module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v2), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.OrliczCondExp
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import TauCeti.Probability.Distributions.TruncatedNormal.Affine
public import TauCeti.Probability.Distributions.TruncatedNormal.Moments

/-!
# Truncated Linear Regression Model, Assumptions, and Basic Expectation Shifts

Foundational definitions, structural assumptions, Orlicz $\psi_1/\psi_2$ norm bridges, and
change-of-measure expectation inequalities for *Linear Regression with Unknown Truncation Beyond
Gaussian Features* (`arXiv:2602.12534v2`):

1. **Truncated linear regression model and observed measures**:
   - `survivalProb`: survival probability $p(x, w; S) = \mathcal{N}(S; \langle w, x \rangle, 1)$.
   - `expectedSurvivalProb`: expected survival mass
     $\mathbb{E}_{x \sim \mathcal{D}}[p(x, w^\star; S^\star)]$.
   - `obsFeatureMeasure`: observed covariate law $\mathcal{D}_{\mathrm{obs}}$ with density
     $p(x, w^\star; S^\star) / \mathbb{E}_{\mathcal{D}}[p(x, w^\star; S^\star)]$ relative to
     $\mathcal{D}$.
   - `responseMarginalMass`: marginal mass
     $\mathcal{D}_y(w; T) = \mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[p(x, w; T)]$.
2. **Union-of-intervals hypothesis class and $(s, q)$-smoothness**:
   - `IsUnionOfIntervals`, `IsUnionOfClosedIntervals`, `IsSmoothDistribution`.
3. **Sub-Gaussian and sub-exponential Orlicz norm bridges**:
   - Equivalence of `ProbabilityTheory.psiOrliczNorm` ($\alpha \in \{1, 2\}$) with the exponential
     moment threshold $\mathbb{E}[\exp((|X|/\sigma)^\alpha)] \le 2$, product bound
     $\|X Y\|_{\psi_1} \le \|X\|_{\psi_2} \|Y\|_{\psi_2}$, and centering bound.
4. **Standing model assumptions and basic expectation inequalities**:
   - `HasSurvivalMass`, `IsSubGaussianFeature`, `HasIdentifiableObsSecondMoment`,
     `HasFeatureMomentBounds`, `integral_obsFeatureMeasure_bounds`,
     `abs_integral_sub_integral_obsFeatureMeasure_le`, and `sq_inner_mean_sub_obsMean_le`.

## Main declarations

- `Papers.«arxiv-2602.12534».survivalProb`
- `Papers.«arxiv-2602.12534».expectedSurvivalProb`
- `Papers.«arxiv-2602.12534».obsFeatureMeasure`
- `Papers.«arxiv-2602.12534».responseMarginalMass`
- `Papers.«arxiv-2602.12534».IsUnionOfIntervals`
- `Papers.«arxiv-2602.12534».IsSmoothDistribution`
- `Papers.«arxiv-2602.12534».HasSurvivalMass`
- `Papers.«arxiv-2602.12534».IsSubGaussianFeature`
- `Papers.«arxiv-2602.12534».HasIdentifiableObsSecondMoment`
- `Papers.«arxiv-2602.12534».HasFeatureMomentBounds`
- `Papers.«arxiv-2602.12534».psiOrliczNorm_mul_le`
- `Papers.«arxiv-2602.12534».integral_obsFeatureMeasure_bounds`
- `Papers.«arxiv-2602.12534».abs_integral_sub_integral_obsFeatureMeasure_le`
- `Papers.«arxiv-2602.12534».sq_inner_mean_sub_obsMean_le`

## Source correspondence

- `def:truncatedRegression`, `eq:DobsMain`, `eq:Dobs`: `obsFeatureMeasure`,
  `integral_obsFeatureMeasure_eq`, `isProbabilityMeasure_obsFeatureMeasure`
- `def:survivalProbability`: `survivalProb`, `expectedSurvivalProb`
- `eq:closenessGuaranteeS`: `responseMarginalMass`
- `def:smoothness`: `IsSmoothDistribution`
- `def:subGaussianNorm`, `eq:subExpSubGausNorm`, `eq:centeredNormBounds`:
  `eOrliczPsiNorm_le_coe_iff_lintegral_exp_le_two`, `psiOrliczNorm_mul_le`,
  `psiOrliczNorm_centered_le`
- `asmp:mass` / `asmp:massMain`: `HasSurvivalMass`
- `asmp:subGaussian` / `asmp:subGaussianMain`: `IsSubGaussianFeature`
- `asmp:conservation` / `asmp:conservationMain`: `HasIdentifiableObsSecondMoment`
- `asmp:moments`: `HasFeatureMomentBounds`
- `asmp:unionOfIntervals`: `IsUnionOfIntervals`, `IsUnionOfClosedIntervals`
- `fact:expectationBounds`: `integral_obsFeatureMeasure_bounds`
- `fact:expectationShift`: `abs_integral_sub_integral_obsFeatureMeasure_le`
- `lem:xMeanDistanceBound`: `sq_inner_mean_sub_obsMean_le`

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2602_12534

/-! ### Section 1: Survival probability and observed feature measure -/

section ModelDefinitions

variable {d : ℕ}

/-- The survival probability $p(x, w; S) = \mathcal{N}(S; \langle w, x \rangle, 1)$ of a covariate
vector $x \in \mathbb{R}^d$ and parameter vector $w \in \mathbb{R}^d$ with respect to a survival
set $S \subseteq \mathbb{R}$. -/
def survivalProb (x w : EuclideanSpace ℝ (Fin d)) (S : Set ℝ) : ℝ :=
  (gaussianReal ⟪w, x⟫_ℝ 1).real S

theorem survivalProb_def (x w : EuclideanSpace ℝ (Fin d)) (S : Set ℝ) :
    survivalProb x w S = (gaussianReal ⟪w, x⟫_ℝ 1).real S := rfl

/-- The survival probability $p(x, w; S)$ is nonnegative. -/
theorem survivalProb_nonneg (x w : EuclideanSpace ℝ (Fin d)) (S : Set ℝ) :
    0 ≤ survivalProb x w S :=
  measureReal_nonneg

/-- The survival probability $p(x, w; S)$ is at most $1$. -/
theorem survivalProb_le_one (x w : EuclideanSpace ℝ (Fin d)) (S : Set ℝ) :
    survivalProb x w S ≤ 1 :=
  measureReal_le_one

@[simp]
theorem survivalProb_univ (x w : EuclideanSpace ℝ (Fin d)) :
    survivalProb x w Set.univ = 1 := by
  simp [survivalProb_def]

@[simp]
theorem survivalProb_empty (x w : EuclideanSpace ℝ (Fin d)) :
    survivalProb x w ∅ = 0 := by
  simp [survivalProb_def]

/-- Monotonicity of `survivalProb` with respect to the survival set $S$. -/
theorem survivalProb_mono (x w : EuclideanSpace ℝ (Fin d)) {S T : Set ℝ} (hST : S ⊆ T) :
    survivalProb x w S ≤ survivalProb x w T :=
  measureReal_mono hST (measure_ne_top _ _)

/-- Expressing the Gaussian mass $(gaussianReal \mu 1).real S$ as a Lebesgue integral of the
indicator-weighted Gaussian density. -/
theorem gaussianReal_real_eq_integral_indicator (μ : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (gaussianReal μ 1).real S = ∫ z, S.indicator (gaussianPDFReal μ 1) z := by
  rw [measureReal_def, gaussianReal_of_var_ne_zero μ one_ne_zero, withDensity_apply _ hS]
  simp_rw [gaussianPDF_def]
  rw [← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun z ↦ gaussianPDFReal_nonneg μ 1 z)
      (measurable_gaussianPDFReal μ 1).aestronglyMeasurable.restrict,
    integral_indicator hS]

private lemma measurable_gaussianReal_real {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (fun μ : ℝ ↦ (gaussianReal μ 1).real S) := by
  have hfun : (fun μ : ℝ ↦ (gaussianReal μ 1).real S) =
      fun μ : ℝ ↦ ∫ z, S.indicator (fun _ ↦ (1 : ℝ)) z * gaussianPDFReal μ 1 z := by
    ext μ
    rw [gaussianReal_real_eq_integral_indicator μ hS]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ S <;> simp [hz]
  rw [hfun]
  have hmeas_prod : StronglyMeasurable
      (fun p : ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) p.2 * gaussianPDFReal p.1 1 p.2) := by
    refine ((measurable_const.indicator hS).comp measurable_snd).stronglyMeasurable.mul ?_
    have hpdf : Continuous (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 1 p.2) := by
      unfold gaussianPDFReal
      fun_prop
    exact hpdf.stronglyMeasurable
  exact hmeas_prod.integral_prod_right'.measurable

/-- For any measurable survival set $S \subseteq \mathbb{R}$, $x \mapsto p(x, w; S)$ is
measurable. -/
@[fun_prop]
theorem measurable_survivalProb (w : EuclideanSpace ℝ (Fin d)) {S : Set ℝ}
    (hS : MeasurableSet S) : Measurable (fun x ↦ survivalProb x w S) :=
  (measurable_gaussianReal_real hS).comp (continuous_const.inner continuous_id).measurable

/-- On any finite measure space, $x \mapsto p(x, w; S)$ is integrable for measurable $S$. -/
theorem integrable_survivalProb (D : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure D]
    (w : EuclideanSpace ℝ (Fin d)) {S : Set ℝ} (hS : MeasurableSet S) :
    Integrable (fun x ↦ survivalProb x w S) D :=
  Integrable.of_mem_Icc 0 1 (measurable_survivalProb w hS).aemeasurable
    (ae_of_all _ fun x ↦ ⟨survivalProb_nonneg x w S, survivalProb_le_one x w S⟩)

/-- The expected survival probability $\mathbb{E}_{x \sim \mathcal{D}}[p(x, w^\star; S^\star)]$
under the base feature distribution $\mathcal{D}$. -/
def expectedSurvivalProb (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) : ℝ :=
  ∫ x, survivalProb x wStar SStar ∂D

theorem expectedSurvivalProb_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    expectedSurvivalProb D wStar SStar = ∫ x, survivalProb x wStar SStar ∂D := rfl

/-- The expected survival probability is nonnegative. -/
theorem expectedSurvivalProb_nonneg (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    0 ≤ expectedSurvivalProb D wStar SStar :=
  integral_nonneg fun x ↦ survivalProb_nonneg x wStar SStar

/-- On a probability space, the expected survival probability is at most $1$. -/
theorem expectedSurvivalProb_le_one (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (wStar : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ}
    (hS : MeasurableSet SStar) :
    expectedSurvivalProb D wStar SStar ≤ 1 := by
  calc expectedSurvivalProb D wStar SStar
      ≤ ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂D :=
        integral_mono (integrable_survivalProb D wStar hS) (integrable_const 1)
          fun x ↦ survivalProb_le_one x wStar SStar
    _ = 1 := by simp

/-- The observed feature distribution $\mathcal{D}_{\mathrm{obs}}$ on $\mathbb{R}^d$, defined by
reweighting $\mathcal{D}$ by the normalized survival probability
$p(x, w^\star; S^\star) / \mathbb{E}_{x \sim \mathcal{D}}[p(x, w^\star; S^\star)]$. -/
def obsFeatureMeasure (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  D.withDensity (fun x ↦ ENNReal.ofReal
    (survivalProb x wStar SStar / expectedSurvivalProb D wStar SStar))

theorem obsFeatureMeasure_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) :
    obsFeatureMeasure D wStar SStar = D.withDensity (fun x ↦ ENNReal.ofReal
      (survivalProb x wStar SStar / expectedSurvivalProb D wStar SStar)) := rfl

/-- When the expected survival probability is strictly positive and $S^\star$ is measurable,
$\mathcal{D}_{\mathrm{obs}}$ is a probability measure. -/
theorem isProbabilityMeasure_obsFeatureMeasure (D : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure D] (wStar : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ}
    (hS : MeasurableSet SStar) (hpos : 0 < expectedSurvivalProb D wStar SStar) :
    IsProbabilityMeasure (obsFeatureMeasure D wStar SStar) := by
  refine ⟨?_⟩
  rw [obsFeatureMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun x ↦ survivalProb x wStar SStar /
      expectedSurvivalProb D wStar SStar) D :=
    (integrable_survivalProb D wStar hS).div_const _
  have hnn : 0 ≤ᵐ[D] fun x ↦ survivalProb x wStar SStar /
      expectedSurvivalProb D wStar SStar :=
    ae_of_all _ fun x ↦ div_nonneg (survivalProb_nonneg x wStar SStar) hpos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div,
    ← expectedSurvivalProb_def, div_self hpos.ne', ENNReal.ofReal_one]

/-- Bochner integral against $\mathcal{D}_{\mathrm{obs}}$ expressed as a survival-weighted integral
against the base feature distribution $\mathcal{D}$. -/
theorem integral_obsFeatureMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Measure (EuclideanSpace ℝ (Fin d))) (wStar : EuclideanSpace ℝ (Fin d))
    {SStar : Set ℝ} (hS : MeasurableSet SStar) (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x, f x ∂(obsFeatureMeasure D wStar SStar) =
      ∫ x, (survivalProb x wStar SStar / expectedSurvivalProb D wStar SStar) • f x ∂D := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal
      (survivalProb x wStar SStar / expectedSurvivalProb D wStar SStar)) :=
    ((measurable_survivalProb wStar hS).div_const _).ennreal_ofReal
  have hlt : ∀ᵐ x ∂D, ENNReal.ofReal
      (survivalProb x wStar SStar / expectedSurvivalProb D wStar SStar) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [obsFeatureMeasure_def, integral_withDensity_eq_integral_toReal_smul hm hlt]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hZ : 0 ≤ expectedSurvivalProb D wStar SStar
  · rw [ENNReal.toReal_ofReal (div_nonneg (survivalProb_nonneg x wStar SStar) hZ)]
  · have hnp : expectedSurvivalProb D wStar SStar ≤ 0 := le_of_not_ge hZ
    have h0 : expectedSurvivalProb D wStar SStar = 0 :=
      le_antisymm hnp (expectedSurvivalProb_nonneg D wStar SStar)
    simp [h0]

/-- Real-valued integral against $\mathcal{D}_{\mathrm{obs}}$ as a ratio of expectations under
$\mathcal{D}$. -/
theorem integral_obsFeatureMeasure_real (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) {SStar : Set ℝ} (hS : MeasurableSet SStar)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂(obsFeatureMeasure D wStar SStar) =
      (∫ x, survivalProb x wStar SStar * f x ∂D) / expectedSurvivalProb D wStar SStar := by
  rw [integral_obsFeatureMeasure_eq D wStar hS f]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]

/-- Integrability transfer from $\mathcal{D}$ to $\mathcal{D}_{\mathrm{obs}}$ for any measurable
survival set $S^\star$. -/
theorem integrable_obsFeatureMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Measure (EuclideanSpace ℝ (Fin d))} {wStar : EuclideanSpace ℝ (Fin d)}
    {SStar : Set ℝ} (hS : MeasurableSet SStar) {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : Integrable f D) :
    Integrable f (obsFeatureMeasure D wStar SStar) := by
  set Z := expectedSurvivalProb D wStar SStar
  set g : EuclideanSpace ℝ (Fin d) → ℝ≥0 :=
    fun x ↦ (ENNReal.ofReal (survivalProb x wStar SStar / Z)).toNNReal
  have hg_meas : Measurable g :=
    (((measurable_survivalProb wStar hS).div_const Z).ennreal_ofReal).ennreal_toNNReal
  have hwd : obsFeatureMeasure D wStar SStar = D.withDensity (fun x ↦ (g x : ℝ≥0∞)) := by
    rw [obsFeatureMeasure_def]
    exact congrArg D.withDensity (funext fun x ↦
      (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm)
  rw [hwd, integrable_withDensity_iff_integrable_smul₀ hg_meas.aemeasurable]
  refine (hf.norm.const_mul |Z|⁻¹).mono'
    (hg_meas.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [NNReal.smul_def, norm_smul, Real.norm_of_nonneg (g x).coe_nonneg]
  have hle : (g x : ℝ) ≤ |Z|⁻¹ := by
    change (ENNReal.ofReal (survivalProb x wStar SStar / Z)).toReal ≤ |Z|⁻¹
    by_cases hZ : 0 < Z
    · rw [ENNReal.toReal_ofReal (div_nonneg (survivalProb_nonneg x wStar SStar) hZ.le),
        abs_of_pos hZ, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hZ.le) (survivalProb_le_one x wStar SStar)
    · have hZ0 : Z = 0 := le_antisymm (not_lt.mp hZ) (expectedSurvivalProb_nonneg D wStar SStar)
      simp [hZ0]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg (f x))

/-- The marginal response mass
$\mathcal{D}_y(w; T) = \mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[p(x, w; T)]$ placed on
$T \subseteq \mathbb{R}$ when $x \sim \mathcal{D}_{\mathrm{obs}}$ and
$y \mid x \sim \mathcal{N}(\langle w, x \rangle, 1)$. -/
def responseMarginalMass (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar w : EuclideanSpace ℝ (Fin d)) (SStar T : Set ℝ) : ℝ :=
  ∫ x, survivalProb x w T ∂(obsFeatureMeasure D wStar SStar)

theorem responseMarginalMass_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar w : EuclideanSpace ℝ (Fin d)) (SStar T : Set ℝ) :
    responseMarginalMass D wStar w SStar T =
      ∫ x, survivalProb x w T ∂(obsFeatureMeasure D wStar SStar) := rfl

end ModelDefinitions

/-! ### Section 2: Union-of-intervals hypothesis class and $(s, q)$-smoothness -/

section SmoothnessAndIntervals

/-- A subset $S \subseteq \mathbb{R}$ belongs to the class $\mathcal{S}_k$ of unions of at most $k$
(possibly unbounded) intervals in $\mathbb{R}$ if $S = \bigcup_{i < k} I_i$ for order-connected sets
$I_i \subseteq \mathbb{R}$. -/
def IsUnionOfIntervals (k : ℕ) (S : Set ℝ) : Prop :=
  ∃ I : Fin k → Set ℝ, (∀ i, Set.OrdConnected (I i)) ∧ S = ⋃ i, I i

theorem isUnionOfIntervals_def (k : ℕ) (S : Set ℝ) :
    IsUnionOfIntervals k S ↔
      ∃ I : Fin k → Set ℝ, (∀ i, Set.OrdConnected (I i)) ∧ S = ⋃ i, I i := Iff.rfl

/-- A subset $S \subseteq \mathbb{R}$ is a union of at most $k$ closed intervals $[a_i, b_i]$. -/
def IsUnionOfClosedIntervals (k : ℕ) (S : Set ℝ) : Prop :=
  ∃ a b : Fin k → ℝ, S = ⋃ i, Set.Icc (a i) (b i)

theorem isUnionOfClosedIntervals_def (k : ℕ) (S : Set ℝ) :
    IsUnionOfClosedIntervals k S ↔ ∃ a b : Fin k → ℝ, S = ⋃ i, Set.Icc (a i) (b i) := Iff.rfl

/-- Every union of at most $k$ closed intervals is a union of at most $k$ intervals. -/
theorem IsUnionOfClosedIntervals.isUnionOfIntervals {k : ℕ} {S : Set ℝ}
    (hS : IsUnionOfClosedIntervals k S) : IsUnionOfIntervals k S := by
  rcases hS with ⟨a, b, rfl⟩
  exact ⟨fun i ↦ Set.Icc (a i) (b i), fun i ↦ Set.ordConnected_Icc, rfl⟩

/-- Every union of at most $k$ closed intervals is Borel measurable. -/
theorem IsUnionOfClosedIntervals.measurableSet {k : ℕ} {S : Set ℝ}
    (hS : IsUnionOfClosedIntervals k S) : MeasurableSet S := by
  rcases hS with ⟨a, b, rfl⟩
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_Icc

/-- **Definition 3.1 (`def:smoothness`)**: A probability distribution $\mu$ is $(s, q)$-smooth with
respect to $\mu^\star$ ($s \in (0, 1]$, $q \ge 1$) if for every measurable set $S$,
$\mu^\star(S) \le \frac{1}{s} \mu(S)^{1/q}$. -/
def IsSmoothDistribution {Ω : Type*} [MeasurableSpace Ω]
    (s q : ℝ) (μ μStar : Measure Ω) : Prop :=
  0 < s ∧ s ≤ 1 ∧ 1 ≤ q ∧ ∀ S : Set Ω, MeasurableSet S →
    μStar.real S ≤ (1 / s) * (μ.real S) ^ (1 / q)

theorem isSmoothDistribution_def {Ω : Type*} [MeasurableSpace Ω]
    (s q : ℝ) (μ μStar : Measure Ω) :
    IsSmoothDistribution s q μ μStar ↔
      0 < s ∧ s ≤ 1 ∧ 1 ≤ q ∧ ∀ S : Set Ω, MeasurableSet S →
        μStar.real S ≤ (1 / s) * (μ.real S) ^ (1 / q) := Iff.rfl

end SmoothnessAndIntervals

/-! ### Section 3: Sub-Gaussian and sub-exponential Orlicz norm bridges -/

section OrliczNormBridges

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition C.8 (`def:subGaussianNorm`)**: On a probability space, for $\alpha > 0$ and
$c > 0$, `eOrliczPsiNorm α X μ ≤ c` holds if and only if
$\mathbb{E}[\exp((|X| / c)^\alpha)] \le 2$. -/
theorem eOrliczPsiNorm_le_coe_iff_lintegral_exp_le_two {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ)
    {c : ℝ≥0} (hc : 0 < c) :
    eOrliczPsiNorm α X μ ≤ (c : ℝ≥0∞) ↔
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / (c : ℝ)) ^ α)) ∂μ ≤ 2 := by
  rw [eOrliczPsiNorm_le_coe_iff hα hX hc]
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp ((|X ω| / (c : ℝ)) ^ α)) =
      ENNReal.ofReal (psiOrlicz α (|X ω| / (c : ℝ))) + 1 := fun ω ↦ by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add
      (psiOrlicz_nonneg α (div_nonneg (abs_nonneg _) c.coe_nonneg)) zero_le_one,
      psiOrlicz_def, sub_add_cancel]
  simp_rw [hpt]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    show (2 : ℝ≥0∞) = 1 + 1 from one_add_one_eq_two.symm]
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).symm

/-- Real-valued threshold criterion for `psiOrliczNorm α X μ ≤ c` from
$\mathbb{E}[\exp((|X| / c)^\alpha)] \le 2$. -/
theorem psiOrliczNorm_le_of_lintegral_exp_le_two {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / c) ^ α)) ∂μ ≤ 2) :
    MemOrliczPsi α X μ ∧ psiOrliczNorm α X μ ≤ c := by
  set cNN : ℝ≥0 := ⟨c, hc.le⟩
  have hcNN : 0 < cNN := NNReal.coe_pos.mp hc
  have he : eOrliczPsiNorm α X μ ≤ (cNN : ℝ≥0∞) :=
    (eOrliczPsiNorm_le_coe_iff_lintegral_exp_le_two hα hX hcNN).mpr h
  rw [← ENNReal.ofReal_coe_nnreal] at he
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top he,
    ENNReal.toReal_le_of_le_ofReal hc.le he⟩

/-- If $\mathbb{E}[\exp((|X| / \sigma)^\alpha)] \le B$ with $B \ge 2$, then by Jensen's inequality
$X \in L^{\psi_\alpha}(\mu)$ and
$\|X\|_{\psi_\alpha} \le \sigma \cdot (\log B / \log 2)^{1/\alpha}$. -/
theorem psiOrliczNorm_le_of_lintegral_exp_le {α σ B : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hB : 2 ≤ B) {X : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : AEStronglyMeasurable X μ)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / σ) ^ α)) ∂μ ≤ ENNReal.ofReal B) :
    MemOrliczPsi α X μ ∧
      psiOrliczNorm α X μ ≤ σ * (Real.log B / Real.log 2) ^ (1 / α) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB_pos : 0 < B := zero_lt_two.trans_le hB
  have hlogB : Real.log 2 ≤ Real.log B := Real.log_le_log zero_lt_two hB
  set k : ℝ := Real.log B / Real.log 2
  have hk1 : 1 ≤ k := (one_le_div hlog2).mpr hlogB
  have hk_pos : 0 < k := zero_lt_one.trans_le hk1
  set c : ℝ := σ * k ^ (1 / α)
  have hc_pos : 0 < c := mul_pos hσ (Real.rpow_pos_of_pos hk_pos _)
  have hB1k : B ^ (1 / k) = 2 := by
    rw [Real.rpow_def_of_pos hB_pos, show Real.log B * (1 / k) = Real.log 2 by
      dsimp [k]; field_simp [hlog2.ne', (hlog2.trans_le hlogB).ne'],
      Real.exp_log zero_lt_two]
  have h1k : 0 ≤ 1 - 1 / k := sub_nonneg.mpr (div_le_one_of_le₀ hk1 hk_pos.le)
  refine psiOrliczNorm_le_of_lintegral_exp_le_two hα hc_pos hX ?_
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp ((|X ω| / c) ^ α)) ≤
      ENNReal.ofReal (2 * (1 - 1 / k)) +
        ENNReal.ofReal (2 / (k * B)) * ENNReal.ofReal (Real.exp ((|X ω| / σ) ^ α)) := fun ω ↦ by
    have hexp_nn : 0 ≤ Real.exp ((|X ω| / σ) ^ α) := Real.exp_nonneg _
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg zero_le_two h1k) (mul_nonneg (by positivity) hexp_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiv : (|X ω| / c) ^ α = (|X ω| / σ) ^ α / k := by
      rw [show |X ω| / c = (|X ω| / σ) / k ^ (1 / α) by dsimp [c]; ring,
        Real.div_rpow (div_nonneg (abs_nonneg _) hσ.le) (Real.rpow_nonneg hk_pos.le _),
        ← Real.rpow_mul hk_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    rw [hdiv]
    set u : ℝ := (|X ω| / σ) ^ α
    have hamgm := Real.geom_mean_le_arith_mean2_weighted h1k (one_div_nonneg.mpr hk_pos.le)
      zero_le_one (div_nonneg (Real.exp_nonneg u) hB_pos.le) (sub_add_cancel 1 (1 / k))
    rw [Real.one_rpow, one_mul, Real.div_rpow (Real.exp_nonneg u) hB_pos.le, hB1k,
      ← Real.exp_mul, mul_one_div] at hamgm
    have hmul : 1 / k * (Real.exp u / B) = (1 / (k * B)) * Real.exp u := by ring
    have h2 : 2 / (k * B) * Real.exp u = 2 * ((1 / (k * B)) * Real.exp u) := by ring
    rw [hmul] at hamgm
    rw [h2]
    linarith
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left h zero_le) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg zero_le_two h1k) (by positivity)]
  have hsum : 2 * (1 - 1 / k) + 2 / (k * B) * B = 2 := by
    field_simp [hk_pos.ne', hB_pos.ne']; ring
  rw [hsum, ENNReal.ofReal_ofNat]

/-- **Equation (5) (`eq:subExpSubGausNorm`)**: For any two sub-Gaussian random variables
$X, Y \in L^{\psi_2}(\mu)$, their product belongs to $L^{\psi_1}(\mu)$ and satisfies
$\|X Y\|_{\psi_1} \le \|X\|_{\psi_2} \|Y\|_{\psi_2}$. -/
theorem eOrliczPsiNorm_one_mul_le {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ) :
    eOrliczPsiNorm 1 (fun ω ↦ X ω * Y ω) μ ≤ eOrliczPsiNorm 2 X μ * eOrliczPsiNorm 2 Y μ := by
  by_cases htop : eOrliczPsiNorm 2 X μ = ⊤ ∨ eOrliczPsiNorm 2 Y μ = ⊤
  · rcases htop with hXt | hYt
    · by_cases hY0 : eOrliczPsiNorm 2 Y μ = 0
      · have haeY : Y =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_two hY).mp hY0
        have haeXY : (fun ω ↦ X ω * Y ω) =ᵐ[μ] 0 :=
          haeY.mono fun ω hω ↦ by simp [hω]
        rw [eOrliczPsiNorm_congr_ae haeXY, eOrliczPsiNorm_zero zero_lt_one]
        exact zero_le
      · rw [hXt, ENNReal.top_mul hY0]; exact le_top
    · by_cases hX0 : eOrliczPsiNorm 2 X μ = 0
      · have haeX : X =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_two hX).mp hX0
        have haeXY : (fun ω ↦ X ω * Y ω) =ᵐ[μ] 0 :=
          haeX.mono fun ω hω ↦ by simp [hω]
        rw [eOrliczPsiNorm_congr_ae haeXY, eOrliczPsiNorm_zero zero_lt_one]
        exact zero_le
      · rw [hYt, ENNReal.mul_top hX0]; exact le_top
  · push Not at htop
    rcases htop with ⟨hXm, hYm⟩
    by_cases hX0 : eOrliczPsiNorm 2 X μ = 0
    · have haeX : X =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_two hX).mp hX0
      have haeXY : (fun ω ↦ X ω * Y ω) =ᵐ[μ] 0 :=
        haeX.mono fun ω hω ↦ by simp [hω]
      rw [eOrliczPsiNorm_congr_ae haeXY, eOrliczPsiNorm_zero zero_lt_one]
      exact zero_le
    by_cases hY0 : eOrliczPsiNorm 2 Y μ = 0
    · have haeY : Y =ᵐ[μ] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_two hY).mp hY0
      have haeXY : (fun ω ↦ X ω * Y ω) =ᵐ[μ] 0 :=
        haeY.mono fun ω hω ↦ by simp [hω]
      rw [eOrliczPsiNorm_congr_ae haeXY, eOrliczPsiNorm_zero zero_lt_one]
      exact zero_le
    set cX : ℝ≥0 := (eOrliczPsiNorm 2 X μ).toNNReal
    set cY : ℝ≥0 := (eOrliczPsiNorm 2 Y μ).toNNReal
    have hcX : 0 < cX := ENNReal.toNNReal_pos hX0 hXm
    have hcY : 0 < cY := ENNReal.toNNReal_pos hY0 hYm
    have hmodX : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / (cX : ℝ))) ∂μ ≤ 1 :=
      (eOrliczPsiNorm_le_coe_iff zero_lt_two hX hcX).mp (ENNReal.coe_toNNReal hXm).symm.le
    have hmodY : ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|Y ω| / (cY : ℝ))) ∂μ ≤ 1 :=
      (eOrliczPsiNorm_le_coe_iff zero_lt_two hY hcY).mp (ENNReal.coe_toNNReal hYm).symm.le
    have hpt : ∀ ω, ENNReal.ofReal (psiOrlicz 1 (|X ω * Y ω| / ((cX * cY : ℝ≥0) : ℝ))) ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (psiOrlicz 2 (|X ω| / (cX : ℝ))) +
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (psiOrlicz 2 (|Y ω| / (cY : ℝ))) := fun ω ↦ by
      have ha : 0 ≤ psiOrlicz 2 (|X ω| / (cX : ℝ)) := psiOrlicz_nonneg 2 (by positivity)
      have hb : 0 ≤ psiOrlicz 2 (|Y ω| / (cY : ℝ)) := psiOrlicz_nonneg 2 (by positivity)
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [psiOrlicz_def, Real.rpow_one, Real.rpow_two, NNReal.coe_mul, abs_mul]
      set u : ℝ := |X ω| / (cX : ℝ)
      set v : ℝ := |Y ω| / (cY : ℝ)
      have huv : |X ω| * |Y ω| / ((cX : ℝ) * (cY : ℝ)) = u * v :=
        (div_mul_div_comm _ _ _ _).symm
      rw [huv]
      have hsq : u * v ≤ 1 / 2 * u ^ 2 + 1 / 2 * v ^ 2 := by
        have : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
        linarith
      have hexp1 : Real.exp (u * v) ≤ Real.exp (1 / 2 * u ^ 2 + 1 / 2 * v ^ 2) :=
        Real.exp_le_exp.mpr hsq
      have hconv := convexOn_exp.2 (mem_univ (u ^ 2)) (mem_univ (v ^ 2))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      linarith
    have hmodXY :
        ∫⁻ ω, ENNReal.ofReal (psiOrlicz 1 (|X ω * Y ω| / ((cX * cY : ℝ≥0) : ℝ))) ∂μ ≤ 1 := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left'
        ((measurable_psiOrlicz_comp_abs zero_lt_two hX cX).const_mul _)]
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (1 / 2) * ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|X ω| / (cX : ℝ))) ∂μ +
            ENNReal.ofReal (1 / 2) * ∫⁻ ω, ENNReal.ofReal (psiOrlicz 2 (|Y ω| / (cY : ℝ))) ∂μ
          ≤ ENNReal.ofReal (1 / 2) * 1 + ENNReal.ofReal (1 / 2) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hmodX zero_le)
              (mul_le_mul_of_nonneg_left hmodY zero_le)
        _ = 1 := by
            rw [mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
            norm_num
    have hle : eOrliczPsiNorm 1 (fun ω ↦ X ω * Y ω) μ ≤ ((cX * cY : ℝ≥0) : ℝ≥0∞) :=
      (eOrliczPsiNorm_le_coe_iff zero_lt_one (hX.mul hY) (mul_pos hcX hcY)).mpr hmodXY
    rwa [ENNReal.coe_mul, ENNReal.coe_toNNReal hXm, ENNReal.coe_toNNReal hYm] at hle
where
  measurable_psiOrlicz_comp_abs {α : ℝ} (hα : 0 < α) {Z : Ω → ℝ}
      (hZ : AEStronglyMeasurable Z μ) (c : ℝ≥0) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (psiOrlicz α (|Z ω| / (c : ℝ)))) μ :=
    ((continuous_psiOrlicz_abs hα c.coe_nonneg).comp_aestronglyMeasurable
      hZ).aemeasurable.ennreal_ofReal

/-- **Equation (5) (`eq:subExpSubGausNorm`, real-valued form)**: For any two sub-Gaussian random
variables $X, Y \in L^{\psi_2}(\mu)$, their product satisfies `MemOrliczPsi 1 (X * Y) μ` and
`psiOrliczNorm 1 (fun ω ↦ X ω * Y ω) μ ≤ psiOrliczNorm 2 X μ * psiOrliczNorm 2 Y μ`. -/
theorem psiOrliczNorm_mul_le {X Y : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hXm : MemOrliczPsi 2 X μ) (hYm : MemOrliczPsi 2 Y μ) :
    MemOrliczPsi 1 (fun ω ↦ X ω * Y ω) μ ∧
      psiOrliczNorm 1 (fun ω ↦ X ω * Y ω) μ ≤ psiOrliczNorm 2 X μ * psiOrliczNorm 2 Y μ := by
  have he := eOrliczPsiNorm_one_mul_le hX hY
  have hfin : eOrliczPsiNorm 2 X μ * eOrliczPsiNorm 2 Y μ ≠ ⊤ :=
    ENNReal.mul_ne_top hXm hYm
  refine ⟨ne_top_of_le_ne_top hfin he, ?_⟩
  have hto := ENNReal.toReal_mono hfin he
  rw [ENNReal.toReal_mul] at hto
  exact hto

/-- **Equation (6) (`eq:centeredNormBounds`)**: For $\alpha \ge 1$ on a probability space,
centering a random variable $X \in L^{\psi_\alpha}(\mu)$ increases its $\psi_\alpha$ norm by at
most a factor of $2$. -/
theorem psiOrliczNorm_centered_le {α : ℝ} (hα : 1 ≤ α) {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ) :
    MemOrliczPsi α (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ∧
      psiOrliczNorm α (fun ω ↦ X ω - ∫ x, X x ∂μ) μ ≤ 2 * psiOrliczNorm α X μ :=
  psiOrliczNorm_sub_integral_le_two_mul hα hX hmem

end OrliczNormBridges

/-! ### Section 4: Standing assumptions and basic expectation inequalities -/

section AssumptionsAndBasicFacts

variable {d : ℕ}

/-- **Assumption 1 (`asmp:mass` / `asmp:massMain`)**: There is $\alpha \in (0, 1]$ such that
$\mathbb{E}_{x \sim \mathcal{D}}[p(x, w^\star; S^\star)] \ge \alpha$. -/
def HasSurvivalMass (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ α ≤ expectedSurvivalProb D wStar SStar

theorem hasSurvivalMass_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) (α : ℝ) :
    HasSurvivalMass D wStar SStar α ↔
      0 < α ∧ α ≤ 1 ∧ α ≤ expectedSurvivalProb D wStar SStar := Iff.rfl

theorem HasSurvivalMass.expectedSurvivalProb_pos {D : Measure (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α : ℝ}
    (h : HasSurvivalMass D wStar SStar α) :
    0 < expectedSurvivalProb D wStar SStar :=
  h.1.trans_le h.2.2

/-- **Assumption 2 (`asmp:subGaussian` / `asmp:subGaussianMain`)**: There is $\sigma \ge 1$ such
that $x \sim \mathcal{D}$ is $\sigma$-sub-Gaussian, i.e., for every unit vector
$v \in \mathbb{R}^d$,
$\|\langle x - \mathbb{E}_{\mathcal{D}}[x], v \rangle\|_{\psi_2} \le \sigma$. -/
def IsSubGaussianFeature (D : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ) : Prop :=
  1 ≤ σ ∧ Integrable id D ∧
    ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      MemOrliczPsi 2 (fun x ↦ ⟪x - ∫ x', x' ∂D, v⟫_ℝ) D ∧
        psiOrliczNorm 2 (fun x ↦ ⟪x - ∫ x', x' ∂D, v⟫_ℝ) D ≤ σ

theorem isSubGaussianFeature_def (D : Measure (EuclideanSpace ℝ (Fin d))) (σ : ℝ) :
    IsSubGaussianFeature D σ ↔
      1 ≤ σ ∧ Integrable id D ∧
        ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
          MemOrliczPsi 2 (fun x ↦ ⟪x - ∫ x', x' ∂D, v⟫_ℝ) D ∧
            psiOrliczNorm 2 (fun x ↦ ⟪x - ∫ x', x' ∂D, v⟫_ℝ) D ≤ σ := Iff.rfl

/-- **Assumption 3 (`asmp:conservation` / `asmp:conservationMain`)**: There is $\rho > 0$ such
that $\mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[x x^\top] \succeq \rho^2 I$, i.e., for every
vector $v \in \mathbb{R}^d$,
$\rho^2 \|v\|^2 \le \mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[\langle x, v \rangle^2]$. -/
def HasIdentifiableObsSecondMoment (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ v : EuclideanSpace ℝ (Fin d),
    ρ ^ 2 * ‖v‖ ^ 2 ≤ ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂(obsFeatureMeasure D wStar SStar)

theorem hasIdentifiableObsSecondMoment_def (D : Measure (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d)) (SStar : Set ℝ) (ρ : ℝ) :
    HasIdentifiableObsSecondMoment D wStar SStar ρ ↔
      0 < ρ ∧ ∀ v : EuclideanSpace ℝ (Fin d),
        ρ ^ 2 * ‖v‖ ^ 2 ≤ ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂(obsFeatureMeasure D wStar SStar) := Iff.rfl

/-- **Assumption 4 (`asmp:moments`)**: There exist constants $\Lambda, M \ge 0$ such that for any
unit vector $v \in \mathbb{R}^d$,
$\mathbb{E}_{x \sim \mathcal{D}}[\langle x, v \rangle^2] \le \Lambda^2$ and
$\mathbb{E}_{x \sim \mathcal{D}}[\langle x, v \rangle^4] \le M^4$. -/
def HasFeatureMomentBounds (D : Measure (EuclideanSpace ℝ (Fin d))) (Λ M : ℝ) : Prop :=
  0 ≤ Λ ∧ 0 ≤ M ∧ (∀ v : EuclideanSpace ℝ (Fin d), MemLp (fun x ↦ ⟪x, v⟫_ℝ) 2 D) ∧
    (∀ v : EuclideanSpace ℝ (Fin d), MemLp (fun x ↦ ⟪x, v⟫_ℝ) 4 D) ∧
    ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      (∫ x, ⟪x, v⟫_ℝ ^ 2 ∂D ≤ Λ ^ 2) ∧ (∫ x, ⟪x, v⟫_ℝ ^ 4 ∂D ≤ M ^ 4)

theorem hasFeatureMomentBounds_def (D : Measure (EuclideanSpace ℝ (Fin d))) (Λ M : ℝ) :
    HasFeatureMomentBounds D Λ M ↔
      0 ≤ Λ ∧ 0 ≤ M ∧ (∀ v : EuclideanSpace ℝ (Fin d), MemLp (fun x ↦ ⟪x, v⟫_ℝ) 2 D) ∧
        (∀ v : EuclideanSpace ℝ (Fin d), MemLp (fun x ↦ ⟪x, v⟫_ℝ) 4 D) ∧
        ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
          (∫ x, ⟪x, v⟫_ℝ ^ 2 ∂D ≤ Λ ^ 2) ∧ (∫ x, ⟪x, v⟫_ℝ ^ 4 ∂D ≤ M ^ 4) := Iff.rfl

/-- Homogeneous scaling of the second-moment bound in `HasFeatureMomentBounds`: for any vector
$v \in \mathbb{R}^d$,
$\mathbb{E}_{x \sim \mathcal{D}}[\langle x, v \rangle^2] \le \Lambda^2 \|v\|^2$. -/
theorem HasFeatureMomentBounds.integral_inner_sq_le {D : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ M : ℝ} (hmom : HasFeatureMomentBounds D Λ M) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂D ≤ Λ ^ 2 * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnorm.ne']
    have h1 := (hmom.2.2.2.2 u hu).1
    have hscale : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫_ℝ ^ 2) =
        fun x ↦ ‖v‖ ^ 2 * ⟪x, u⟫_ℝ ^ 2 := by
      ext x
      simp only [u, inner_smul_right]
      field_simp [hnorm.ne']
    rw [hscale, integral_const_mul, mul_comm (‖v‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- Homogeneous scaling of the fourth-moment bound in `HasFeatureMomentBounds`: for any vector
$v \in \mathbb{R}^d$,
$\mathbb{E}_{x \sim \mathcal{D}}[\langle x, v \rangle^4] \le M^4 \|v\|^4$. -/
theorem HasFeatureMomentBounds.integral_inner_pow_four_le {D : Measure (EuclideanSpace ℝ (Fin d))}
    {Λ M : ℝ} (hmom : HasFeatureMomentBounds D Λ M) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪x, v⟫_ℝ ^ 4 ∂D ≤ M ^ 4 * ‖v‖ ^ 4 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnorm.ne']
    have h1 := (hmom.2.2.2.2 u hu).2
    have hscale : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, v⟫_ℝ ^ 4) =
        fun x ↦ ‖v‖ ^ 4 * ⟪x, u⟫_ℝ ^ 4 := by
      ext x
      simp only [u, inner_smul_right]
      field_simp [hnorm.ne']
    rw [hscale, integral_const_mul, mul_comm (‖v‖ ^ 4)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- **Fact C.4 (`fact:expectationBounds`)**: Under Assumption 1 (`HasSurvivalMass`), for any
integrable nonnegative function $f : \mathbb{R}^d \to \mathbb{R}_{\ge 0}$,
$$\mathbb{E}_{\mathcal{D}}[p_{S^\star}(x) f(x)] \le \mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[f(x)]
  \le \frac{1}{\alpha} \mathbb{E}_{\mathcal{D}}[p_{S^\star}(x) f(x)]
  \le \frac{1}{\alpha} \mathbb{E}_{\mathcal{D}}[f(x)].$$ -/
theorem integral_obsFeatureMeasure_bounds {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f D) (hnn : ∀ x, 0 ≤ f x) :
    ∫ x, survivalProb x wStar SStar * f x ∂D ≤
        ∫ x, f x ∂(obsFeatureMeasure D wStar SStar) ∧
      ∫ x, f x ∂(obsFeatureMeasure D wStar SStar) ≤
        (1 / α) * ∫ x, survivalProb x wStar SStar * f x ∂D ∧
      (1 / α) * ∫ x, survivalProb x wStar SStar * f x ∂D ≤
        (1 / α) * ∫ x, f x ∂D := by
  have hZ_pos : 0 < expectedSurvivalProb D wStar SStar := hmass.expectedSurvivalProb_pos
  have hZ_le1 : expectedSurvivalProb D wStar SStar ≤ 1 := expectedSurvivalProb_le_one D wStar hS
  have hpf_int : Integrable (fun x ↦ survivalProb x wStar SStar * f x) D := by
    refine hf.norm.mono' ((measurable_survivalProb wStar hS).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (survivalProb_nonneg x wStar SStar) (hnn x)),
      Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    exact mul_le_of_le_one_left (hnn x) (survivalProb_le_one x wStar SStar)
  have hpf_nn : 0 ≤ ∫ x, survivalProb x wStar SStar * f x ∂D :=
    integral_nonneg fun x ↦ mul_nonneg (survivalProb_nonneg x wStar SStar) (hnn x)
  rw [integral_obsFeatureMeasure_real D wStar hS f]
  refine ⟨?_, ?_, ?_⟩
  · exact (le_div_iff₀ hZ_pos).mpr (mul_le_of_le_one_right hpf_nn hZ_le1)
  · rw [div_eq_inv_mul, one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hmass.1 hmass.2.2) hpf_nn
  · refine mul_le_mul_of_nonneg_left (integral_mono hpf_int hf fun x ↦ ?_)
      (one_div_nonneg.mpr hmass.1.le)
    exact mul_le_of_le_one_left (hnn x) (survivalProb_le_one x wStar SStar)

/-- **Fact C.5 (`fact:expectationShift`)**: Under Assumption 1 (`HasSurvivalMass`), for any
integrable function $f : \mathbb{R}^d \to \mathbb{R}$,
$$\left|\mathbb{E}_{x \sim \mathcal{D}}[f(x)] -
  \mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[f(x)]\right|
  \le \frac{1}{\alpha} \mathbb{E}_{x \sim \mathcal{D}}[|f(x)|].$$ -/
theorem abs_integral_sub_integral_obsFeatureMeasure_le {D : Measure (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f D) :
    |∫ x, f x ∂D - ∫ x, f x ∂(obsFeatureMeasure D wStar SStar)| ≤
      (1 / α) * ∫ x, |f x| ∂D := by
  set Z := expectedSurvivalProb D wStar SStar
  have hZ_pos : 0 < Z := hmass.expectedSurvivalProb_pos
  have hα_pos : 0 < α := hmass.1
  have hpf_int : Integrable (fun x ↦ (survivalProb x wStar SStar / Z) * f x) D := by
    refine (hf.norm.const_mul Z⁻¹).mono'
      (((measurable_survivalProb wStar hS).div_const Z).aestronglyMeasurable.mul
        hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (survivalProb_nonneg x wStar SStar)
      hZ_pos.le), div_eq_mul_inv, mul_comm _ Z⁻¹, mul_assoc, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (survivalProb_le_one x wStar SStar))
      (inv_nonneg.mpr hZ_pos.le)
  have hsub : ∫ x, f x ∂D - ∫ x, f x ∂(obsFeatureMeasure D wStar SStar) =
      ∫ x, f x * (1 - survivalProb x wStar SStar / Z) ∂D := by
    rw [integral_obsFeatureMeasure_real D wStar hS f, ← integral_div]
    simp_rw [mul_div_right_comm]
    rw [← integral_sub hf hpf_int]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [hsub]
  calc |∫ x, f x * (1 - survivalProb x wStar SStar / Z) ∂D|
      ≤ ∫ x, |f x * (1 - survivalProb x wStar SStar / Z)| ∂D :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (1 / α) * |f x| ∂D := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (hf.abs.const_mul (1 / α)) (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [abs_mul, mul_comm |f x|]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hp0 : 0 ≤ survivalProb x wStar SStar / Z :=
          div_nonneg (survivalProb_nonneg x wStar SStar) hZ_pos.le
        have hp_le : survivalProb x wStar SStar / Z ≤ 1 / α := by
          calc survivalProb x wStar SStar / Z
              ≤ 1 / Z := div_le_div_of_nonneg_right (survivalProb_le_one x wStar SStar) hZ_pos.le
            _ ≤ 1 / α := one_div_le_one_div_of_le hα_pos hmass.2.2
        have h1α : 1 ≤ 1 / α := (one_le_div hα_pos).mpr hmass.2.1
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
    _ = (1 / α) * ∫ x, |f x| ∂D := integral_const_mul _ _

/-- **Lemma C.6 (`lem:xMeanDistanceBound`)**: Under Assumptions 1 (`HasSurvivalMass`) and 4
(`HasFeatureMomentBounds`), for $\mu = \mathbb{E}_{\mathcal{D}}[x]$ and
$\hat{\mu} = \mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[x]$ and any unit vector $v \in \mathbb{R}^d$,
$$\langle v, \mu - \hat{\mu} \rangle^2 \le \frac{\Lambda^2}{\alpha^2}.$$ -/
theorem sq_inner_mean_sub_obsMean_le {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hD_int : Integrable id D)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ⟪v, (∫ x, x ∂D) - ∫ x, x ∂(obsFeatureMeasure D wStar SStar)⟫_ℝ ^ 2 ≤
      Λ ^ 2 / α ^ 2 := by
  have hobs_int : Integrable id (obsFeatureMeasure D wStar SStar) :=
    integrable_obsFeatureMeasure hS hD_int
  have hmem2 : MemLp (fun x ↦ ⟪v, x⟫_ℝ) 2 D := by
    simpa [real_inner_comm] using hmom.2.2.1 v
  have hinner_D : Integrable (fun x ↦ ⟪v, x⟫_ℝ) D := hmem2.integrable one_le_two
  have hlin : ⟪v, (∫ x, x ∂D) - ∫ x, x ∂(obsFeatureMeasure D wStar SStar)⟫_ℝ =
      (∫ x, ⟪v, x⟫_ℝ ∂D) - ∫ x, ⟪v, x⟫_ℝ ∂(obsFeatureMeasure D wStar SStar) := by
    rw [inner_sub_right]
    have hD_comm := (innerSL ℝ v).integral_comp_comm hD_int
    have hobs_comm := (innerSL ℝ v).integral_comp_comm hobs_int
    dsimp only [Function.comp_def, id_eq, innerSL_apply_apply] at hD_comm hobs_comm
    rw [hD_comm, hobs_comm]
  rw [hlin, ← sq_abs]
  have hshift := abs_integral_sub_integral_obsFeatureMeasure_le hS hmass hinner_D
  have hcs : (∫ x, |⟪v, x⟫_ℝ| ∂D) ^ 2 ≤ ∫ x, ⟪v, x⟫_ℝ ^ 2 ∂D := by
    set m1 := ∫ x, |⟪v, x⟫_ℝ| ∂D
    have hsq_int : Integrable (fun x ↦ ⟪v, x⟫_ℝ ^ 2) D := hmem2.integrable_sq
    have hnonneg : 0 ≤ ∫ x, (|⟪v, x⟫_ℝ| - m1) ^ 2 ∂D := integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : (fun x : EuclideanSpace ℝ (Fin d) ↦ (|⟪v, x⟫_ℝ| - m1) ^ 2) =
        fun x ↦ (⟪v, x⟫_ℝ ^ 2 + m1 ^ 2) - 2 * m1 * |⟪v, x⟫_ℝ| := by
      ext x
      have : |⟪v, x⟫_ℝ| ^ 2 = ⟪v, x⟫_ℝ ^ 2 := sq_abs _
      linarith
    have h1 := integral_sub (hsq_int.add (integrable_const (m1 ^ 2)))
      (hinner_D.abs.const_mul (2 * m1))
    have h2 := integral_add hsq_int (integrable_const (m1 ^ 2))
    have h3 : ∫ x : EuclideanSpace ℝ (Fin d), 2 * m1 * |⟪v, x⟫_ℝ| ∂D = 2 * m1 * m1 :=
      integral_const_mul (2 * m1) (fun x ↦ |⟪v, x⟫_ℝ|)
    have h4 : ∫ _ : EuclideanSpace ℝ (Fin d), m1 ^ 2 ∂D = m1 ^ 2 := by simp
    rw [hexpand] at hnonneg
    dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2
    linarith
  have h2_le : ∫ x, ⟪v, x⟫_ℝ ^ 2 ∂D ≤ Λ ^ 2 := by
    simpa [real_inner_comm] using (hmom.2.2.2.2 v hv).1
  have habs_le : ∫ x, |⟪v, x⟫_ℝ| ∂D ≤ Λ := by
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _), ← Real.sqrt_sq hmom.1]
    exact Real.sqrt_le_sqrt (hcs.trans h2_le)
  have hbound : |∫ x, ⟪v, x⟫_ℝ ∂D - ∫ x, ⟪v, x⟫_ℝ ∂(obsFeatureMeasure D wStar SStar)| ≤
      Λ / α := by
    calc |∫ x, ⟪v, x⟫_ℝ ∂D - ∫ x, ⟪v, x⟫_ℝ ∂(obsFeatureMeasure D wStar SStar)|
        ≤ (1 / α) * ∫ x, |⟪v, x⟫_ℝ| ∂D := hshift
      _ ≤ (1 / α) * Λ := mul_le_mul_of_nonneg_left habs_le (one_div_nonneg.mpr hmass.1.le)
      _ = Λ / α := one_div_mul_eq_div α Λ
  calc |∫ x, ⟪v, x⟫_ℝ ∂D - ∫ x, ⟪v, x⟫_ℝ ∂(obsFeatureMeasure D wStar SStar)| ^ 2
      ≤ (Λ / α) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbound 2
    _ = Λ ^ 2 / α ^ 2 := div_pow Λ α 2

end AssumptionsAndBasicFacts

end Papers.arxiv_2602_12534

end
