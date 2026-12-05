module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Duo Xu, Faramarz Fekri,
   "Goal-Oriented Logic-based Semantic Communication for Neuro-Symbolic Reasoning with
   Applications onto Autonomous Driving", arXiv:2608.00878 (v1),
   https://arxiv.org/abs/2608.00878. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Density
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
public import TauCeti.Probability.Distributions.Dirichlet.Moments
public import TauCeti.Probability.Distributions.DirichletMultinomial.Basic
import TauCeti.Probability.Distributions.Dirichlet.Marginal

/-!
# Random-Support Dirichlet-Categorical Frequency and Support Layers

This module formalizes Sections IV-A, IV-B, and IV-C of `arXiv:2608.00878v1`:

1. **The Frequency Layer and Carnap's $\lambda$-System**:
   - The symmetric Dirichlet prior with concentration parameter $\lambda / K$ on the standard
     simplex and its chart-level Dirichlet monomial integral identity.
   - Marginal state-description probabilities in Gamma-ratio and rising-factorial forms, together
     with their connection to the Dirichlet-multinomial distribution.
   - Equivalence between marginalizing the latent frequency vector and multiplying Carnap's
     sequential predictive probabilities along an observation sequence.
   - Posterior Dirichlet conjugacy, the predictive convex-combination decomposition into empirical
     frequency and uniform prior weight, and asymptotic convergence as the sample size grows.

2. **The Support Layer, Existence Dials, and Probabilities of Generalizations**:
   - Almost-sure coordinate positivity and boundary nullity of the full-support symmetric Dirichlet
     law, motivating random supports for strict universal generalizations.
   - Conditional symmetric Dirichlet measures on active support subsets and Beta existence dials.
   - Prior and posterior probabilities of generalizations determined by forbidden Q-sentence sets,
     including the product formula over forbidden types, the homogeneous and Beta-integrated forms,
     and logical falsification when observed types intersect the forbidden set.

## Source correspondence

- , : `symmetricDirichletParam`,
  `symmetricDirichletMeasure`, `isProbabilityMeasure_symmetricDirichletMeasure`
- , : `dirichletMonomialChart`,
  `integral_dirichletMonomialChart_eq_prod_Gamma_div_Gamma`
- : `risingFactorialReal`, `stateDescriptionProb`,
  `stateDescriptionProb_eq_Gamma`, `stateDescriptionProb_eq_risingFactorial`
- : `prefixCount`, `totalCount`, `carnapSequentialProb`,
  `prod_carnapSequentialProb_eq_stateDescriptionProb`
- : `posteriorDirichletParam`, `posteriorDirichletMeasure`,
  `posteriorDirichletMeasure_eq_withDensity`, `integral_eval_posteriorDirichletMeasure`
- : `carnapPredictiveProb`,
  `carnapPredictiveProb_eq_convex_combination`, `carnapPredictiveWeight_nonneg`,
  `carnapPredictiveWeight_add_eq_one`, `tendsto_carnapPredictiveProb_atTop`
- : `ae_pos_symmetricDirichletMeasure`,
  `symmetricDirichletMeasure_coord_eq_zero`
- , : `supportDirichletParam`,
  `supportDirichletMeasure`, `supportDirichletMeasure_def`,
  `isProbabilityMeasure_supportDirichletMeasure`, `integral_prod_pow_supportDirichletMeasure`,
  `map_eval_supportDirichletMeasure`
- : `integral_id_betaDial`
- , : `supportPriorProb`,
  `supportPriorProb_def`, `generalizationPriorProb`
- : `generalizationPriorProb_eq_prod`,
  `generalizationPriorProb_const`, `integral_generalizationPriorProb_beta`,
  `integral_generalizationPriorProb_const_beta`
- : `generalizationPosteriorProb`,
  `generalizationPosteriorProb_of_disjoint`,
  `generalizationPosteriorProb_eq_zero_of_not_disjoint`
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00878

open MeasureTheory ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Section IV-A: Symmetric Dirichlet prior and simplex monomial integral -/

/-- Constant concentration parameter vector `i ↦ lam / K` of the symmetric Dirichlet prior. -/
def symmetricDirichletParam (ι : Type*) [Fintype ι] (lam : ℝ) : ι → ℝ :=
  fun _ ↦ lam / Fintype.card ι

/-- Evaluation of the symmetric Dirichlet parameter at any coordinate `i`. -/
@[simp]
theorem symmetricDirichletParam_apply (ι : Type*) [Fintype ι] (lam : ℝ) (i : ι) :
    symmetricDirichletParam ι lam i = lam / Fintype.card ι := by rfl

/-- For `lam > 0` on a nonempty finite type, every coordinate of `symmetricDirichletParam` is
strictly positive. -/
theorem symmetricDirichletParam_pos {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ℝ}
    (hlam : 0 < lam) (i : ι) : 0 < symmetricDirichletParam ι lam i := by
  exact div_pos hlam (Nat.cast_pos.mpr Fintype.card_pos)

/-- The coordinates of `symmetricDirichletParam ι lam` sum to the total concentration `lam`. -/
theorem sum_symmetricDirichletParam (ι : Type*) [Fintype ι] [Nonempty ι] (lam : ℝ) :
    ∑ i : ι, symmetricDirichletParam ι lam i = lam := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [symmetricDirichletParam, mul_div_cancel₀ _ hcard]

/-- Symmetric Dirichlet measure on `EuclideanSpace ℝ ι` with uniform parameter `lam / K`. -/
def symmetricDirichletMeasure (ι : Type*) [Fintype ι] (lam : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  dirichletMeasure (symmetricDirichletParam ι lam)

/-- For `lam > 0` on a nonempty finite type, `symmetricDirichletMeasure ι lam` is a probability
measure. -/
theorem isProbabilityMeasure_symmetricDirichletMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ℝ} (hlam : 0 < lam) : IsProbabilityMeasure (symmetricDirichletMeasure ι lam) := by
  exact isProbabilityMeasure_dirichletMeasure (symmetricDirichletParam_pos hlam)

/-- Under `symmetricDirichletMeasure ι lam`, the frequency coordinates almost surely sum to `1`. -/
theorem ae_sum_eq_one_symmetricDirichletMeasure {ι : Type*} [Fintype ι] (lam : ℝ) :
    ∀ᵐ θ ∂symmetricDirichletMeasure ι lam, ∑ i : ι, θ i = 1 := by
  exact ae_sum_eq_one_dirichletMeasure

/-- Under the symmetric Dirichlet prior with `lam > 0`, every Q-sentence coordinate has prior mean
`1 / Fintype.card ι`. -/
theorem integral_eval_symmetricDirichletMeasure {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ℝ}
    (hlam : 0 < lam) (i : ι) :
    ∫ θ, θ i ∂symmetricDirichletMeasure ι lam = 1 / Fintype.card ι := by
  have hne : lam ≠ 0 := hlam.ne'
  rw [symmetricDirichletMeasure,
    integral_eval_dirichletMeasure (symmetricDirichletParam_pos hlam) i,
    sum_symmetricDirichletParam, symmetricDirichletParam_apply]
  field_simp

/-- Unnormalized Dirichlet monomial kernel on the `(K - 1)`-dimensional simplex chart dropping the
reference coordinate `i₀`. -/
def dirichletMonomialChart {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → ℝ) (i₀ : ι)
    (x : {i // i ≠ i₀} → ℝ) : ℝ :=
  let _ := Classical.propDecidable (x ∈ dirichletChartRegion i₀)
  if x ∈ dirichletChartRegion i₀ then
    (∏ j : {i // i ≠ i₀}, x j ^ (β j - 1)) * (1 - ∑ j : {i // i ≠ i₀}, x j) ^ (β i₀ - 1)
  else 0

/-- Evaluation of `dirichletMonomialChart` inside the open simplex chart region. -/
@[simp]
theorem dirichletMonomialChart_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → ℝ)
    {i₀ : ι} {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ dirichletChartRegion i₀) :
    dirichletMonomialChart β i₀ x =
      (∏ j : {i // i ≠ i₀}, x j ^ (β j - 1)) * (1 - ∑ j : {i // i ≠ i₀}, x j) ^ (β i₀ - 1) := by
  exact ite_eq_left hx

/-- Outside the open simplex chart region, `dirichletMonomialChart` vanishes. -/
@[simp]
theorem dirichletMonomialChart_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ι → ℝ)
    {i₀ : ι} {x : {i // i ≠ i₀} → ℝ} (hx : x ∉ dirichletChartRegion i₀) :
    dirichletMonomialChart β i₀ x = 0 := by
  exact ite_eq_right hx

/-- On the simplex chart region, `dirichletMonomialChart β i₀ x` equals the full product
`∏ i, (dirichletChart i₀ x i) ^ (β i - 1)` over all simplex coordinates. -/
theorem dirichletMonomialChart_eq_prod_dirichletChart {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) {i₀ : ι} {x : {i // i ≠ i₀} → ℝ} (hx : x ∈ dirichletChartRegion i₀) :
    dirichletMonomialChart β i₀ x = ∏ i : ι, dirichletChart i₀ x i ^ (β i - 1) := by
  rw [dirichletMonomialChart_of_mem β hx,
    Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ dirichletChart i₀ x i ^ (β i - 1)) i₀]
  simp only [dirichletChart_apply_self, dirichletChart_apply_coe]
  ring

/-- For positive parameters `β i > 0`, the unnormalized monomial kernel on the simplex chart is the
multivariate Beta normalizing constant times the normalized real Dirichlet chart density. -/
theorem dirichletMonomialChart_eq_mul_dirichletChartPDFReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] {β : ι → ℝ} (hβ : ∀ i, 0 < β i) (i₀ : ι) (x : {i // i ≠ i₀} → ℝ) :
    dirichletMonomialChart β i₀ x =
      ((∏ i : ι, Real.Gamma (β i)) / Real.Gamma (∑ i : ι, β i)) *
        dirichletChartPDFReal β i₀ x := by
  have : Nonempty ι := ⟨i₀⟩
  by_cases hx : x ∈ dirichletChartRegion i₀
  · have hΓsum : Real.Gamma (∑ i : ι, β i) ≠ 0 :=
      (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ hβ i) Finset.univ_nonempty)).ne'
    have hΓprod : (∏ i : ι, Real.Gamma (β i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (hβ i)).ne'
    rw [dirichletMonomialChart_of_mem β hx, dirichletChartPDFReal_of_mem β hx]
    field_simp
  · rw [dirichletMonomialChart_of_notMem β hx, dirichletChartPDFReal_of_notMem β hx, mul_zero]

/-- The real-valued Dirichlet chart density integrates to `1` over the chart coordinates when all
concentration parameters are positive. -/
theorem integral_dirichletChartPDFReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → ℝ} (hβ : ∀ i, 0 < β i) (i₀ : ι) :
    ∫ x, dirichletChartPDFReal β i₀ x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (dirichletChartPDFReal_nonneg hβ i₀))
    (integrable_dirichletChartPDFReal hβ i₀).aestronglyMeasurable]
  simp_rw [← dirichletChartPDF_eq_ofReal]
  rw [lintegral_dirichletChartPDF_eq_one hβ i₀, ENNReal.toReal_one]

/-- The integral of the unnormalized Dirichlet monomial kernel over the simplex chart equals the
multivariate Beta ratio `(∏ i, Γ(β i)) / Γ(∑ i, β i)`. -/
theorem integral_dirichletMonomialChart_eq_prod_Gamma_div_Gamma {ι : Type*} [Fintype ι]
    [DecidableEq ι] {β : ι → ℝ} (hβ : ∀ i, 0 < β i) (i₀ : ι) :
    ∫ x, dirichletMonomialChart β i₀ x =
      (∏ i : ι, Real.Gamma (β i)) / Real.Gamma (∑ i : ι, β i) := by
  simp_rw [dirichletMonomialChart_eq_mul_dirichletChartPDFReal hβ i₀]
  rw [integral_const_mul, integral_dirichletChartPDFReal_eq_one hβ i₀, mul_one]

/-! ### Marginal state-description probability and rising factorials -/

/-- The real rising factorial `(a)_m = a (a + 1) ⋯ (a + m - 1)`, defined by evaluating the
ascending Pochhammer polynomial `ascPochhammer ℝ m` at `a`. -/
def risingFactorialReal (a : ℝ) (m : ℕ) : ℝ :=
  (ascPochhammer ℝ m).eval a

/-- The zeroth rising factorial is `1`. -/
@[simp]
theorem risingFactorialReal_zero (a : ℝ) : risingFactorialReal a 0 = 1 := by
  simp [risingFactorialReal]

/-- The rising factorial of order `m + 1` satisfies `(a)_{m+1} = (a)_m (a + m)`. -/
theorem risingFactorialReal_succ (a : ℝ) (m : ℕ) :
    risingFactorialReal a (m + 1) = risingFactorialReal a m * (a + m) := by
  simp [risingFactorialReal, ascPochhammer_succ_right]

/-- Explicit product formula `(a)_m = ∏ j ∈ Finset.range m, (a + j)` for the rising factorial. -/
theorem risingFactorialReal_eq_prod_range (a : ℝ) (m : ℕ) :
    risingFactorialReal a m = ∏ j ∈ Finset.range m, (a + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [risingFactorialReal_succ, ih, Finset.prod_range_succ]

/-- For `a > 0`, the rising factorial `(a)_m` equals the Gamma ratio `Γ(a + m) / Γ(a)`. -/
theorem risingFactorialReal_eq_Gamma_div_Gamma {a : ℝ} (ha : 0 < a) (m : ℕ) :
    risingFactorialReal a m = Real.Gamma (a + m) / Real.Gamma a := by
  exact (Real.Gamma_add_nat_div_Gamma_eq a fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]).symm

/-- For `a > 0`, the rising factorial `(a)_m` is strictly positive for all `m : ℕ`. -/
theorem risingFactorialReal_pos {a : ℝ} (ha : 0 < a) (m : ℕ) :
    0 < risingFactorialReal a m := by
  rw [risingFactorialReal_eq_prod_range]
  exact Finset.prod_pos fun j _ ↦ by positivity

/-- Marginal probability of a state-description with observation counts `m : ι → ℕ` under the
symmetric Dirichlet prior with total concentration `lam`. -/
def stateDescriptionProb (ι : Type*) [Fintype ι] (lam : ℝ) (m : ι → ℕ) : ℝ :=
  ∫ θ, (∏ i : ι, θ i ^ m i) ∂symmetricDirichletMeasure ι lam

/-- Gamma-ratio closed form for the marginal probability of a state-description with counts `m`
summing to `M`. -/
theorem stateDescriptionProb_eq_Gamma {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ℝ}
    (hlam : 0 < lam) (m : ι → ℕ) {M : ℕ} (hM : ∑ i : ι, m i = M) :
    stateDescriptionProb ι lam m =
      (Real.Gamma lam / Real.Gamma (lam + M)) *
        ∏ i : ι, (Real.Gamma ((m i : ℝ) + lam / Fintype.card ι) /
          Real.Gamma (lam / Fintype.card ι)) := by
  rw [stateDescriptionProb, symmetricDirichletMeasure,
    integral_prod_pow_dirichletMeasure (symmetricDirichletParam_pos hlam) m,
    sum_symmetricDirichletParam]
  simp only [symmetricDirichletParam_apply, ← Nat.cast_sum, hM]
  simp_rw [add_comm (lam / (Fintype.card ι : ℝ))]

/-- Rising-factorial closed form `(∏ i, (λ / K)_{m_i}) / (λ)_M` for the marginal probability of a
state-description with counts `m` summing to `M`. -/
theorem stateDescriptionProb_eq_risingFactorial {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ℝ}
    (hlam : 0 < lam) (m : ι → ℕ) {M : ℕ} (hM : ∑ i : ι, m i = M) :
    stateDescriptionProb ι lam m =
      (∏ i : ι, risingFactorialReal (lam / Fintype.card ι) (m i)) /
        risingFactorialReal lam M := by
  have hparam : 0 < lam / Fintype.card ι := div_pos hlam (Nat.cast_pos.mpr Fintype.card_pos)
  rw [stateDescriptionProb_eq_Gamma hlam m hM, risingFactorialReal_eq_Gamma_div_Gamma hlam M]
  have hprod :
      (∏ i : ι, risingFactorialReal (lam / Fintype.card ι) (m i)) =
        ∏ i : ι, (Real.Gamma ((m i : ℝ) + lam / Fintype.card ι) /
          Real.Gamma (lam / Fintype.card ι)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [risingFactorialReal_eq_Gamma_div_Gamma hparam (m i), add_comm]
  rw [hprod, div_div_eq_mul_div]
  ring

/-- The marginal state-description probability is strictly positive for `lam > 0`. -/
theorem stateDescriptionProb_pos {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ℝ}
    (hlam : 0 < lam) (m : ι → ℕ) : 0 < stateDescriptionProb ι lam m := by
  rw [stateDescriptionProb_eq_risingFactorial hlam m rfl]
  have hparam : 0 < lam / Fintype.card ι := div_pos hlam (Nat.cast_pos.mpr Fintype.card_pos)
  exact div_pos (Finset.prod_pos fun i _ ↦ risingFactorialReal_pos hparam (m i))
    (risingFactorialReal_pos hlam _)

/-- The Dirichlet-multinomial probability mass of a count vector `m` with `∑ i, m i = M` equals
the multinomial coefficient `M! / ∏ i, m_i!` times the state-description probability. -/
theorem dirichletMultinomialMeasure_real_singleton_eq_mul_stateDescriptionProb {ι : Type*}
    [Fintype ι] [Nonempty ι] {lam : ℝ} (hlam : 0 < lam) (m : ι → ℕ) {M : ℕ}
    (hM : ∑ i : ι, m i = M) :
    (dirichletMultinomialMeasure M (symmetricDirichletParam ι lam)).real {m} =
      ((M.factorial : ℝ) / ∏ i : ι, ((m i).factorial : ℝ)) * stateDescriptionProb ι lam m := by
  rw [dirichletMultinomialMeasure_real_singleton (symmetricDirichletParam_pos hlam) M m,
    ite_eq_left hM, stateDescriptionProb_eq_Gamma hlam m hM, sum_symmetricDirichletParam]
  simp only [symmetricDirichletParam_apply]
  simp_rw [add_comm (lam / (Fintype.card ι : ℝ))]

/-! ### Equivalence with Carnap's sequential predictive rule -/

/-- Number of prior occurrences `m_i^{(t-1)}` of category `i` strictly before step `t : Fin M` in
an observation sequence `X : Fin M → ι`. -/
def prefixCount {ι : Type*} [DecidableEq ι] {M : ℕ} (X : Fin M → ι) (t : Fin M) (i : ι) : ℕ :=
  (Finset.univ.filter fun s : Fin M ↦ s < t ∧ X s = i).card

/-- Total number of occurrences `m_i` of category `i` across an observation sequence
`X : Fin M → ι`. -/
def totalCount {ι : Type*} [DecidableEq ι] {M : ℕ} (X : Fin M → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun s : Fin M ↦ X s = i).card

private theorem prefixCount_castSucc {ι : Type*} [DecidableEq ι] {M : ℕ}
    (X : Fin (M + 1) → ι) (t : Fin M) (i : ι) :
    prefixCount X t.castSucc i = prefixCount (X ∘ Fin.castSucc) t i := by
  simp only [prefixCount, Finset.card_filter, Fin.sum_univ_castSucc,
    Fin.castSucc_lt_castSucc_iff, not_lt_of_ge (Fin.le_last _), false_and, ↓reduceIte, add_zero]
  rfl

private theorem prefixCount_last {ι : Type*} [DecidableEq ι] {M : ℕ}
    (X : Fin (M + 1) → ι) (i : ι) :
    prefixCount X (Fin.last M) i = totalCount (X ∘ Fin.castSucc) i := by
  simp only [prefixCount, totalCount, Finset.card_filter, Fin.sum_univ_castSucc,
    Fin.castSucc_lt_last, true_and, lt_self_iff_false, false_and, ↓reduceIte, add_zero]
  rfl

private theorem totalCount_succ {ι : Type*} [DecidableEq ι] {M : ℕ}
    (X : Fin (M + 1) → ι) (i : ι) :
    totalCount X i =
      totalCount (X ∘ Fin.castSucc) i + if X (Fin.last M) = i then 1 else 0 := by
  simp only [totalCount, Finset.card_filter, Fin.sum_univ_castSucc]
  rfl

/-- The category counts `totalCount X i` across all `i : ι` sum to the sequence length `M`. -/
@[simp]
theorem sum_totalCount {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} (X : Fin M → ι) :
    ∑ i : ι, totalCount X i = M := by
  induction M with
  | zero => simp [totalCount]
  | succ M ih => simp_rw [totalCount_succ X]; rw [Finset.sum_add_distrib, ih]; simp

private theorem prod_prefixCount_add_eq_prod_risingFactorialReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ℝ) :
    ∀ {M : ℕ} (X : Fin M → ι),
      (∏ t : Fin M, ((prefixCount X t (X t) : ℝ) + a)) =
        ∏ i : ι, risingFactorialReal a (totalCount X i)
  | 0, _ => by simp [totalCount]
  | M + 1, X => by
    rw [Fin.prod_univ_castSucc]
    simp_rw [prefixCount_castSucc, prefixCount_last]
    have ih := prod_prefixCount_add_eq_prod_risingFactorialReal a (X ∘ Fin.castSucc)
    change (∏ t : Fin M, ((prefixCount (X ∘ Fin.castSucc) t ((X ∘ Fin.castSucc) t) : ℝ) + a)) *
        ((totalCount (X ∘ Fin.castSucc) (X (Fin.last M)) : ℝ) + a) = _
    rw [ih]
    have hstep (i : ι) :
        risingFactorialReal a (totalCount X i) =
          risingFactorialReal a (totalCount (X ∘ Fin.castSucc) i) *
            if X (Fin.last M) = i then (a + (totalCount (X ∘ Fin.castSucc) i : ℝ)) else 1 := by
      rw [totalCount_succ]
      split_ifs with h
      · rw [risingFactorialReal_succ]
      · rw [add_zero, mul_one]
    simp_rw [hstep]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq, ite_eq_left (Finset.mem_univ _)]
    ring

private theorem prod_fin_add_eq_risingFactorialReal (lam : ℝ) :
    ∀ M : ℕ, (∏ t : Fin M, ((t.val : ℝ) + lam)) = risingFactorialReal lam M
  | 0 => by simp
  | M + 1 => by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [prod_fin_add_eq_risingFactorialReal lam M, risingFactorialReal_succ]
    ring

/-- Carnap's sequential predictive probability `(m_{X_t}^{(t-1)} + λ / K) / (t + λ)` for the
observation `X t` at 0-indexed step `t : Fin M` given the prefix `X 0, …, X (t - 1)`. -/
def carnapSequentialProb (ι : Type*) [Fintype ι] [DecidableEq ι] (lam : ℝ) {M : ℕ}
    (X : Fin M → ι) (t : Fin M) : ℝ :=
  ((prefixCount X t (X t) : ℝ) + lam / Fintype.card ι) / ((t.val : ℝ) + lam)

/-- Multiplying Carnap's sequential predictive probabilities over an entire observation sequence
`X : Fin M → ι` produces the rising-factorial ratio `(∏ i, (λ / K)_{m_i}) / (λ)_M`. -/
theorem prod_carnapSequentialProb_eq_risingFactorial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) {M : ℕ} (X : Fin M → ι) :
    (∏ t : Fin M, carnapSequentialProb ι lam X t) =
      (∏ i : ι, risingFactorialReal (lam / Fintype.card ι) (totalCount X i)) /
        risingFactorialReal lam M := by
  simp only [carnapSequentialProb]
  rw [Finset.prod_div_distrib,
    prod_prefixCount_add_eq_prod_risingFactorialReal (lam / Fintype.card ι) X,
    prod_fin_add_eq_risingFactorialReal lam M]

/-- Multiplying Carnap's sequential predictive probabilities along an observation sequence
`X : Fin M → ι` equals the marginal state-description probability obtained by integrating out the
Dirichlet frequency vector. -/
theorem prod_carnapSequentialProb_eq_stateDescriptionProb {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam) {M : ℕ} (X : Fin M → ι) :
    (∏ t : Fin M, carnapSequentialProb ι lam X t) =
      stateDescriptionProb ι lam (totalCount X) := by
  rw [prod_carnapSequentialProb_eq_risingFactorial,
    stateDescriptionProb_eq_risingFactorial hlam (totalCount X) (sum_totalCount X)]

/-! ### Posterior Dirichlet conjugacy and predictive probability -/

/-- Posterior Dirichlet concentration parameter vector `i ↦ m_i + λ / K` after observing category
counts `m : ι → ℕ`. -/
def posteriorDirichletParam (ι : Type*) [Fintype ι] (lam : ℝ) (m : ι → ℕ) : ι → ℝ :=
  fun i ↦ (m i : ℝ) + lam / Fintype.card ι

/-- Evaluation of the posterior Dirichlet parameter at coordinate `i`. -/
@[simp]
theorem posteriorDirichletParam_apply (ι : Type*) [Fintype ι] (lam : ℝ) (m : ι → ℕ) (i : ι) :
    posteriorDirichletParam ι lam m i = (m i : ℝ) + lam / Fintype.card ι := by rfl

/-- For `lam > 0` on a nonempty finite index type, every posterior concentration parameter is
strictly positive. -/
theorem posteriorDirichletParam_pos {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ℝ}
    (hlam : 0 < lam) (m : ι → ℕ) (i : ι) : 0 < posteriorDirichletParam ι lam m i := by
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (symmetricDirichletParam_pos hlam i)

/-- The posterior Dirichlet concentration parameters sum to `M + lam` when `∑ i, m i = M`. -/
theorem sum_posteriorDirichletParam {ι : Type*} [Fintype ι] [Nonempty ι] (lam : ℝ)
    (m : ι → ℕ) {M : ℕ} (hM : ∑ i : ι, m i = M) :
    ∑ i : ι, posteriorDirichletParam ι lam m i = (M : ℝ) + lam := by
  simp only [posteriorDirichletParam, Finset.sum_add_distrib, ← Nat.cast_sum, hM]
  exact congrArg ((M : ℝ) + ·) (sum_symmetricDirichletParam ι lam)

/-- Posterior Dirichlet measure on `EuclideanSpace ℝ ι` given observation counts `m : ι → ℕ`. -/
def posteriorDirichletMeasure (ι : Type*) [Fintype ι] (lam : ℝ) (m : ι → ℕ) :
    Measure (EuclideanSpace ℝ ι) :=
  dirichletMeasure (posteriorDirichletParam ι lam m)

/-- For `lam > 0` on a nonempty finite index type, `posteriorDirichletMeasure ι lam m` is a
probability measure. -/
theorem isProbabilityMeasure_posteriorDirichletMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ℝ} (hlam : 0 < lam) (m : ι → ℕ) :
    IsProbabilityMeasure (posteriorDirichletMeasure ι lam m) := by
  exact isProbabilityMeasure_dirichletMeasure (posteriorDirichletParam_pos hlam m)

/-- Bayes posterior conjugacy: conditioning the symmetric Dirichlet
prior `symmetricDirichletMeasure ι lam` on categorical observation counts `m` via the normalized
likelihood `(∏ i, θ i ^ m i) / stateDescriptionProb ι lam m` yields
`posteriorDirichletMeasure ι lam m`. -/
theorem posteriorDirichletMeasure_eq_withDensity {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam : ℝ} (hlam : 0 < lam) (m : ι → ℕ) :
    (symmetricDirichletMeasure ι lam).withDensity
        (fun θ ↦ ENNReal.ofReal ((∏ i : ι, θ i ^ m i) / stateDescriptionProb ι lam m)) =
      posteriorDirichletMeasure ι lam m := by
  classical
  let a := symmetricDirichletParam ι lam
  let b := posteriorDirichletParam ι lam m
  have ha : ∀ i, 0 < a i := symmetricDirichletParam_pos hlam
  have hb : ∀ i, 0 < b i := posteriorDirichletParam_pos hlam m
  have hprob : 0 < stateDescriptionProb ι lam m := stateDescriptionProb_pos hlam m
  let i₀ : ι := Classical.arbitrary ι
  let g : EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun θ ↦ ENNReal.ofReal ((∏ i : ι, θ i ^ m i) / stateDescriptionProb ι lam m)
  have hg_meas : Measurable g := by fun_prop
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs]
  have hmap_a := dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha i₀
  have hmap_b := dirichletMeasure_eq_map_withDensity_dirichletChartPDF hb i₀
  have h1 :
      ∫⁻ θ in s, g θ ∂dirichletMeasure a =
        ∫⁻ x, dirichletChartPDF a i₀ x * s.indicator g (dirichletChart i₀ x) := by
    rw [← lintegral_indicator hs, hmap_a,
      lintegral_map (hg_meas.indicator hs) measurable_dirichletChart]
    exact lintegral_withDensity_eq_lintegral_mul _ (measurable_dirichletChartPDF a i₀)
      ((hg_meas.indicator hs).comp measurable_dirichletChart)
  have h2 :
      dirichletMeasure b s =
        ∫⁻ x, dirichletChartPDF b i₀ x * s.indicator (fun _ ↦ 1) (dirichletChart i₀ x) := by
    rw [← setLIntegral_one s, ← lintegral_indicator hs, hmap_b,
      lintegral_map (measurable_const.indicator hs) measurable_dirichletChart]
    exact lintegral_withDensity_eq_lintegral_mul _ (measurable_dirichletChartPDF b i₀)
      ((measurable_const.indicator hs).comp measurable_dirichletChart)
  change ∫⁻ θ in s, g θ ∂dirichletMeasure a = dirichletMeasure b s
  rw [h1, h2]
  refine lintegral_congr fun x ↦ ?_
  by_cases hmem : dirichletChart i₀ x ∈ s
  · simp only [Set.indicator_of_mem hmem, mul_one]
    by_cases hx : x ∈ dirichletChartRegion i₀
    · have hΓa : (∏ i : ι, Real.Gamma (a i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (ha i)).ne'
      have hΓb : (∏ i : ι, Real.Gamma (b i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.Gamma_pos_of_pos (hb i)).ne'
      have hΓsa : Real.Gamma (∑ i : ι, a i) ≠ 0 :=
        (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ ha i) Finset.univ_nonempty)).ne'
      have hΓsb : Real.Gamma (∑ i : ι, b i) ≠ 0 :=
        (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ ↦ hb i) Finset.univ_nonempty)).ne'
      have hsumM : ∑ i : ι, m i = ∑ i : ι, m i := rfl
      have hc :
          stateDescriptionProb ι lam m =
            (Real.Gamma (∑ i : ι, a i) / Real.Gamma (∑ i : ι, b i)) *
              ∏ i : ι, Real.Gamma (b i) / Real.Gamma (a i) := by
        rw [stateDescriptionProb_eq_Gamma hlam m hsumM, sum_symmetricDirichletParam,
          sum_posteriorDirichletParam lam m hsumM, add_comm lam ((∑ i : ι, m i : ℕ) : ℝ)]
        rfl
      have hdens (c : ι → ℝ) :
          dirichletChartPDFReal c i₀ x =
            (Real.Gamma (∑ i : ι, c i) / ∏ i : ι, Real.Gamma (c i)) *
              ∏ i : ι, dirichletChart i₀ x i ^ (c i - 1) := by
        have hp := Fintype.prod_eq_mul_prod_subtype_ne
          (fun i ↦ dirichletChart i₀ x i ^ (c i - 1)) i₀
        rw [dirichletChartPDFReal_of_mem c hx, hp]
        simp only [dirichletChart_apply_self, dirichletChart_apply_coe]
        ring
      have hpos_chart (i : ι) : 0 < dirichletChart i₀ x i := by
        rw [mem_dirichletChartRegion_iff] at hx
        by_cases hi : i = i₀
        · subst hi; rw [dirichletChart_apply_self]; linarith
        · rw [dirichletChart_apply_of_ne i₀ x hi]; exact hx.1 ⟨i, hi⟩
      have hpow :
          (∏ i : ι, dirichletChart i₀ x i ^ (a i - 1)) *
              (∏ i : ι, dirichletChart i₀ x i ^ m i) =
            ∏ i : ι, dirichletChart i₀ x i ^ (b i - 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_natCast, ← Real.rpow_add (hpos_chart i)]
        congr 1
        simp only [b, posteriorDirichletParam_apply, a, symmetricDirichletParam_apply]
        ring
      have hnonneg_lik :
          0 ≤ (∏ i : ι, dirichletChart i₀ x i ^ m i) / stateDescriptionProb ι lam m :=
        div_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hpos_chart i).le _) hprob.le
      rw [dirichletChartPDF_eq_ofReal, dirichletChartPDF_eq_ofReal]
      change ENNReal.ofReal (dirichletChartPDFReal a i₀ x) *
          ENNReal.ofReal ((∏ i : ι, dirichletChart i₀ x i ^ m i) / stateDescriptionProb ι lam m) =
        ENNReal.ofReal (dirichletChartPDFReal b i₀ x)
      rw [← ENNReal.ofReal_mul (dirichletChartPDFReal_nonneg ha i₀ x)]
      congr 1
      rw [hdens a, hdens b, hc, mul_div_assoc', mul_assoc, hpow, Finset.prod_div_distrib]
      field_simp [hprob.ne']
    · simp [dirichletChartPDF_of_notMem _ hx]
  · simp [Set.indicator_of_notMem hmem]

/-- Posterior expectation of coordinate `θ i` under `posteriorDirichletMeasure ι lam m`, giving the
predictive probability `(m_i + λ / K) / (M + λ)` of observing category `i` on trial `M + 1`. -/
theorem integral_eval_posteriorDirichletMeasure {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ℝ}
    (hlam : 0 < lam) (m : ι → ℕ) {M : ℕ} (hM : ∑ j : ι, m j = M) (i : ι) :
    ∫ θ, θ i ∂posteriorDirichletMeasure ι lam m =
      ((m i : ℝ) + lam / Fintype.card ι) / ((M : ℝ) + lam) := by
  rw [posteriorDirichletMeasure,
    integral_eval_dirichletMeasure (posteriorDirichletParam_pos hlam m) i,
    sum_posteriorDirichletParam lam m hM, posteriorDirichletParam_apply]

/-- Carnap's predictive probability `(m_i + λ / K) / (M + λ)` for category `i` after `M` total
observations with category count `m_i` in a language of `K` Q-sentences. -/
def carnapPredictiveProb (K : ℕ) (lam : ℝ) (M m_i : ℕ) : ℝ :=
  ((m_i : ℝ) + lam / K) / ((M : ℝ) + lam)

/-- The posterior mean of coordinate `θ i` equals
`carnapPredictiveProb (Fintype.card ι) lam M (m i)`. -/
theorem integral_eval_posteriorDirichletMeasure_eq_carnapPredictiveProb {ι : Type*} [Fintype ι]
    [Nonempty ι] {lam : ℝ} (hlam : 0 < lam) (m : ι → ℕ) {M : ℕ} (hM : ∑ j : ι, m j = M)
    (i : ι) :
    ∫ θ, θ i ∂posteriorDirichletMeasure ι lam m =
      carnapPredictiveProb (Fintype.card ι) lam M (m i) := by
  exact integral_eval_posteriorDirichletMeasure hlam m hM i

/-- For `M > 0`, Carnap's predictive probability decomposes as a convex combination of the
empirical frequency `m_i / M` and the uniform prior weight `1 / K`. -/
theorem carnapPredictiveProb_eq_convex_combination {K : ℕ} {lam : ℝ} {M : ℕ} (hM : 0 < M)
    (m_i : ℕ) :
    carnapPredictiveProb K lam M m_i =
      ((M : ℝ) / ((M : ℝ) + lam)) * ((m_i : ℝ) / (M : ℝ)) +
        (lam / ((M : ℝ) + lam)) * (1 / (K : ℝ)) := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h1 : ((M : ℝ) / ((M : ℝ) + lam)) * ((m_i : ℝ) / (M : ℝ)) =
      (m_i : ℝ) / ((M : ℝ) + lam) := by
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hMr]
  rw [carnapPredictiveProb, h1]
  ring

/-- The empirical and prior weights in the predictive convex-combination decomposition are
nonnegative for `lam > 0`. -/
theorem carnapPredictiveWeight_nonneg {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    0 ≤ (M : ℝ) / ((M : ℝ) + lam) ∧ 0 ≤ lam / ((M : ℝ) + lam) :=
  ⟨by positivity, by positivity⟩

/-- The empirical and prior weights in the predictive convex-combination decomposition sum to `1`
for `lam > 0`. -/
theorem carnapPredictiveWeight_add_eq_one {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    (M : ℝ) / ((M : ℝ) + lam) + lam / ((M : ℝ) + lam) = 1 := by
  rw [← add_div, div_self (by positivity)]

/-- Summing Carnap's predictive probabilities over all categories `i : ι` gives `1`. -/
theorem sum_carnapPredictiveProb {ι : Type*} [Fintype ι] [Nonempty ι] {lam : ℝ}
    (hlam : 0 < lam) (m : ι → ℕ) :
    ∑ i : ι, carnapPredictiveProb (Fintype.card ι) lam (∑ j : ι, m j) (m i) = 1 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden : ((∑ j : ι, m j : ℕ) : ℝ) + lam ≠ 0 := by positivity
  simp only [carnapPredictiveProb, ← Finset.sum_div, Finset.sum_add_distrib, ← Nat.cast_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- As the number of observations `M` tends to infinity, the prior contribution
`(λ / (M + λ)) * (1 / K)` in Carnap's predictive rule vanishes. -/
theorem tendsto_carnapPriorWeight_atTop (K : ℕ) (lam : ℝ) :
    Tendsto (fun M : ℕ ↦ (lam / ((M : ℝ) + lam)) * (1 / (K : ℝ))) atTop (𝓝 0) := by
  have hdenom : Tendsto (fun M : ℕ ↦ (M : ℝ) + lam) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa using (tendsto_const_nhds.div_atTop hdenom).mul tendsto_const_nhds

/-- As `M → ∞`, if the empirical frequency `m_seq M / M` converges to `p`, then Carnap's predictive
probability `carnapPredictiveProb K lam M (m_seq M)` converges to `p`. -/
theorem tendsto_carnapPredictiveProb_atTop (K : ℕ) (lam : ℝ) {m_seq : ℕ → ℕ} {p : ℝ}
    (hp : Tendsto (fun M : ℕ ↦ (m_seq M : ℝ) / (M : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun M : ℕ ↦ carnapPredictiveProb K lam M (m_seq M)) atTop (𝓝 p) := by
  have hzero (c : ℝ) : Tendsto (fun M : ℕ ↦ c / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnum :
      Tendsto (fun M : ℕ ↦ (m_seq M : ℝ) / (M : ℝ) + (lam / (K : ℝ)) / (M : ℝ))
        atTop (𝓝 (p + 0)) := hp.add (hzero (lam / (K : ℝ)))
  have hden : Tendsto (fun M : ℕ ↦ 1 + lam / (M : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (hzero lam)
  have hquot := hnum.div hden (by norm_num)
  rw [add_zero, add_zero, div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [Pi.div_apply, carnapPredictiveProb]
  field_simp

/-! ### Section IV-B: Full-support interiority, random supports, and existence dials -/

/-- Under the full-support symmetric Dirichlet prior, every coordinate `θ i` is almost surely
strictly positive. -/
theorem ae_pos_symmetricDirichletMeasure {ι : Type*} [Fintype ι] (lam : ℝ) :
    ∀ᵐ θ ∂symmetricDirichletMeasure ι lam, ∀ i : ι, 0 < θ i := by
  exact ae_pos_dirichletMeasure

/-- Under the full-support symmetric Dirichlet prior, the event `{θ | θ i = 0}` has measure zero. -/
theorem symmetricDirichletMeasure_coord_eq_zero {ι : Type*} [Fintype ι] (lam : ℝ) (i : ι) :
    symmetricDirichletMeasure ι lam {θ | θ i = 0} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_pos_symmetricDirichletMeasure lam] with θ hθ
  exact (hθ i).ne'

/-- Under the full-support symmetric Dirichlet prior, the event `{θ | ∃ i, θ i = 0}` has measure
zero. -/
theorem symmetricDirichletMeasure_exists_coord_eq_zero {ι : Type*} [Fintype ι] (lam : ℝ) :
    symmetricDirichletMeasure ι lam {θ | ∃ i : ι, θ i = 0} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_pos_symmetricDirichletMeasure lam] with θ hθ ⟨i, hi⟩
  exact (hθ i).ne' hi

/-- Conditional symmetric Dirichlet parameter `i ↦ λ / |S|` on a support subset `S : Finset ι`. -/
def supportDirichletParam {ι : Type*} (S : Finset ι) (lam : ℝ) : S → ℝ :=
  fun _ ↦ lam / S.card

/-- Evaluation of the conditional support Dirichlet parameter at any active coordinate `i : S`. -/
@[simp]
theorem supportDirichletParam_apply {ι : Type*} (S : Finset ι) (lam : ℝ) (i : S) :
    supportDirichletParam S lam i = lam / S.card := by rfl

/-- On a nonempty support `S` with `lam > 0`, every conditional Dirichlet parameter is strictly
positive. -/
theorem supportDirichletParam_pos {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {lam : ℝ}
    (hlam : 0 < lam) (i : S) : 0 < supportDirichletParam S lam i :=
  div_pos hlam (Nat.cast_pos.mpr hS.card_pos)

/-- The conditional support Dirichlet parameters sum to `lam` on any nonempty support `S`. -/
theorem sum_supportDirichletParam {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (lam : ℝ) :
    ∑ i : S, supportDirichletParam S lam i = lam := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  simp [supportDirichletParam_apply, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]

/-- Conditional symmetric Dirichlet measure on the active support coordinates `S : Finset ι`. -/
def supportDirichletMeasure {ι : Type*} (S : Finset ι) (lam : ℝ) :
    Measure (EuclideanSpace ℝ S) :=
  dirichletMeasure (supportDirichletParam S lam)

/-- Definitional characterization of `supportDirichletMeasure`. -/
theorem supportDirichletMeasure_def {ι : Type*} (S : Finset ι) (lam : ℝ) :
    supportDirichletMeasure S lam = dirichletMeasure (supportDirichletParam S lam) := by rfl

/-- Natural mixed moment of `supportDirichletMeasure S lam` on a nonempty support `S`. -/
theorem integral_prod_pow_supportDirichletMeasure {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {lam : ℝ} (hlam : 0 < lam) (k : S → ℕ) :
    ∫ θ, (∏ j : S, θ j ^ k j) ∂supportDirichletMeasure S lam =
      (Real.Gamma lam / Real.Gamma (lam + ∑ j : S, (k j : ℝ))) *
        ∏ j : S, Real.Gamma ((k j : ℝ) + lam / S.card) / Real.Gamma (lam / S.card) := by
  have : Nonempty S := hS.to_subtype
  rw [supportDirichletMeasure_def,
    integral_prod_pow_dirichletMeasure (supportDirichletParam_pos hS hlam) k,
    sum_supportDirichletParam hS lam]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [supportDirichletParam_apply, add_comm]

/-- For a nonempty support `S` and `lam > 0`, `supportDirichletMeasure S lam` is a probability
measure. -/
theorem isProbabilityMeasure_supportDirichletMeasure {ι : Type*} {S : Finset ι}
    (hS : S.Nonempty) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (supportDirichletMeasure S lam) := by
  have : Nonempty S := hS.to_subtype
  exact isProbabilityMeasure_dirichletMeasure fun _ ↦
    div_pos hlam (Nat.cast_pos.mpr hS.card_pos)

/-- Under `supportDirichletMeasure S lam` on a nonempty support `S` with `lam > 0`, each active
coordinate has conditional mean `1 / S.card`. -/
theorem integral_eval_supportDirichletMeasure {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {lam : ℝ} (hlam : 0 < lam) (i : S) :
    ∫ θ, θ i ∂supportDirichletMeasure S lam = 1 / S.card := by
  have : Nonempty S := hS.to_subtype
  have hpos : ∀ j : S, 0 < supportDirichletParam S lam j := fun _ ↦
    div_pos hlam (Nat.cast_pos.mpr hS.card_pos)
  have hne : lam ≠ 0 := hlam.ne'
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [supportDirichletMeasure, integral_eval_dirichletMeasure hpos i]
  simp only [supportDirichletParam, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_div_cancel₀ _ hcard]
  field_simp

/-- Under `supportDirichletMeasure S lam` with `2 ≤ S.card` and `lam > 0`, any active coordinate
`θ i` has marginal distribution `Beta(lam / |S|, lam - lam / |S|)`. -/
theorem map_eval_supportDirichletMeasure {ι : Type*} {S : Finset ι} (hS : 2 ≤ S.card)
    {lam : ℝ} (hlam : 0 < lam) (i : S) :
    (supportDirichletMeasure S lam).map (fun θ ↦ θ i) =
      betaMeasure (lam / S.card) (lam - lam / S.card) := by
  classical
  have hSpos : 0 < S.card := by omega
  have : Nontrivial S := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]; omega
  have hpos : ∀ j : S, 0 < supportDirichletParam S lam j := fun _ ↦
    div_pos hlam (Nat.cast_pos.mpr hSpos)
  rw [supportDirichletMeasure, map_eval_dirichletMeasure hpos i]
  congr 1
  simp only [supportDirichletParam, Finset.sum_const]
  have hcard_filter : (Finset.univ.filter fun j : S ↦ j ≠ i).card = S.card - 1 := by
    have : Finset.univ.filter (fun j : S ↦ j ≠ i) = Finset.univ.erase i := by
      ext j; simp [Finset.mem_erase]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_coe]
  rw [hcard_filter, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSpos.ne'
  field_simp

/-- The prior expectation of a Beta-distributed existence dial `ρ_i ~ Beta(a, b)` with `a > 0` and
`b > 0` is `a / (a + b)`. -/
theorem integral_id_betaDial {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ ρ, ρ ∂betaMeasure a b = a / (a + b) := by
  exact integral_id_betaMeasure ha hb

/-! ### Section IV-C: Probabilities of generalizations -/

/-- Independent Bernoulli product probability `(∏ i ∈ S, ρ i) * ∏ i ∈ Sᶜ, (1 - ρ i)` assigned to a
support subset `S : Finset ι` by existence dials `ρ : ι → ℝ`. -/
def supportPriorProb {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) (S : Finset ι) : ℝ :=
  (∏ i ∈ S, ρ i) * ∏ i ∈ Sᶜ, (1 - ρ i)

/-- Definitional characterization of `supportPriorProb`. -/
theorem supportPriorProb_def {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) (S : Finset ι) :
    supportPriorProb ρ S = (∏ i ∈ S, ρ i) * ∏ i ∈ Sᶜ, (1 - ρ i) := by rfl

/-- If every existence dial lies in `[0, 1]`, `supportPriorProb ρ S` is nonnegative. -/
theorem supportPriorProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ι → ℝ}
    (h0 : ∀ i, 0 ≤ ρ i) (h1 : ∀ i, ρ i ≤ 1) (S : Finset ι) :
    0 ≤ supportPriorProb ρ S := by
  exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ h0 i)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (h1 i))

/-- The support prior probabilities `supportPriorProb ρ S` sum to `1` over all `S : Finset ι`. -/
@[simp]
theorem sum_supportPriorProb {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) :
    ∑ S : Finset ι, supportPriorProb ρ S = 1 := by
  simpa [supportPriorProb] using (Fintype.prod_add ρ fun i ↦ 1 - ρ i).symm

/-- Prior probability of a generalization with forbidden Q-sentence set `F : Finset ι`, defined as
the total probability of all supports `S` disjoint from `F`. -/
def generalizationPriorProb {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ)
    (F : Finset ι) : ℝ :=
  ∑ S : Finset ι with Disjoint S F, supportPriorProb ρ S

/-- A generalization with empty forbidden set has prior probability `1`. -/
@[simp]
theorem generalizationPriorProb_empty {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ) :
    generalizationPriorProb ρ ∅ = 1 := by
  simp [generalizationPriorProb]

/-- Under independent existence dials `ρ : ι → ℝ`, the prior probability of a generalization with
forbidden set `F` factors as `∏ i ∈ F, (1 - ρ i)`. -/
theorem generalizationPriorProb_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ι → ℝ)
    (F : Finset ι) : generalizationPriorProb ρ F = ∏ i ∈ F, (1 - ρ i) := by
  rw [generalizationPriorProb]
  have hfilter : (Finset.univ.filter fun S : Finset ι ↦ Disjoint S F) = Fᶜ.powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.disjoint_left, Finset.subset_iff, Finset.mem_compl]
  rw [hfilter]
  have hterm (S : Finset ι) (hS : S ∈ Fᶜ.powerset) :
      supportPriorProb ρ S =
        ((∏ i ∈ S, ρ i) * ∏ i ∈ Fᶜ \ S, (1 - ρ i)) * ∏ i ∈ F, (1 - ρ i) := by
    have hsub : ∀ i ∈ S, i ∉ F := fun i hi ↦
      Finset.mem_compl.mp (Finset.mem_powerset.mp hS hi)
    have hunion : (Fᶜ \ S) ∪ F = Sᶜ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun hiF hiS ↦ hsub i hiS hiF),
        fun hiS ↦ if hiF : i ∈ F then Or.inr hiF else Or.inl ⟨hiF, hiS⟩⟩
    have hdisj : Disjoint (Fᶜ \ S) F :=
      Finset.disjoint_left.mpr fun i hi ↦ (Finset.mem_compl.mp (Finset.mem_sdiff.mp hi).1)
    rw [supportPriorProb, ← hunion, Finset.prod_union hdisj, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.prod_add]
  simp

/-- In the homogeneous case `ρ i = r`, the generalization prior probability simplifies to
`(1 - r) ^ F.card`. -/
theorem generalizationPriorProb_const {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ℝ)
    (F : Finset ι) : generalizationPriorProb (fun _ ↦ r) F = (1 - r) ^ F.card := by
  rw [generalizationPriorProb_eq_prod, Finset.prod_const]

/-- Averaging the homogeneous generalization prior `(1 - r) ^ f` over a `Beta(a, b)` prior on `r`
with `a > 0` and `b > 0` yields the Beta-function ratio `B(a, b + f) / B(a, b)`. -/
theorem integral_generalizationPriorProb_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℕ) :
    ∫ r, (1 - r) ^ f ∂betaMeasure a b = beta a (b + f) / beta a b := by
  have hfun : (fun r : ℝ ↦ (1 - r) ^ f) = fun r : ℝ ↦ r ^ (0 : ℝ) * (1 - r) ^ (f : ℝ) := by
    ext r; rw [Real.rpow_zero, one_mul, Real.rpow_natCast]
  have hbf : 0 < b + (f : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg f)
  simpa [hfun] using
    integral_rpow_mul_one_sub_rpow_betaMeasure (q := 0) (s := (f : ℝ)) ha hb
      (by simpa using ha) hbf

/-- Averaging `generalizationPriorProb (fun _ ↦ r) F` over a `Beta(a, b)` prior on `r` with
`a > 0` and `b > 0` yields the Beta-function ratio `B(a, b + |F|) / B(a, b)`. -/
theorem integral_generalizationPriorProb_const_beta {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (F : Finset ι) :
    ∫ r, generalizationPriorProb (fun _ : ι ↦ r) F ∂betaMeasure a b =
      beta a (b + F.card) / beta a b := by
  simp_rw [generalizationPriorProb_const]
  exact integral_generalizationPriorProb_beta ha hb F.card

/-- Posterior probability of a generalization with forbidden set `F` given observed Q-sentence set
`O` and posterior existence dials `ρPost : ι → ℝ`. -/
def generalizationPosteriorProb {ι : Type*} [DecidableEq ι] (O F : Finset ι)
    (ρPost : ι → ℝ) : ℝ :=
  if Disjoint O F then ∏ i ∈ F, (1 - ρPost i) else 0

/-- When the observed types `O` are disjoint from the forbidden set `F`, the posterior
generalization probability is `∏ i ∈ F, (1 - ρPost i)`. -/
@[simp]
theorem generalizationPosteriorProb_of_disjoint {ι : Type*} [DecidableEq ι] {O F : Finset ι}
    (h : Disjoint O F) (ρPost : ι → ℝ) :
    generalizationPosteriorProb O F ρPost = ∏ i ∈ F, (1 - ρPost i) := by
  exact ite_eq_left h

/-- If any observed Q-sentence type lies in the forbidden set (`¬ Disjoint O F`), the
generalization is logically falsified and its posterior probability is `0`. -/
@[simp]
theorem generalizationPosteriorProb_eq_zero_of_not_disjoint {ι : Type*} [DecidableEq ι]
    {O F : Finset ι} (h : ¬ Disjoint O F) (ρPost : ι → ℝ) :
    generalizationPosteriorProb O F ρPost = 0 := by
  exact ite_eq_right h

/-- When every observed Q-sentence type `i ∈ O` has posterior existence probability `ρPost i = 1`,
`generalizationPosteriorProb O F ρPost` agrees unconditionally with
`generalizationPriorProb ρPost F` (and with `∏ i ∈ F, (1 - ρPost i)`). -/
theorem generalizationPosteriorProb_eq_generalizationPriorProb_of_eq_one_on_observed
    {ι : Type*} [Fintype ι] [DecidableEq ι] (O F : Finset ι) {ρPost : ι → ℝ}
    (hO : ∀ i ∈ O, ρPost i = 1) :
    generalizationPosteriorProb O F ρPost = generalizationPriorProb ρPost F := by
  rw [generalizationPriorProb_eq_prod, generalizationPosteriorProb]
  split_ifs with hdisj
  · rfl
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨i, hiO, hiF⟩
    symm
    refine Finset.prod_eq_zero hiF ?_
    rw [hO i hiO, sub_self]

end Papers.arxiv_2608_00878
