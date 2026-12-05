module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Chen, Shun Watanabe, Lei Yu, "On The
   Most Discriminative Boolean Functions for Correlated Sources", arXiv:2607.28162 (v1),
   https://arxiv.org/abs/2607.28162v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.CorrelatedSources.Basic

/-!
# Fourier Analysis Identities on Correlated Boolean Sources

Formalization of Section 2 (`\section{Fourier Analysis}`) of Jun Chen, Shun Watanabe, and Lei Yu,
*On The Most Discriminative Boolean Functions for Correlated Sources* (`arXiv:2607.28162v1`),
stated directly on the canonical `BooleanFunction` Walsh–Fourier and correlated-source carriers.

## Main declarations

- **Parity character & Parseval identities**:
  `Papers.arxiv_2607_28162.walshChar_eq_prod_neg_one_pow`,
  `Papers.arxiv_2607_28162.walshChar_eq_neg_one_pow_sum`,
  `Papers.arxiv_2607_28162.sum_nonempty_fourierCoeff_sq_eq_one`.
- **Uniform & correlated pair marginals**: `Papers.arxiv_2607_28162.uniformCubeMeasure`,
  `Papers.arxiv_2607_28162.integral_uniformCubeMeasure`,
  `Papers.arxiv_2607_28162.fourierCoeff_empty_eq_expect`,
  `Papers.arxiv_2607_28162.correlatedSourceMeasure_map_fst`,
  `Papers.arxiv_2607_28162.correlatedSourceMeasure_map_snd`,
  `Papers.arxiv_2607_28162.integral_fst_correlatedSourceMeasure`,
  `Papers.arxiv_2607_28162.integral_snd_correlatedSourceMeasure`.
- **Conditional expectation, noise stability & agreement**:
  `Papers.arxiv_2607_28162.noiseOp_eq_condExpect_sum`,
  `Papers.arxiv_2607_28162.crossExpect_eq_sum_fourierCoeff`,
  `Papers.arxiv_2607_28162.integral_mul_correlatedSourceMeasure`,
  `Papers.arxiv_2607_28162.crossExpect_eq_two_mul_prob_sub_one`,
  `Papers.arxiv_2607_28162.noiseStab_eq_two_mul_prob_sub_one`,
  `Papers.arxiv_2607_28162.prob_eq_of_isBoolValued`.
- **Marginal probabilities, level-$k$ output law & non-parity factorization**:
  `Papers.arxiv_2607_28162.prob_fst_eq_one_of_isBoolValued`,
  `Papers.arxiv_2607_28162.prob_fst_eq_neg_one_of_isBoolValued`,
  `Papers.arxiv_2607_28162.prob_snd_eq_one_of_isBoolValued`,
  `Papers.arxiv_2607_28162.prob_snd_eq_neg_one_of_isBoolValued`,
  `Papers.arxiv_2607_28162.realOutputJointMeasure_real_singleton_self_of_isLevelK`,
  `Papers.arxiv_2607_28162.nonParityLevelTwo_eq_factored`.

## Source correspondence

- `Most-Discriminative-Function.tex`, Section 2, equations `\eqref{eq:parity-orthogonality}` through
  `\eqref{eq:joint-of-level-k-function}` and the 4-variable level-2 non-parity identity.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2607_28162

open MeasureTheory
open scoped BigOperators BooleanFunction ENNReal

open BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" n "]" => (Fin n → Bool)

private lemma sum_fintype_eq {α M : Type*} [AddCommMonoid M]
    {inst₁ inst₂ : Fintype α} (g : α → M) :
    (@Finset.univ α inst₁).sum g = (@Finset.univ α inst₂).sum g :=
  Finset.sum_bij (fun p _ ↦ p) (fun p _ ↦ @Finset.mem_univ _ inst₂ p)
    (fun _ _ _ _ h ↦ h) (fun b _ ↦ ⟨b, @Finset.mem_univ _ inst₁ b, rfl⟩) (fun _ _ ↦ rfl)

/-! ### Parity Characters, Parseval Identity, and Uniform Cube Measure -/

section FourierBasis

/-- Product formula $\chi_S(x) = \prod_{i \in S} (-1)^{x_i}$ with bits mapped to $\{0, 1\}$. -/
theorem walshChar_eq_prod_neg_one_pow {n : ℕ} (S : Finset (Fin n)) (x : Ω[n]) :
    walshChar S x = ∏ i ∈ S, (-1 : ℝ) ^ (if x i then 1 else 0) := by
  rw [walshChar_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases x i <;> simp [boolSign_false, boolSign_true]

/-- Power-of-sum formula $\chi_S(x) = (-1)^{\sum_{i \in S} x_i}$ with bits mapped to $\{0, 1\}$. -/
theorem walshChar_eq_neg_one_pow_sum {n : ℕ} (S : Finset (Fin n)) (x : Ω[n]) :
    walshChar S x = (-1 : ℝ) ^ (∑ i ∈ S, if x i then 1 else 0) := by
  rw [walshChar_eq_prod_neg_one_pow]
  induction S using Finset.induction with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, pow_add]

/-- For an unbiased Boolean-valued ($\pm 1$) function $f$,
$\sum_{S \neq \emptyset} \widehat{f}(S)^2 = 1$. -/
theorem sum_nonempty_fourierCoeff_sq_eq_one {n : ℕ} {f : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hf0 : fourierCoeff f ∅ = 0) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
      fourierCoeff f S ^ 2 = 1 := by
  have h : ∑ S : Finset (Fin n), fourierCoeff f S ^ 2 = 1 := by
    rw [← parseval f]
    exact hf.cubeExpect_sq
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin n))),
    hf0, zero_pow two_ne_zero, zero_add] at h
  refine Eq.trans (Finset.sum_congr ?_ fun _ _ ↦ rfl) h
  ext S
  simp [Finset.nonempty_iff_ne_empty]

/-- Uniform probability measure on $\{0, 1\}^n$. -/
def uniformCubeMeasure (n : ℕ) : Measure Ω[n] := (uniformCubePMF (Fin n)).toMeasure

/-- Definitional unfolding of `uniformCubeMeasure`. -/
lemma uniformCubeMeasure_def (n : ℕ) :
    uniformCubeMeasure n = (uniformCubePMF (Fin n)).toMeasure := rfl

/-- `uniformCubeMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureUniformCubeMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure n) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Expectation under `uniformCubeMeasure n` equals `BooleanFunction.cubeExpect`. -/
theorem integral_uniformCubeMeasure {n : ℕ} (f : Ω[n] → ℝ) :
    ∫ x, f x ∂(uniformCubeMeasure n) = cubeExpect f := by
  have hnn : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  rw [uniformCubeMeasure_def, integral_fintype Integrable.of_finite]
  simp_rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    uniformCubePMF_apply, Fintype.card_fin, ENNReal.toReal_ofReal hnn, smul_eq_mul,
    cubeExpect_def, Fintype.card_fin, div_eq_inv_mul, Finset.mul_sum]
  exact sum_fintype_eq _

/-- Empty Fourier coefficient identity $\widehat{f}(\emptyset) = \mathbb{E}[f(X^n)]$ for
$X^n \sim \mathrm{Unif}(\{0, 1\}^n)$. -/
theorem fourierCoeff_empty_eq_expect {n : ℕ} (f : Ω[n] → ℝ) :
    fourierCoeff f ∅ = ∫ x, f x ∂(uniformCubeMeasure n) := by
  rw [fourierCoeff_empty, integral_uniformCubeMeasure]

/-- Empty Fourier coefficient equals the finite uniform expectation `𝔼 x : Fin n → Bool, f x`. -/
theorem fourierCoeff_empty_eq_fintype_expect {n : ℕ} (f : Ω[n] → ℝ) :
    fourierCoeff f ∅ = 𝔼 x : Ω[n], f x := by
  rw [fourierCoeff_empty, cubeExpect_def, Fintype.card_fin,
    Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  exact sum_fintype_eq f

end FourierBasis

/-! ### Correlated Source Marginals, Noise Conditional Expectation, and Agreement -/

section CorrelatedPairsAndNoise

/-- First marginal measure of `correlatedSourceMeasure (Fin n) ρ hρ` is `uniformCubeMeasure n`. -/
theorem correlatedSourceMeasure_map_fst (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (correlatedSourceMeasure (Fin n) ρ hρ).map Prod.fst = uniformCubeMeasure n := by
  rw [correlatedSourceMeasure_def, uniformCubeMeasure_def,
    PMF.toMeasure_map Prod.fst _ (measurable_of_finite _), correlatedSourcePMF_fst]

/-- Second marginal measure of `correlatedSourceMeasure (Fin n) ρ hρ` is `uniformCubeMeasure n`. -/
theorem correlatedSourceMeasure_map_snd (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (correlatedSourceMeasure (Fin n) ρ hρ).map Prod.snd = uniformCubeMeasure n := by
  rw [correlatedSourceMeasure_def, uniformCubeMeasure_def,
    PMF.toMeasure_map Prod.snd _ (measurable_of_finite _), correlatedSourcePMF_snd]

/-- Marginal expectation $\mathbb{E}[f(X^n)] = \widehat{f}(\emptyset)$ under
`correlatedSourceMeasure (Fin n) ρ hρ`. -/
theorem integral_fst_correlatedSourceMeasure {n : ℕ} (f : Ω[n] → ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : Ω[n] × Ω[n], f p.1 ∂(correlatedSourceMeasure (Fin n) ρ hρ) =
      fourierCoeff f ∅ := by
  have hint : Integrable f ((correlatedSourceMeasure (Fin n) ρ hρ).map Prod.fst) :=
    Integrable.of_finite
  rw [← integral_map (measurable_fst.aemeasurable) hint.aestronglyMeasurable,
    correlatedSourceMeasure_map_fst, fourierCoeff_empty_eq_expect]

/-- Marginal expectation $\mathbb{E}[g(Y^n)] = \widehat{g}(\emptyset)$ under
`correlatedSourceMeasure (Fin n) ρ hρ`. -/
theorem integral_snd_correlatedSourceMeasure {n : ℕ} (g : Ω[n] → ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : Ω[n] × Ω[n], g p.2 ∂(correlatedSourceMeasure (Fin n) ρ hρ) =
      fourierCoeff g ∅ := by
  have hint : Integrable g ((correlatedSourceMeasure (Fin n) ρ hρ).map Prod.snd) :=
    Integrable.of_finite
  rw [← integral_map (measurable_snd.aemeasurable) hint.aestronglyMeasurable,
    correlatedSourceMeasure_map_snd, fourierCoeff_empty_eq_expect]

/-- Conditional expectation representation $T_\rho f(x) = \mathbb{E}[f(Y^n) \mid X^n = x]$ under
the $\rho$-correlated source distribution `correlatedSourcePMF (Fin n) ρ hρ`. -/
theorem noiseOp_eq_condExpect_sum {n : ℕ} (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (f : Ω[n] → ℝ) (x : Ω[n]) :
    noiseOp ρ f x = ∑ y : Ω[n],
      ((correlatedSourcePMF (Fin n) ρ hρ (x, y)).toReal /
        (uniformCubePMF (Fin n) x).toReal) * f y := by
  rw [noiseOp_eq_sum_noiseKernel, sum_fintype_eq]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hnn : 0 ≤ noiseKernel ρ x y := noiseKernel_nonneg (abs_le.mpr hρ) x y
  have h2pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  rw [correlatedSourcePMF_apply, uniformCubePMF_apply, Fintype.card_fin,
    ENNReal.toReal_ofReal (mul_nonneg h2pos.le hnn), ENNReal.toReal_ofReal h2pos.le,
    mul_div_cancel_left₀ _ h2pos.ne']

/-- Spectral expansion of cross-expectation:
$\langle f, T_\rho g \rangle = \sum_{S \subseteq \mathrm{Fin}\,n}
\rho^{|S|}\,\widehat{f}(S)\,\widehat{g}(S)$. -/
theorem crossExpect_eq_sum_fourierCoeff {n : ℕ} (f g : Ω[n] → ℝ) (ρ : ℝ) :
    cubeInner f (noiseOp ρ g) =
      ∑ S : Finset (Fin n), ρ ^ S.card * fourierCoeff f S * fourierCoeff g S := by
  rw [plancherel]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [fourierCoeff_noiseOp]
  ring

/-- Expectation identity $\mathbb{E}[f(X^n)\,g(Y^n)] = \langle f, T_\rho g \rangle$ under
`correlatedSourceMeasure (Fin n) ρ hρ`. -/
theorem integral_mul_correlatedSourceMeasure {n : ℕ} (f g : Ω[n] → ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : Ω[n] × Ω[n], f p.1 * g p.2 ∂(correlatedSourceMeasure (Fin n) ρ hρ) =
      cubeInner f (noiseOp ρ g) := by
  rw [← integral_prod_realOutputJointMeasure f g ρ hρ, realOutputJointMeasure_def,
    integral_map (measurable_of_finite (Prod.map f g)).aemeasurable (by fun_prop)]
  rfl

private lemma prod_eq_two_mul_indicator_sub_one {α : Type*} (f g : α → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hg : ∀ x, g x = 1 ∨ g x = -1) (x : α) :
    f x * g x = 2 * ({y | f y = g y} : Set α).indicator (fun _ ↦ (1 : ℝ)) x - 1 := by
  by_cases heq : f x = g x
  · rw [Set.indicator_of_mem heq, mul_one, ← heq]
    rcases hf x with hx | hx <;> rw [hx] <;> norm_num
  · rw [Set.indicator_of_notMem heq, mul_zero, zero_sub]
    rcases hf x with hx | hx <;> rcases hg x with hy | hy <;>
      first | exact absurd (hx.trans hy.symm) heq | (rw [hx, hy]; norm_num)

private lemma prod_eq_indicator_eq_sub_indicator_ne {α : Type*} (f g : α → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hg : ∀ x, g x = 1 ∨ g x = -1) (x : α) :
    f x * g x = ({y | f y = g y} : Set α).indicator (fun _ ↦ (1 : ℝ)) x -
      ({y | f y ≠ g y} : Set α).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases heq : f x = g x
  · rw [Set.indicator_of_mem heq, Set.indicator_of_notMem (not_not.mpr heq), sub_zero, ← heq]
    rcases hf x with hx | hx <;> rw [hx] <;> norm_num
  · rw [Set.indicator_of_notMem heq, Set.indicator_of_mem heq, zero_sub]
    rcases hf x with hx | hx <;> rcases hg x with hy | hy <;>
      first | exact absurd (hx.trans hy.symm) heq | (rw [hx, hy]; norm_num)

/-- Agreement-disagreement difference formula for Boolean-valued ($\pm 1$) functions:
$\langle f, T_\rho g \rangle = \Pr[f(X^n) = g(Y^n)] - \Pr[f(X^n) \neq g(Y^n)]$. -/
theorem crossExpect_eq_prob_eq_sub_prob_ne {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    cubeInner f (noiseOp ρ g) =
      (correlatedSourceMeasure (Fin n) ρ hρ).real {p | f p.1 = g p.2} -
        (correlatedSourceMeasure (Fin n) ρ hρ).real {p | f p.1 ≠ g p.2} := by
  have hpt : (fun p : Ω[n] × Ω[n] ↦ f p.1 * g p.2) =
      fun p ↦ ({q : Ω[n] × Ω[n] | f q.1 = g q.2}).indicator 1 p -
        ({q : Ω[n] × Ω[n] | f q.1 ≠ g q.2}).indicator 1 p :=
    funext fun p ↦ prod_eq_indicator_eq_sub_indicator_ne
      (fun q ↦ f q.1) (fun q ↦ g q.2) (fun q ↦ hf q.1) (fun q ↦ hg q.2) p
  rw [← integral_mul_correlatedSourceMeasure f g ρ hρ, hpt,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_indicator_one (Set.toFinite _).measurableSet,
    integral_indicator_one (Set.toFinite _).measurableSet]

/-- Agreement formula for Boolean-valued ($\pm 1$) functions:
$\langle f, T_\rho g \rangle = 2\,\Pr[f(X^n) = g(Y^n)] - 1$. -/
theorem crossExpect_eq_two_mul_prob_sub_one {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    cubeInner f (noiseOp ρ g) =
      2 * (correlatedSourceMeasure (Fin n) ρ hρ).real {p | f p.1 = g p.2} - 1 := by
  have hpt : (fun p : Ω[n] × Ω[n] ↦ f p.1 * g p.2) =
      fun p ↦ 2 * ({q : Ω[n] × Ω[n] | f q.1 = g q.2}).indicator 1 p - 1 :=
    funext fun p ↦ prod_eq_two_mul_indicator_sub_one
      (fun q ↦ f q.1) (fun q ↦ g q.2) (fun q ↦ hf q.1) (fun q ↦ hg q.2) p
  rw [← integral_mul_correlatedSourceMeasure f g ρ hρ, hpt,
    integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_indicator_one (Set.toFinite _).measurableSet]
  simp

/-- Agreement-disagreement difference formula for noise stability of Boolean-valued ($\pm 1$)
functions: $\mathbf{Stab}_\rho[f] = \Pr[f(X^n) = f(Y^n)] - \Pr[f(X^n) \neq f(Y^n)]$. -/
theorem noiseStab_eq_prob_eq_sub_prob_ne {n : ℕ} {f : Ω[n] → ℝ}
    (hf : IsBoolValued f) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    noiseStab ρ f =
      (correlatedSourceMeasure (Fin n) ρ hρ).real {p | f p.1 = f p.2} -
        (correlatedSourceMeasure (Fin n) ρ hρ).real {p | f p.1 ≠ f p.2} := by
  rw [noiseStab_def]
  exact crossExpect_eq_prob_eq_sub_prob_ne hf hf ρ hρ

/-- Agreement formula for noise stability of Boolean-valued ($\pm 1$) functions:
$\mathbf{Stab}_\rho[f] = 2\,\Pr[f(X^n) = f(Y^n)] - 1$. -/
theorem noiseStab_eq_two_mul_prob_sub_one {n : ℕ} {f : Ω[n] → ℝ}
    (hf : IsBoolValued f) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    noiseStab ρ f =
      2 * (correlatedSourceMeasure (Fin n) ρ hρ).real {p | f p.1 = f p.2} - 1 := by
  rw [noiseStab_def]
  exact crossExpect_eq_two_mul_prob_sub_one hf hf ρ hρ

/-- Agreement probability formula $\Pr[f(X^n) = g(Y^n)] = \frac{1 + \langle f, T_\rho g \rangle}{2}$
for Boolean-valued ($\pm 1$) functions. -/
theorem prob_eq_of_isBoolValued {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (correlatedSourceMeasure (Fin n) ρ hρ).real {p | f p.1 = g p.2} =
      (1 + cubeInner f (noiseOp ρ g)) / 2 := by
  linarith [crossExpect_eq_two_mul_prob_sub_one hf hg ρ hρ]

end CorrelatedPairsAndNoise

/-! ### Marginal Probabilities, Level-$k$ Law, and Non-Parity Factorization -/

section MarginalsAndLevelK

private lemma prob_eq_one_of_boolValued {n : ℕ} {h : Ω[n] → ℝ} (hh : IsBoolValued h)
    (proj : Ω[n] × Ω[n] → Ω[n]) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (hint : ∫ p : Ω[n] × Ω[n], h (proj p) ∂(correlatedSourceMeasure (Fin n) ρ hρ) =
      fourierCoeff h ∅) :
    (correlatedSourceMeasure (Fin n) ρ hρ).real {p | h (proj p) = 1} = marginalPos h := by
  have hpt : (fun p : Ω[n] × Ω[n] ↦
      ({q : Ω[n] × Ω[n] | h (proj q) = 1}).indicator (fun _ ↦ (1 : ℝ)) p) =
      fun p ↦ (1 + h (proj p)) / 2 := funext fun p ↦ by
    by_cases hp : h (proj p) = 1
    · rw [Set.indicator_of_mem hp, hp]; norm_num
    · rw [Set.indicator_of_notMem hp, (hh (proj p)).resolve_left hp]; norm_num
  have hmeas : MeasurableSet {q : Ω[n] × Ω[n] | h (proj q) = 1} :=
    (Set.toFinite _).measurableSet
  rw [← integral_indicator_one hmeas]
  change (∫ p, ({q : Ω[n] × Ω[n] | h (proj q) = 1}).indicator
    (fun _ ↦ (1 : ℝ)) p ∂(correlatedSourceMeasure (Fin n) ρ hρ)) = marginalPos h
  rw [hpt, integral_div, integral_add Integrable.of_finite Integrable.of_finite, hint,
    marginalPos_def]
  simp

private lemma prob_eq_neg_one_of_boolValued {n : ℕ} {h : Ω[n] → ℝ} (hh : IsBoolValued h)
    (proj : Ω[n] × Ω[n] → Ω[n]) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1)
    (hint : ∫ p : Ω[n] × Ω[n], h (proj p) ∂(correlatedSourceMeasure (Fin n) ρ hρ) =
      fourierCoeff h ∅) :
    (correlatedSourceMeasure (Fin n) ρ hρ).real {p | h (proj p) = -1} = marginalNeg h := by
  have hpt : (fun p : Ω[n] × Ω[n] ↦
      ({q : Ω[n] × Ω[n] | h (proj q) = -1}).indicator (fun _ ↦ (1 : ℝ)) p) =
      fun p ↦ (1 - h (proj p)) / 2 := funext fun p ↦ by
    by_cases hp : h (proj p) = -1
    · rw [Set.indicator_of_mem hp, hp]; norm_num
    · rw [Set.indicator_of_notMem hp, (hh (proj p)).resolve_right hp]; norm_num
  have hmeas : MeasurableSet {q : Ω[n] × Ω[n] | h (proj q) = -1} :=
    (Set.toFinite _).measurableSet
  rw [← integral_indicator_one hmeas]
  change (∫ p, ({q : Ω[n] × Ω[n] | h (proj q) = -1}).indicator
    (fun _ ↦ (1 : ℝ)) p ∂(correlatedSourceMeasure (Fin n) ρ hρ)) = marginalNeg h
  rw [hpt, integral_div, integral_sub Integrable.of_finite Integrable.of_finite, hint,
    marginalNeg_def]
  simp

/-- Marginal probability $\Pr[f(X^n) = 1] = \frac{1 + \widehat{f}(\emptyset)}{2}$ for
Boolean-valued ($\pm 1$) functions. -/
theorem prob_fst_eq_one_of_isBoolValued {n : ℕ} {f : Ω[n] → ℝ}
    (hf : IsBoolValued f) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (correlatedSourceMeasure (Fin n) ρ hρ).real {p | f p.1 = 1} = marginalPos f :=
  prob_eq_one_of_boolValued hf Prod.fst ρ hρ (integral_fst_correlatedSourceMeasure f ρ hρ)

/-- Marginal probability $\Pr[f(X^n) = -1] = \frac{1 - \widehat{f}(\emptyset)}{2}$ for
Boolean-valued ($\pm 1$) functions. -/
theorem prob_fst_eq_neg_one_of_isBoolValued {n : ℕ} {f : Ω[n] → ℝ}
    (hf : IsBoolValued f) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (correlatedSourceMeasure (Fin n) ρ hρ).real {p | f p.1 = -1} = marginalNeg f :=
  prob_eq_neg_one_of_boolValued hf Prod.fst ρ hρ (integral_fst_correlatedSourceMeasure f ρ hρ)

/-- Marginal probability $\Pr[g(Y^n) = 1] = \frac{1 + \widehat{g}(\emptyset)}{2}$ for
Boolean-valued ($\pm 1$) functions. -/
theorem prob_snd_eq_one_of_isBoolValued {n : ℕ} {g : Ω[n] → ℝ}
    (hg : IsBoolValued g) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (correlatedSourceMeasure (Fin n) ρ hρ).real {p | g p.2 = 1} = marginalPos g :=
  prob_eq_one_of_boolValued hg Prod.snd ρ hρ (integral_snd_correlatedSourceMeasure g ρ hρ)

/-- Marginal probability $\Pr[g(Y^n) = -1] = \frac{1 - \widehat{g}(\emptyset)}{2}$ for
Boolean-valued ($\pm 1$) functions. -/
theorem prob_snd_eq_neg_one_of_isBoolValued {n : ℕ} {g : Ω[n] → ℝ}
    (hg : IsBoolValued g) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    (correlatedSourceMeasure (Fin n) ρ hρ).real {p | g p.2 = -1} = marginalNeg g :=
  prob_eq_neg_one_of_boolValued hg Prod.snd ρ hρ (integral_snd_correlatedSourceMeasure g ρ hρ)

/-- Identical level-$k$ joint output distribution formula ($k \ge 1$):
$\Pr[f(X^n) = \sigma(u),\, f(Y^n) = \sigma(v)] = \frac{1 + \sigma(u)\,\sigma(v)\,\rho^k}{4}$. -/
theorem realOutputJointMeasure_real_singleton_self_of_isLevelK {n k : ℕ} (hk : 0 < k)
    {f : Ω[n] → ℝ} (hf : IsBoolValued f) (hfk : IsLevelK k f)
    (ρ : ℝ) (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (u v : Bool) :
    (realOutputJointMeasure f f ρ hρ).real {(σ u, σ v)} =
      (1 + σ u * σ v * ρ ^ k) / 4 := by
  rw [realOutputJointMeasure_real_singleton_of_isLevelK hk hf hf hfk hfk ρ hρ u v,
    cubeInner_self_of_isBoolValued hf, mul_one]

/-- Factored form of `BooleanFunction.nonParityLevelTwo`:
$f(x) = \chi_{\{0\}}(x)\frac{\chi_{\{2\}}(x) + \chi_{\{3\}}(x)}{2} +
\chi_{\{1\}}(x)\frac{\chi_{\{2\}}(x) - \chi_{\{3\}}(x)}{2}$. -/
theorem nonParityLevelTwo_eq_factored (x : Ω[4]) :
    nonParityLevelTwo x =
      walshChar {0} x * ((walshChar {2} x + walshChar {3} x) / 2) +
        walshChar {1} x * ((walshChar {2} x - walshChar {3} x) / 2) := by
  rw [nonParityLevelTwo_apply]
  have h02 : walshChar ({0, 2} : Finset (Fin 4)) x = σ (x 0) * σ (x 2) := by
    rw [walshChar_insert (by decide), walshChar_singleton]
  have h03 : walshChar ({0, 3} : Finset (Fin 4)) x = σ (x 0) * σ (x 3) := by
    rw [walshChar_insert (by decide), walshChar_singleton]
  have h12 : walshChar ({1, 2} : Finset (Fin 4)) x = σ (x 1) * σ (x 2) := by
    rw [walshChar_insert (by decide), walshChar_singleton]
  have h13 : walshChar ({1, 3} : Finset (Fin 4)) x = σ (x 1) * σ (x 3) := by
    rw [walshChar_insert (by decide), walshChar_singleton]
  simp only [walshChar_singleton, h02, h03, h12, h13]
  ring

end MarginalsAndLevelK

end Papers.arxiv_2607_28162
