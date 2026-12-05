module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Rigidity and
   stability for biased cross-intersecting families", arXiv:2607.26871,
   https://arxiv.org/abs/2607.26871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2607_26871.SemidefiniteEstimate
import Papers.arxiv_2607_26871.TwoPointConcentration

/-!
# Biased Expectation, Variance, and One-Coordinate Approximation

Inhomogeneous $\mathbf{r}$-biased expectation and variance on `Finset ι`, canonical bridges to
`ProbabilityTheory.bernoulliProdMeasure`, and the one-coordinate approximation theorem for set
families with small higher-degree Fourier weight in `arXiv:2607.26871` (`arXiv:2607.26871v1`),
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_26871.biasedExpectation`,
  `Papers.arxiv_2607_26871.integral_bernoulliProdMeasure_eq_biasedExpectation`:
  $\mathbf{r}$-biased expectation $\mathbb{E}_{\mu_{\mathbf{r}}}[g]$ and bridge to integration
  against `ProbabilityTheory.bernoulliProdMeasure`.
- `Papers.arxiv_2607_26871.biasedVariance`,
  `Papers.arxiv_2607_26871.biasedVariance_indicator_one`,
  `Papers.arxiv_2607_26871.biasedVariance_eq_sum_fourierCoeff_sq_nonempty`,
  `Papers.arxiv_2607_26871.variance_bernoulliProdMeasure_boolToFinset`:
  $\mathbf{r}$-biased variance $\mathrm{Var}_{\mu_{\mathbf{r}}}(g)$, indicator and Parseval
  identities, and canonical bridge to `ProbabilityTheory.variance`.
- `Papers.arxiv_2607_26871.IsOneCoordFamily`,
  `Papers.arxiv_2607_26871.exists_one_coord_approx`: one-coordinate family predicate
  $\mathcal{H} \in \{\emptyset, 2^\iota\} \cup \{\mathcal{S}_j, \overline{\mathcal{S}}_j : j\}$
  and symmetric-difference approximation bound
  $\mu_{\mathbf{r}}(\mathcal{A} \triangle \mathcal{H}) \le
  \frac{3201}{\mathrm{Var}_{\mu_{\mathbf{r}}}(\mathbf{1}_{\mathcal{A}})}
  W_{>1}^{\mu_{\mathbf{r}}}(\mathbf{1}_{\mathcal{A}})$.

## Source correspondence

- `Rigidity_and_stability.tex` (`arXiv:2607.26871v1`):
  - Section 3.2 ("One-coordinate approximation"): $\mathbb{E}_{\mu_{\mathbf{r}}}$,
    $\mathrm{Var}_{\mu_{\mathbf{r}}}$, and
    (lines 4582–5189).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_26871

open MeasureTheory ProbabilityTheory
open scoped symmDiff

/-! ### Inhomogeneous $\mathbf{r}$-biased expectation, variance, and canonical bridges -/

/-- Every map out of a finite Boolean cube $\iota \to \mathrm{Bool}$ is measurable for the product
$\sigma$-algebra. -/
private theorem measurable_of_pi_bool {ι β : Type*} [Finite ι] [MeasurableSpace β]
    (f : (ι → Bool) → β) : Measurable f := by
  intro s _
  rw [measurableSpace_pi_bool_eq_top]
  trivial

section BiasedMoments
variable {ι : Type*} [Fintype ι]

/-- The inhomogeneous $\mathbf{r}$-biased expectation
$\mathbb{E}_{\mu_{\mathbf{r}}}[g] = \sum_{A \subseteq \iota} \mu_{\mathbf{r}}(\{A\}) g(A)$. -/
def biasedExpectation (r : ι → ℝ) (g : Finset ι → ℝ) : ℝ :=
  ∑ A : Finset ι, biasedWeight r A * g A

/-- Unfolding equation for `biasedExpectation`. -/
theorem biasedExpectation_def (r : ι → ℝ) (g : Finset ι → ℝ) :
    biasedExpectation r g = ∑ A : Finset ι, biasedWeight r A * g A := by
  rfl

/-- Expectation of the identically-$1$ function `(1 : Finset ι → ℝ)` equals $1$. -/
@[simp] theorem biasedExpectation_one (r : ι → ℝ) : biasedExpectation r 1 = 1 := by
  simp [biasedExpectation_def]

/-- Expectation of the zero function `(0 : Finset ι → ℝ)` vanishes. -/
@[simp] theorem biasedExpectation_zero (r : ι → ℝ) : biasedExpectation r 0 = 0 := by
  simp [biasedExpectation_def]

/-- Expectation of a constant function `fun _ ↦ c` equals $c$. -/
@[simp] theorem biasedExpectation_const (r : ι → ℝ) (c : ℝ) :
    biasedExpectation r (fun _ ↦ c) = c := by
  rw [biasedExpectation_def, ← Finset.sum_mul, sum_biasedWeight, one_mul]

/-- Expectation of a set-family indicator `𝒜.indicator 1` equals `biasedMeasure r 𝒜`. -/
@[simp] theorem biasedExpectation_indicator_one (r : ι → ℝ) (𝒜 : Set (Finset ι)) :
    biasedExpectation r (𝒜.indicator 1) = biasedMeasure r 𝒜 := by
  classical
  rw [biasedExpectation_def, biasedMeasure_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hA : A ∈ 𝒜 <;> simp [hA]

/-- Linearity of `biasedExpectation` over pointwise sums. -/
theorem biasedExpectation_add (r : ι → ℝ) (f g : Finset ι → ℝ) :
    biasedExpectation r (fun A ↦ f A + g A) = biasedExpectation r f + biasedExpectation r g := by
  simp only [biasedExpectation_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `biasedExpectation` over pointwise differences. -/
theorem biasedExpectation_sub (r : ι → ℝ) (f g : Finset ι → ℝ) :
    biasedExpectation r (fun A ↦ f A - g A) = biasedExpectation r f - biasedExpectation r g := by
  simp only [biasedExpectation_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Scalar homogeneity of `biasedExpectation`. -/
theorem biasedExpectation_const_mul (r : ι → ℝ) (c : ℝ) (g : Finset ι → ℝ) :
    biasedExpectation r (fun A ↦ c * g A) = c * biasedExpectation r g := by
  simp only [biasedExpectation_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `biasedExpectation` for nonnegative functions when $r_i \in [0, 1]$. -/
theorem biasedExpectation_nonneg {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Icc 0 1) {g : Finset ι → ℝ}
    (hg : ∀ A, 0 ≤ g A) : 0 ≤ biasedExpectation r g := by
  rw [biasedExpectation_def]
  exact Finset.sum_nonneg fun A _ ↦ mul_nonneg (biasedWeight_nonneg hr A) (hg A)

/-- Monotonicity of `biasedExpectation` when $r_i \in [0, 1]$. -/
theorem biasedExpectation_mono {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Icc 0 1) {f g : Finset ι → ℝ}
    (hfg : ∀ A, f A ≤ g A) : biasedExpectation r f ≤ biasedExpectation r g := by
  rw [biasedExpectation_def, biasedExpectation_def]
  exact Finset.sum_le_sum fun A _ ↦
    mul_le_mul_of_nonneg_left (hfg A) (biasedWeight_nonneg hr A)

/-- Identification of the empty Fourier coefficient $\widehat{g}_{\mathbf{r}}(\emptyset)$ with
`biasedExpectation r g`. -/
theorem fourierCoeff_empty_eq_biasedExpectation (r : ι → ℝ) (g : Finset ι → ℝ) :
    fourierCoeff r g ∅ = biasedExpectation r g := by
  rw [fourierCoeff_empty, biasedExpectation_def]

/-- Pointwise-product expectation equals `biasedInner`. -/
theorem biasedExpectation_mul_eq_biasedInner (r : ι → ℝ) (f g : Finset ι → ℝ) :
    biasedExpectation r (fun A ↦ f A * g A) = biasedInner r f g := by
  simp only [biasedExpectation_def, biasedInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Second moment $\mathbb{E}_{\mu_{\mathbf{r}}}[g^2]$ equals `biasedInner r g g`. -/
theorem biasedExpectation_sq_eq_biasedInner_self (r : ι → ℝ) (g : Finset ι → ℝ) :
    biasedExpectation r (fun A ↦ g A ^ 2) = biasedInner r g g := by
  simp only [sq, biasedExpectation_mul_eq_biasedInner]

/-- Canonical bridge identifying Bochner integration of $g \circ \mathrm{boolToFinset}$ under
`ProbabilityTheory.bernoulliProdMeasure` with `biasedExpectation`. -/
theorem integral_bernoulliProdMeasure_eq_biasedExpectation (r : ι → unitInterval)
    (g : Finset ι → ℝ) :
    ∫ ω, g (boolToFinset ω) ∂bernoulliProdMeasure r =
      biasedExpectation (fun i ↦ (r i : ℝ)) g := by
  exact integral_bernoulliProdMeasure_boolToFinset r g

/-- The inhomogeneous $\mathbf{r}$-biased variance
$\mathrm{Var}_{\mu_{\mathbf{r}}}(g) =
\mathbb{E}_{\mu_{\mathbf{r}}}[(g - \mathbb{E}_{\mu_{\mathbf{r}}}[g])^2]$. -/
def biasedVariance (r : ι → ℝ) (g : Finset ι → ℝ) : ℝ :=
  biasedExpectation r (fun A ↦ (g A - biasedExpectation r g) ^ 2)

/-- Unfolding equation for `biasedVariance`. -/
theorem biasedVariance_def (r : ι → ℝ) (g : Finset ι → ℝ) :
    biasedVariance r g = biasedExpectation r (fun A ↦ (g A - biasedExpectation r g) ^ 2) := by
  rfl

/-- Nonnegativity of `biasedVariance` when $r_i \in [0, 1]$. -/
theorem biasedVariance_nonneg {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Icc 0 1) (g : Finset ι → ℝ) :
    0 ≤ biasedVariance r g := by
  exact biasedExpectation_nonneg hr fun _ ↦ sq_nonneg _

/-- Second-moment identity
$\mathrm{Var}_{\mu_{\mathbf{r}}}(g) = \mathbb{E}_{\mu_{\mathbf{r}}}[g^2] -
(\mathbb{E}_{\mu_{\mathbf{r}}}[g])^2$. -/
theorem biasedVariance_eq_sub_sq (r : ι → ℝ) (g : Finset ι → ℝ) :
    biasedVariance r g = biasedExpectation r (fun A ↦ g A ^ 2) - biasedExpectation r g ^ 2 := by
  set m := biasedExpectation r g
  have hexp : (fun A : Finset ι ↦ (g A - m) ^ 2) =
      fun A ↦ (g A ^ 2 - 2 * m * g A) + m ^ 2 := by
    ext A; ring
  rw [biasedVariance_def, hexp, biasedExpectation_add, biasedExpectation_sub,
    biasedExpectation_const_mul, biasedExpectation_const]
  ring

/-- Translation invariance of `biasedVariance` under adding a constant on the right. -/
theorem biasedVariance_add_const (r : ι → ℝ) (g : Finset ι → ℝ) (c : ℝ) :
    biasedVariance r (fun A ↦ g A + c) = biasedVariance r g := by
  rw [biasedVariance_def, biasedExpectation_add, biasedExpectation_const]
  have h : (fun A : Finset ι ↦ (g A + c - (biasedExpectation r g + c)) ^ 2) =
      fun A ↦ (g A - biasedExpectation r g) ^ 2 := by
    ext A; ring
  rw [h, ← biasedVariance_def]

/-- Translation invariance of `biasedVariance` under adding a constant on the left. -/
theorem biasedVariance_const_add (r : ι → ℝ) (c : ℝ) (g : Finset ι → ℝ) :
    biasedVariance r (fun A ↦ c + g A) = biasedVariance r g := by
  have h : (fun A : Finset ι ↦ c + g A) = fun A ↦ g A + c := by
    ext A; ring
  rw [h, biasedVariance_add_const]

/-- For a mean-zero function, `biasedVariance r g` coincides with `biasedInner r g g`. -/
theorem biasedVariance_of_biasedExpectation_eq_zero (r : ι → ℝ) {g : Finset ι → ℝ}
    (hg : biasedExpectation r g = 0) :
    biasedVariance r g = biasedInner r g g := by
  rw [biasedVariance_eq_sub_sq, hg, biasedExpectation_sq_eq_biasedInner_self]
  ring

/-- Variance of a set-family indicator:
$\mathrm{Var}_{\mu_{\mathbf{r}}}(\mathbf{1}_{\mathcal{A}}) =
\mu_{\mathbf{r}}(\mathcal{A}) (1 - \mu_{\mathbf{r}}(\mathcal{A}))$. -/
@[simp] theorem biasedVariance_indicator_one (r : ι → ℝ) (𝒜 : Set (Finset ι)) :
    biasedVariance r (𝒜.indicator 1) = biasedMeasure r 𝒜 * (1 - biasedMeasure r 𝒜) := by
  have hsq : (fun A : Finset ι ↦ (𝒜.indicator (1 : Finset ι → ℝ) A) ^ 2) = 𝒜.indicator 1 := by
    ext A
    by_cases hA : A ∈ 𝒜 <;> simp [hA]
  rw [biasedVariance_eq_sub_sq, hsq, biasedExpectation_indicator_one]
  ring

/-- Parseval identity for `biasedVariance`:
$\mathrm{Var}_{\mu_{\mathbf{r}}}(g) = \sum_{T \neq \emptyset} \widehat{g}_{\mathbf{r}}(T)^2$. -/
theorem biasedVariance_eq_sum_fourierCoeff_sq_nonempty [DecidableEq ι] {r : ι → ℝ}
    (hr : ∀ i, r i ∈ Set.Ioo 0 1) (g : Finset ι → ℝ) :
    biasedVariance r g =
      ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset ι)), fourierCoeff r g T ^ 2 := by
  rw [sum_fourierCoeff_sq_nonempty hr g, fourierCoeff_empty_eq_biasedExpectation,
    ← biasedExpectation_sq_eq_biasedInner_self, biasedVariance_eq_sub_sq]

/-- Canonical bridge identifying `ProbabilityTheory.variance` of $g \circ \mathrm{boolToFinset}$
under `bernoulliProdMeasure r` with `biasedVariance`. -/
theorem variance_bernoulliProdMeasure_boolToFinset (r : ι → unitInterval)
    (g : Finset ι → ℝ) :
    Var[fun ω ↦ g (boolToFinset ω); bernoulliProdMeasure r] =
      biasedVariance (fun i ↦ (r i : ℝ)) g := by
  rw [variance_eq_integral (measurable_of_pi_bool (fun ω ↦ g (boolToFinset ω))).aemeasurable,
    integral_bernoulliProdMeasure_eq_biasedExpectation r g]
  exact integral_bernoulliProdMeasure_eq_biasedExpectation r
    (fun A ↦ (g A - biasedExpectation (fun i ↦ (r i : ℝ)) g) ^ 2)

end BiasedMoments

/-! ### One-coordinate families and Fourier subspace helpers -/

/-- A set family $\mathcal{H} \subseteq 2^\iota$ is a one-coordinate family if it is empty, the
full power set, a principal coordinate star $\mathcal{S}_j$, or a complementary antistar
$\overline{\mathcal{S}}_j$. -/
def IsOneCoordFamily {ι : Type*} (ℋ : Set (Finset ι)) : Prop :=
  ℋ = ∅ ∨ ℋ = Set.univ ∨ ∃ j : ι, ℋ = starFamily j ∨ ℋ = antiStarFamily j

/-- Defining equivalence for `IsOneCoordFamily`. -/
@[simp, grind =] theorem isOneCoordFamily_iff {ι : Type*} {ℋ : Set (Finset ι)} :
    IsOneCoordFamily ℋ ↔
      ℋ = ∅ ∨ ℋ = Set.univ ∨ ∃ j : ι, ℋ = starFamily j ∨ ℋ = antiStarFamily j := by
  rfl

/-- Fourier coefficient of a linear combination $\sum_{T \in M} c(T) v_{\mathbf{r}}(T)$ over a
subset of modes $M \subseteq 2^\iota$. -/
private theorem fourierCoeff_sum_fourierBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Ioo 0 1) (M : Finset (Finset ι)) (c : Finset ι → ℝ)
    (U : Finset ι) :
    fourierCoeff r (fun A ↦ ∑ T ∈ M, c T * fourierBasis r T A) U =
      if U ∈ M then c U else 0 := by
  have hlin : ∀ (S : Finset (Finset ι)),
      fourierCoeff r (fun A ↦ ∑ T ∈ S, c T * fourierBasis r T A) U =
        ∑ T ∈ S, c T * biasedInner r (fourierBasis r T) (fourierBasis r U) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp [fourierCoeff_def, biasedInner_def]
    | insert T₀ S hT₀ ih =>
      have hsplit : (fun A ↦ ∑ T ∈ insert T₀ S, c T * fourierBasis r T A) =
          fun A ↦ c T₀ * fourierBasis r T₀ A + ∑ T ∈ S, c T * fourierBasis r T A := by
        ext A; exact Finset.sum_insert hT₀
      rw [hsplit, fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_def, ih,
        Finset.sum_insert hT₀]
  rw [hlin M]
  have hsum : (∑ T ∈ M, c T * biasedInner r (fourierBasis r T) (fourierBasis r U)) =
      ∑ T ∈ M, if T = U then c T else 0 := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [biasedInner_fourierBasis hr T U]
    split_ifs <;> ring
  rw [hsum, Finset.sum_ite_eq']

/-- Pointwise two-point distance bound $(|x| - 1)^2 \le (x - s)^2$ whenever $s \in \{-1, 1\}$. -/
private theorem sq_abs_sub_one_le_sq_sub {x s : ℝ} (hs : s = 1 ∨ s = -1) :
    (|x| - 1) ^ 2 ≤ (x - s) ^ 2 := by
  rcases hs with rfl | rfl <;> rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx]; nlinarith
  · rw [abs_of_nonneg hx]; nlinarith
  · rw [abs_of_nonpos hx]; ring_nf; linarith

/-! ### One-coordinate approximation theorem -/

/-- One-coordinate approximation under inhomogeneous $\mathbf{r}$-biased product measure: for any
$r_i \in (0, 1)$ and $\mathcal{A} \subseteq 2^\iota$ with $0 < \mu_{\mathbf{r}}(\mathcal{A}) < 1$,
there exists a family $\mathcal{H} \in \{\emptyset, 2^\iota\} \cup
\{\mathcal{S}_j, \overline{\mathcal{S}}_j : j \in \iota\}$ such that
$\mu_{\mathbf{r}}(\mathcal{A} \triangle \mathcal{H}) \le
\frac{3201}{\mathrm{Var}_{\mu_{\mathbf{r}}}(\mathbf{1}_{\mathcal{A}})}
W_{>1}^{\mu_{\mathbf{r}}}(\mathbf{1}_{\mathcal{A}})$. -/
theorem exists_one_coord_approx {ι : Type*} [Fintype ι]
    {r : ι → ℝ} (hr : ∀ i, r i ∈ Set.Ioo 0 1)
    {𝒜 : Set (Finset ι)} (h𝒜0 : 0 < biasedMeasure r 𝒜) (h𝒜1 : biasedMeasure r 𝒜 < 1) :
    ∃ ℋ : Set (Finset ι), IsOneCoordFamily ℋ ∧
      biasedMeasure r (𝒜 ∆ ℋ) ≤
        3201 / biasedVariance r (𝒜.indicator 1) * fourierWeightGtOne r (𝒜.indicator 1) := by
  classical
  have hr_Icc : ∀ i, r i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hr i).1.le, (hr i).2.le⟩
  -- Deduce Nonempty ι from 0 < biasedMeasure r 𝒜 < 1
  have hne_ι : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    by_cases hemp_mem : (∅ : Finset ι) ∈ 𝒜
    · have huniv : 𝒜 = Set.univ := by
        ext A
        simp only [Set.mem_univ, iff_true]
        rwa [Finset.eq_empty_of_isEmpty A]
      rw [huniv, biasedMeasure_univ] at h𝒜1
      exact lt_irrefl 1 h𝒜1
    · have hempty_set : 𝒜 = ∅ := by
        ext A
        simp only [Set.mem_empty_iff_false, iff_false]
        rwa [Finset.eq_empty_of_isEmpty A]
      rw [hempty_set, biasedMeasure_empty] at h𝒜0
      exact lt_irrefl 0 h𝒜0
  obtain ⟨i₀⟩ := hne_ι
  -- Set f = 1_𝒜, F = 2f - 1, s^2 = Var(f), w = W_{>1}(f)
  set f : Finset ι → ℝ := 𝒜.indicator 1
  set F : Finset ι → ℝ := fun A ↦ 2 * f A - 1
  set s2 := biasedVariance r f
  set w := fourierWeightGtOne r f
  have hs2_eq : s2 = biasedMeasure r 𝒜 * (1 - biasedMeasure r 𝒜) :=
    biasedVariance_indicator_one r 𝒜
  have hs2_pos : 0 < s2 := by
    rw [hs2_eq]
    exact mul_pos h𝒜0 (sub_pos.mpr h𝒜1)
  have hs2_le : s2 ≤ 1 / 4 := by
    rw [hs2_eq]
    nlinarith [sq_nonneg (biasedMeasure r 𝒜 - 1 / 2)]
  have hw_nonneg : 0 ≤ w := fourierWeightGtOne_nonneg r f
  -- Case 1: w > s^2 / 2
  rcases lt_or_ge (s2 / 2) w with hw_large | hw_small
  · have hhalf_le : (1 / 2 : ℝ) ≤ 3201 / s2 * w := by
      have h1 : 1 / 2 < w / s2 := by
        rw [lt_div_iff₀ hs2_pos]
        linarith
      have h2 : w / s2 ≤ 3201 / s2 * w := by
        calc w / s2 = 1 / s2 * w := by ring
          _ ≤ 3201 / s2 * w := by gcongr; norm_num
      exact h1.le.trans h2
    by_cases h𝒜_half : biasedMeasure r 𝒜 ≤ 1 / 2
    · refine ⟨∅, Or.inl rfl, ?_⟩
      have hsymm : 𝒜 ∆ (∅ : Set (Finset ι)) = 𝒜 := symmDiff_bot 𝒜
      rw [hsymm]
      exact h𝒜_half.trans hhalf_le
    · refine ⟨Set.univ, Or.inr (Or.inl rfl), ?_⟩
      have hsymm : 𝒜 ∆ (Set.univ : Set (Finset ι)) = 𝒜ᶜ := by
        ext A
        by_cases hA : A ∈ 𝒜 <;> simp [symmDiff, hA]
      rw [hsymm, biasedMeasure_compl]
      linarith
  · -- Case 2: w ≤ s^2 / 2
    have hF_pm : ∀ A, F A = 1 ∨ F A = -1 := fun A ↦ by
      by_cases hA : A ∈ 𝒜
      · left; simp [F, f, hA]; norm_num
      · right; simp [F, f, hA]
    have hF_coeff : ∀ {T : Finset ι}, T ≠ ∅ → fourierCoeff r F T = 2 * fourierCoeff r f T := by
      intro T hT
      have hdef : F = fun A ↦ (fun B ↦ 2 * f B) A - (fun _ ↦ (1 : ℝ)) A := rfl
      rw [hdef, fourierCoeff_sub, fourierCoeff_const_mul, fourierCoeff_const hr 1 T,
        ite_eq_right_iff.mpr fun h ↦ (hT h).elim, sub_zero]
    -- Degree decomposition F = m + ∑_i X_i + R
    set m := fourierCoeff r F ∅
    let X : ι → Finset ι → ℝ := fun i A ↦ fourierCoeff r F {i} * fourierBasis r {i} A
    let highModes : Finset (Finset ι) := Finset.univ.filter fun T : Finset ι ↦ 2 ≤ T.card
    let R : Finset ι → ℝ := fun A ↦ ∑ T ∈ highModes, fourierCoeff r F T * fourierBasis r T A
    let L : Finset ι → ℝ := fun A ↦ m + ∑ i : ι, X i A
    have hF_decomp : ∀ A : Finset ι, F A = L A + R A := by
      intro A
      rw [← fourier_inversion hr F A]
      have herase : (∑ T : Finset ι, fourierCoeff r F T * fourierBasis r T A) =
          fourierCoeff r F ∅ * fourierBasis r ∅ A +
            ∑ T ∈ Finset.univ.filter (· ≠ (∅ : Finset ι)),
              fourierCoeff r F T * fourierBasis r T A := by
        have hflt : Finset.univ.filter (· ≠ (∅ : Finset ι)) = Finset.univ.erase ∅ := by
          ext T; simp
        rw [hflt, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
      have hpart : Finset.univ.filter (· ≠ (∅ : Finset ι)) =
          Finset.univ.image (fun i : ι ↦ ({i} : Finset ι)) ∪ highModes := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, highModes]
        constructor
        · intro hT
          have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
          by_cases h2 : 2 ≤ T.card
          · exact Or.inr h2
          · have h1 : T.card = 1 := by omega
            obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
            exact Or.inl ⟨i, rfl⟩
        · rintro (⟨i, rfl⟩ | h2)
          · exact Finset.singleton_ne_empty i
          · intro h0; subst h0; simp at h2
      have hdisj : Disjoint (Finset.univ.image fun i : ι ↦ ({i} : Finset ι)) highModes := by
        rw [Finset.disjoint_left]
        rintro T hT1 hT2
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hT1
        simp only [highModes, Finset.mem_filter, Finset.mem_univ, true_and] at hT2
        obtain ⟨i, rfl⟩ := hT1
        simp at hT2
      rw [herase, fourierBasis_empty, mul_one, hpart, Finset.sum_union hdisj,
        Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
      dsimp [L, X, R, m]
      ring
    -- Fourier coefficients of R and partial degree-1 sums
    have hR_coeff : ∀ T : Finset ι,
        fourierCoeff r R T = if T ∈ highModes then fourierCoeff r F T else 0 :=
      fourierCoeff_sum_fourierBasis hr highModes (fourierCoeff r F)
    have hXsum_coeff : ∀ (J : Finset ι) (T : Finset ι),
        fourierCoeff r (fun A ↦ ∑ i ∈ J, X i A) T =
          if T ∈ J.image (fun i : ι ↦ ({i} : Finset ι)) then fourierCoeff r F T else 0 := by
      intro J T
      have himg : (fun A ↦ ∑ i ∈ J, X i A) =
          fun A ↦ ∑ S ∈ J.image (fun i : ι ↦ ({i} : Finset ι)),
            fourierCoeff r F S * fourierBasis r S A := by
        ext A
        rw [Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
      rw [himg]
      exact fourierCoeff_sum_fourierBasis hr _ (fourierCoeff r F) T
    have hR_norm : biasedInner r R R = 4 * w := by
      rw [parseval_biasedInner hr R R]
      have hsq : (∑ T : Finset ι, fourierCoeff r R T * fourierCoeff r R T) =
          ∑ T ∈ highModes, fourierCoeff r F T ^ 2 := by
        simp_rw [hR_coeff]
        have hite : (fun T : Finset ι ↦
            (if T ∈ highModes then fourierCoeff r F T else 0) *
              (if T ∈ highModes then fourierCoeff r F T else 0)) =
            fun T ↦ if T ∈ highModes then fourierCoeff r F T ^ 2 else 0 := by
          ext T; split_ifs <;> ring
        rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hsq]
      dsimp only [w, highModes]
      rw [fourierWeightGtOne_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hT_ne : T ≠ ∅ := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        intro h0; subst h0; simp at hT
      rw [hF_coeff hT_ne]
      ring
    have hXsum_mean : ∀ J : Finset ι, biasedExpectation r (fun A ↦ ∑ i ∈ J, X i A) = 0 := by
      intro J
      rw [← fourierCoeff_empty_eq_biasedExpectation, hXsum_coeff J ∅]
      have hnot : (∅ : Finset ι) ∉ J.image (fun i : ι ↦ ({i} : Finset ι)) := by
        simp
      simp [hnot]
    have hXsum_inner : ∀ J : Finset ι,
        biasedInner r (fun A ↦ ∑ i ∈ J, X i A) (fun A ↦ ∑ i ∈ J, X i A) =
          ∑ i ∈ J, fourierCoeff r F {i} ^ 2 := by
      intro J
      rw [parseval_biasedInner hr]
      simp_rw [hXsum_coeff J]
      set M := J.image (fun i : ι ↦ ({i} : Finset ι))
      have hite : (fun T : Finset ι ↦
          (if T ∈ M then fourierCoeff r F T else 0) *
            (if T ∈ M then fourierCoeff r F T else 0)) =
          fun T ↦ if T ∈ M then fourierCoeff r F T ^ 2 else 0 := by
        ext T; split_ifs <;> ring
      rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
    have hL_var : biasedVariance r L = 4 * (s2 - w) := by
      have h1 : biasedVariance r L =
          biasedVariance r (fun A ↦ ∑ i ∈ (Finset.univ : Finset ι), X i A) :=
        biasedVariance_const_add r m _
      rw [h1, biasedVariance_of_biasedExpectation_eq_zero r (hXsum_mean Finset.univ),
        hXsum_inner Finset.univ]
      have hF1 : (∑ i : ι, fourierCoeff r F {i} ^ 2) = 4 * ∑ i : ι, fourierCoeff r f {i} ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hF_coeff (Finset.singleton_ne_empty i)]
        ring
      have hs2_parseval : s2 = (∑ i : ι, fourierCoeff r f {i} ^ 2) + w := by
        dsimp only [s2, w]
        rw [biasedVariance_eq_sum_fourierCoeff_sq_nonempty hr f,
          sum_fourierCoeff_singleton_sq_add_fourierWeightGtOne r f]
      linarith
    -- Lift to bernoulliProdMeasure r_unit and apply Lemma 3.4
    let r_unit : ι → unitInterval := fun i ↦ ⟨r i, ⟨(hr i).1.le, (hr i).2.le⟩⟩
    have hr_coe : (fun i : ι ↦ (r_unit i : ℝ)) = r := rfl
    let P : Measure (ι → Bool) := bernoulliProdMeasure r_unit
    let φ : ι → Bool → ℝ := fun i b ↦
      (if i = i₀ then m else 0) +
        fourierCoeff r F {i} *
          (if b = true then -1 / coordSqrtOdds (r i) else coordSqrtOdds (r i))
    let Y : ι → (ι → Bool) → ℝ := fun i ↦ φ i ∘ fun ω ↦ ω i
    have hY_indep : iIndepFun Y P :=
      (iIndepFun_eval_bernoulliProdMeasure r_unit).comp φ fun _ ↦ Measurable.of_discrete
    have hY_lp : ∀ i : ι, MemLp (Y i) 2 P := by
      intro i
      refine MemLp.of_bound (measurable_of_pi_bool (Y i)).aestronglyMeasurable
        (max |φ i true| |φ i false|) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      dsimp only [Y, Function.comp_apply]
      cases ω i
      · exact le_max_right _ _
      · exact le_max_left _ _
    have hY_apply : ∀ (i : ι) (ω : ι → Bool),
        Y i ω = (if i = i₀ then m else 0) + X i (boolToFinset ω) := by
      intro i ω
      dsimp only [Y, φ, X, Function.comp_apply]
      simp only [fourierBasis_singleton_apply, mem_boolToFinset]
    have hY_sum : ∀ ω : ι → Bool, (∑ i : ι, Y i ω) = L (boolToFinset ω) := by
      intro ω
      simp only [hY_apply, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        L]
    have hconc_L : ∫ ω, (|∑ i : ι, Y i ω| - 1) ^ 2 ∂P ≤ 4 * w := by
      have hfun : (fun ω : ι → Bool ↦ (|∑ i : ι, Y i ω| - 1) ^ 2) =
          fun ω ↦ (fun A ↦ (|L A| - 1) ^ 2) (boolToFinset ω) := by
        ext ω; rw [hY_sum]
      dsimp only [P]
      rw [hfun, integral_bernoulliProdMeasure_eq_biasedExpectation r_unit
          (fun A ↦ (|L A| - 1) ^ 2), hr_coe, ← hR_norm,
        ← biasedExpectation_sq_eq_biasedInner_self]
      refine biasedExpectation_mono hr_Icc fun A ↦ ?_
      have hLR : L A - F A = -R A := by
        have hd := hF_decomp A
        linarith
      calc (|L A| - 1) ^ 2 ≤ (L A - F A) ^ 2 := sq_abs_sub_one_le_sq_sub (hF_pm A)
        _ = (-R A) ^ 2 := by rw [hLR]
        _ = R A ^ 2 := by ring
    have h4w_le_one : 4 * w ≤ 1 := by linarith
    have hvar_Y_eq : Var[fun ω ↦ ∑ i : ι, Y i ω; P] = 4 * (s2 - w) := by
      have hfun : (fun ω : ι → Bool ↦ ∑ i : ι, Y i ω) = fun ω ↦ L (boolToFinset ω) := by
        ext ω; exact hY_sum ω
      dsimp only [P]
      rw [hfun, variance_bernoulliProdMeasure_boolToFinset r_unit L, hr_coe, hL_var]
    have hvar_Y_pos : 0 < Var[fun ω ↦ ∑ i : ι, Y i ω; P] := by
      rw [hvar_Y_eq]
      linarith
    obtain ⟨k, hk_var⟩ := exists_erase_variance_le_of_two_point_concentration
      hY_indep hY_lp h4w_le_one hconc_L hvar_Y_pos
    rw [hvar_Y_eq] at hk_var
    -- Identify Var(∑_{i ≠ k} Y_i) with biasedInner r U U where U = ∑_{i ≠ k} X_i
    let U : Finset ι → ℝ := fun A ↦ ∑ i ∈ Finset.univ.erase k, X i A
    have hU_inner_le : biasedInner r U U ≤ 3200 * w / s2 := by
      let ck : ℝ := ∑ i ∈ Finset.univ.erase k, if i = i₀ then m else 0
      have herase_fun : (fun ω : ι → Bool ↦ ∑ i ∈ Finset.univ.erase k, Y i ω) =
          fun ω ↦ (fun A ↦ ck + U A) (boolToFinset ω) := by
        ext ω
        simp_rw [hY_apply, Finset.sum_add_distrib]
        rfl
      dsimp only [P] at hk_var
      rw [herase_fun, variance_bernoulliProdMeasure_boolToFinset r_unit (fun A ↦ ck + U A), hr_coe,
        biasedVariance_const_add,
        biasedVariance_of_biasedExpectation_eq_zero r (hXsum_mean (Finset.univ.erase k))] at hk_var
      have hs2w_pos : 0 < s2 - w := by linarith
      have hdiv : 1600 * (4 * w) / (4 * (s2 - w)) ≤ 3200 * w / s2 := by
        have h1 : 1600 * (4 * w) / (4 * (s2 - w)) = 1600 * w / (s2 - w) := by
          field_simp [hs2w_pos.ne']
        have h2 : 1600 * w / (s2 - w) ≤ 1600 * w / (s2 / 2) := by
          gcongr
          linarith
        calc 1600 * (4 * w) / (4 * (s2 - w))
            ≤ 1600 * w / (s2 / 2) := h1 ▸ h2
          _ = 3200 * w / s2 := by ring
      exact hk_var.trans hdiv
    -- Orthogonality ⟨U, R⟩ = 0 and L^2 bound on F - G where G = m + X_k
    let G : Finset ι → ℝ := fun A ↦ m + X k A
    have hUR_ortho : biasedInner r U R = 0 := by
      rw [parseval_biasedInner hr U R]
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      rw [hXsum_coeff (Finset.univ.erase k) T, hR_coeff T]
      by_cases hT : T ∈ highModes
      · have hnot : T ∉ (Finset.univ.erase k).image (fun i : ι ↦ ({i} : Finset ι)) := by
          simp only [highModes, Finset.mem_filter, Finset.mem_univ, true_and] at hT
          rintro hmem
          simp only [Finset.mem_image] at hmem
          obtain ⟨i, _, rfl⟩ := hmem
          simp at hT
        simp [hT, hnot]
      · simp [hT]
    have hFG_sq : biasedExpectation r (fun A ↦ (F A - G A) ^ 2) ≤ 3201 / s2 * w := by
      have hFG_eq : ∀ A : Finset ι, F A - G A = U A + R A := by
        intro A
        have hsum_split : (∑ i : ι, X i A) = X k A + U A :=
          (Finset.add_sum_erase Finset.univ (fun i ↦ X i A) (Finset.mem_univ k)).symm
        have hd := hF_decomp A
        dsimp only [L] at hd
        dsimp only [G]
        linarith
      have hexp : (fun A : Finset ι ↦ (F A - G A) ^ 2) =
          fun A ↦ (U A ^ 2 + 2 * (U A * R A)) + R A ^ 2 := by
        ext A; rw [hFG_eq A]; ring
      rw [hexp, biasedExpectation_add, biasedExpectation_add, biasedExpectation_const_mul,
        biasedExpectation_sq_eq_biasedInner_self, biasedExpectation_mul_eq_biasedInner,
        biasedExpectation_sq_eq_biasedInner_self, hUR_ortho, hR_norm]
      have h4w_le : 4 * w ≤ w / s2 := by
        rw [le_div_iff₀ hs2_pos]
        nlinarith
      calc biasedInner r U U + 2 * 0 + 4 * w
          ≤ 3200 * w / s2 + 2 * 0 + w / s2 := by gcongr
        _ = 3201 / s2 * w := by ring
    -- Threshold G at 0 to obtain a one-coordinate family ℋ = {B | 0 ≤ G B}
    let ℋ : Set (Finset ι) := {B : Finset ι | 0 ≤ G B}
    have hℋ_one : IsOneCoordFamily ℋ := by
      let gin : ℝ := m + fourierCoeff r F {k} * (-1 / coordSqrtOdds (r k))
      let gout : ℝ := m + fourierCoeff r F {k} * coordSqrtOdds (r k)
      have hG_ite : ∀ B : Finset ι, G B = if k ∈ B then gin else gout := by
        intro B
        dsimp only [G, X, gin, gout]
        rw [fourierBasis_singleton_apply]
        split_ifs <;> rfl
      by_cases hin : 0 ≤ gin <;> by_cases hout : 0 ≤ gout
      · refine Or.inr (Or.inl ?_)
        ext B
        simp only [ℋ, Set.mem_ofPred, Set.mem_univ, iff_true, hG_ite B]
        split_ifs <;> assumption
      · refine Or.inr (Or.inr ⟨k, Or.inl ?_⟩)
        ext B
        simp only [ℋ, Set.mem_ofPred, mem_starFamily, hG_ite B]
        by_cases hkB : k ∈ B <;> simp [hkB, hin, hout]
      · refine Or.inr (Or.inr ⟨k, Or.inr ?_⟩)
        ext B
        simp only [ℋ, Set.mem_ofPred, mem_antiStarFamily, hG_ite B]
        by_cases hkB : k ∈ B <;> simp [hkB, hin, hout]
      · refine Or.inl ?_
        ext B
        simp only [ℋ, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, hG_ite B]
        split_ifs <;> assumption
    refine ⟨ℋ, hℋ_one, ?_⟩
    have hpt_ind : ∀ B : Finset ι, (𝒜 ∆ ℋ).indicator 1 B ≤ (F B - G B) ^ 2 := by
      intro B
      by_cases hB : B ∈ 𝒜 ∆ ℋ
      · rw [Set.indicator_of_mem hB, Pi.one_apply]
        rcases hB with ⟨hBA, hBH⟩ | ⟨hBH, hBA⟩
        · have hFB : F B = 1 := by simp [F, f, hBA]; norm_num
          have hGB : G B < 0 := not_le.mp hBH
          rw [hFB]
          nlinarith
        · have hFB : F B = -1 := by simp [F, f, hBA]
          have hGB : 0 ≤ G B := hBH
          rw [hFB]
          nlinarith
      · rw [Set.indicator_of_notMem hB]
        exact sq_nonneg _
    calc biasedMeasure r (𝒜 ∆ ℋ)
        = biasedExpectation r ((𝒜 ∆ ℋ).indicator 1) :=
          (biasedExpectation_indicator_one r (𝒜 ∆ ℋ)).symm
      _ ≤ biasedExpectation r (fun B ↦ (F B - G B) ^ 2) :=
          biasedExpectation_mono hr_Icc hpt_ind
      _ ≤ 3201 / s2 * w := hFG_sq

end Papers.arxiv_2607_26871
