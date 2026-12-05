module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Tavakoli, Thinh Nguyen, and Bella Bose,
"Chi-Squared Geometry for Robust Finite-Blocklength Information and Dispersion Analysis",
arXiv:2608.17305 (v1), https://arxiv.org/abs/2608.17305v1. Original paper copyright (c) 2026
Hassan Tavakoli, Thinh Nguyen, and Bella Bose, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.EmpiricalPMF
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2608_17305.Curvature

import PaperLib.Probability.PopoviciuVariance
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Chi-Squared Geometry for DMCs: Dispersion Decomposition and Two-Sided Equivalence

Formalization of Sections III.C and IV.A of Tavakoli, Nguyen, and Bose, *"Chi-Squared Geometry
for Robust Finite-Blocklength Information and Dispersion Analysis"* (`arXiv:2608.17305v1`):

1. **Law-of-total-variance column-wise dispersion decomposition**: `withinColDispersion`,
`betweenColDispersion`, and Theorem 3
   (`channelDispersion_eq_withinColDispersion_add_betweenColDispersion`).
2. **Variance comparison via derivative bounds and Popoviciu's inequality**: general
measure-theoretic Lemma 2 (`variance_comp_bounds_of_ae`),
   independent-copy representation `pmfVar_eq_half_sum_sq_sub` for canonical
   `ProbabilityTheory.pmfVar` and `ProbabilityTheory.pmfExpect`, finite-PMF Lemma 2
   (`mul_sq_pmfVar_le_pmfVar_comp`, `pmfVar_comp_le_mul_sq_pmfVar`, `pmfVar_comp_bounds`), and
   Popoviciu's inequality `pmfVar_le_sq_sub_div_four` via
   `ProbabilityTheory.finset_variance_le_sq_of_bounded`.
3. **Two-sided dispersion equivalence**: `dispLowerConst`, `dispUpperConst`, `colPostRelDevVar`,
posterior
   mean and variance identities, Steps 1–5 of Theorem 2 (`colPostRelDevVar_div_le_colInfoVar`,
   `colInfoVar_le_colPostRelDevVar_div`, `mul_colRelMoment_two_le_colPostRelDevVar`,
   `colPostRelDevVar_le_mul_colRelMoment_two`,
   `dispLowerConst_mul_chiSqMutualInfo_le_withinColDispersion`,
   `withinColDispersion_le_dispUpperConst_mul_chiSqMutualInfo`,
   `betweenColDispersion_le_pow_four_div_four`,
   `dispLowerConst_mul_chiSqMutualInfo_le_channelDispersion`,
   `channelDispersion_le_dispUpperConst_mul_chiSqMutualInfo_add`,
   `channelDispersion_sandwich`), and asymptotic limits `tendsto_dispLowerConst_zero`,
   `tendsto_dispUpperConst_zero`.

## Main declarations

- `Papers.arxiv_2608_17305.withinColDispersion`,
  `Papers.arxiv_2608_17305.betweenColDispersion`,
  `Papers.arxiv_2608_17305.channelDispersion_eq_withinColDispersion_add_betweenColDispersion`.
- `Papers.arxiv_2608_17305.variance_comp_bounds_of_ae`,
  `Papers.arxiv_2608_17305.pmfVar_eq_secondMoment_sub_sq`,
  `Papers.arxiv_2608_17305.pmfVar_eq_half_sum_sq_sub`,
  `Papers.arxiv_2608_17305.mul_sq_pmfVar_le_pmfVar_comp_of_ae`,
  `Papers.arxiv_2608_17305.mul_sq_pmfVar_le_pmfVar_comp`,
  `Papers.arxiv_2608_17305.pmfVar_comp_le_mul_sq_pmfVar_of_ae`,
  `Papers.arxiv_2608_17305.pmfVar_comp_le_mul_sq_pmfVar`,
  `Papers.arxiv_2608_17305.pmfVar_comp_bounds_of_ae`,
  `Papers.arxiv_2608_17305.pmfVar_comp_bounds`,
  `Papers.arxiv_2608_17305.pmfVar_le_sq_sub_div_four`.
- `Papers.arxiv_2608_17305.dispLowerConst`, `Papers.arxiv_2608_17305.dispUpperConst`,
  `Papers.arxiv_2608_17305.colPostRelDevVar`,
  `Papers.arxiv_2608_17305.sum_posteriorWeight_mul_colRelDev`,
  `Papers.arxiv_2608_17305.pmfExpect_posteriorPMF_colRelDev`,
  `Papers.arxiv_2608_17305.pmfExpect_posteriorPMF_natInfoDensity`,
  `Papers.arxiv_2608_17305.pmfExpect_channelOutputPMF_colMean`,
  `Papers.arxiv_2608_17305.colPostRelDevVar_div_le_colInfoVar`,
  `Papers.arxiv_2608_17305.colInfoVar_le_colPostRelDevVar_div`,
  `Papers.arxiv_2608_17305.mul_colRelMoment_two_le_colPostRelDevVar`,
  `Papers.arxiv_2608_17305.colPostRelDevVar_le_mul_colRelMoment_two`,
  `Papers.arxiv_2608_17305.dispLowerConst_mul_chiSqMutualInfo_le_withinColDispersion`,
  `Papers.arxiv_2608_17305.withinColDispersion_le_dispUpperConst_mul_chiSqMutualInfo`,
  `Papers.arxiv_2608_17305.colMean_le_sq_of_concParam_le`,
  `Papers.arxiv_2608_17305.betweenColDispersion_le_pow_four_div_four`,
  `Papers.arxiv_2608_17305.dispLowerConst_pos`,
  `Papers.arxiv_2608_17305.dispLowerConst_mul_chiSqMutualInfo_le_channelDispersion`,
  `Papers.arxiv_2608_17305.channelDispersion_le_dispUpperConst_mul_chiSqMutualInfo_add`,
  `Papers.arxiv_2608_17305.channelDispersion_sandwich`,
  `Papers.arxiv_2608_17305.tendsto_dispLowerConst_zero`,
  `Papers.arxiv_2608_17305.tendsto_dispUpperConst_zero`.

## Source correspondence

In `CameraReadyJG.tex`:
- Section IV.A:
  - `\label{thm:dispersion}`, `\label{eq:disp_decomp}`: `withinColDispersion`,
    `withinColDispersion_def`, `withinColDispersion_nonneg`, `betweenColDispersion`,
    `betweenColDispersion_def`, `betweenColDispersion_nonneg`,
    `channelDispersion_eq_withinColDispersion_add_betweenColDispersion`.
- Section III.C:
  - `\label{lem:varcomp}`: `variance_comp_bounds_of_ae`, `pmfVar_eq_secondMoment_sub_sq`,
    `pmfVar_eq_half_sum_sq_sub`, `mul_sq_pmfVar_le_pmfVar_comp_of_ae`,
    `mul_sq_pmfVar_le_pmfVar_comp`, `pmfVar_comp_le_mul_sq_pmfVar_of_ae`,
    `pmfVar_comp_le_mul_sq_pmfVar`, `pmfVar_comp_bounds_of_ae`, `pmfVar_comp_bounds`.
  - `\label{thm:lc}`, `\label{eq:lc_bound}`: `dispLowerConst`, `dispLowerConst_def`,
    `dispUpperConst`, `dispUpperConst_def`, `colPostRelDevVar`, `colPostRelDevVar_def`,
    `colPostRelDevVar_nonneg`, `dispLowerConst_pos`,
    `dispLowerConst_mul_chiSqMutualInfo_le_channelDispersion`,
    `channelDispersion_le_dispUpperConst_mul_chiSqMutualInfo_add`,
    `channelDispersion_sandwich`, `tendsto_dispLowerConst_zero`,
    `tendsto_dispUpperConst_zero`.
  - `\label{eq:step1}`: `colPostRelDevVar_div_le_colInfoVar`,
    `colInfoVar_le_colPostRelDevVar_div`.
  - `\label{eq:varlb}`, `\label{eq:popcalc}`: `sum_posteriorWeight_mul_colRelDev`,
    `pmfExpect_posteriorPMF_colRelDev`, `mul_colRelMoment_two_le_colPostRelDevVar`,
    `colPostRelDevVar_le_mul_colRelMoment_two`.
  - `\label{eq:step3}`: `dispLowerConst_mul_chiSqMutualInfo_le_withinColDispersion`,
    `withinColDispersion_le_dispUpperConst_mul_chiSqMutualInfo`.
  - `\label{eq:between_ub}`: `pmfVar_le_sq_sub_div_four`, `pmfExpect_channelOutputPMF_colMean`,
    `colMean_le_sq_of_concParam_le`, `betweenColDispersion_le_pow_four_div_four`.

## Formalization Notes

- None in the scope of this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2608_17305

/-! ### 1. Law-of-total-variance column-wise dispersion decomposition -/

section DispersionDecomposition

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Within-column dispersion component $\sum_{y \in Y} (p W)(y)\,\sigma_y^2$. -/
def withinColDispersion (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ∑ y : Y, (channelOutputPMF p W y).toReal * colInfoVar p W y

lemma withinColDispersion_def (p : PMF X) (W : DiscreteChannel X Y) :
    withinColDispersion p W =
      ∑ y : Y, (channelOutputPMF p W y).toReal * colInfoVar p W y := rfl

/-- `withinColDispersion p W` is nonnegative. -/
theorem withinColDispersion_nonneg (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ withinColDispersion p W :=
  Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (colInfoVar_nonneg p W y)

/-- Between-column dispersion component $\sum_{y \in Y} (p W)(y)\,(\mu_y - I(X; Y))^2$. -/
def betweenColDispersion (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ∑ y : Y, (channelOutputPMF p W y).toReal * (colMean p W y - natMutualInfo p W) ^ 2

lemma betweenColDispersion_def (p : PMF X) (W : DiscreteChannel X Y) :
    betweenColDispersion p W =
      ∑ y : Y, (channelOutputPMF p W y).toReal * (colMean p W y - natMutualInfo p W) ^ 2 := rfl

/-- `betweenColDispersion p W` is nonnegative. -/
theorem betweenColDispersion_nonneg (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ betweenColDispersion p W :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- **Theorem 3**:
law-of-total-variance decomposition of channel dispersion into within-column and between-column
terms:
$$V(X; Y) = \sum_{y \in Y} (p W)(y)\,\sigma_y^2 + \sum_{y \in Y} (p W)(y)\,(\mu_y - I(X; Y))^2.$$
-/
theorem channelDispersion_eq_withinColDispersion_add_betweenColDispersion
    (p : PMF X) (W : DiscreteChannel X Y) :
    channelDispersion p W = withinColDispersion p W + betweenColDispersion p W := by
  rw [channelDispersion_def, Finset.sum_comm, withinColDispersion_def, betweenColDispersion_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : channelOutputPMF p W y = 0
  · have hsum0 : (∑ x : X, (p x).toReal * (W x y).toReal) = 0 := by
      rw [← toReal_channelOutputPMF_apply, hy, ENNReal.toReal_zero]
    have hterm0 : ∀ x ∈ (Finset.univ : Finset X), (p x).toReal * (W x y).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hsum0
    have hlhs : (∑ x : X,
        (p x).toReal * (W x y).toReal * (natInfoDensity p W x y - natMutualInfo p W) ^ 2) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [hterm0 x hx, zero_mul]
    rw [hlhs, hy, ENNReal.toReal_zero, zero_mul, zero_mul, add_zero]
  · have hs : (channelOutputPMF p W y).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hy, (channelOutputPMF p W).apply_ne_top y⟩
    have hpw : ∀ x : X,
        (p x).toReal * (W x y).toReal =
          (channelOutputPMF p W y).toReal * posteriorWeight p W x y := fun x ↦ by
      rw [posteriorWeight_def, mul_div_cancel₀ _ hs]
    have hcol : (∑ x : X,
        posteriorWeight p W x y * (natInfoDensity p W x y - natMutualInfo p W) ^ 2) =
        colInfoVar p W y + (colMean p W y - natMutualInfo p W) ^ 2 := by
      have hexp : ∀ x : X,
          posteriorWeight p W x y * (natInfoDensity p W x y - natMutualInfo p W) ^ 2 =
            posteriorWeight p W x y * (natInfoDensity p W x y - colMean p W y) ^ 2 +
              2 * (colMean p W y - natMutualInfo p W) *
                (posteriorWeight p W x y * natInfoDensity p W x y) -
              2 * (colMean p W y - natMutualInfo p W) * colMean p W y *
                posteriorWeight p W x y +
              posteriorWeight p W x y * (colMean p W y - natMutualInfo p W) ^ 2 := fun x ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_add_distrib, ← colInfoVar_def, ← Finset.mul_sum, ← colMean_def,
        ← Finset.mul_sum, ← Finset.sum_mul, sum_posteriorWeight_eq_one p W y hy]
      ring
    calc ∑ x : X,
          (p x).toReal * (W x y).toReal * (natInfoDensity p W x y - natMutualInfo p W) ^ 2
        = (channelOutputPMF p W y).toReal *
            ∑ x : X,
              posteriorWeight p W x y * (natInfoDensity p W x y - natMutualInfo p W) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [hpw x, mul_assoc]
      _ = (channelOutputPMF p W y).toReal * colInfoVar p W y +
            (channelOutputPMF p W y).toReal * (colMean p W y - natMutualInfo p W) ^ 2 := by
          rw [hcol, mul_add]

end DispersionDecomposition

/-! ### 2. Variance comparison via derivative bounds and Popoviciu's inequality -/

section VarianceComparison

private lemma mul_sq_sub_le_sq_sub_of_hasDerivAt {g g' : ℝ → ℝ} {η α : ℝ} (hα0 : 0 ≤ α)
    (hd : ∀ u ∈ Set.Icc (-η) η, HasDerivAt g (g' u) u)
    (hα : ∀ u ∈ Set.Icc (-η) η, α ≤ g' u)
    {u v : ℝ} (hu : u ∈ Set.Icc (-η) η) (hv : v ∈ Set.Icc (-η) η) :
    α ^ 2 * (u - v) ^ 2 ≤ (g u - g v) ^ 2 := by
  have hd_sub : ∀ x ∈ Set.Icc (-η) η, HasDerivAt (fun x ↦ g x - α * x) (g' x - α) x :=
    fun x hx ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ α * x) α x := by
        simpa using (hasDerivAt_id x).const_mul α
      exact (hd x hx).sub hlin
  have hmono : MonotoneOn (fun x ↦ g x - α * x) (Set.Icc (-η) η) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-η) η)
      (fun x hx ↦ (hd_sub x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd_sub x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ sub_nonneg.mpr (hα x (interior_subset hx)))
  rcases le_total v u with hvu | huv
  · have h1 := hmono hv hu hvu
    have h2 : 0 ≤ α * (u - v) := mul_nonneg hα0 (sub_nonneg.mpr hvu)
    nlinarith
  · have h1 := hmono hu hv huv
    have h2 : 0 ≤ α * (v - u) := mul_nonneg hα0 (sub_nonneg.mpr huv)
    nlinarith

private lemma sq_sub_le_mul_sq_sub_of_hasDerivAt {g g' : ℝ → ℝ} {η β : ℝ}
    (hd : ∀ u ∈ Set.Icc (-η) η, HasDerivAt g (g' u) u)
    (h0 : ∀ u ∈ Set.Icc (-η) η, 0 ≤ g' u)
    (hβ : ∀ u ∈ Set.Icc (-η) η, g' u ≤ β)
    {u v : ℝ} (hu : u ∈ Set.Icc (-η) η) (hv : v ∈ Set.Icc (-η) η) :
    (g u - g v) ^ 2 ≤ β ^ 2 * (u - v) ^ 2 := by
  have hmono_g : MonotoneOn g (Set.Icc (-η) η) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-η) η)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ h0 x (interior_subset hx))
  have hd_sub : ∀ x ∈ Set.Icc (-η) η, HasDerivAt (fun x ↦ β * x - g x) (β - g' x) x :=
    fun x hx ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ β * x) β x := by
        simpa using (hasDerivAt_id x).const_mul β
      exact hlin.sub (hd x hx)
  have hmono_sub : MonotoneOn (fun x ↦ β * x - g x) (Set.Icc (-η) η) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-η) η)
      (fun x hx ↦ (hd_sub x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd_sub x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ sub_nonneg.mpr (hβ x (interior_subset hx)))
  rcases le_total v u with hvu | huv
  · have h1 := hmono_g hv hu hvu
    have h2 := hmono_sub hv hu hvu
    nlinarith
  · have h1 := hmono_g hu hv huv
    have h2 := hmono_sub hu hv huv
    nlinarith

private lemma integrable_sq_sub_left {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) (ω₁ : Ω) :
    Integrable (fun ω₂ ↦ (Z ω₁ - Z ω₂) ^ 2) μ := by
  have hZ1 : Integrable Z μ := hZ.integrable one_le_two
  have hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) μ := hZ.integrable_sq
  have heq : (fun ω₂ ↦ (Z ω₁ - Z ω₂) ^ 2) =
      fun ω₂ ↦ (Z ω₁) ^ 2 - (2 * Z ω₁) * Z ω₂ + (Z ω₂) ^ 2 := by
    funext ω₂; ring
  rw [heq]
  exact ((integrable_const _).sub (hZ1.const_mul _)).add hZ2

private lemma integral_sq_sub_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) (ω₁ : Ω) :
    ∫ ω₂, (Z ω₁ - Z ω₂) ^ 2 ∂μ =
      (Z ω₁) ^ 2 - 2 * Z ω₁ * (∫ ω₂, Z ω₂ ∂μ) + ∫ ω₂, (Z ω₂) ^ 2 ∂μ := by
  have hZ1 : Integrable Z μ := hZ.integrable one_le_two
  have hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) μ := hZ.integrable_sq
  have hsub : Integrable (fun ω₂ ↦ (Z ω₁) ^ 2 - (2 * Z ω₁) * Z ω₂) μ :=
    (integrable_const _).sub (hZ1.const_mul _)
  have heq : (fun ω₂ ↦ (Z ω₁ - Z ω₂) ^ 2) =
      fun ω₂ ↦ (Z ω₁) ^ 2 - (2 * Z ω₁) * Z ω₂ + (Z ω₂) ^ 2 := by
    funext ω₂; ring
  rw [heq, integral_add hsub hZ2,
    integral_sub (integrable_const _) (hZ1.const_mul _), integral_const, integral_const_mul]
  simp [mul_assoc]

private lemma integrable_integral_sq_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    Integrable (fun ω₁ ↦ ∫ ω₂, (Z ω₁ - Z ω₂) ^ 2 ∂μ) μ := by
  have hZ1 : Integrable Z μ := hZ.integrable one_le_two
  have hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) μ := hZ.integrable_sq
  have heq : (fun ω₁ ↦ ∫ ω₂, (Z ω₁ - Z ω₂) ^ 2 ∂μ) =
      fun ω₁ ↦ (Z ω₁) ^ 2 - (2 * ∫ ω₂, Z ω₂ ∂μ) * Z ω₁ + ∫ ω₂, (Z ω₂) ^ 2 ∂μ := by
    funext ω₁
    rw [integral_sq_sub_eq μ hZ ω₁]
    ring
  rw [heq]
  exact (hZ2.sub (hZ1.const_mul _)).add (integrable_const _)

private lemma variance_eq_half_integral_sq_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) :
    Var[Z; μ] = (1 / 2 : ℝ) * ∫ ω₁, ∫ ω₂, (Z ω₁ - Z ω₂) ^ 2 ∂μ ∂μ := by
  have hZ1 : Integrable Z μ := hZ.integrable one_le_two
  have hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) μ := hZ.integrable_sq
  have hsub : Integrable (fun ω₁ ↦ (Z ω₁) ^ 2 - (2 * ∫ ω₂, Z ω₂ ∂μ) * Z ω₁) μ :=
    hZ2.sub (hZ1.const_mul _)
  have heq : (fun ω₁ ↦ ∫ ω₂, (Z ω₁ - Z ω₂) ^ 2 ∂μ) =
      fun ω₁ ↦ (Z ω₁) ^ 2 - (2 * ∫ ω₂, Z ω₂ ∂μ) * Z ω₁ + ∫ ω₂, (Z ω₂) ^ 2 ∂μ := by
    funext ω₁
    rw [integral_sq_sub_eq μ hZ ω₁]
    ring
  rw [variance_eq_sub hZ, heq,
    integral_add hsub (integrable_const _),
    integral_sub hZ2 (hZ1.const_mul _), integral_const_mul, integral_const]
  simp only [Pi.pow_apply, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **Lemma 2 (`\label{lem:varcomp}`, general measure-theoretic form)**: for any probability measure
$\mu$, if $0 \le \alpha \le g'(u) \le \beta$ on $[-\eta, \eta]$ and $|U| \le \eta$ $\mu$-a.e., then
$\alpha^2\,\mathrm{Var}_\mu(U) \le \mathrm{Var}_\mu(g \circ U) \le \beta^2\,\mathrm{Var}_\mu(U)$. -/
theorem variance_comp_bounds_of_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {U : Ω → ℝ} {g g' : ℝ → ℝ} {η α β : ℝ}
    (hα0 : 0 ≤ α) (hd : ∀ u ∈ Set.Icc (-η) η, HasDerivAt g (g' u) u)
    (hαβ : ∀ u ∈ Set.Icc (-η) η, α ≤ g' u ∧ g' u ≤ β)
    (hU_meas : AEMeasurable U μ) (hU : ∀ᵐ ω ∂μ, |U ω| ≤ η) :
    α ^ 2 * Var[U; μ] ≤ Var[g ∘ U; μ] ∧ Var[g ∘ U; μ] ≤ β ^ 2 * Var[U; μ] := by
  obtain ⟨ω₀, hω₀⟩ := hU.exists
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hω₀
  have hU_icc : ∀ᵐ ω ∂μ, U ω ∈ Set.Icc (-η) η := by
    filter_upwards [hU] with ω hω
    exact abs_le.mp hω
  have hU_lp : MemLp U 2 μ := memLp_of_bounded hU_icc hU_meas.aestronglyMeasurable 2
  have hclamp_cont : Continuous (fun u : ℝ ↦ max (-η) (min η u)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u : ℝ, max (-η) (min η u) ∈ Set.Icc (-η) η := fun u ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg_cont : ContinuousOn g (Set.Icc (-η) η) :=
    fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt
  have hg_ext_cont : Continuous (fun u : ℝ ↦ g (max (-η) (min η u))) :=
    hg_cont.comp_continuous hclamp_cont hclamp_mem
  have hg_ae_eq : (fun ω ↦ g (max (-η) (min η (U ω)))) =ᵐ[μ] g ∘ U := by
    filter_upwards [hU_icc] with ω hω
    have hmin : min η (U ω) = U ω := min_eq_right hω.2
    have hmax : max (-η) (U ω) = U ω := max_eq_right hω.1
    simp [Function.comp_apply, hmin, hmax]
  have hgU_aesm : AEStronglyMeasurable (g ∘ U) μ :=
    (hg_ext_cont.measurable.comp_aemeasurable hU_meas).aestronglyMeasurable.congr hg_ae_eq
  have hmono_g : MonotoneOn g (Set.Icc (-η) η) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-η) η) hg_cont
      (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hα0.trans (hαβ x (interior_subset hx)).1)
  have hgU_icc : ∀ᵐ ω ∂μ, (g ∘ U) ω ∈ Set.Icc (g (-η)) (g η) := by
    filter_upwards [hU_icc] with ω hω
    exact ⟨hmono_g ⟨le_rfl, by linarith⟩ hω hω.1, hmono_g hω ⟨by linarith, le_rfl⟩ hω.2⟩
  have hgU_lp : MemLp (g ∘ U) 2 μ := memLp_of_bounded hgU_icc hgU_aesm 2
  rw [variance_eq_half_integral_sq_sub μ hU_lp, variance_eq_half_integral_sq_sub μ hgU_lp]
  constructor
  · rw [← mul_left_comm (1 / 2 : ℝ) (α ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_const_mul]
    refine integral_mono_ae ((integrable_integral_sq_sub μ hU_lp).const_mul _)
      (integrable_integral_sq_sub μ hgU_lp) ?_
    filter_upwards [hU_icc] with ω₁ hω₁
    rw [← integral_const_mul]
    refine integral_mono_ae ((integrable_sq_sub_left μ hU_lp ω₁).const_mul _)
      (integrable_sq_sub_left μ hgU_lp ω₁) ?_
    filter_upwards [hU_icc] with ω₂ hω₂
    exact mul_sq_sub_le_sq_sub_of_hasDerivAt hα0 hd (fun u hu ↦ (hαβ u hu).1) hω₁ hω₂
  · rw [← mul_left_comm (1 / 2 : ℝ) (β ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_integral_sq_sub μ hgU_lp)
      ((integrable_integral_sq_sub μ hU_lp).const_mul _) ?_
    filter_upwards [hU_icc] with ω₁ hω₁
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_sq_sub_left μ hgU_lp ω₁)
      ((integrable_sq_sub_left μ hU_lp ω₁).const_mul _) ?_
    filter_upwards [hU_icc] with ω₂ hω₂
    exact sq_sub_le_mul_sq_sub_of_hasDerivAt hd (fun u hu ↦ hα0.trans (hαβ u hu).1)
      (fun u hu ↦ (hαβ u hu).2) hω₁ hω₂

section FinitePMF

variable {Ω : Type*} [Fintype Ω]

/-- Second-moment identity $\mathrm{Var}_q(U) = \mathbb{E}_q[U^2] - (\mathbb{E}_q[U])^2$. -/
theorem pmfVar_eq_secondMoment_sub_sq (q : PMF Ω) (U : Ω → ℝ) :
    pmfVar q U = (∑ ω : Ω, (q ω).toReal * (U ω) ^ 2) - (pmfExpect q U) ^ 2 := by
  have hexp : ∀ ω : Ω,
      (q ω).toReal * (U ω - pmfExpect q U) ^ 2 =
        (q ω).toReal * (U ω) ^ 2 - 2 * pmfExpect q U * ((q ω).toReal * U ω) +
          (q ω).toReal * (pmfExpect q U) ^ 2 := fun ω ↦ by ring
  rw [pmfVar_apply]
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← pmfExpect_apply, q.sum_toReal_eq_one]
  ring

/-- Independent-copy representation
$\mathrm{Var}_q(U) = \frac{1}{2} \sum_{\omega, \omega'} q(\omega) q(\omega')
(U(\omega) - U(\omega'))^2$. -/
theorem pmfVar_eq_half_sum_sq_sub (q : PMF Ω) (U : Ω → ℝ) :
    pmfVar q U =
      (1 / 2 : ℝ) * ∑ ω : Ω, ∑ ω' : Ω, (q ω).toReal * (q ω').toReal * (U ω - U ω') ^ 2 := by
  have hinner : ∀ ω : Ω,
      (∑ ω' : Ω, (q ω).toReal * (q ω').toReal * (U ω - U ω') ^ 2) =
        (q ω).toReal * (U ω) ^ 2 - 2 * pmfExpect q U * ((q ω).toReal * U ω) +
          (q ω).toReal * ∑ ω' : Ω, (q ω').toReal * (U ω') ^ 2 := fun ω ↦ by
    have hpt : ∀ ω' : Ω,
        (q ω).toReal * (q ω').toReal * (U ω - U ω') ^ 2 =
          (q ω').toReal * ((q ω).toReal * (U ω) ^ 2) -
            2 * ((q ω).toReal * U ω) * ((q ω').toReal * U ω') +
            (q ω).toReal * ((q ω').toReal * (U ω') ^ 2) := fun ω' ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← pmfExpect_apply, q.sum_toReal_eq_one]
    ring
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← pmfExpect_apply q U, q.sum_toReal_eq_one,
    pmfVar_eq_secondMoment_sub_sq]
  ring

/-- **Lemma 2 (`\label{lem:varcomp}`, lower bound, a.s. form)**: if $0 \le \alpha \le g'(u)$ on
$[-\eta, \eta]$ and $|U(\omega)| \le \eta$ whenever $q(\omega) \ne 0$, then
$\alpha^2\,\mathrm{Var}_q(U) \le \mathrm{Var}_q(g \circ U)$. -/
theorem mul_sq_pmfVar_le_pmfVar_comp_of_ae (q : PMF Ω) (U : Ω → ℝ) {g g' : ℝ → ℝ} {η α : ℝ}
    (hα0 : 0 ≤ α) (hd : ∀ u ∈ Set.Icc (-η) η, HasDerivAt g (g' u) u)
    (hα : ∀ u ∈ Set.Icc (-η) η, α ≤ g' u)
    (hU : ∀ ω : Ω, q ω ≠ 0 → |U ω| ≤ η) :
    α ^ 2 * pmfVar q U ≤ pmfVar q (g ∘ U) := by
  rw [pmfVar_eq_half_sum_sq_sub q U, pmfVar_eq_half_sum_sq_sub q (g ∘ U),
    ← mul_left_comm (1 / 2 : ℝ) (α ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω' _ ↦ ?_
  by_cases hqω : q ω = 0
  · simp [hqω]
  · by_cases hqω' : q ω' = 0
    · simp [hqω']
    · rw [← mul_left_comm ((q ω).toReal * (q ω').toReal) (α ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_sq_sub_le_sq_sub_of_hasDerivAt hα0 hd hα
          (abs_le.mp (hU ω hqω)) (abs_le.mp (hU ω' hqω')))
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- **Lemma 2 (`\label{lem:varcomp}`, lower bound)**: if $0 \le \alpha \le g'(u)$ on
$[-\eta, \eta]$ and $|U(\omega)| \le \eta$ for all $\omega$, then
$\alpha^2\,\mathrm{Var}_q(U) \le \mathrm{Var}_q(g \circ U)$. -/
theorem mul_sq_pmfVar_le_pmfVar_comp (q : PMF Ω) (U : Ω → ℝ) {g g' : ℝ → ℝ} {η α : ℝ}
    (hα0 : 0 ≤ α) (hd : ∀ u ∈ Set.Icc (-η) η, HasDerivAt g (g' u) u)
    (hα : ∀ u ∈ Set.Icc (-η) η, α ≤ g' u)
    (hU : ∀ ω : Ω, |U ω| ≤ η) :
    α ^ 2 * pmfVar q U ≤ pmfVar q (g ∘ U) :=
  mul_sq_pmfVar_le_pmfVar_comp_of_ae q U hα0 hd hα fun ω _ ↦ hU ω

/-- **Lemma 2 (`\label{lem:varcomp}`, upper bound, a.s. form)**: if $0 \le g'(u) \le \beta$ on
$[-\eta, \eta]$ and $|U(\omega)| \le \eta$ whenever $q(\omega) \ne 0$, then
$\mathrm{Var}_q(g \circ U) \le \beta^2\,\mathrm{Var}_q(U)$. -/
theorem pmfVar_comp_le_mul_sq_pmfVar_of_ae (q : PMF Ω) (U : Ω → ℝ) {g g' : ℝ → ℝ} {η β : ℝ}
    (hd : ∀ u ∈ Set.Icc (-η) η, HasDerivAt g (g' u) u)
    (h0 : ∀ u ∈ Set.Icc (-η) η, 0 ≤ g' u)
    (hβ : ∀ u ∈ Set.Icc (-η) η, g' u ≤ β)
    (hU : ∀ ω : Ω, q ω ≠ 0 → |U ω| ≤ η) :
    pmfVar q (g ∘ U) ≤ β ^ 2 * pmfVar q U := by
  rw [pmfVar_eq_half_sum_sq_sub q U, pmfVar_eq_half_sum_sq_sub q (g ∘ U),
    ← mul_left_comm (1 / 2 : ℝ) (β ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω' _ ↦ ?_
  by_cases hqω : q ω = 0
  · simp [hqω]
  · by_cases hqω' : q ω' = 0
    · simp [hqω']
    · rw [← mul_left_comm ((q ω).toReal * (q ω').toReal) (β ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (sq_sub_le_mul_sq_sub_of_hasDerivAt hd h0 hβ
          (abs_le.mp (hU ω hqω)) (abs_le.mp (hU ω' hqω')))
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- **Lemma 2 (`\label{lem:varcomp}`, upper bound)**: if $0 \le g'(u) \le \beta$ on
$[-\eta, \eta]$ and $|U(\omega)| \le \eta$ for all $\omega$, then
$\mathrm{Var}_q(g \circ U) \le \beta^2\,\mathrm{Var}_q(U)$. -/
theorem pmfVar_comp_le_mul_sq_pmfVar (q : PMF Ω) (U : Ω → ℝ) {g g' : ℝ → ℝ} {η β : ℝ}
    (hd : ∀ u ∈ Set.Icc (-η) η, HasDerivAt g (g' u) u)
    (h0 : ∀ u ∈ Set.Icc (-η) η, 0 ≤ g' u)
    (hβ : ∀ u ∈ Set.Icc (-η) η, g' u ≤ β)
    (hU : ∀ ω : Ω, |U ω| ≤ η) :
    pmfVar q (g ∘ U) ≤ β ^ 2 * pmfVar q U :=
  pmfVar_comp_le_mul_sq_pmfVar_of_ae q U hd h0 hβ fun ω _ ↦ hU ω

/-- **Lemma 2 (`\label{lem:varcomp}`, two-sided a.s. form)**: if $0 \le \alpha \le g'(u) \le \beta$
on $[-\eta, \eta]$ and $|U(\omega)| \le \eta$ whenever $q(\omega) \ne 0$, then
$\alpha^2\,\mathrm{Var}_q(U) \le \mathrm{Var}_q(g \circ U) \le \beta^2\,\mathrm{Var}_q(U)$. -/
theorem pmfVar_comp_bounds_of_ae (q : PMF Ω) (U : Ω → ℝ) {g g' : ℝ → ℝ} {η α β : ℝ}
    (hα0 : 0 ≤ α) (hd : ∀ u ∈ Set.Icc (-η) η, HasDerivAt g (g' u) u)
    (hαβ : ∀ u ∈ Set.Icc (-η) η, α ≤ g' u ∧ g' u ≤ β)
    (hU : ∀ ω : Ω, q ω ≠ 0 → |U ω| ≤ η) :
    α ^ 2 * pmfVar q U ≤ pmfVar q (g ∘ U) ∧ pmfVar q (g ∘ U) ≤ β ^ 2 * pmfVar q U :=
  ⟨mul_sq_pmfVar_le_pmfVar_comp_of_ae q U hα0 hd (fun u hu ↦ (hαβ u hu).1) hU,
    pmfVar_comp_le_mul_sq_pmfVar_of_ae q U hd (fun u hu ↦ hα0.trans (hαβ u hu).1)
      (fun u hu ↦ (hαβ u hu).2) hU⟩

/-- **Lemma 2**: if $0 \le \alpha \le g'(u) \le \beta$ on $[-\eta, \eta]$
and $|U(\omega)| \le \eta$ for all $\omega$, then
$\alpha^2\,\mathrm{Var}_q(U) \le \mathrm{Var}_q(g \circ U) \le \beta^2\,\mathrm{Var}_q(U)$. -/
theorem pmfVar_comp_bounds (q : PMF Ω) (U : Ω → ℝ) {g g' : ℝ → ℝ} {η α β : ℝ}
    (hα0 : 0 ≤ α) (hd : ∀ u ∈ Set.Icc (-η) η, HasDerivAt g (g' u) u)
    (hαβ : ∀ u ∈ Set.Icc (-η) η, α ≤ g' u ∧ g' u ≤ β)
    (hU : ∀ ω : Ω, |U ω| ≤ η) :
    α ^ 2 * pmfVar q U ≤ pmfVar q (g ∘ U) ∧ pmfVar q (g ∘ U) ≤ β ^ 2 * pmfVar q U :=
  pmfVar_comp_bounds_of_ae q U hα0 hd hαβ fun ω _ ↦ hU ω

/-- **Popoviciu's inequality on `PMF`**: if $a \le U(\omega) \le b$ for
all $\omega \in \Omega$, then $\mathrm{Var}_q(U) \le (b - a)^2 / 4$. -/
theorem pmfVar_le_sq_sub_div_four (q : PMF Ω) (U : Ω → ℝ) {a b : ℝ}
    (h : ∀ ω : Ω, a ≤ U ω ∧ U ω ≤ b) :
    pmfVar q U ≤ (b - a) ^ 2 / 4 := by
  rw [pmfVar_apply, pmfExpect_apply]
  have hpop := finset_variance_le_sq_of_bounded (s := Finset.univ)
    (p := fun ω ↦ (q ω).toReal) (X := U)
    (fun _ _ ↦ ENNReal.toReal_nonneg) q.sum_toReal_eq_one (fun ω _ ↦ h ω)
  linarith [show ((b - a) / 2) ^ 2 = (b - a) ^ 2 / 4 by ring]

end FinitePMF

end VarianceComparison

/-! ### 3. Two-sided dispersion equivalence -/

section TwoSidedDispersionEquivalence

variable {X Y : Type*}

/-- Lower dispersion equivalence multiplier $c_-(\eta) = (1 - \eta - \eta^2) / (1 + \eta)^2$. -/
def dispLowerConst (η : ℝ) : ℝ :=
  (1 - η - η ^ 2) / (1 + η) ^ 2

lemma dispLowerConst_def (η : ℝ) :
    dispLowerConst η = (1 - η - η ^ 2) / (1 + η) ^ 2 := rfl

/-- Upper dispersion equivalence multiplier $c_+(\eta) = (1 + \eta) / (1 - \eta)^2$. -/
def dispUpperConst (η : ℝ) : ℝ :=
  (1 + η) / (1 - η) ^ 2

lemma dispUpperConst_def (η : ℝ) :
    dispUpperConst η = (1 + η) / (1 - η) ^ 2 := rfl

/-- Posterior variance
$\mathrm{Var}_{r_y}(\Delta_y) = \sum_{x \in X} r_{x,y} (\delta_{x,y} - m_{2,y})^2$
of the relative deviation $\Delta_y$ in column $y$ (`\label{thm:lc}`, Steps 1–2). -/
def colPostRelDevVar [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) : ℝ :=
  ∑ x : X, posteriorWeight p W x y * (colRelDev p W x y - colRelMoment p W 2 y) ^ 2

lemma colPostRelDevVar_def [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    colPostRelDevVar p W y =
      ∑ x : X, posteriorWeight p W x y * (colRelDev p W x y - colRelMoment p W 2 y) ^ 2 := rfl

/-- `colPostRelDevVar p W y` is nonnegative. -/
theorem colPostRelDevVar_nonneg [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    0 ≤ colPostRelDevVar p W y :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (posteriorWeight_nonneg p W x y) (sq_nonneg _)

/-- Posterior mean identity
$\mathbb{E}_{r_y}[\Delta_y] = \sum_{x \in X} r_{x,y} \delta_{x,y} = m_{2,y}$
when `channelOutputPMF p W y ≠ 0` (`\label{thm:lc}`, Step 2). -/
theorem sum_posteriorWeight_mul_colRelDev [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) :
    ∑ x : X, posteriorWeight p W x y * colRelDev p W x y = colRelMoment p W 2 y := by
  have hpt : ∀ x : X,
      posteriorWeight p W x y * colRelDev p W x y =
        (p x).toReal * (colRelDev p W x y) ^ 1 +
          (p x).toReal * (colRelDev p W x y) ^ 2 := fun x ↦ by
    rw [posteriorWeight_eq_mul_one_add_colRelDev p W x y hy]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, ← colRelMoment_def, colRelMoment_one, zero_add]

/-- Posterior expectation of `colRelDev` under `posteriorPMF p W y hy` equals `colRelMoment p W 2 y`
(`\label{thm:lc}`, Step 2). -/
theorem pmfExpect_posteriorPMF_colRelDev [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) :
    pmfExpect (posteriorPMF p W y hy) (fun x ↦ colRelDev p W x y) = colRelMoment p W 2 y := by
  simp_rw [pmfExpect_apply, toReal_posteriorPMF_apply]
  exact sum_posteriorWeight_mul_colRelDev p W y hy

/-- Posterior expectation of `natInfoDensity` under `posteriorPMF p W y hy` equals `colMean p W
y`. -/
theorem pmfExpect_posteriorPMF_natInfoDensity [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) (hy : channelOutputPMF p W y ≠ 0) :
    pmfExpect (posteriorPMF p W y hy) (fun x ↦ natInfoDensity p W x y) = colMean p W y := by
  simp_rw [pmfExpect_apply, toReal_posteriorPMF_apply, colMean_def]

/-- Posterior variance of `colRelDev` under `posteriorPMF p W y hy` equals `colPostRelDevVar p W y`
(`\label{thm:lc}`, Steps 1–2). -/
theorem pmfVar_posteriorPMF_colRelDev [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) :
    pmfVar (posteriorPMF p W y hy) (fun x ↦ colRelDev p W x y) = colPostRelDevVar p W y := by
  simp_rw [pmfVar_apply, toReal_posteriorPMF_apply, pmfExpect_posteriorPMF_colRelDev p W y hy,
    colPostRelDevVar_def]

/-- Posterior variance of `natInfoDensity` under `posteriorPMF p W y hy` equals `colInfoVar p W y`
(`\label{def:density}`, Step 1). -/
theorem pmfVar_posteriorPMF_natInfoDensity [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) (hy : channelOutputPMF p W y ≠ 0) :
    pmfVar (posteriorPMF p W y hy) (fun x ↦ natInfoDensity p W x y) = colInfoVar p W y := by
  simp_rw [pmfVar_apply, toReal_posteriorPMF_apply, pmfExpect_posteriorPMF_natInfoDensity p W y hy,
    colInfoVar_def]

/-- **Theorem 2, Step 1 (`\label{eq:step1}`, lower bound)**: if $|\delta_{x,y}| \le \eta < 1$ for
all $x \in X$, then $\mathrm{Var}_{r_y}(\Delta_y) / (1 + \eta)^2 \le \sigma_y^2$. -/
theorem colPostRelDevVar_div_le_colInfoVar [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) {η : ℝ} (hη : η < 1) (h : ∀ x : X, |colRelDev p W x y| ≤ η) :
    colPostRelDevVar p W y / (1 + η) ^ 2 ≤ colInfoVar p W y := by
  by_cases hy : channelOutputPMF p W y = 0
  · simp [colPostRelDevVar_def, colInfoVar_def, posteriorWeight_def, hy]
  · obtain ⟨x₀⟩ := p.support_nonempty
    have hη0 : 0 ≤ η := (abs_nonneg _).trans (h x₀)
    have hα0 : 0 ≤ 1 / (1 + η) := by positivity
    have hd : ∀ u ∈ Set.Icc (-η) η,
        HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + u)) u := fun u hu ↦ by
      have hpos : 0 < 1 + u := by linarith [hu.1]
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 u := by
        simpa using (hasDerivAt_id u).const_add (1 : ℝ)
      simpa [one_div] using h1.log hpos.ne'
    have hα : ∀ u ∈ Set.Icc (-η) η, 1 / (1 + η) ≤ 1 / (1 + u) := fun u hu ↦
      one_div_le_one_div_of_le (by linarith [hu.1]) (by linarith [hu.2])
    have hcomp : ((fun u : ℝ ↦ Real.log (1 + u)) ∘ fun x : X ↦ colRelDev p W x y) =
        fun x : X ↦ natInfoDensity p W x y :=
      funext fun x ↦ (natInfoDensity_eq_log_one_add_colRelDev p W x y hy).symm
    have hvar := mul_sq_pmfVar_le_pmfVar_comp (posteriorPMF p W y hy)
      (fun x : X ↦ colRelDev p W x y) hα0 hd hα h
    rw [hcomp, pmfVar_posteriorPMF_colRelDev p W y hy,
      pmfVar_posteriorPMF_natInfoDensity p W y hy] at hvar
    have hdiv : (1 / (1 + η)) ^ 2 * colPostRelDevVar p W y =
        colPostRelDevVar p W y / (1 + η) ^ 2 := by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
    linarith

/-- **Theorem 2, Step 1 (`\label{eq:step1}`, upper bound)**: if $|\delta_{x,y}| \le \eta < 1$ for
all $x \in X$, then $\sigma_y^2 \le \mathrm{Var}_{r_y}(\Delta_y) / (1 - \eta)^2$. -/
theorem colInfoVar_le_colPostRelDevVar_div [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) {η : ℝ} (hη : η < 1) (h : ∀ x : X, |colRelDev p W x y| ≤ η) :
    colInfoVar p W y ≤ colPostRelDevVar p W y / (1 - η) ^ 2 := by
  by_cases hy : channelOutputPMF p W y = 0
  · simp [colPostRelDevVar_def, colInfoVar_def, posteriorWeight_def, hy]
  · have hd : ∀ u ∈ Set.Icc (-η) η,
        HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + u)) u := fun u hu ↦ by
      have hpos : 0 < 1 + u := by linarith [hu.1]
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 u := by
        simpa using (hasDerivAt_id u).const_add (1 : ℝ)
      simpa [one_div] using h1.log hpos.ne'
    have h0 : ∀ u ∈ Set.Icc (-η) η, 0 ≤ 1 / (1 + u) := fun u hu ↦
      one_div_nonneg.mpr (by linarith [hu.1])
    have hβ : ∀ u ∈ Set.Icc (-η) η, 1 / (1 + u) ≤ 1 / (1 - η) := fun u hu ↦
      one_div_le_one_div_of_le (by linarith) (by linarith [hu.1])
    have hcomp : ((fun u : ℝ ↦ Real.log (1 + u)) ∘ fun x : X ↦ colRelDev p W x y) =
        fun x : X ↦ natInfoDensity p W x y :=
      funext fun x ↦ (natInfoDensity_eq_log_one_add_colRelDev p W x y hy).symm
    have hvar := pmfVar_comp_le_mul_sq_pmfVar (posteriorPMF p W y hy)
      (fun x : X ↦ colRelDev p W x y) hd h0 hβ h
    rw [hcomp, pmfVar_posteriorPMF_colRelDev p W y hy,
      pmfVar_posteriorPMF_natInfoDensity p W y hy] at hvar
    have hdiv : (1 / (1 - η)) ^ 2 * colPostRelDevVar p W y =
        colPostRelDevVar p W y / (1 - η) ^ 2 := by
      rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
    linarith

/-- **Theorem 2, Step 2 (`\label{eq:varlb}`, lower bound)**: when `channelOutputPMF p W y ≠ 0` and
$|\delta_{x,y}| \le \eta$ for all $x \in X$,
$(1 - \eta - \eta^2)\,m_{2,y} \le \mathrm{Var}_{r_y}(\Delta_y)$. -/
theorem mul_colRelMoment_two_le_colPostRelDevVar [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) (hy : channelOutputPMF p W y ≠ 0) {η : ℝ} (h : ∀ x : X, |colRelDev p W x y| ≤ η) :
    (1 - η - η ^ 2) * colRelMoment p W 2 y ≤ colPostRelDevVar p W y := by
  have hvar : colPostRelDevVar p W y =
      (∑ x : X, posteriorWeight p W x y * (colRelDev p W x y) ^ 2) -
        (colRelMoment p W 2 y) ^ 2 := by
    rw [← pmfVar_posteriorPMF_colRelDev p W y hy, pmfVar_eq_secondMoment_sub_sq,
      pmfExpect_posteriorPMF_colRelDev p W y hy]
    simp_rw [toReal_posteriorPMF_apply]
  have h2nd : (1 - η) * colRelMoment p W 2 y ≤
      ∑ x : X, posteriorWeight p W x y * (colRelDev p W x y) ^ 2 := by
    rw [colRelMoment_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [posteriorWeight_eq_mul_one_add_colRelDev p W x y hy, ← mul_left_comm (p x).toReal (1 - η),
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (h x)).1]) (sq_nonneg _)
  have hm2_sq : (colRelMoment p W 2 y) ^ 2 ≤ η ^ 2 * colRelMoment p W 2 y := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (colRelMoment_two_le_sq_of_abs_colRelDev_le p W y h)
      (colRelMoment_two_nonneg p W y)
  linarith

/-- **Theorem 2, Step 2 (`\label{eq:popcalc}`, upper bound)**: if $|\delta_{x,y}| \le \eta$ for all
$x \in X$, then $\mathrm{Var}_{r_y}(\Delta_y) \le (1 + \eta)\,m_{2,y}$. -/
theorem colPostRelDevVar_le_mul_colRelMoment_two [Fintype X] (p : PMF X) (W : DiscreteChannel X Y)
    (y : Y) {η : ℝ} (h : ∀ x : X, |colRelDev p W x y| ≤ η) :
    colPostRelDevVar p W y ≤ (1 + η) * colRelMoment p W 2 y := by
  by_cases hy : channelOutputPMF p W y = 0
  · simp [colPostRelDevVar_def, posteriorWeight_def, colRelMoment_two, hy]
  · have hvar : colPostRelDevVar p W y =
        (∑ x : X, posteriorWeight p W x y * (colRelDev p W x y) ^ 2) -
          (colRelMoment p W 2 y) ^ 2 := by
      rw [← pmfVar_posteriorPMF_colRelDev p W y hy, pmfVar_eq_secondMoment_sub_sq,
        pmfExpect_posteriorPMF_colRelDev p W y hy]
      simp_rw [toReal_posteriorPMF_apply]
    have h2nd : (∑ x : X, posteriorWeight p W x y * (colRelDev p W x y) ^ 2) ≤
        (1 + η) * colRelMoment p W 2 y := by
      rw [colRelMoment_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [posteriorWeight_eq_mul_one_add_colRelDev p W x y hy,
        ← mul_left_comm (p x).toReal (1 + η), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (h x)).2]) (sq_nonneg _)
    linarith [sq_nonneg (colRelMoment p W 2 y)]

/-- **Theorem 2, Step 3 (`\label{eq:step3}`, lower bound)**: when `concParam p W ≤ η` and `η < 1`,
$$c_-(\eta)\,\chi^2(X; Y) \le \sum_{y \in Y} (p W)(y)\,\sigma_y^2.$$ -/
theorem dispLowerConst_mul_chiSqMutualInfo_le_withinColDispersion [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) {η : ℝ} (hη : concParam p W ≤ η) (hη1 : η < 1) :
    dispLowerConst η * chiSqMutualInfo p W ≤ withinColDispersion p W := by
  have hdev : ∀ x y, |colRelDev p W x y| ≤ η :=
    fun x y ↦ (abs_colRelDev_le_concParam p W x y).trans hη
  rw [chiSqMutualInfo_eq_sum_colRelMoment_two, withinColDispersion_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : channelOutputPMF p W y = 0
  · simp [hy]
  · rw [← mul_left_comm (channelOutputPMF p W y).toReal (dispLowerConst η)]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [dispLowerConst_def, div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right
      (mul_colRelMoment_two_le_colPostRelDevVar p W y hy fun x ↦ hdev x y) (sq_nonneg _)).trans
      (colPostRelDevVar_div_le_colInfoVar p W y hη1 fun x ↦ hdev x y)

/-- **Theorem 2, Step 3 (`\label{eq:step3}`, upper bound)**: when `concParam p W ≤ η` and `η < 1`,
$$\sum_{y \in Y} (p W)(y)\,\sigma_y^2 \le c_+(\eta)\,\chi^2(X; Y).$$ -/
theorem withinColDispersion_le_dispUpperConst_mul_chiSqMutualInfo [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) {η : ℝ} (hη : concParam p W ≤ η) (hη1 : η < 1) :
    withinColDispersion p W ≤ dispUpperConst η * chiSqMutualInfo p W := by
  have hdev : ∀ x y, |colRelDev p W x y| ≤ η :=
    fun x y ↦ (abs_colRelDev_le_concParam p W x y).trans hη
  rw [chiSqMutualInfo_eq_sum_colRelMoment_two, withinColDispersion_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : channelOutputPMF p W y = 0
  · simp [hy]
  · rw [← mul_left_comm (channelOutputPMF p W y).toReal (dispUpperConst η)]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [dispUpperConst_def, div_mul_eq_mul_div]
    exact (colInfoVar_le_colPostRelDevVar_div p W y hη1 fun x ↦ hdev x y).trans
      (div_le_div_of_nonneg_right
        (colPostRelDevVar_le_mul_colRelMoment_two p W y fun x ↦ hdev x y) (sq_nonneg _))

/-- Expectation of `colMean p W` under `channelOutputPMF p W` equals `natMutualInfo p W`. -/
theorem pmfExpect_channelOutputPMF_colMean [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    pmfExpect (channelOutputPMF p W) (colMean p W) = natMutualInfo p W := by
  rw [pmfExpect_apply, natMutualInfo_eq_sum_mul_colMean]

/-- Variance of `colMean p W` under `channelOutputPMF p W` equals `betweenColDispersion p W`. -/
theorem pmfVar_channelOutputPMF_colMean [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    pmfVar (channelOutputPMF p W) (colMean p W) = betweenColDispersion p W := by
  rw [pmfVar_apply, pmfExpect_channelOutputPMF_colMean, betweenColDispersion_def]

/-- **Theorem 2, Step 4 (`\label{eq:between_ub}`, column mean bound)**: when `concParam p W ≤ η`,
$\mu_y \le \eta^2$ for every $y \in Y$. -/
theorem colMean_le_sq_of_concParam_le [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) {η : ℝ} (hη : concParam p W ≤ η) :
    colMean p W y ≤ η ^ 2 :=
  (colMean_le_colRelMoment_two p W y).trans
    (colRelMoment_two_le_sq_of_abs_colRelDev_le p W y
      fun x ↦ (abs_colRelDev_le_concParam p W x y).trans hη)

/-- **Theorem 2, Step 4**: when `concParam p W ≤ η`, Popoviciu's
inequality yields the unconditional between-column bound
$$\sum_{y \in Y} (p W)(y)\,(\mu_y - I(X; Y))^2 \le \frac{\eta^4}{4}.$$ -/
theorem betweenColDispersion_le_pow_four_div_four [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) {η : ℝ} (hη : concParam p W ≤ η) :
    betweenColDispersion p W ≤ η ^ 4 / 4 := by
  rw [← pmfVar_channelOutputPMF_colMean]
  have hpop := pmfVar_le_sq_sub_div_four (channelOutputPMF p W) (colMean p W)
    (a := 0) (b := η ^ 2) fun y ↦ ⟨colMean_nonneg p W y, colMean_le_sq_of_concParam_le p W y hη⟩
  linarith [show (η ^ 2 - 0) ^ 2 / 4 = η ^ 4 / 4 by ring]

/-- For $0 \le \eta < 1 / 2$, `0 < dispLowerConst η`. -/
theorem dispLowerConst_pos {η : ℝ} (hη0 : 0 ≤ η) (hη_half : η < 1 / 2) :
    0 < dispLowerConst η := by
  rw [dispLowerConst_def]
  exact div_pos (by nlinarith) (by positivity)

/-- **Theorem 2 (`\label{thm:lc}`, lower bound)**: when
`concParam p W ≤ η` and `η < 1`,
$$c_-(\eta)\,\chi^2(X; Y) \le V(X; Y).$$ -/
theorem dispLowerConst_mul_chiSqMutualInfo_le_channelDispersion [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) {η : ℝ} (hη : concParam p W ≤ η) (hη1 : η < 1) :
    dispLowerConst η * chiSqMutualInfo p W ≤ channelDispersion p W := by
  rw [channelDispersion_eq_withinColDispersion_add_betweenColDispersion]
  linarith [dispLowerConst_mul_chiSqMutualInfo_le_withinColDispersion p W hη hη1,
    betweenColDispersion_nonneg p W]

/-- **Theorem 2 (`\label{thm:lc}`, upper bound)**: when
`concParam p W ≤ η` and `η < 1`,
$$V(X; Y) \le c_+(\eta)\,\chi^2(X; Y) + \frac{\eta^4}{4}.$$ -/
theorem channelDispersion_le_dispUpperConst_mul_chiSqMutualInfo_add [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) {η : ℝ} (hη : concParam p W ≤ η) (hη1 : η < 1) :
    channelDispersion p W ≤ dispUpperConst η * chiSqMutualInfo p W + η ^ 4 / 4 := by
  rw [channelDispersion_eq_withinColDispersion_add_betweenColDispersion]
  exact add_le_add (withinColDispersion_le_dispUpperConst_mul_chiSqMutualInfo p W hη hη1)
    (betweenColDispersion_le_pow_four_div_four p W hη)

/-- **Theorem 2 (`\label{thm:lc}`, two-sided dispersion sandwich)**: when
`concParam p W ≤ η` and `η < 1`,
$$c_-(\eta)\,\chi^2(X; Y) \le V(X; Y) \le c_+(\eta)\,\chi^2(X; Y) + \frac{\eta^4}{4}.$$ -/
theorem channelDispersion_sandwich [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) {η : ℝ} (hη : concParam p W ≤ η) (hη1 : η < 1) :
    dispLowerConst η * chiSqMutualInfo p W ≤ channelDispersion p W ∧
      channelDispersion p W ≤ dispUpperConst η * chiSqMutualInfo p W + η ^ 4 / 4 :=
  ⟨dispLowerConst_mul_chiSqMutualInfo_le_channelDispersion p W hη hη1,
    channelDispersion_le_dispUpperConst_mul_chiSqMutualInfo_add p W hη hη1⟩

/-- **Theorem 2**: $c_-(\eta) \to 1$ as $\eta \to 0$. -/
theorem tendsto_dispLowerConst_zero :
    Tendsto dispLowerConst (𝓝 0) (𝓝 1) := by
  have hcont : ContinuousAt dispLowerConst 0 := by
    rw [funext dispLowerConst_def]
    refine ContinuousAt.div ?_ ?_ (by norm_num)
    · exact ((continuous_const.sub continuous_id).sub (continuous_id.pow 2)).continuousAt
    · exact ((continuous_const.add continuous_id).pow 2).continuousAt
  have h0 : dispLowerConst 0 = 1 := by
    rw [dispLowerConst_def]
    norm_num
  rw [← h0]
  exact hcont.tendsto

/-- **Theorem 2**: $c_+(\eta) \to 1$ as $\eta \to 0$. -/
theorem tendsto_dispUpperConst_zero :
    Tendsto dispUpperConst (𝓝 0) (𝓝 1) := by
  have hcont : ContinuousAt dispUpperConst 0 := by
    rw [funext dispUpperConst_def]
    refine ContinuousAt.div ?_ ?_ (by norm_num)
    · exact (continuous_const.add continuous_id).continuousAt
    · exact ((continuous_const.sub continuous_id).pow 2).continuousAt
  have h0 : dispUpperConst 0 = 1 := by
    rw [dispUpperConst_def]
    norm_num
  rw [← h0]
  exact hcont.tendsto

end TwoSidedDispersionEquivalence

end Papers.arxiv_2608_17305

end
