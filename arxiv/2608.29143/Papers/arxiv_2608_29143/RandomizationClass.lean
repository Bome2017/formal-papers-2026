module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Laura Battagliola, Oscar Peralta,
   "Least Variability in a Polynomial-Square Class of Rational Kernels", arXiv:2608.29143,
   https://arxiv.org/abs/2608.29143. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Probability.Density

/-!
# Positive Randomization and the Polynomial-Square Repeated-Pole Class

Formalization under standard Lean axioms of the foundational randomization framework and the
polynomial-square repeated-pole class of rational kernels from Battagliola and Peralta,
*Least Variability in a Polynomial-Square Class of Rational Kernels* (`arXiv:2608.29143`).

## Main declarations

* `Papers.arxiv_2608_29143.randomizationOp`: positive randomization operator
  `∫ u in Set.Ioi 0, h (t * u) * κ u`, together with nonnegativity, range, and monotonicity
  preservation.
* `Papers.arxiv_2608_29143.abs_integral_sub_le_variance`,
  `Papers.arxiv_2608_29143.sSup_abs_integral_sub_eq_variance`,
  `Papers.arxiv_2608_29143.tendsto_integral_exp_neg_mul_sub_div_sq`, and
  `Papers.arxiv_2608_29143.tendsto_abs_integral_exp_neg_mul_sub_div_sq`: exact time-domain
  concentration error bound and transform-domain local variance expansion for mean-one
  nonnegative randomizers.
* `Papers.arxiv_2608_29143.momentFunctional`, `Papers.arxiv_2608_29143.kernel`,
  `Papers.arxiv_2608_29143.kernelMeasure`, `Papers.arxiv_2608_29143.laplaceTransform`, and
  `Papers.arxiv_2608_29143.erlangDensity`: moment functionals `Q_k(a)`, normalized
  polynomial-square densities `κ_{λ,a}`, probability measure structure, rational Laplace transforms,
  and confluent Erlang expansions.
* `Papers.arxiv_2608_29143.centerRate`, `Papers.arxiv_2608_29143.scvObj`,
  `Papers.arxiv_2608_29143.optVar`, and `Papers.arxiv_2608_29143.closedOptVar`: unit-mean
  centering rate, squared coefficient of variation objective, strict Cauchy–Schwarz positivity,
  and exact `m = 0` evaluation.

## Source correspondence

Corresponds to Section 2 (`sec:foundations`) of
`main-square-class_CME.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial
open scoped Nat Topology Interval

namespace Papers.arxiv_2608_29143

/-! ### Positive randomization operator -/

/-- Positive randomization operator associated with a density `κ` on `(0, ∞)`, sending a test
function `h : ℝ → ℝ` to `t ↦ ∫ u in Set.Ioi 0, h (t * u) * κ u`. -/
def randomizationOp (κ h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), h (t * u) * κ u

theorem randomizationOp_def (κ h : ℝ → ℝ) (t : ℝ) :
    randomizationOp κ h t = ∫ u in Set.Ioi (0 : ℝ), h (t * u) * κ u :=
  rfl

/-- Positive randomization preserves global nonnegativity whenever `κ` is nonnegative on
`(0, ∞)`. -/
theorem randomizationOp_nonneg {κ h : ℝ → ℝ} (hκ : ∀ u > 0, 0 ≤ κ u) (hh : 0 ≤ h) (t : ℝ) :
    0 ≤ randomizationOp κ h t := by
  rw [randomizationOp_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact mul_nonneg (hh (t * u)) (hκ u hu)

/-- Positive randomization preserves nonnegativity on `[0, ∞)` for `0 ≤ t`. -/
theorem randomizationOp_nonneg_of_nonnegOn {κ h : ℝ → ℝ} (hκ : ∀ u > 0, 0 ≤ κ u)
    (hh : ∀ x ≥ 0, 0 ≤ h x) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ randomizationOp κ h t := by
  rw [randomizationOp_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  exact mul_nonneg (hh (t * u) (mul_nonneg ht hu.le)) (hκ u hu)

/-- Pointwise lower bound preservation for the randomization operator under an integrable
kernel of unit mass on `(0, ∞)`. -/
theorem const_le_randomizationOp {κ h : ℝ → ℝ} (hκ : ∀ u > 0, 0 ≤ κ u)
    (hκ1 : ∫ u in Set.Ioi (0 : ℝ), κ u = 1) {a : ℝ} (ha : ∀ x ≥ 0, a ≤ h x)
    {t : ℝ} (ht : 0 ≤ t) (hint : IntegrableOn (fun u ↦ h (t * u) * κ u) (Set.Ioi 0)) :
    a ≤ randomizationOp κ h t := by
  have hκ_int : IntegrableOn κ (Set.Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [hκ1]; exact one_ne_zero)
  rw [randomizationOp_def]
  calc
    a = a * ∫ u in Set.Ioi (0 : ℝ), κ u := by rw [hκ1, mul_one]
    _ = ∫ u in Set.Ioi (0 : ℝ), a * κ u := (integral_const_mul a κ).symm
    _ ≤ ∫ u in Set.Ioi (0 : ℝ), h (t * u) * κ u := by
      refine integral_mono_ae (hκ_int.const_mul a) hint ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_le_mul_of_nonneg_right (ha (t * u) (mul_nonneg ht hu.le)) (hκ u hu)

/-- Pointwise upper bound preservation for the randomization operator under an integrable
kernel of unit mass on `(0, ∞)`. -/
theorem randomizationOp_le_const {κ h : ℝ → ℝ} (hκ : ∀ u > 0, 0 ≤ κ u)
    (hκ1 : ∫ u in Set.Ioi (0 : ℝ), κ u = 1) {b : ℝ} (hb : ∀ x ≥ 0, h x ≤ b)
    {t : ℝ} (ht : 0 ≤ t) (hint : IntegrableOn (fun u ↦ h (t * u) * κ u) (Set.Ioi 0)) :
    randomizationOp κ h t ≤ b := by
  have hκ_int : IntegrableOn κ (Set.Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [hκ1]; exact one_ne_zero)
  rw [randomizationOp_def]
  calc
    ∫ u in Set.Ioi (0 : ℝ), h (t * u) * κ u ≤ ∫ u in Set.Ioi (0 : ℝ), b * κ u := by
      refine integral_mono_ae hint (hκ_int.const_mul b) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_le_mul_of_nonneg_right (hb (t * u) (mul_nonneg ht hu.le)) (hκ u hu)
    _ = b * ∫ u in Set.Ioi (0 : ℝ), κ u := integral_const_mul b κ
    _ = b := by rw [hκ1, mul_one]

/-- Infimum range bound for the randomization operator on `[0, ∞)`. -/
theorem sInf_le_randomizationOp {κ h : ℝ → ℝ} (hκ : ∀ u > 0, 0 ≤ κ u)
    (hκ1 : ∫ u in Set.Ioi (0 : ℝ), κ u = 1) (hbdd : BddBelow (h '' Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (hint : IntegrableOn (fun u ↦ h (t * u) * κ u) (Set.Ioi 0)) :
    sInf (h '' Set.Ici 0) ≤ randomizationOp κ h t :=
  const_le_randomizationOp hκ hκ1
    (fun x hx ↦ csInf_le hbdd ⟨x, hx, rfl⟩) ht hint

/-- Supremum range bound for the randomization operator on `[0, ∞)`. -/
theorem randomizationOp_le_sSup {κ h : ℝ → ℝ} (hκ : ∀ u > 0, 0 ≤ κ u)
    (hκ1 : ∫ u in Set.Ioi (0 : ℝ), κ u = 1) (hbdd : BddAbove (h '' Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) (hint : IntegrableOn (fun u ↦ h (t * u) * κ u) (Set.Ioi 0)) :
    randomizationOp κ h t ≤ sSup (h '' Set.Ici 0) :=
  randomizationOp_le_const hκ hκ1
    (fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩) ht hint

/-- Automatic integrability of `u ↦ h (t * u) * κ u` on `(0, ∞)` when `h` is measurable
and bounded on `[0, ∞)`, and `κ` has unit integral on `(0, ∞)`. -/
theorem integrableOn_comp_mul_of_bdd {κ h : ℝ → ℝ} (hκ1 : ∫ u in Set.Ioi (0 : ℝ), κ u = 1)
    (hm : Measurable h) (hbddL : BddBelow (h '' Set.Ici 0))
    (hbddU : BddAbove (h '' Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u ↦ h (t * u) * κ u) (Set.Ioi 0) := by
  have hκ_int : IntegrableOn κ (Set.Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [hκ1]; exact one_ne_zero)
  let C : ℝ := max |sInf (h '' Set.Ici 0)| |sSup (h '' Set.Ici 0)|
  refine (hκ_int.norm.const_mul C).mono'
    ((hm.comp (measurable_const.mul measurable_id)).aestronglyMeasurable.mul
      hκ_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have htu : t * u ∈ Set.Ici (0 : ℝ) := mul_nonneg ht hu.le
  have hlo : sInf (h '' Set.Ici 0) ≤ h (t * u) := csInf_le hbddL ⟨t * u, htu, rfl⟩
  have hhi : h (t * u) ≤ sSup (h '' Set.Ici 0) := le_csSup hbddU ⟨t * u, htu, rfl⟩
  have hneg : -C ≤ h (t * u) := by
    have h1 := neg_abs_le (sInf (h '' Set.Ici 0))
    have h2 : |sInf (h '' Set.Ici 0)| ≤ C := le_max_left _ _
    linarith
  have hpos : h (t * u) ≤ C := by
    have h1 := le_abs_self (sSup (h '' Set.Ici 0))
    have h2 : |sSup (h '' Set.Ici 0)| ≤ C := le_max_right _ _
    linarith
  have habs : |h (t * u)| ≤ C := abs_le.mpr ⟨hneg, hpos⟩
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right habs (norm_nonneg (κ u))

/-- Range preservation for bounded measurable functions on `[0, ∞)`. -/
theorem randomizationOp_mem_Icc_sInf_sSup {κ h : ℝ → ℝ} (hκ : ∀ u > 0, 0 ≤ κ u)
    (hκ1 : ∫ u in Set.Ioi (0 : ℝ), κ u = 1) (hm : Measurable h)
    (hbddL : BddBelow (h '' Set.Ici 0)) (hbddU : BddAbove (h '' Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    randomizationOp κ h t ∈ Set.Icc (sInf (h '' Set.Ici 0)) (sSup (h '' Set.Ici 0)) := by
  have hint := integrableOn_comp_mul_of_bdd hκ1 hm hbddL hbddU ht
  exact ⟨sInf_le_randomizationOp hκ hκ1 hbddL ht hint,
    randomizationOp_le_sSup hκ hκ1 hbddU ht hint⟩

/-- Monotonicity preservation for increasing functions on `[0, ∞)`. -/
theorem randomizationOp_mono_of_integrable {κ h : ℝ → ℝ} (hκ : ∀ u > 0, 0 ≤ κ u)
    (hh : MonotoneOn h (Set.Ici 0)) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂)
    (hint₁ : IntegrableOn (fun u ↦ h (t₁ * u) * κ u) (Set.Ioi 0))
    (hint₂ : IntegrableOn (fun u ↦ h (t₂ * u) * κ u) (Set.Ioi 0)) :
    randomizationOp κ h t₁ ≤ randomizationOp κ h t₂ := by
  rw [randomizationOp_def, randomizationOp_def]
  refine integral_mono_ae hint₁ hint₂ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have h1 : t₁ * u ∈ Set.Ici (0 : ℝ) := mul_nonneg ht₁ hu.le
  have h2 : t₂ * u ∈ Set.Ici (0 : ℝ) := mul_nonneg (ht₁.trans ht) hu.le
  exact mul_le_mul_of_nonneg_right (hh h1 h2 (mul_le_mul_of_nonneg_right ht hu.le)) (hκ u hu)

/-- Monotonicity preservation for decreasing functions on `[0, ∞)`. -/
theorem randomizationOp_anti_of_integrable {κ h : ℝ → ℝ} (hκ : ∀ u > 0, 0 ≤ κ u)
    (hh : AntitoneOn h (Set.Ici 0)) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂)
    (hint₁ : IntegrableOn (fun u ↦ h (t₁ * u) * κ u) (Set.Ioi 0))
    (hint₂ : IntegrableOn (fun u ↦ h (t₂ * u) * κ u) (Set.Ioi 0)) :
    randomizationOp κ h t₂ ≤ randomizationOp κ h t₁ := by
  rw [randomizationOp_def, randomizationOp_def]
  refine integral_mono_ae hint₂ hint₁ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have h1 : t₁ * u ∈ Set.Ici (0 : ℝ) := mul_nonneg ht₁ hu.le
  have h2 : t₂ * u ∈ Set.Ici (0 : ℝ) := mul_nonneg (ht₁.trans ht) hu.le
  exact mul_le_mul_of_nonneg_right (hh h1 h2 (mul_le_mul_of_nonneg_right ht hu.le)) (hκ u hu)

/-- Monotonicity preservation for bounded increasing functions on `[0, ∞)`. -/
theorem randomizationOp_mono {κ h : ℝ → ℝ} (hκ : ∀ u > 0, 0 ≤ κ u)
    (hκ1 : ∫ u in Set.Ioi (0 : ℝ), κ u = 1) (hh : MonotoneOn h (Set.Ici 0))
    (hbddL : BddBelow (h '' Set.Ici 0)) (hbddU : BddAbove (h '' Set.Ici 0))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    randomizationOp κ h t₁ ≤ randomizationOp κ h t₂ := by
  let h' : ℝ → ℝ := fun x ↦ if 0 ≤ x then h x else h 0
  have hh'_mono : Monotone h' := by
    intro x y hxy
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · simp only [h', ite_eq_left hx, ite_eq_left hy]
      exact hh hx hy hxy
    · exact absurd (hx.trans hxy) hy
    · simp only [h', ite_eq_right hx, ite_eq_left hy]
      exact hh (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
    · simp only [h', ite_eq_right hx, ite_eq_right hy, le_rfl]
  have hh'_eq : ∀ t ≥ 0, (fun u ↦ h (t * u) * κ u) =ᵐ[volume.restrict (Set.Ioi 0)]
      (fun u ↦ h' (t * u) * κ u) := by
    intro t ht0
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    simp [h', mul_nonneg ht0 hu.le]
  have hint : ∀ t ≥ 0, IntegrableOn (fun u ↦ h (t * u) * κ u) (Set.Ioi 0) := by
    intro t ht0
    have hbddL' : BddBelow (h' '' Set.Ici 0) := by
      refine ⟨sInf (h '' Set.Ici 0), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only [h']
      rw [ite_eq_left (Set.mem_Ici.mp hx)]
      exact csInf_le hbddL ⟨x, hx, rfl⟩
    have hbddU' : BddAbove (h' '' Set.Ici 0) := by
      refine ⟨sSup (h '' Set.Ici 0), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only [h']
      rw [ite_eq_left (Set.mem_Ici.mp hx)]
      exact le_csSup hbddU ⟨x, hx, rfl⟩
    exact (integrableOn_comp_mul_of_bdd hκ1 hh'_mono.measurable hbddL' hbddU' ht0).congr
      (hh'_eq t ht0).symm
  exact randomizationOp_mono_of_integrable hκ hh ht₁ ht (hint t₁ ht₁) (hint t₂ (ht₁.trans ht))

/-- Monotonicity preservation for bounded decreasing functions on `[0, ∞)`. -/
theorem randomizationOp_anti {κ h : ℝ → ℝ} (hκ : ∀ u > 0, 0 ≤ κ u)
    (hκ1 : ∫ u in Set.Ioi (0 : ℝ), κ u = 1) (hh : AntitoneOn h (Set.Ici 0))
    (hbddL : BddBelow (h '' Set.Ici 0)) (hbddU : BddAbove (h '' Set.Ici 0))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    randomizationOp κ h t₂ ≤ randomizationOp κ h t₁ := by
  let h' : ℝ → ℝ := fun x ↦ if 0 ≤ x then h x else h 0
  have hh'_anti : Antitone h' := by
    intro x y hxy
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · simp only [h', ite_eq_left hx, ite_eq_left hy]
      exact hh hx hy hxy
    · exact absurd (hx.trans hxy) hy
    · simp only [h', ite_eq_right hx, ite_eq_left hy]
      exact hh (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
    · simp only [h', ite_eq_right hx, ite_eq_right hy, le_rfl]
  have hh'_eq : ∀ t ≥ 0, (fun u ↦ h (t * u) * κ u) =ᵐ[volume.restrict (Set.Ioi 0)]
      (fun u ↦ h' (t * u) * κ u) := by
    intro t ht0
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    simp [h', mul_nonneg ht0 hu.le]
  have hint : ∀ t ≥ 0, IntegrableOn (fun u ↦ h (t * u) * κ u) (Set.Ioi 0) := by
    intro t ht0
    have hbddL' : BddBelow (h' '' Set.Ici 0) := by
      refine ⟨sInf (h '' Set.Ici 0), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only [h']
      rw [ite_eq_left (Set.mem_Ici.mp hx)]
      exact csInf_le hbddL ⟨x, hx, rfl⟩
    have hbddU' : BddAbove (h' '' Set.Ici 0) := by
      refine ⟨sSup (h '' Set.Ici 0), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp only [h']
      rw [ite_eq_left (Set.mem_Ici.mp hx)]
      exact le_csSup hbddU ⟨x, hx, rfl⟩
    exact (integrableOn_comp_mul_of_bdd hκ1 hh'_anti.measurable hbddL' hbddU' ht0).congr
      (hh'_eq t ht0).symm
  exact randomizationOp_anti_of_integrable hκ hh ht₁ ht (hint t₁ ht₁) (hint t₂ (ht₁.trans ht))

/-! ### Exact concentration error bound -/

private lemma abs_sub_taylor_one_le_of_contDiffOn {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ 2 h (Set.Ici 0))
    (hh2 : ∀ x ∈ Set.Ici (0 : ℝ), |iteratedDerivWithin 2 h (Set.Ici 0) x| ≤ 1)
    {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    |h (t * u) - (h t + t * iteratedDerivWithin 1 h (Set.Ici 0) t * (u - 1))| ≤
      (t ^ 2 / 2) * (u - 1) ^ 2 := by
  rcases eq_or_ne u 1 with rfl | hu1
  · simp
  have hne : t ≠ t * u := fun heq ↦ hu1 (mul_left_cancel₀ ht.ne' (by simpa using heq)).symm
  set s := Set.uIcc t (t * u)
  have hs_sub : s ⊆ Set.Ici 0 := by
    intro x hx
    rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact le_trans ht.le h1
    · exact le_trans (mul_nonneg ht.le hu) h1
  have hs_uniq : UniqueDiffOn ℝ s := uniqueDiffOn_uIcc hne
  have hici_uniq : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hderiv_eq : ∀ k ≤ 2, ∀ x ∈ s,
      iteratedDerivWithin k h s x = iteratedDerivWithin k h (Set.Ici 0) x := by
    intro k hk x hx
    simp only [iteratedDerivWithin]
    rw [iteratedFDerivWithin_subset hs_sub hs_uniq hici_uniq (hh.of_le (by exact_mod_cast hk)) hx]
  have htay := taylor_integral_remainder (f := h) (x₀ := t) (x := t * u) (n := 1) (hh.mono hs_sub)
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one] at htay
  have ht_mem : t ∈ s := Set.left_mem_uIcc
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
    iteratedDerivWithin_zero, Nat.factorial_one, pow_one, smul_eq_mul] at htay
  rw [hderiv_eq 1 (by decide) t ht_mem] at htay
  have hlin : h t + (t * u - t) * iteratedDerivWithin 1 h (Set.Ici 0) t =
      h t + t * iteratedDerivWithin 1 h (Set.Ici 0) t * (u - 1) := by ring
  rw [hlin] at htay
  rw [htay]
  rcases le_total t (t * u) with htu | hut
  · have hbound : ∀ x ∈ Set.Ioc t (t * u),
        ‖(t * u - x) / 1 * iteratedDerivWithin (1 + 1) h s x‖ ≤ t * u - x := by
      intro x hx
      have hx_s : x ∈ s := Set.mem_uIcc.mpr (Or.inl ⟨hx.1.le, hx.2⟩)
      have hx_sub : 0 ≤ t * u - x := sub_nonneg.mpr hx.2
      rw [hderiv_eq 2 le_rfl x hx_s]
      simp only [div_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hx_sub]
      exact mul_le_of_le_one_right hx_sub (hh2 x (hs_sub hx_s))
    have hint_g : IntervalIntegrable (fun x ↦ t * u - x) volume t (t * u) :=
      (continuous_const.sub continuous_id).intervalIntegrable t (t * u)
    have hint_eq : ∫ x in t..(t * u), (t * u - x) = (t ^ 2 / 2) * (u - 1) ^ 2 := by
      have hderiv : ∀ x ∈ Set.uIcc t (t * u),
          HasDerivAt (fun y : ℝ ↦ -(t * u - y) ^ 2 / 2) (t * u - x) x := by
        intro x _
        have hd : HasDerivAt (fun y : ℝ ↦ -(t * u - y) ^ 2 / 2)
            (-((2 : ℝ) * (t * u - x) ^ (2 - 1) * -1) / 2) x :=
          (((hasDerivAt_id x).const_sub (t * u)).pow 2).neg.div_const 2
        rwa [show -((2 : ℝ) * (t * u - x) ^ (2 - 1) * -1) / 2 = t * u - x by ring] at hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
      ring
    calc
      |∫ x in t..(t * u), (t * u - x) / 1 * iteratedDerivWithin (1 + 1) h s x|
        = ‖∫ x in t..(t * u), (t * u - x) / 1 * iteratedDerivWithin (1 + 1) h s x‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in t..(t * u), (t * u - x) :=
          intervalIntegral.norm_integral_le_of_norm_le htu
            (Filter.Eventually.of_forall hbound) hint_g
      _ = (t ^ 2 / 2) * (u - 1) ^ 2 := hint_eq
  · have hbound : ∀ x ∈ Set.Ioc (t * u) t,
        ‖(t * u - x) / 1 * iteratedDerivWithin (1 + 1) h s x‖ ≤ x - t * u := by
      intro x hx
      have hx_s : x ∈ s := Set.mem_uIcc.mpr (Or.inr ⟨hx.1.le, hx.2⟩)
      have hx_sub : 0 ≤ x - t * u := sub_nonneg.mpr hx.1.le
      rw [hderiv_eq 2 le_rfl x hx_s]
      simp only [div_one, Real.norm_eq_abs, abs_mul, abs_sub_comm (t * u) x, abs_of_nonneg hx_sub]
      exact mul_le_of_le_one_right hx_sub (hh2 x (hs_sub hx_s))
    have hint_g : IntervalIntegrable (fun x ↦ x - t * u) volume (t * u) t :=
      (continuous_id.sub continuous_const).intervalIntegrable (t * u) t
    have hint_eq : ∫ x in (t * u)..t, (x - t * u) = (t ^ 2 / 2) * (u - 1) ^ 2 := by
      have hderiv : ∀ x ∈ Set.uIcc (t * u) t,
          HasDerivAt (fun y : ℝ ↦ (y - t * u) ^ 2 / 2) (x - t * u) x := by
        intro x _
        have hd : HasDerivAt (fun y : ℝ ↦ (y - t * u) ^ 2 / 2)
            ((2 : ℝ) * (x - t * u) ^ (2 - 1) * 1 / 2) x :=
          (((hasDerivAt_id x).sub_const (t * u)).pow 2).div_const 2
        rwa [show (2 : ℝ) * (x - t * u) ^ (2 - 1) * 1 / 2 = x - t * u by ring] at hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
      ring
    calc
      |∫ x in t..(t * u), (t * u - x) / 1 * iteratedDerivWithin (1 + 1) h s x|
        = ‖∫ x in t..(t * u), (t * u - x) / 1 * iteratedDerivWithin (1 + 1) h s x‖ :=
          (Real.norm_eq_abs _).symm
      _ = ‖∫ x in (t * u)..t, (t * u - x) / 1 * iteratedDerivWithin (1 + 1) h s x‖ := by
          rw [intervalIntegral.integral_symm (t * u) t, norm_neg]
      _ ≤ ∫ x in (t * u)..t, (x - t * u) :=
          intervalIntegral.norm_integral_le_of_norm_le hut
            (Filter.Eventually.of_forall hbound) hint_g
      _ = (t ^ 2 / 2) * (u - 1) ^ 2 := hint_eq

/-- Integrability of `ω ↦ h (t * U ω)` for any `C^2` test function on `[0, ∞)` with bounded
second derivative and any nonnegative random variable `U` with finite second moment. -/
theorem integrable_comp_mul_of_contDiffOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} (hU : AEMeasurable U μ) (hUnn : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hUmean : ∫ ω, U ω ∂μ = 1) (hUsq : Integrable (fun ω ↦ U ω ^ 2) μ)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 2 h (Set.Ici 0))
    (hh2 : ∀ x ∈ Set.Ici (0 : ℝ), |iteratedDerivWithin 2 h (Set.Ici 0) x| ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun ω ↦ h (t * U ω)) μ := by
  have hU_int : Integrable U μ :=
    Integrable.of_integral_ne_zero (by rw [hUmean]; exact one_ne_zero)
  let h' : ℝ → ℝ := fun x ↦ if 0 ≤ x then h x else h 0
  have hh'_cont : Continuous h' :=
    continuous_if_le continuous_const continuous_id
      (fun x hx ↦ hh.continuousOn.continuousWithinAt hx)
      (fun _ _ ↦ continuousWithinAt_const)
      (fun x hx ↦ by rw [hx])
  have hmeas : AEStronglyMeasurable (fun ω ↦ h (t * U ω)) μ := by
    refine (hh'_cont.measurable.comp_aemeasurable
      (hU.const_mul t)).aestronglyMeasurable.congr ?_
    filter_upwards [hUnn] with ω hω
    simp [h', mul_nonneg ht.le hω]
  set c₁ := t * iteratedDerivWithin 1 h (Set.Ici 0) t
  have hdom : Integrable (fun ω ↦ |h t| + |c₁| * |U ω - 1| + (t ^ 2 / 2) * (U ω - 1) ^ 2) μ := by
    have hsub : Integrable (fun ω ↦ U ω - 1) μ := hU_int.sub (integrable_const 1)
    have hsub_sq : Integrable (fun ω ↦ (U ω - 1) ^ 2) μ := by
      have heq : (fun ω ↦ (U ω - 1) ^ 2) = fun ω ↦ U ω ^ 2 - 2 * U ω + 1 := by
        ext ω; ring
      rw [heq]
      exact (hUsq.sub (hU_int.const_mul 2)).add (integrable_const 1)
    exact ((integrable_const |h t|).add (hsub.norm.const_mul |c₁|)).add
      (hsub_sq.const_mul (t ^ 2 / 2))
  refine hdom.mono' hmeas ?_
  filter_upwards [hUnn] with ω hω
  have htay := abs_sub_taylor_one_le_of_contDiffOn hh hh2 ht hω
  change |h (t * U ω) - (h t + c₁ * (U ω - 1))| ≤ (t ^ 2 / 2) * (U ω - 1) ^ 2 at htay
  rw [Real.norm_eq_abs]
  calc
    |h (t * U ω)| = |(h (t * U ω) - (h t + c₁ * (U ω - 1))) + (h t + c₁ * (U ω - 1))| := by
      ring_nf
    _ ≤ |h (t * U ω) - (h t + c₁ * (U ω - 1))| + |h t + c₁ * (U ω - 1)| := abs_add_le _ _
    _ ≤ (t ^ 2 / 2) * (U ω - 1) ^ 2 + (|h t| + |c₁| * |U ω - 1|) := by
      gcongr
      exact (abs_add_le _ _).trans (by rw [abs_mul])
    _ = |h t| + |c₁| * |U ω - 1| + (t ^ 2 / 2) * (U ω - 1) ^ 2 := by ring

/-- Pointwise expectation concentration bound for mean-one nonnegative randomizers:
`|E[h(tU)] - h(t)| ≤ (t^2 / 2) * Var(U)` for every `C^2([0, ∞))` function with `‖h''‖_∞ ≤ 1`. -/
theorem abs_integral_sub_le_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} (hU : AEMeasurable U μ) (hUnn : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hUmean : ∫ ω, U ω ∂μ = 1) (hUsq : Integrable (fun ω ↦ U ω ^ 2) μ)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 2 h (Set.Ici 0))
    (hh2 : ∀ x ∈ Set.Ici (0 : ℝ), |iteratedDerivWithin 2 h (Set.Ici 0) x| ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    |∫ ω, h (t * U ω) ∂μ - h t| ≤ (t ^ 2 / 2) * ProbabilityTheory.variance U μ := by
  have hU_int : Integrable U μ :=
    Integrable.of_integral_ne_zero (by rw [hUmean]; exact one_ne_zero)
  have hhU_int : Integrable (fun ω ↦ h (t * U ω)) μ :=
    integrable_comp_mul_of_contDiffOn hU hUnn hUmean hUsq hh hh2 ht
  set c₁ := t * iteratedDerivWithin 1 h (Set.Ici 0) t
  let R : Ω → ℝ := fun ω ↦ h (t * U ω) - (h t + c₁ * (U ω - 1))
  have hU1_int : Integrable (fun ω ↦ U ω - 1) μ := hU_int.sub (integrable_const 1)
  have hlin_int : Integrable (fun ω ↦ h t + c₁ * (U ω - 1)) μ :=
    (integrable_const (h t)).add (hU1_int.const_mul c₁)
  have hR_int : Integrable R μ := hhU_int.sub hlin_int
  have hU1_zero : ∫ ω, (U ω - 1) ∂μ = 0 := by
    rw [integral_sub hU_int (integrable_const 1), hUmean, integral_const]
    simp [measureReal_def]
  have hlin_eq : ∫ ω, (h t + c₁ * (U ω - 1)) ∂μ = h t := by
    rw [integral_add (integrable_const (h t)) (hU1_int.const_mul c₁), integral_const,
      integral_const_mul, hU1_zero]
    simp [measureReal_def]
  have hR_eq : ∫ ω, R ω ∂μ = ∫ ω, h (t * U ω) ∂μ - h t := by
    change ∫ ω, (h (t * U ω) - (h t + c₁ * (U ω - 1))) ∂μ = _
    rw [integral_sub hhU_int hlin_int, hlin_eq]
  have hsub_sq_int : Integrable (fun ω ↦ (U ω - 1) ^ 2) μ := by
    have heq : (fun ω ↦ (U ω - 1) ^ 2) = fun ω ↦ U ω ^ 2 - 2 * U ω + 1 := by
      ext ω; ring
    rw [heq]
    exact (hUsq.sub (hU_int.const_mul 2)).add (integrable_const 1)
  have hvar : ProbabilityTheory.variance U μ = ∫ ω, (U ω - 1) ^ 2 ∂μ := by
    rw [variance_eq_integral hU, hUmean]
  rw [← hR_eq, hvar, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_ae hR_int.abs (hsub_sq_int.const_mul (t ^ 2 / 2)) ?_
  filter_upwards [hUnn] with ω hω
  exact abs_sub_taylor_one_le_of_contDiffOn hh hh2 ht hω

/-- Regularity of the quadratic extremizer `h₀(x) = x^2 / 2` on `[0, ∞)`. -/
theorem contDiffOn_sq_div_two : ContDiffOn ℝ 2 (fun x : ℝ ↦ x ^ 2 / 2) (Set.Ici 0) :=
  (by fun_prop : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2 / 2)).contDiffOn

/-- Second derivative bound for `h₀(x) = x^2 / 2` on `[0, ∞)`. -/
theorem abs_iteratedDerivWithin_two_sq_div_two :
    ∀ x ∈ Set.Ici (0 : ℝ), |iteratedDerivWithin 2 (fun x : ℝ ↦ x ^ 2 / 2) (Set.Ici 0) x| ≤ 1 := by
  intro x hx
  have heq : (fun x : ℝ ↦ x ^ 2 / 2) = fun x : ℝ ↦ x ^ 2 * (1 / 2) := by
    ext y; ring
  rw [heq, iteratedDerivWithin_mul_const_field, iteratedDerivWithin_pow hx (uniqueDiffOn_Ici 0) 2 2]
  norm_num

/-- Attainment of the concentration error bound by `h₀(x) = x^2 / 2`. -/
theorem abs_integral_sq_div_two_sub_eq_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} (hU : AEMeasurable U μ)
    (hUmean : ∫ ω, U ω ∂μ = 1) (hUsq : Integrable (fun ω ↦ U ω ^ 2) μ) (t : ℝ) :
    |∫ ω, (t * U ω) ^ 2 / 2 ∂μ - t ^ 2 / 2| = (t ^ 2 / 2) * ProbabilityTheory.variance U μ := by
  have hmem : MemLp U 2 μ :=
    (memLp_two_iff_integrable_sq hU.aestronglyMeasurable).mpr hUsq
  have hvar : ProbabilityTheory.variance U μ = (∫ ω, U ω ^ 2 ∂μ) - 1 := by
    rw [variance_eq_sub hmem, hUmean, one_pow]
    rfl
  have hint_eq : ∫ ω, (t * U ω) ^ 2 / 2 ∂μ = (t ^ 2 / 2) * ∫ ω, U ω ^ 2 ∂μ := by
    have heq : (fun ω ↦ (t * U ω) ^ 2 / 2) = fun ω ↦ (t ^ 2 / 2) * U ω ^ 2 := by
      ext ω; ring
    rw [heq, integral_const_mul]
  rw [hint_eq, hvar]
  have hnn : 0 ≤ (t ^ 2 / 2) * ((∫ ω, U ω ^ 2 ∂μ) - 1) := by
    rw [← hvar]
    exact mul_nonneg (by positivity) (variance_nonneg U μ)
  have hsub : (t ^ 2 / 2) * ∫ ω, U ω ^ 2 ∂μ - t ^ 2 / 2 =
      (t ^ 2 / 2) * ((∫ ω, U ω ^ 2 ∂μ) - 1) := by ring
  rw [hsub, abs_of_nonneg hnn]

/-- Exact worst-case concentration error over `C^2([0, ∞))` functions with `‖h''‖_∞ ≤ 1`:
`sup_h |E[h(tU)] - h(t)| = (t^2 / 2) * Var(U)`. -/
theorem sSup_abs_integral_sub_eq_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} (hU : AEMeasurable U μ) (hUnn : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hUmean : ∫ ω, U ω ∂μ = 1) (hUsq : Integrable (fun ω ↦ U ω ^ 2) μ)
    {t : ℝ} (ht : 0 < t) :
    sSup { v : ℝ | ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Set.Ici 0) ∧
      (∀ x ∈ Set.Ici (0 : ℝ), |iteratedDerivWithin 2 h (Set.Ici 0) x| ≤ 1) ∧
      v = |∫ ω, h (t * U ω) ∂μ - h t| } = (t ^ 2 / 2) * ProbabilityTheory.variance U μ := by
  set S : Set ℝ := { v : ℝ | ∃ h : ℝ → ℝ, ContDiffOn ℝ 2 h (Set.Ici 0) ∧
    (∀ x ∈ Set.Ici (0 : ℝ), |iteratedDerivWithin 2 h (Set.Ici 0) x| ≤ 1) ∧
    v = |∫ ω, h (t * U ω) ∂μ - h t| }
  have hmem : (t ^ 2 / 2) * ProbabilityTheory.variance U μ ∈ S :=
    ⟨fun x : ℝ ↦ x ^ 2 / 2, contDiffOn_sq_div_two, abs_iteratedDerivWithin_two_sq_div_two,
      (abs_integral_sq_div_two_sub_eq_variance hU hUmean hUsq t).symm⟩
  have hle : ∀ v ∈ S, v ≤ (t ^ 2 / 2) * ProbabilityTheory.variance U μ := by
    rintro v ⟨h, hh, hh2, rfl⟩
    exact abs_integral_sub_le_variance hU hUnn hUmean hUsq hh hh2 ht
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup ⟨_, hle⟩ hmem)

private lemma exp_neg_sub_one_add_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - 1 + x ∧
      Real.exp (-x) - 1 + x ≤ x ^ 2 / 2 ∧
      x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) - 1 + x := by
  have h1 : ∀ t : ℝ, 0 ≤ Real.exp (-t) - 1 + t := fun t ↦ by
    linarith [Real.add_one_le_exp (-t)]
  have hderiv1 : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt (fun y : ℝ ↦ Real.exp (-y) - 1 + y) (1 - Real.exp (-t)) t := fun t _ ↦ by
    have hd := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).sub_const 1 |>.add
      (hasDerivAt_id t)
    exact hd.congr_deriv (by ring)
  have h2_of_nonneg : ∀ {y : ℝ}, 0 ≤ y → Real.exp (-y) - 1 + y ≤ y ^ 2 / 2 := by
    intro y hy
    have hd_y : ∀ t ∈ Set.uIcc 0 y,
        HasDerivAt (fun z : ℝ ↦ Real.exp (-z) - 1 + z) (1 - Real.exp (-t)) t := fun t _ ↦ by
      have hd := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).sub_const 1 |>.add
        (hasDerivAt_id t)
      exact hd.congr_deriv (by ring)
    have hd_sq : ∀ t ∈ Set.uIcc 0 y, HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) t t := fun t _ ↦
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ 1 - Real.exp (-t)) volume 0 y :=
      (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 y
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 y :=
      continuous_id.intervalIntegrable 0 y
    have hle := intervalIntegral.integral_mono_on hy hi1 hi2 fun t _ ↦ by linarith [h1 t]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_y hi1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sq hi2] at hle
    simp only [neg_zero, Real.exp_zero, sub_self, add_zero, zero_pow (by decide : 2 ≠ 0),
      zero_div] at hle
    linarith
  have hd_rem : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2 - (Real.exp (-z) - 1 + z))
        (t - 1 + Real.exp (-t)) t := fun t ht ↦
    (((hasDerivAt_pow 2 t).div_const 2).sub (hderiv1 t ht)).congr_deriv (by ring)
  have hd_cub : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun z : ℝ ↦ z ^ 3 / 6) (t ^ 2 / 2) t :=
    fun t _ ↦ ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
  have hi_rem : IntervalIntegrable (fun t : ℝ ↦ t - 1 + Real.exp (-t)) volume 0 x :=
    ((continuous_id.sub continuous_const).add
      (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 x
  have hi_sq : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 / 2) volume 0 x :=
    ((continuous_pow 2).div_const 2).intervalIntegrable 0 x
  have hle3 := intervalIntegral.integral_mono_on hx hi_rem hi_sq fun t ht ↦ by
    linarith [h2_of_nonneg ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_rem hi_rem,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd_cub hi_sq] at hle3
  refine ⟨h1 x, h2_of_nonneg hx, ?_⟩
  simp only [neg_zero, Real.exp_zero, sub_self, add_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_div] at hle3
  linarith

private lemma tendsto_exp_neg_mul_sub_one_add_div_sq {u : ℝ} (hu : 0 ≤ u) :
    Filter.Tendsto (fun s : ℝ ↦ (Real.exp (-s * u) - 1 + s * u) / s ^ 2)
      (𝓝[>] 0) (𝓝 (u ^ 2 / 2)) := by
  have hlow : Filter.Tendsto (fun s : ℝ ↦ u ^ 2 / 2 - s * u ^ 3 / 6)
      (𝓝[>] 0) (𝓝 (u ^ 2 / 2)) := by
    have hcont : Continuous (fun s : ℝ ↦ u ^ 2 / 2 - s * u ^ 3 / 6) := by fun_prop
    have h0 := hcont.tendsto 0
    simp only [zero_mul, zero_div, sub_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hb := (exp_neg_sub_one_add_bounds (mul_nonneg hs.le hu)).2.2
    rw [le_div_iff₀ (sq_pos_of_pos hs), neg_mul]
    linarith [show (u ^ 2 / 2 - s * u ^ 3 / 6) * s ^ 2 = (s * u) ^ 2 / 2 - (s * u) ^ 3 / 6 by ring]
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hb := (exp_neg_sub_one_add_bounds (mul_nonneg hs.le hu)).2.1
    rw [div_le_iff₀ (sq_pos_of_pos hs), neg_mul]
    linarith [show u ^ 2 / 2 * s ^ 2 = (s * u) ^ 2 / 2 by ring]

/-- Local second-order Laplace transform expansion for a mean-one nonnegative randomizer:
as `s ↓ 0`, `(E[e^{-s U}] - e^{-s}) / s^2 → Var(U) / 2`. -/
theorem tendsto_integral_exp_neg_mul_sub_div_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : Ω → ℝ} (hU : AEMeasurable U μ) (hUnn : ∀ᵐ ω ∂μ, 0 ≤ U ω)
    (hUmean : ∫ ω, U ω ∂μ = 1) (hUsq : Integrable (fun ω ↦ U ω ^ 2) μ) :
    Filter.Tendsto (fun s : ℝ ↦ ((∫ ω, Real.exp (-s * U ω) ∂μ) - Real.exp (-s)) / s ^ 2)
      (𝓝[>] 0) (𝓝 (ProbabilityTheory.variance U μ / 2)) := by
  have hU_int : Integrable U μ :=
    Integrable.of_integral_ne_zero (by rw [hUmean]; exact one_ne_zero)
  have hmem : MemLp U 2 μ := (memLp_two_iff_integrable_sq hU.aestronglyMeasurable).mpr hUsq
  let F : ℝ → Ω → ℝ := fun s ω ↦ (Real.exp (-s * U ω) - 1 + s * U ω) / s ^ 2
  have hdom : Filter.Tendsto (fun s : ℝ ↦ ∫ ω, F s ω ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ω, U ω ^ 2 / 2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω ↦ U ω ^ 2 / 2) ?_ ?_
      (hUsq.div_const 2) ?_
    · filter_upwards [self_mem_nhdsWithin] with s _
      refine (((Real.continuous_exp.measurable.comp_aemeasurable
        (hU.const_mul (-s))).sub aemeasurable_const).add
        (hU.const_mul s)).div_const (s ^ 2) |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      filter_upwards [hUnn] with ω hω
      have hb := exp_neg_sub_one_add_bounds (mul_nonneg hs.le hω)
      have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
      have hnn : 0 ≤ F s ω := div_nonneg (by simpa [neg_mul] using hb.1) hs2.le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, div_le_iff₀ hs2, neg_mul]
      have hb2 := hb.2.1
      linarith [show (s * U ω) ^ 2 / 2 = U ω ^ 2 / 2 * s ^ 2 by ring]
    · filter_upwards [hUnn] with ω hω
      exact tendsto_exp_neg_mul_sub_one_add_div_sq hω
  have h1 := hdom.sub (tendsto_exp_neg_mul_sub_one_add_div_sq zero_le_one)
  have hvar : ProbabilityTheory.variance U μ = (∫ ω, U ω ^ 2 ∂μ) - 1 := by
    rw [variance_eq_sub hmem, hUmean, one_pow]
    rfl
  have hlim_eq : (∫ ω, U ω ^ 2 / 2 ∂μ) - 1 ^ 2 / 2 = ProbabilityTheory.variance U μ / 2 := by
    rw [integral_div, hvar]
    ring
  rw [hlim_eq] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hexp_int : Integrable (fun ω ↦ Real.exp (-s * U ω)) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.measurable.comp_aemeasurable (hU.const_mul (-s))).aestronglyMeasurable)
      ?_
    filter_upwards [hUnn] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  have hF_eq : ∫ ω, F s ω ∂μ = ((∫ ω, Real.exp (-s * U ω) ∂μ) - 1 + s) / s ^ 2 := by
    dsimp only [F]
    rw [integral_div,
      integral_add (f := fun ω ↦ Real.exp (-s * U ω) - 1) (g := fun ω ↦ s * U ω)
        (hexp_int.sub (integrable_const 1)) (hU_int.const_mul s),
      integral_sub hexp_int (integrable_const 1), integral_const_mul, hUmean, integral_const]
    simp [measureReal_def]
  rw [hF_eq]
  simp only [neg_mul, mul_one]
  ring

/-- Transform-domain local variance identity for a mean-one nonnegative randomizer:
`|E[e^{-s U}] - e^{-s}| / s^2 → Var(U) / 2` as `s ↓ 0`, i.e.,
`|K(s) - e^{-s}| = (Var(U) / 2) s^2 + o(s^2)`. -/
theorem tendsto_abs_integral_exp_neg_mul_sub_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ} (hU : AEMeasurable U μ)
    (hUnn : ∀ᵐ ω ∂μ, 0 ≤ U ω) (hUmean : ∫ ω, U ω ∂μ = 1)
    (hUsq : Integrable (fun ω ↦ U ω ^ 2) μ) :
    Filter.Tendsto (fun s : ℝ ↦ |(∫ ω, Real.exp (-s * U ω) ∂μ) - Real.exp (-s)| / s ^ 2)
      (𝓝[>] 0) (𝓝 (ProbabilityTheory.variance U μ / 2)) := by
  have h := (tendsto_integral_exp_neg_mul_sub_div_sq hU hUnn hUmean hUsq).abs
  rw [abs_of_nonneg (div_nonneg (variance_nonneg U μ) zero_le_two)] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [abs_div, abs_of_pos (sq_pos_of_pos hs)]

/-! ### Polynomial-square class and moment functionals -/

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-b * x)) (Set.Ioi 0) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := b)
    hn one_pos hb
  refine h.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_one, Real.rpow_natCast]

private lemma integrableOn_pow_mul_exp_neg_Ioi (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-x)) (Set.Ioi 0) := by
  simpa using integrableOn_pow_mul_exp_neg_mul_Ioi n one_pos

private lemma integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-b * x) = (n ! : ℝ) / b ^ (n + 1) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (n : ℝ)) (b := b)
    one_pos hn hb
  have heq : ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-b * x) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (n : ℝ) * Real.exp (-b * x ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [Real.rpow_one, Real.rpow_natCast]
  rw [heq, h]
  have harg1 : (-((n : ℝ) + 1) / 1) = -((n + 1 : ℕ) : ℝ) := by
    push_cast; ring
  have harg2 : (((n : ℝ) + 1) / 1) = ((n : ℝ) + 1) := by ring
  rw [harg1, harg2, Real.Gamma_nat_eq_factorial, Real.rpow_neg hb.le, Real.rpow_natCast]
  ring

private lemma integral_pow_mul_exp_neg_Ioi (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-x) = (n ! : ℝ) := by
  have h := integral_pow_mul_exp_neg_mul_Ioi n one_pos
  simpa using h

/-- Moment functional `Q_k(a) = ∫_0^∞ z^k e^{-z} a(z)^2 dz` for a real polynomial `a`. -/
def momentFunctional (k : ℕ) (a : ℝ[X]) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ), z ^ k * Real.exp (-z) * (a.eval z) ^ 2

theorem momentFunctional_def (k : ℕ) (a : ℝ[X]) :
    momentFunctional k a = ∫ z in Set.Ioi (0 : ℝ), z ^ k * Real.exp (-z) * (a.eval z) ^ 2 :=
  rfl

/-- Integrability of `z ↦ z^k e^{-z} a(z)^2` on `(0, ∞)` for any `k : ℕ` and `a : ℝ[X]`. -/
theorem integrableOn_pow_mul_exp_neg_mul_sq (k : ℕ) (a : ℝ[X]) :
    IntegrableOn (fun z : ℝ ↦ z ^ k * Real.exp (-z) * (a.eval z) ^ 2) (Set.Ioi 0) := by
  have heq : (fun z : ℝ ↦ z ^ k * Real.exp (-z) * (a.eval z) ^ 2) =
      fun z : ℝ ↦ ∑ r ∈ Finset.range ((a ^ 2).natDegree + 1),
        (a ^ 2).coeff r * (z ^ (r + k) * Real.exp (-z)) := by
    ext z
    rw [← Polynomial.eval_pow, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_add]
    ring
  rw [heq]
  exact integrable_finsetSum (Finset.range ((a ^ 2).natDegree + 1)) fun r _ ↦
    (integrableOn_pow_mul_exp_neg_Ioi (r + k)).const_mul ((a ^ 2).coeff r)

/-- Exact finite double-sum formula for `Q_k(a)` in terms of the coefficients of `a`. -/
theorem momentFunctional_eq_sum (k : ℕ) (a : ℝ[X]) :
    momentFunctional k a =
      ∑ i ∈ Finset.range (a.natDegree + 1), ∑ j ∈ Finset.range (a.natDegree + 1),
        ((i + j + k)! : ℝ) * a.coeff i * a.coeff j := by
  rw [momentFunctional_def]
  have heq : (fun z : ℝ ↦ z ^ k * Real.exp (-z) * (a.eval z) ^ 2) =
      fun z : ℝ ↦ ∑ i ∈ Finset.range (a.natDegree + 1),
        ∑ j ∈ Finset.range (a.natDegree + 1),
          (a.coeff i * a.coeff j) * (z ^ (i + j + k) * Real.exp (-z)) := by
    ext z
    rw [Polynomial.eval_eq_sum_range, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_add, pow_add]
    ring
  rw [heq, integral_finsetSum (Finset.range (a.natDegree + 1)) fun i _ ↦
    integrable_finsetSum (Finset.range (a.natDegree + 1)) fun j _ ↦
      (integrableOn_pow_mul_exp_neg_Ioi (i + j + k)).const_mul (a.coeff i * a.coeff j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum (Finset.range (a.natDegree + 1)) fun j _ ↦
    (integrableOn_pow_mul_exp_neg_Ioi (i + j + k)).const_mul (a.coeff i * a.coeff j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_pow_mul_exp_neg_Ioi (i + j + k)]
  ring

/-- Exact single-sum formula for `Q_k(a)` in terms of the coefficients of `a^2`. -/
theorem momentFunctional_eq_sum_sq (k : ℕ) (a : ℝ[X]) :
    momentFunctional k a =
      ∑ r ∈ Finset.range ((a ^ 2).natDegree + 1), ((r + k)! : ℝ) * (a ^ 2).coeff r := by
  rw [momentFunctional_def]
  have heq : (fun z : ℝ ↦ z ^ k * Real.exp (-z) * (a.eval z) ^ 2) =
      fun z : ℝ ↦ ∑ r ∈ Finset.range ((a ^ 2).natDegree + 1),
        (a ^ 2).coeff r * (z ^ (r + k) * Real.exp (-z)) := by
    ext z
    rw [← Polynomial.eval_pow, Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_add]
    ring
  rw [heq, integral_finsetSum (Finset.range ((a ^ 2).natDegree + 1)) fun r _ ↦
    (integrableOn_pow_mul_exp_neg_Ioi (r + k)).const_mul ((a ^ 2).coeff r)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul, integral_pow_mul_exp_neg_Ioi (r + k)]
  ring

/-- Single-sum formula for `Q_k(a)` over `Finset.range (2 * a.natDegree + 1)`. -/
theorem momentFunctional_eq_sum_two_mul (k : ℕ) (a : ℝ[X]) :
    momentFunctional k a =
      ∑ r ∈ Finset.range (2 * a.natDegree + 1), ((r + k)! : ℝ) * (a ^ 2).coeff r := by
  rw [momentFunctional_eq_sum_sq]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ Polynomial.natDegree_pow_le)) ?_
  intro r _ hr
  rw [Finset.mem_range, not_lt] at hr
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr, mul_zero]

/-- Nonnegativity of `Q_k(a)`. -/
theorem momentFunctional_nonneg (k : ℕ) (a : ℝ[X]) : 0 ≤ momentFunctional k a := by
  rw [momentFunctional_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  positivity

/-- Strict positivity of `Q_k(a)` for every nonzero polynomial `a`. -/
theorem momentFunctional_pos {a : ℝ[X]} (ha : a ≠ 0) (k : ℕ) : 0 < momentFunctional k a := by
  refine lt_of_le_of_ne (momentFunctional_nonneg k a) (fun hzero ↦ ?_)
  have hint := integrableOn_pow_mul_exp_neg_mul_sq k a
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun z : ℝ ↦ z ^ k * Real.exp (-z) * (a.eval z) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    positivity
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero.symm
  have hae_roots : ∀ᵐ z ∂(volume.restrict (Set.Ioi (0 : ℝ))), z ∉ (a.roots.toFinset : Set ℝ) := by
    rw [ae_iff]
    simp only [not_not]
    have hle : (volume.restrict (Set.Ioi (0 : ℝ))) (a.roots.toFinset : Set ℝ) ≤
        volume (a.roots.toFinset : Set ℝ) := Measure.restrict_apply_le _ _
    rw [Finset.measure_zero a.roots.toFinset volume, nonpos_iff_eq_zero] at hle
    exact hle
  have hneZero : NeZero (volume.restrict (Set.Ioi (0 : ℝ))) := ⟨by
    intro hbot
    have h1 : (volume.restrict (Set.Ioi (0 : ℝ))) Set.univ = 0 := by rw [hbot]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_Ioi] at h1
    exact ENNReal.top_ne_zero h1⟩
  obtain ⟨z, hz_pos, hz_eq, hz_not_root⟩ :=
    ((ae_restrict_mem measurableSet_Ioi).and (hae_zero.and hae_roots)).exists
  change 0 < z at hz_pos
  have ha_eval : a.eval z = 0 := by
    have hne1 : z ^ k * Real.exp (-z) ≠ 0 := by positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz_eq).resolve_left hne1)
  exact hz_not_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ha).mpr ha_eval))

/-- Quadratic homogeneity `Q_k(c a) = c^2 Q_k(a)` under scalar multiplication. -/
theorem momentFunctional_C_mul (c : ℝ) (k : ℕ) (a : ℝ[X]) :
    momentFunctional k (Polynomial.C c * a) = c ^ 2 * momentFunctional k a := by
  rw [momentFunctional_def, momentFunctional_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- Normalized polynomial-square kernel density `κ_{λ,a}(u) = λ e^{-λu} a(λu)^2 / Q_0(a)`
for `u ≥ 0`, extended by `0` for `u < 0`. -/
def kernel (lam : ℝ) (a : ℝ[X]) (u : ℝ) : ℝ :=
  if 0 ≤ u then lam * Real.exp (-lam * u) * (a.eval (lam * u)) ^ 2 / momentFunctional 0 a else 0

theorem kernel_def (lam : ℝ) (a : ℝ[X]) (u : ℝ) :
    kernel lam a u =
      if 0 ≤ u then lam * Real.exp (-lam * u) * (a.eval (lam * u)) ^ 2 / momentFunctional 0 a
      else 0 :=
  rfl

/-- Nonnegativity of `κ_{λ,a}` for `0 ≤ λ`. -/
theorem kernel_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ[X]) (u : ℝ) : 0 ≤ kernel lam a u := by
  rw [kernel_def]
  split_ifs with hu
  · have hQ : 0 ≤ momentFunctional 0 a := momentFunctional_nonneg 0 a
    positivity
  · exact le_rfl

/-- Projective invariance `κ_{λ, ca} = κ_{λ, a}` for `c ≠ 0`. -/
theorem kernel_C_mul (lam : ℝ) {c : ℝ} (hc : c ≠ 0) (a : ℝ[X]) (u : ℝ) :
    kernel lam (Polynomial.C c * a) u = kernel lam a u := by
  by_cases ha : a = 0
  · subst ha; simp
  rw [kernel_def, kernel_def]
  split_ifs with hu
  · rw [momentFunctional_C_mul c 0 a, Polynomial.eval_mul, Polynomial.eval_C]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have hQ : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
    field_simp
  · rfl

/-- Probability measure on `ℝ` with density `κ_{λ,a}` with respect to Lebesgue measure. -/
def kernelMeasure (lam : ℝ) (a : ℝ[X]) : Measure ℝ :=
  MeasureTheory.volume.withDensity fun u ↦ ENNReal.ofReal (kernel lam a u)

theorem kernelMeasure_def (lam : ℝ) (a : ℝ[X]) :
    kernelMeasure lam a =
      MeasureTheory.volume.withDensity fun u ↦ ENNReal.ofReal (kernel lam a u) :=
  rfl

private lemma measurable_kernel (lam : ℝ) (a : ℝ[X]) : Measurable (kernel lam a) := by
  unfold kernel
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  have ha : Measurable (fun u : ℝ ↦ a.eval (lam * u)) :=
    (a.continuous.comp (continuous_const.mul continuous_id)).measurable
  fun_prop

private lemma integrableOn_pow_mul_kernel (k : ℕ) {lam : ℝ} (hlam : 0 < lam) (a : ℝ[X]) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * kernel lam a u) (Set.Ioi 0) := by
  have hint := integrableOn_pow_mul_exp_neg_mul_sq k a
  have hint' : IntegrableOn (fun u : ℝ ↦ (lam * u) ^ k * Real.exp (-(lam * u)) *
      (a.eval (lam * u)) ^ 2) (Set.Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff
      (fun z : ℝ ↦ z ^ k * Real.exp (-z) * (a.eval z) ^ 2) 0 hlam, mul_zero]
    exact hint
  refine IntegrableOn.congr_fun (hint'.const_mul (lam / (lam ^ k * momentFunctional 0 a)))
    (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  rw [kernel_def, ite_eq_left hu.le, mul_pow, neg_mul]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp

/-- Unit total mass `∫_0^∞ κ_{λ,a}(u) du = 1` for `λ > 0` and `a ≠ 0`. -/
theorem integral_kernel {lam : ℝ} (hlam : 0 < lam) {a : ℝ[X]} (ha : a ≠ 0) :
    ∫ u in Set.Ioi (0 : ℝ), kernel lam a u = 1 := by
  have hQ : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  have h1 : ∫ u in Set.Ioi (0 : ℝ), kernel lam a u =
      (lam / momentFunctional 0 a) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(lam * u)) * (a.eval (lam * u)) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [kernel_def, ite_eq_left hu.le, neg_mul]
    ring
  rw [h1, integral_comp_mul_left_Ioi (fun z : ℝ ↦ Real.exp (-z) * (a.eval z) ^ 2) 0 hlam,
    mul_zero, smul_eq_mul]
  have hQ0 : ∫ z in Set.Ioi (0 : ℝ), Real.exp (-z) * (a.eval z) ^ 2 = momentFunctional 0 a := by
    rw [momentFunctional_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    simp
  rw [hQ0]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp

/-- For `λ > 0` and `a ≠ 0`, `kernelMeasure lam a` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_kernelMeasure {lam : ℝ} (hlam : 0 < lam) {a : ℝ[X]} (ha : a ≠ 0) :
    MeasureTheory.IsProbabilityMeasure (kernelMeasure lam a) := by
  refine ⟨?_⟩
  rw [kernelMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint_Ioi : IntegrableOn (kernel lam a) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_kernel 0 hlam a
  have hint_Ici : IntegrableOn (kernel lam a) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_Ioi
  have hint_univ : Integrable (kernel lam a) volume := by
    rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
    refine ⟨(integrableOn_zero :
      IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iio 0) volume).congr_fun
      (fun u (hu : u < 0) ↦ (ite_eq_right (not_le.mpr hu)).symm) measurableSet_Iio, hint_Ici⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_univ
    (ae_of_all _ (kernel_nonneg hlam.le a))]
  have hint_eq : ∫ u, kernel lam a u = ∫ u in Set.Ioi (0 : ℝ), kernel lam a u := by
    rw [← integral_Ici_eq_integral_Ioi, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro u hu
    rw [Set.mem_Ici, not_le] at hu
    exact ite_eq_right (not_le.mpr hu)
  rw [hint_eq, integral_kernel hlam ha, ENNReal.ofReal_one]

/-- Laplace transform `K_{λ,a}(s) = ∫_0^∞ e^{-su} κ_{λ,a}(u) du`. -/
def laplaceTransform (lam : ℝ) (a : ℝ[X]) (s : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (-s * u) * kernel lam a u

theorem laplaceTransform_def (lam : ℝ) (a : ℝ[X]) (s : ℝ) :
    laplaceTransform lam a s = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-s * u) * kernel lam a u :=
  rfl

/-- Rational Laplace transform formula for `K_{λ,a}(s)` when `λ > 0`, `a ≠ 0`, and `s > -λ`. -/
theorem laplaceTransform_eq_sum {lam : ℝ} (hlam : 0 < lam) {a : ℝ[X]} (ha : a ≠ 0)
    {s : ℝ} (hs : -lam < s) :
    laplaceTransform lam a s =
      (∑ r ∈ Finset.range (2 * a.natDegree + 1),
        (a ^ 2).coeff r * (r ! : ℝ) * (lam / (s + lam)) ^ (r + 1)) / momentFunctional 0 a := by
  have hslam : 0 < 1 + s / lam := by
    have h1 : 0 < s + lam := by linarith
    have h2 : 1 + s / lam = (s + lam) / lam := by
      have hlam_ne : lam ≠ 0 := hlam.ne'
      field_simp
      ring
    rw [h2]
    exact div_pos h1 hlam
  have hQ : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  rw [laplaceTransform_def]
  have hsub : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-s * u) * kernel lam a u =
      (1 / momentFunctional 0 a) *
        ∫ z in Set.Ioi (0 : ℝ), Real.exp (-(1 + s / lam) * z) * (a.eval z) ^ 2 := by
    have h1 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-s * u) * kernel lam a u =
        (lam / momentFunctional 0 a) * ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(1 + s / lam) * (lam * u)) * (a.eval (lam * u)) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [kernel_def, ite_eq_left hu.le]
      have hlam_ne : lam ≠ 0 := hlam.ne'
      have hexp : Real.exp (-s * u) * Real.exp (-lam * u) =
          Real.exp (-(1 + s / lam) * (lam * u)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring
      calc
        Real.exp (-s * u) * (lam * Real.exp (-lam * u) * (a.eval (lam * u)) ^ 2 /
            momentFunctional 0 a)
          = (lam / momentFunctional 0 a) *
              ((Real.exp (-s * u) * Real.exp (-lam * u)) * (a.eval (lam * u)) ^ 2) := by ring
        _ = (lam / momentFunctional 0 a) *
              (Real.exp (-(1 + s / lam) * (lam * u)) * (a.eval (lam * u)) ^ 2) := by rw [hexp]
    rw [h1, integral_comp_mul_left_Ioi
      (fun z : ℝ ↦ Real.exp (-(1 + s / lam) * z) * (a.eval z) ^ 2) 0 hlam, mul_zero, smul_eq_mul]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    field_simp
  rw [hsub]
  have heq : (fun z : ℝ ↦ Real.exp (-(1 + s / lam) * z) * (a.eval z) ^ 2) =
      fun z : ℝ ↦ ∑ r ∈ Finset.range (2 * a.natDegree + 1),
        (a ^ 2).coeff r * (z ^ r * Real.exp (-(1 + s / lam) * z)) := by
    ext z
    rw [← Polynomial.eval_pow,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_pow_le), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [heq, integral_finsetSum (Finset.range (2 * a.natDegree + 1)) fun r _ ↦
    (integrableOn_pow_mul_exp_neg_mul_Ioi r hslam).const_mul _]
  have hsum : ∑ r ∈ Finset.range (2 * a.natDegree + 1),
      ∫ z in Set.Ioi (0 : ℝ), (a ^ 2).coeff r * (z ^ r * Real.exp (-(1 + s / lam) * z)) =
      ∑ r ∈ Finset.range (2 * a.natDegree + 1),
        (a ^ 2).coeff r * (r ! : ℝ) * (lam / (s + lam)) ^ (r + 1) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi r hslam]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hslam_ne : s + lam ≠ 0 := by linarith
    have hinv : (1 + s / lam)⁻¹ = lam / (s + lam) := by
      rw [show 1 + s / lam = (s + lam) / lam by field_simp; ring, inv_div]
    rw [div_eq_mul_inv, ← inv_pow, hinv]
    ring
  rw [hsum]
  ring

/-- Unit normalization of the Laplace transform at `s = 0`: `K_{λ,a}(0) = 1`. -/
theorem laplaceTransform_zero {lam : ℝ} (hlam : 0 < lam) {a : ℝ[X]} (ha : a ≠ 0) :
    laplaceTransform lam a 0 = 1 := by
  rw [laplaceTransform_def]
  have heq : Set.EqOn (fun u : ℝ ↦ Real.exp (-0 * u) * kernel lam a u) (kernel lam a)
      (Set.Ioi 0) := by
    intro u _
    simp
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_kernel hlam ha]

/-- Positivity of the leading pole coefficient `(a^2)_{2m} (2m)! > 0` for `a ≠ 0`. -/
theorem leading_pole_coeff_pos {a : ℝ[X]} (ha : a ≠ 0) :
    0 < (a ^ 2).coeff (2 * a.natDegree) * ((2 * a.natDegree)! : ℝ) := by
  have hdeg : (a ^ 2).natDegree = 2 * a.natDegree := by
    rw [sq, Polynomial.natDegree_mul ha ha, two_mul]
  have hcoeff : (a ^ 2).coeff (2 * a.natDegree) = a.leadingCoeff ^ 2 := by
    rw [← hdeg, Polynomial.coeff_natDegree, sq, Polynomial.leadingCoeff_mul, ← sq]
  rw [hcoeff]
  have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha
  have hfact : (0 : ℝ) < ((2 * a.natDegree)! : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- Erlang probability density function of order `r + 1` and rate `λ > 0`:
`g_{r+1, λ}(u) = λ^{r+1} u^r e^{-λu} / r!` for `u ≥ 0`, and `0` for `u < 0`. -/
def erlangDensity (r : ℕ) (lam u : ℝ) : ℝ :=
  if 0 ≤ u then lam ^ (r + 1) * u ^ r * Real.exp (-lam * u) / (r ! : ℝ) else 0

theorem erlangDensity_def (r : ℕ) (lam u : ℝ) :
    erlangDensity r lam u =
      if 0 ≤ u then lam ^ (r + 1) * u ^ r * Real.exp (-lam * u) / (r ! : ℝ) else 0 :=
  rfl

/-- The signed Erlang mixture weights `w_r = (a^2)_r r! / Q_0(a)` sum to `1` for `a ≠ 0`. -/
theorem sum_erlangWeights_eq_one {a : ℝ[X]} (ha : a ≠ 0) :
    ∑ r ∈ Finset.range (2 * a.natDegree + 1),
      (a ^ 2).coeff r * (r ! : ℝ) / momentFunctional 0 a = 1 := by
  rw [← Finset.sum_div]
  have h0 : ∑ r ∈ Finset.range (2 * a.natDegree + 1), (a ^ 2).coeff r * (r ! : ℝ) =
      momentFunctional 0 a := by
    rw [momentFunctional_eq_sum_two_mul 0 a]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [add_zero, mul_comm]
  rw [h0, div_self (momentFunctional_pos ha 0).ne']

/-- Confluent Erlang mixture expansion of `κ_{λ,a}`: for `a ≠ 0` and `u ≥ 0`,
`κ_{λ,a}(u) = ∑_{r=0}^{2m} w_r g_{r+1, λ}(u)` where `w_r = (a^2)_r r! / Q_0(a)`. -/
theorem kernel_eq_sum_erlangDensity (lam : ℝ) {a : ℝ[X]} (ha : a ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    kernel lam a u = ∑ r ∈ Finset.range (2 * a.natDegree + 1),
      ((a ^ 2).coeff r * (r ! : ℝ) / momentFunctional 0 a) * erlangDensity r lam u := by
  rw [kernel_def, ite_eq_left hu, ← Polynomial.eval_pow,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_pow_le),
    Finset.mul_sum, Finset.sum_div]
  have hQ : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [erlangDensity_def, ite_eq_left hu, mul_pow, pow_succ lam r]
  have hfact : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp

/-! ### Moments, centering rate, objective `V(a)`, and `v_m` -/

/-- General `k`-th moment of `κ_{λ,a}` on `(0, ∞)`:
`∫_0^∞ u^k κ_{λ,a}(u) du = Q_k(a) / (λ^k Q_0(a))`. -/
theorem integral_pow_mul_kernel (k : ℕ) {lam : ℝ} (hlam : 0 < lam) {a : ℝ[X]} (ha : a ≠ 0) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ k * kernel lam a u =
      momentFunctional k a / (lam ^ k * momentFunctional 0 a) := by
  have hQ : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have h1 : ∫ u in Set.Ioi (0 : ℝ), u ^ k * kernel lam a u =
      (1 / (lam ^ k * momentFunctional 0 a)) *
        ∫ u in Set.Ioi (0 : ℝ),
          lam * ((lam * u) ^ k * Real.exp (-(lam * u)) * (a.eval (lam * u)) ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [kernel_def, ite_eq_left hu.le, mul_pow, neg_mul]
    field_simp
  rw [h1, integral_const_mul,
    integral_comp_mul_left_Ioi (fun z : ℝ ↦ z ^ k * Real.exp (-z) * (a.eval z) ^ 2) 0 hlam,
    mul_zero, smul_eq_mul, ← momentFunctional_def]
  field_simp

/-- First moment of `κ_{λ,a}` on `(0, ∞)`: `∫_0^∞ u κ_{λ,a}(u) du = Q_1(a) / (λ Q_0(a))`. -/
theorem integral_mul_kernel {lam : ℝ} (hlam : 0 < lam) {a : ℝ[X]} (ha : a ≠ 0) :
    ∫ u in Set.Ioi (0 : ℝ), u * kernel lam a u =
      momentFunctional 1 a / (lam * momentFunctional 0 a) := by
  simpa using integral_pow_mul_kernel 1 hlam ha

/-- Second moment of `κ_{λ,a}` on `(0, ∞)`:
`∫_0^∞ u^2 κ_{λ,a}(u) du = Q_2(a) / (λ^2 Q_0(a))`. -/
theorem integral_sq_mul_kernel {lam : ℝ} (hlam : 0 < lam) {a : ℝ[X]} (ha : a ≠ 0) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * kernel lam a u =
      momentFunctional 2 a / (lam ^ 2 * momentFunctional 0 a) := by
  simpa using integral_pow_mul_kernel 2 hlam ha

private lemma integrable_kernelMeasure_iff {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ[X])
    (g : ℝ → ℝ) :
    Integrable g (kernelMeasure lam a) ↔
      IntegrableOn (fun u : ℝ ↦ kernel lam a u * g u) (Set.Ioi 0) := by
  rw [kernelMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_kernel lam a).aemeasurable (ae_of_all _ (kernel_nonneg hlam a))]
  simp only [smul_eq_mul]
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  have hzero : IntegrableOn (fun u : ℝ ↦ kernel lam a u * g u) (Set.Iio 0) := by
    refine (integrableOn_zero :
      IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Iio 0) volume).congr_fun ?_ measurableSet_Iio
    intro u (hu : u < 0)
    dsimp only
    rw [kernel_def, ite_eq_right (not_le.mpr hu), zero_mul]
  exact and_iff_right hzero

private lemma integral_kernelMeasure_eq {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ[X]) (g : ℝ → ℝ) :
    ∫ u, g u ∂(kernelMeasure lam a) = ∫ u in Set.Ioi (0 : ℝ), kernel lam a u * g u := by
  rw [kernelMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_kernel lam a).aemeasurable (ae_of_all _ (kernel_nonneg hlam a))]
  simp only [smul_eq_mul]
  rw [← integral_Ici_eq_integral_Ioi, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro u hu
  rw [Set.mem_Ici, not_le] at hu
  rw [kernel_def, ite_eq_right (not_le.mpr hu), zero_mul]

/-- Expectation of `id` under `kernelMeasure lam a`. -/
theorem integral_id_kernelMeasure {lam : ℝ} (hlam : 0 < lam) {a : ℝ[X]} (ha : a ≠ 0) :
    ∫ u, u ∂(kernelMeasure lam a) = momentFunctional 1 a / (lam * momentFunctional 0 a) := by
  change ∫ u, id u ∂(kernelMeasure lam a) = _
  rw [integral_kernelMeasure_eq hlam.le a id]
  simp_rw [id_eq, mul_comm (kernel lam a _) _]
  exact integral_mul_kernel hlam ha

/-- Second moment of `id` under `kernelMeasure lam a`. -/
theorem integral_sq_kernelMeasure {lam : ℝ} (hlam : 0 < lam) {a : ℝ[X]} (ha : a ≠ 0) :
    ∫ u, u ^ 2 ∂(kernelMeasure lam a) =
      momentFunctional 2 a / (lam ^ 2 * momentFunctional 0 a) := by
  rw [integral_kernelMeasure_eq hlam.le a (fun u ↦ u ^ 2)]
  simp_rw [mul_comm (kernel lam a _) _]
  exact integral_sq_mul_kernel hlam ha

/-- Variance of `id` under `kernelMeasure lam a`. -/
theorem variance_kernelMeasure {lam : ℝ} (hlam : 0 < lam) {a : ℝ[X]} (ha : a ≠ 0) :
    ProbabilityTheory.variance id (kernelMeasure lam a) =
      (momentFunctional 0 a * momentFunctional 2 a - (momentFunctional 1 a) ^ 2) /
        (lam ^ 2 * (momentFunctional 0 a) ^ 2) := by
  have hprob : IsProbabilityMeasure (kernelMeasure lam a) :=
    isProbabilityMeasure_kernelMeasure hlam ha
  have hint_sq : Integrable (fun u : ℝ ↦ u ^ 2) (kernelMeasure lam a) := by
    rw [integrable_kernelMeasure_iff hlam.le a]
    simpa [mul_comm] using integrableOn_pow_mul_kernel 2 hlam a
  have hmem : MemLp id 2 (kernelMeasure lam a) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint_sq
  rw [variance_eq_sub hmem]
  have h1 : (kernelMeasure lam a)[id] = momentFunctional 1 a / (lam * momentFunctional 0 a) :=
    integral_id_kernelMeasure hlam ha
  have h2 : (kernelMeasure lam a)[id ^ 2] =
      momentFunctional 2 a / (lam ^ 2 * momentFunctional 0 a) :=
    integral_sq_kernelMeasure hlam ha
  rw [h1, h2]
  have hQ : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp

/-- Unit-mean centering rate `λ(a) = Q_1(a) / Q_0(a)`. -/
def centerRate (a : ℝ[X]) : ℝ :=
  momentFunctional 1 a / momentFunctional 0 a

theorem centerRate_def (a : ℝ[X]) :
    centerRate a = momentFunctional 1 a / momentFunctional 0 a :=
  rfl

/-- Strict positivity of the centering rate `λ(a) > 0` for `a ≠ 0`. -/
theorem centerRate_pos {a : ℝ[X]} (ha : a ≠ 0) : 0 < centerRate a :=
  div_pos (momentFunctional_pos ha 1) (momentFunctional_pos ha 0)

/-- The centered kernel `κ_{λ(a), a}` has unit mean on `(0, ∞)`. -/
theorem integral_mul_kernel_centerRate {a : ℝ[X]} (ha : a ≠ 0) :
    ∫ u in Set.Ioi (0 : ℝ), u * kernel (centerRate a) a u = 1 := by
  rw [integral_mul_kernel (centerRate_pos ha) ha, centerRate_def]
  have h0 : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  have h1 : momentFunctional 1 a ≠ 0 := (momentFunctional_pos ha 1).ne'
  field_simp

/-- Expectation of `id` under the centered measure `kernelMeasure (centerRate a) a` is `1`. -/
theorem integral_id_kernelMeasure_centerRate {a : ℝ[X]} (ha : a ≠ 0) :
    ∫ u, u ∂(kernelMeasure (centerRate a) a) = 1 := by
  rw [integral_id_kernelMeasure (centerRate_pos ha) ha, centerRate_def]
  have h0 : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  have h1 : momentFunctional 1 a ≠ 0 := (momentFunctional_pos ha 1).ne'
  field_simp

/-- Squared coefficient of variation objective `V(a) = Q_0(a) Q_2(a) / Q_1(a)^2 - 1`. -/
def scvObj (a : ℝ[X]) : ℝ :=
  momentFunctional 0 a * momentFunctional 2 a / (momentFunctional 1 a) ^ 2 - 1

theorem scvObj_def (a : ℝ[X]) :
    scvObj a = momentFunctional 0 a * momentFunctional 2 a / (momentFunctional 1 a) ^ 2 - 1 :=
  rfl

/-- Scale invariance `V(ca) = V(a)` for `c ≠ 0`. -/
theorem scvObj_C_mul {c : ℝ} (hc : c ≠ 0) (a : ℝ[X]) :
    scvObj (Polynomial.C c * a) = scvObj a := by
  rw [scvObj_def, scvObj_def, momentFunctional_C_mul c 0 a, momentFunctional_C_mul c 1 a,
    momentFunctional_C_mul c 2 a]
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have hmul : (c ^ 2 * momentFunctional 0 a) * (c ^ 2 * momentFunctional 2 a) =
      c ^ 4 * (momentFunctional 0 a * momentFunctional 2 a) := by ring
  have hden : (c ^ 2 * momentFunctional 1 a) ^ 2 = c ^ 4 * (momentFunctional 1 a) ^ 2 := by ring
  rw [hmul, hden, mul_div_mul_left _ _ hc4]

/-- Strict Cauchy–Schwarz inequality `Q_1(a)^2 < Q_0(a) Q_2(a)` for every nonzero `a : ℝ[X]`. -/
theorem momentFunctional_one_sq_lt {a : ℝ[X]} (ha : a ≠ 0) :
    (momentFunctional 1 a) ^ 2 < momentFunctional 0 a * momentFunctional 2 a := by
  set t := momentFunctional 1 a / momentFunctional 0 a
  set b := (Polynomial.X - Polynomial.C t) * a
  have hb : b ≠ 0 := mul_ne_zero (Polynomial.X_sub_C_ne_zero t) ha
  have hpos : 0 < momentFunctional 0 b := momentFunctional_pos hb 0
  have hint0 := integrableOn_pow_mul_exp_neg_mul_sq 0 a
  have hint1 := integrableOn_pow_mul_exp_neg_mul_sq 1 a
  have hint2 := integrableOn_pow_mul_exp_neg_mul_sq 2 a
  have heq : momentFunctional 0 b =
      momentFunctional 2 a - 2 * t * momentFunctional 1 a + t ^ 2 * momentFunctional 0 a := by
    rw [momentFunctional_def]
    have hfun : (fun z : ℝ ↦ z ^ 0 * Real.exp (-z) * (b.eval z) ^ 2) =
        fun z : ℝ ↦ (z ^ 2 * Real.exp (-z) * (a.eval z) ^ 2 -
          (2 * t) * (z ^ 1 * Real.exp (-z) * (a.eval z) ^ 2)) +
          t ^ 2 * (z ^ 0 * Real.exp (-z) * (a.eval z) ^ 2) := by
      ext z
      simp only [b, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring
    rw [hfun]
    have hsub_int : IntegrableOn (fun z : ℝ ↦ z ^ 2 * Real.exp (-z) * (a.eval z) ^ 2 -
        (2 * t) * (z ^ 1 * Real.exp (-z) * (a.eval z) ^ 2)) (Set.Ioi 0) :=
      hint2.sub (hint1.const_mul (2 * t))
    have h1 := integral_add hsub_int (hint0.const_mul (t ^ 2))
    have h2 := integral_sub hint2 (hint1.const_mul (2 * t))
    change ∫ z in Set.Ioi (0 : ℝ), (z ^ 2 * Real.exp (-z) * (a.eval z) ^ 2 -
      (2 * t) * (z ^ 1 * Real.exp (-z) * (a.eval z) ^ 2)) +
      t ^ 2 * (z ^ 0 * Real.exp (-z) * (a.eval z) ^ 2) = _
    rw [h1, h2, integral_const_mul, integral_const_mul]
    rfl
  rw [heq] at hpos
  have hQ0 : 0 < momentFunctional 0 a := momentFunctional_pos ha 0
  have hQ0_ne : momentFunctional 0 a ≠ 0 := hQ0.ne'
  have hident : momentFunctional 2 a - 2 * t * momentFunctional 1 a + t ^ 2 * momentFunctional 0 a =
      (momentFunctional 0 a * momentFunctional 2 a - (momentFunctional 1 a) ^ 2) /
        momentFunctional 0 a := by
    simp only [t]
    field_simp
    ring
  rw [hident, div_pos_iff_of_pos_right hQ0] at hpos
  linarith

/-- Strict positivity `V(a) > 0` for every nonzero polynomial `a : ℝ[X]`. -/
theorem scvObj_pos {a : ℝ[X]} (ha : a ≠ 0) : 0 < scvObj a := by
  rw [scvObj_def, sub_pos, one_lt_div (sq_pos_of_pos (momentFunctional_pos ha 1))]
  exact momentFunctional_one_sq_lt ha

/-- Variance of the centered measure `kernelMeasure (centerRate a) a` equals `V(a)`. -/
theorem variance_kernelMeasure_centerRate {a : ℝ[X]} (ha : a ≠ 0) :
    ProbabilityTheory.variance id (kernelMeasure (centerRate a) a) = scvObj a := by
  rw [variance_kernelMeasure (centerRate_pos ha) ha, centerRate_def, scvObj_def]
  have h0 : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  have h1 : momentFunctional 1 a ≠ 0 := (momentFunctional_pos ha 1).ne'
  field_simp

/-- Optimal variance `v_m = inf_{deg a = m} V(a)` over real polynomials of exact degree `m`. -/
def optVar (m : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ a : ℝ[X], a ≠ 0 ∧ a.natDegree = m ∧ v = scvObj a }

theorem optVar_def (m : ℕ) :
    optVar m = sInf { v : ℝ | ∃ a : ℝ[X], a ≠ 0 ∧ a.natDegree = m ∧ v = scvObj a } :=
  rfl

/-- Relaxed optimal variance `inf_{0 ≠ a, deg a ≤ m} V(a)` over polynomials of degree
at most `m`. -/
def closedOptVar (m : ℕ) : ℝ :=
  sInf { v : ℝ | ∃ a : ℝ[X], a ≠ 0 ∧ a.natDegree ≤ m ∧ v = scvObj a }

theorem closedOptVar_def (m : ℕ) :
    closedOptVar m = sInf { v : ℝ | ∃ a : ℝ[X], a ≠ 0 ∧ a.natDegree ≤ m ∧ v = scvObj a } :=
  rfl

private lemma momentFunctional_one (k : ℕ) : momentFunctional k (1 : ℝ[X]) = (k ! : ℝ) := by
  rw [momentFunctional_def]
  have heq : (fun z : ℝ ↦ z ^ k * Real.exp (-z) * ((1 : ℝ[X]).eval z) ^ 2) =
      fun z : ℝ ↦ z ^ k * Real.exp (-z) := by
    ext z; simp
  rw [heq, integral_pow_mul_exp_neg_Ioi k]

/-- Squared coefficient of variation `Var(T_a) / E[T_a]^2` of the unit-rate law
`kernelMeasure 1 a` equals `scvObj a`. -/
theorem scv_kernelMeasure_one_eq_scvObj {a : ℝ[X]} (ha : a ≠ 0) :
    ProbabilityTheory.variance id (kernelMeasure 1 a) /
      (∫ u, u ∂(kernelMeasure 1 a)) ^ 2 = scvObj a := by
  rw [variance_kernelMeasure one_pos ha, integral_id_kernelMeasure one_pos ha, scvObj_def]
  have h0 : momentFunctional 0 a ≠ 0 := (momentFunctional_pos ha 0).ne'
  have h1 : momentFunctional 1 a ≠ 0 := (momentFunctional_pos ha 1).ne'
  field_simp

/-- For every nonzero constant polynomial `C c`, the unit-mean centering rate is `1`. -/
theorem centerRate_C_const {c : ℝ} (hc : c ≠ 0) : centerRate (Polynomial.C c) = 1 := by
  have h1 : Polynomial.C c = Polynomial.C c * (1 : ℝ[X]) := (mul_one _).symm
  rw [h1, centerRate_def, momentFunctional_C_mul c 1 1, momentFunctional_C_mul c 0 1,
    momentFunctional_one 1, momentFunctional_one 0]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp
  norm_num

/-- For every nonzero constant polynomial `C c`, `V(C c) = 1` (the unit-rate exponential case). -/
theorem scvObj_C_const {c : ℝ} (hc : c ≠ 0) : scvObj (Polynomial.C c) = 1 := by
  have h1 : Polynomial.C c = Polynomial.C c * (1 : ℝ[X]) := (mul_one _).symm
  rw [h1, scvObj_C_mul hc 1, scvObj_def, momentFunctional_one 0, momentFunctional_one 1,
    momentFunctional_one 2]
  norm_num

/-- Exact evaluation `v_0 = 1` at polynomial degree `m = 0`. -/
theorem optVar_zero : optVar 0 = 1 := by
  rw [optVar_def]
  have hset : { v : ℝ | ∃ a : ℝ[X], a ≠ 0 ∧ a.natDegree = 0 ∧ v = scvObj a } = {1} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, hdeg, rfl⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at ha ⊢
      exact scvObj_C_const (Polynomial.C_ne_zero.mp ha)
    · rintro rfl
      exact ⟨1, one_ne_zero, Polynomial.natDegree_one, (scvObj_C_const one_ne_zero).symm⟩
  rw [hset, csInf_singleton]

/-- Exact evaluation of the relaxed degree-at-most-zero optimum: `closedOptVar 0 = 1`. -/
theorem closedOptVar_zero : closedOptVar 0 = 1 := by
  rw [closedOptVar_def]
  have hset : { v : ℝ | ∃ a : ℝ[X], a ≠ 0 ∧ a.natDegree ≤ 0 ∧ v = scvObj a } =
      { v : ℝ | ∃ a : ℝ[X], a ≠ 0 ∧ a.natDegree = 0 ∧ v = scvObj a } := by
    ext v
    simp only [Set.mem_ofPred_eq, Nat.le_zero]
  rw [hset, ← optVar_def, optVar_zero]

end Papers.arxiv_2608_29143
