module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongseok Namkoong, "Local Sensitivity Under
   Transport Restrictions", arXiv:2606.04276, https://arxiv.org/abs/2606.04276. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04276.CausalBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Level-vs-Slope Separation on $(0, 1)$ and Smooth Causal Witness

This module formalizes the level-vs-slope separation theorems and non-degenerate smooth continuous
witness on the uniform distribution `unifIoo` over $(0, 1)$ under standard Lean axioms:

1. **Regression slope vs. variance**: `exists_same_variance_arbitrary_regression_slope` builds
   smooth regressions with fixed unit variance and arbitrarily large gradient energy.
2. **Propensity slope vs. inverse overlap**: `exists_same_overlap_arbitrary_propensity_slope`
   builds smooth propensities bounded in $[1/4, 3/4]$ with identical inverse-overlap expectation
   equal to $2$ and arbitrarily large propensity-slope energy.
3. **Intended-domain smooth witness**: `exists_hasCausalNuisances_smooth_noisy` constructs a
   non-degenerate noisy continuous-covariate model inhabiting `HasCausalNuisances` and all
   gradient-energy hypotheses.

## Main declarations

- `Papers.arxiv_2606_04276.unifIoo`,
  `Papers.arxiv_2606_04276.exists_same_variance_arbitrary_regression_slope`,
  `Papers.arxiv_2606_04276.exists_same_overlap_arbitrary_propensity_slope`,
  `Papers.arxiv_2606_04276.exists_hasCausalNuisances_smooth_noisy`.

## Source correspondence

Source: `causal.tex`.

- `\label{fig:slope}`: `unifIoo`, `exists_same_variance_arbitrary_regression_slope`,
  `exists_same_overlap_arbitrary_propensity_slope`, `exists_hasCausalNuisances_smooth_noisy`.

## Formalization Notes

None.
-/

open MeasureTheory Filter
open scoped ENNReal Gradient ProbabilityTheory Topology

namespace Papers.arxiv_2606_04276

@[expose] public section

/-! ### 4. Level-vs-Slope Separation on $(0, 1)$ and Intended-Domain Witness -/

section LevelVsSlope

/-- Uniform probability measure on the open unit interval $(0, 1) \subseteq \mathbb{R}$. -/
noncomputable def unifIoo : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Definitional equality for `unifIoo`. -/
theorem unifIoo_def : unifIoo = volume.restrict (Set.Ioo (0 : ℝ) 1) := rfl

/-- `unifIoo` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureUnifIoo : IsProbabilityMeasure unifIoo := by
  refine ⟨?_⟩
  rw [unifIoo_def, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

private theorem integral_unifIoo_eq_intervalIntegral {f : ℝ → ℝ} :
    ∫ x, f x ∂unifIoo = ∫ x in (0 : ℝ)..1, f x := by
  rw [unifIoo_def, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

private theorem integral_unifIoo_sin_two_pi_mul {k : ℕ} (hk : k ≠ 0) :
    ∫ x, Real.sin (2 * Real.pi * (k : ℝ) * x) ∂unifIoo = 0 := by
  set ω : ℝ := 2 * Real.pi * (k : ℝ)
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (Nat.cast_ne_zero.mpr hk)
  have hcont : Continuous (fun x : ℝ ↦ Real.sin (ω * x)) := by fun_prop
  rw [integral_unifIoo_eq_intervalIntegral]
  let F : ℝ → ℝ := fun x ↦ -Real.cos (ω * x) / ω
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (ω * x)) x := fun x _ ↦ by
    have h₁ : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    have h₂ := ((Real.hasDerivAt_cos (ω * x)).comp x h₁).neg.div_const ω
    refine h₂.congr_deriv ?_
    field_simp [hω]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hcos1 : Real.cos (ω * 1) = 1 := by
    have heq : ω * 1 = (k : ℝ) * (2 * Real.pi) := by simp [ω]; ring
    rw [heq, Real.cos_nat_mul_two_pi]
  simp only [F, mul_one] at hcos1 ⊢
  rw [hcos1]
  simp

private theorem integral_unifIoo_cos_sq_two_pi_mul {k : ℕ} (hk : k ≠ 0) :
    ∫ x, Real.cos (2 * Real.pi * (k : ℝ) * x) ^ 2 ∂unifIoo = 1 / 2 := by
  set ω : ℝ := 2 * Real.pi * (k : ℝ)
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    (Nat.cast_ne_zero.mpr hk)
  have hcont : Continuous (fun x : ℝ ↦ Real.cos (ω * x) ^ 2) := by fun_prop
  rw [integral_unifIoo_eq_intervalIntegral]
  let G : ℝ → ℝ := fun x ↦ x / 2 + Real.sin (2 * ω * x) / (4 * ω)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (Real.cos (ω * x) ^ 2) x := fun x _ ↦ by
    have h₁ : HasDerivAt (fun y : ℝ ↦ 2 * ω * y) (2 * ω) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * ω)
    have h₂ := ((Real.hasDerivAt_sin (2 * ω * x)).comp x h₁).div_const (4 * ω)
    have h₃ : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    refine (h₃.add h₂).congr_deriv ?_
    have hcos2 : Real.cos (2 * ω * x) = 2 * Real.cos (ω * x) ^ 2 - 1 := by
      rw [show 2 * ω * x = 2 * (ω * x) by ring, Real.cos_two_mul]
    rw [hcos2]
    field_simp [hω]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hsin1 : Real.sin (2 * ω * 1) = 0 := by
    have heq : 2 * ω * 1 = 0 + ((2 * k : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; simp [ω]; ring
    rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  simp only [G, mul_one] at hsin1 ⊢
  rw [hsin1]
  simp

/-- **Regression level-vs-slope separation**: for every threshold $M \in \mathbb{R}$, there exist
smooth regressions $\mu_{\mathrm{lin}}, \mu_{\mathrm{osc}} : \mathbb{R} \to \mathbb{R}$ on
`unifIoo` having identical unit variance $\mathrm{Var}(\mu) = 1$, baseline gradient energy
$\int \|\nabla \mu_{\mathrm{lin}}\|^2\,\mathrm{d}P_{\mathrm{unif}} = 12$, and arbitrarily large
oscillatory gradient energy
$\int \|\nabla \mu_{\mathrm{osc}}\|^2\,\mathrm{d}P_{\mathrm{unif}} > M$. -/
theorem exists_same_variance_arbitrary_regression_slope (M : ℝ) :
    ∃ μ_lin μ_osc : ℝ → ℝ,
      ContDiff ℝ ⊤ μ_lin ∧ ContDiff ℝ ⊤ μ_osc ∧
      ProbabilityTheory.variance μ_lin unifIoo = 1 ∧
      ProbabilityTheory.variance μ_osc unifIoo = 1 ∧
      (∫ x, ‖∇ μ_lin x‖ ^ 2 ∂unifIoo) = 12 ∧
      M < ∫ x, ‖∇ μ_osc x‖ ^ 2 ∂unifIoo := by
  let k : ℕ := max 1 (Nat.ceil (max 0 M) + 1)
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hk_ne : k ≠ 0 := hk_pos.ne'
  set ω : ℝ := 2 * Real.pi * (k : ℝ)
  let μ_lin : ℝ → ℝ := fun x ↦ Real.sqrt 12 * (x - 1 / 2)
  let μ_osc : ℝ → ℝ := fun x ↦ Real.sqrt 2 * Real.sin (ω * x)
  have hsm_lin : ContDiff ℝ ⊤ μ_lin := by fun_prop
  have hsm_osc : ContDiff ℝ ⊤ μ_osc := by fun_prop
  have hmean_lin : ∫ x, μ_lin x ∂unifIoo = 0 := by
    rw [integral_unifIoo_eq_intervalIntegral]
    let F : ℝ → ℝ := fun x ↦ Real.sqrt 12 * ((x - 1 / 2) ^ 2 / 2)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (μ_lin x) x := fun x _ ↦ by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
      have h₁ := ((hsub.pow 2).div_const 2).const_mul (Real.sqrt 12)
      refine h₁.congr_deriv ?_
      simp only [μ_lin]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hsm_lin.continuous.intervalIntegrable _ _)]
    simp only [F]; ring
  have hvar_lin : ProbabilityTheory.variance μ_lin unifIoo = 1 := by
    rw [ProbabilityTheory.variance_of_integral_eq_zero hsm_lin.continuous.measurable.aemeasurable
      hmean_lin]
    have hcont2 : Continuous (fun x : ℝ ↦ μ_lin x ^ 2) := by fun_prop
    rw [integral_unifIoo_eq_intervalIntegral]
    let F₂ : ℝ → ℝ := fun x ↦ 4 * (x - 1 / 2) ^ 3
    have hderiv2 : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F₂ (μ_lin x ^ 2) x := fun x _ ↦ by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
      have h₁ := (hsub.pow 3).const_mul 4
      refine h₁.congr_deriv ?_
      simp only [μ_lin, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv2 (hcont2.intervalIntegrable _ _)]
    norm_num [F₂]
  have hgrad_lin : (∫ x, ‖∇ μ_lin x‖ ^ 2 ∂unifIoo) = 12 := by
    have hpt : ∀ x : ℝ, ‖∇ μ_lin x‖ ^ 2 = 12 := fun x ↦ by
      have hd : HasDerivAt μ_lin (Real.sqrt 12) x := by
        simpa [μ_lin] using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul (Real.sqrt 12)
      rw [gradient_eq_deriv', hd.deriv, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
    simp_rw [hpt]
    simp
  have hmean_osc : ∫ x, μ_osc x ∂unifIoo = 0 := by
    change ∫ x, Real.sqrt 2 * Real.sin (ω * x) ∂unifIoo = 0
    rw [integral_const_mul, integral_unifIoo_sin_two_pi_mul hk_ne, mul_zero]
  have hvar_osc : ProbabilityTheory.variance μ_osc unifIoo = 1 := by
    rw [ProbabilityTheory.variance_of_integral_eq_zero hsm_osc.continuous.measurable.aemeasurable
      hmean_osc]
    have hrew : (fun x : ℝ ↦ μ_osc x ^ 2) =
        fun x ↦ 2 * (1 - Real.cos (ω * x) ^ 2) := by
      ext x
      simp only [μ_osc, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sin_sq]
    have hcos_int : Integrable (fun x : ℝ ↦ Real.cos (ω * x) ^ 2) unifIoo :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [Real.cos_sq_le_one (ω * x)])
    rw [hrew, integral_const_mul, integral_sub (integrable_const 1) hcos_int,
      integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_unifIoo_cos_sq_two_pi_mul hk_ne]
    norm_num
  have hgrad_osc : (∫ x, ‖∇ μ_osc x‖ ^ 2 ∂unifIoo) = 2 * ω ^ 2 * (1 / 2) := by
    have hpt : (fun x : ℝ ↦ ‖∇ μ_osc x‖ ^ 2) =
        fun x ↦ (2 * ω ^ 2) * Real.cos (ω * x) ^ 2 := by
      ext x
      have h₁ : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by
        simpa using (hasDerivAt_id x).const_mul ω
      have hd : HasDerivAt μ_osc (Real.sqrt 2 * (Real.cos (ω * x) * ω)) x :=
        ((Real.hasDerivAt_sin (ω * x)).comp x h₁).const_mul (Real.sqrt 2)
      rw [gradient_eq_deriv', hd.deriv, Real.norm_eq_abs, sq_abs]
      calc (Real.sqrt 2 * (Real.cos (ω * x) * ω)) ^ 2
          = Real.sqrt 2 ^ 2 * ω ^ 2 * Real.cos (ω * x) ^ 2 := by ring
        _ = (2 * ω ^ 2) * Real.cos (ω * x) ^ 2 := by
              rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hpt, integral_const_mul, integral_unifIoo_cos_sq_two_pi_mul hk_ne]
  refine ⟨μ_lin, μ_osc, hsm_lin, hsm_osc, hvar_lin, hvar_osc, hgrad_lin, ?_⟩
  rw [hgrad_osc]
  have hk_gt : M < (k : ℝ) := by
    have h₁ : M ≤ max 0 M := le_max_right 0 M
    have h₂ : max 0 M ≤ (Nat.ceil (max 0 M) : ℝ) := Nat.le_ceil (max 0 M)
    have h₃ : (Nat.ceil (max 0 M) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (max 0 M) + 1)
    linarith
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left 1 _
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsq : (k : ℝ) ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have heq : 2 * ω ^ 2 * (1 / 2) = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by simp only [ω]; ring
  linarith

/-- **Propensity level-vs-slope separation**: for every threshold $M \in \mathbb{R}$, there exist
smooth propensities $\pi_{\mathrm{flat}}, \pi_{\mathrm{osc}} : \mathbb{R} \to \mathbb{R}$ strictly
bounded in $[1/4, 3/4]$ on $(0, 1)$ having identical inverse-overlap expectation
$\mathbb{E}[1/\pi_0] = 2$, zero propensity-slope energy for $\pi_{\mathrm{flat}}$, and arbitrarily
large propensity-slope energy
$\int (\|\nabla \pi_{\mathrm{osc}}\|^2 / \pi_{\mathrm{osc}}^3)\,\mathrm{d}P_{\mathrm{unif}} > M$. -/
theorem exists_same_overlap_arbitrary_propensity_slope (M : ℝ) :
    ∃ π_flat π_osc : ℝ → ℝ,
      ContDiff ℝ ⊤ π_flat ∧ ContDiff ℝ ⊤ π_osc ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 1 / 4 ≤ π_flat x ∧ π_flat x ≤ 3 / 4) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 1 / 4 ≤ π_osc x ∧ π_osc x ≤ 3 / 4) ∧
      (∫ x, 1 / π_flat x ∂unifIoo) = 2 ∧
      (∫ x, 1 / π_osc x ∂unifIoo) = 2 ∧
      (∫ x, ‖∇ π_flat x‖ ^ 2 / π_flat x ^ 3 ∂unifIoo) = 0 ∧
      M < ∫ x, ‖∇ π_osc x‖ ^ 2 / π_osc x ^ 3 ∂unifIoo := by
  let k : ℕ := max 1 (Nat.ceil (max 0 M) + 1)
  have hk_ne : k ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  set ω : ℝ := 2 * Real.pi * (k : ℝ)
  let g : ℝ → ℝ := fun x ↦ 2 + (1 / 2 : ℝ) * Real.sin (ω * x)
  let π_flat : ℝ → ℝ := fun _ ↦ 1 / 2
  let π_osc : ℝ → ℝ := fun x ↦ (g x)⁻¹
  have hg_lb : ∀ x : ℝ, 3 / 2 ≤ g x := fun x ↦ by
    have hsin := Real.neg_one_le_sin (ω * x); simp only [g]; linarith
  have hg_ub : ∀ x : ℝ, g x ≤ 5 / 2 := fun x ↦ by
    have hsin := Real.sin_le_one (ω * x); simp only [g]; linarith
  have hg_pos : ∀ x : ℝ, 0 < g x := fun x ↦ by linarith [hg_lb x]
  have hg_ne : ∀ x : ℝ, g x ≠ 0 := fun x ↦ (hg_pos x).ne'
  have hsm_flat : ContDiff ℝ ⊤ π_flat := contDiff_const
  have hsm_g : ContDiff ℝ ⊤ g := by fun_prop
  have hsm_osc : ContDiff ℝ ⊤ π_osc := hsm_g.inv hg_ne
  have hbd_flat : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 1 / 4 ≤ π_flat x ∧ π_flat x ≤ 3 / 4 :=
    fun _ _ ↦ by simp only [π_flat]; constructor <;> norm_num
  have hbd_osc : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 1 / 4 ≤ π_osc x ∧ π_osc x ≤ 3 / 4 := fun x _ ↦ by
    have h₁ : (2 / 5 : ℝ) ≤ (g x)⁻¹ := by
      have hinv := inv_anti₀ (hg_pos x) (hg_ub x)
      linarith
    have h₂ : (g x)⁻¹ ≤ (2 / 3 : ℝ) := by
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) (hg_lb x)
      linarith
    exact ⟨by linarith, by linarith⟩
  have hint_flat : (∫ x, 1 / π_flat x ∂unifIoo) = 2 := by
    simp [π_flat]
  have hint_osc : (∫ x, 1 / π_osc x ∂unifIoo) = 2 := by
    have hrew : (fun x : ℝ ↦ 1 / π_osc x) = g := by ext x; simp [π_osc]
    have hsin_int : Integrable (fun x : ℝ ↦ Real.sin (ω * x)) unifIoo :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    rw [hrew, integral_add (integrable_const 2) (hsin_int.const_mul (1 / 2)),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_unifIoo_sin_two_pi_mul hk_ne]
    norm_num
  have hslope_flat : (∫ x, ‖∇ π_flat x‖ ^ 2 / π_flat x ^ 3 ∂unifIoo) = 0 := by
    have hzero : (fun x : ℝ ↦ ‖∇ π_flat x‖ ^ 2 / π_flat x ^ 3) = fun _ ↦ 0 := by
      ext x
      rw [gradient_eq_deriv', deriv_const x (1 / 2 : ℝ), norm_zero]
      norm_num
    rw [hzero, integral_zero]
  have hpt_osc : ∀ x : ℝ,
      ‖∇ π_osc x‖ ^ 2 / π_osc x ^ 3 =
        ((1 / 2 : ℝ) * ω * Real.cos (ω * x)) ^ 2 / g x := fun x ↦ by
    have h₁ : HasDerivAt (fun y : ℝ ↦ ω * y) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    have hdg : HasDerivAt g ((1 / 2 : ℝ) * (Real.cos (ω * x) * ω)) x := by
      simpa [g] using ((Real.hasDerivAt_sin (ω * x)).comp x h₁).const_mul (1 / 2 : ℝ)
    have hdπ : HasDerivAt π_osc
        (-((1 / 2 : ℝ) * (Real.cos (ω * x) * ω)) / g x ^ 2) x := hdg.inv (hg_ne x)
    rw [gradient_eq_deriv', hdπ.deriv, Real.norm_eq_abs, sq_abs]
    simp only [π_osc]
    have hg0 := hg_ne x
    field_simp [hg0]
  have hcont_slope : Continuous (fun x : ℝ ↦ ‖∇ π_osc x‖ ^ 2 / π_osc x ^ 3) := by
    simp_rw [hpt_osc]
    exact Continuous.div (by fun_prop) hsm_g.continuous hg_ne
  have hint_slope : Integrable (fun x : ℝ ↦ ‖∇ π_osc x‖ ^ 2 / π_osc x ^ 3) unifIoo := by
    refine Integrable.of_bound hcont_slope.aestronglyMeasurable ((1 / 2 * ω) ^ 2 * (2 / 3)) ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [hpt_osc, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sq_nonneg _) (hg_pos x).le), div_eq_mul_inv]
    have hcos_le : ((1 / 2 : ℝ) * ω * Real.cos (ω * x)) ^ 2 ≤ ((1 / 2 : ℝ) * ω) ^ 2 := by
      have hc := Real.cos_sq_le_one (ω * x)
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * ω)]
    have hinv_le : (g x)⁻¹ ≤ 2 / 3 := by
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) (hg_lb x)
      linarith
    exact mul_le_mul hcos_le hinv_le (inv_nonneg.mpr (hg_pos x).le) (sq_nonneg _)
  have hcos_int : Integrable (fun x : ℝ ↦ (1 / 10 * ω ^ 2) * Real.cos (ω * x) ^ 2) unifIoo :=
    Integrable.of_bound (by fun_prop) (1 / 10 * ω ^ 2) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
      have hc := Real.cos_sq_le_one (ω * x)
      nlinarith [sq_nonneg ω])
  have hlb_int : (Real.pi ^ 2 / 5) * (k : ℝ) ^ 2 ≤
      ∫ x, ‖∇ π_osc x‖ ^ 2 / π_osc x ^ 3 ∂unifIoo := by
    have hmono : ∫ x, (1 / 10 * ω ^ 2) * Real.cos (ω * x) ^ 2 ∂unifIoo ≤
        ∫ x, ‖∇ π_osc x‖ ^ 2 / π_osc x ^ 3 ∂unifIoo := by
      refine integral_mono hcos_int hint_slope fun x ↦ ?_
      rw [hpt_osc, div_eq_mul_inv]
      have hinv_ge : (2 / 5 : ℝ) ≤ (g x)⁻¹ := by
        have hinv := inv_anti₀ (hg_pos x) (hg_ub x)
        linarith
      have hsq_eq : ((1 / 2 : ℝ) * ω * Real.cos (ω * x)) ^ 2 =
          (1 / 4 * ω ^ 2) * Real.cos (ω * x) ^ 2 := by ring
      rw [hsq_eq]
      have hterm_nn : 0 ≤ ω ^ 2 * Real.cos (ω * x) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      calc (1 / 10 * ω ^ 2) * Real.cos (ω * x) ^ 2
          = (1 / 4 * (ω ^ 2 * Real.cos (ω * x) ^ 2)) * (2 / 5) := by ring
        _ ≤ (1 / 4 * (ω ^ 2 * Real.cos (ω * x) ^ 2)) * (g x)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_ge (by positivity)
        _ = (1 / 4 * ω ^ 2 * Real.cos (ω * x) ^ 2) * (g x)⁻¹ := by ring
    refine le_trans ?_ hmono
    rw [integral_const_mul, integral_unifIoo_cos_sq_two_pi_mul hk_ne]
    simp only [ω]
    ring_nf
    exact le_rfl
  refine ⟨π_flat, π_osc, hsm_flat, hsm_osc, hbd_flat, hbd_osc, hint_flat, hint_osc, hslope_flat,
    lt_of_lt_of_le ?_ hlb_int⟩
  have hk_gt : M < (k : ℝ) := by
    have h₁ : M ≤ max 0 M := le_max_right 0 M
    have h₂ : max 0 M ≤ (Nat.ceil (max 0 M) : ℝ) := Nat.le_ceil (max 0 M)
    have h₃ : (Nat.ceil (max 0 M) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (max 0 M) + 1)
    linarith
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left 1 _
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hk_lt : (k : ℝ) < (Real.pi ^ 2 / 5) * (k : ℝ) ^ 2 := by
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left 1 _
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact hk_gt.trans hk_lt

/-- **Non-degenerate intended-domain witness**: explicit continuous-covariate observational law
on $\mathbb{R} \times \mathrm{Bool} \times \mathbb{R}$ with covariate marginal `unifIoo`, smooth
nonconstant regression $\mu_1(x) = x$, strict overlap $\pi_0(x) = 1/2$, and strictly positive
conditional outcome variance $\sigma_1^2(x) = 1$, jointly inhabiting `HasCausalNuisances` and all
hypotheses of `integral_norm_obsSpatialGrad_causalEIF_sq`. -/
theorem exists_hasCausalNuisances_smooth_noisy :
    ∃ (P₀ : Measure (ℝ × Bool × ℝ)) (_ : IsProbabilityMeasure P₀)
      (π₀ μ₁ σ₁Sq : ℝ → ℝ) (η : ℝ),
      HasCausalNuisances P₀ π₀ μ₁ σ₁Sq η ∧
      P₀.map Prod.fst = unifIoo ∧
      (∀ x, ∇ μ₁ x = 1) ∧
      (∀ x, σ₁Sq x = 1) ∧
      (∀ᵐ o ∂P₀, DifferentiableAt ℝ μ₁ o.1 ∧ DifferentiableAt ℝ π₀ o.1) ∧
      MemLp (fun o : ℝ × Bool × ℝ ↦ (gradient μ₁) o.1) 2 P₀ ∧
      MemLp (fun o : ℝ × Bool × ℝ ↦
        MeasureTheory.trtInd o • (o.2.2 - μ₁ o.1) • (gradient π₀) o.1) 2 P₀ := by
  let f₁ : ℝ → ℝ × Bool × ℝ := fun x ↦ (x, true, x + 1)
  let f₂ : ℝ → ℝ × Bool × ℝ := fun x ↦ (x, true, x - 1)
  let f₃ : ℝ → ℝ × Bool × ℝ := fun x ↦ (x, false, 0)
  have hf₁ : Measurable f₁ := by fun_prop
  have hf₂ : Measurable f₂ := by fun_prop
  have hf₃ : Measurable f₃ := by fun_prop
  let P₀ : Measure (ℝ × Bool × ℝ) :=
    (4⁻¹ : ℝ≥0∞) • unifIoo.map f₁ + (4⁻¹ : ℝ≥0∞) • unifIoo.map f₂ +
      (2⁻¹ : ℝ≥0∞) • unifIoo.map f₃
  have hprob : IsProbabilityMeasure P₀ := by
    refine ⟨?_⟩
    simp only [P₀, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    have h4 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [h4, ENNReal.inv_two_add_inv_two]
  have hmap_int : ∀ {g : ℝ × Bool × ℝ → ℝ}, Measurable g →
      (∀ x, ‖g (f₁ x)‖ ≤ 3 ∧ ‖g (f₂ x)‖ ≤ 3 ∧ ‖g (f₃ x)‖ ≤ 3) →
      Integrable g P₀ ∧
        ∫ o, g o ∂P₀ = (1 / 4 : ℝ) * (∫ x, g (f₁ x) ∂unifIoo) +
          (1 / 4 : ℝ) * (∫ x, g (f₂ x) ∂unifIoo) +
          (1 / 2 : ℝ) * (∫ x, g (f₃ x) ∂unifIoo) := by
    intro g hg hbd
    have hi₁ : Integrable g (unifIoo.map f₁) :=
      (integrable_map_measure hg.aestronglyMeasurable hf₁.aemeasurable).mpr
        (Integrable.of_bound (hg.comp hf₁).aestronglyMeasurable 3
          (Eventually.of_forall fun x ↦ (hbd x).1))
    have hi₂ : Integrable g (unifIoo.map f₂) :=
      (integrable_map_measure hg.aestronglyMeasurable hf₂.aemeasurable).mpr
        (Integrable.of_bound (hg.comp hf₂).aestronglyMeasurable 3
          (Eventually.of_forall fun x ↦ (hbd x).2.1))
    have hi₃ : Integrable g (unifIoo.map f₃) :=
      (integrable_map_measure hg.aestronglyMeasurable hf₃.aemeasurable).mpr
        (Integrable.of_bound (hg.comp hf₃).aestronglyMeasurable 3
          (Eventually.of_forall fun x ↦ (hbd x).2.2))
    have h4 : (4⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
    have h2 : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
    have hintP₀ : Integrable g P₀ :=
      ((hi₁.smul_measure h4).add_measure (hi₂.smul_measure h4)).add_measure (hi₃.smul_measure h2)
    refine ⟨hintP₀, ?_⟩
    rw [integral_add_measure ((hi₁.smul_measure h4).add_measure (hi₂.smul_measure h4))
        (hi₃.smul_measure h2),
      integral_add_measure (hi₁.smul_measure h4) (hi₂.smul_measure h4),
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_map hf₁.aemeasurable hg.aestronglyMeasurable,
      integral_map hf₂.aemeasurable hg.aestronglyMeasurable,
      integral_map hf₃.aemeasurable hg.aestronglyMeasurable]
    norm_num [smul_eq_mul]
  have hP₀_ae_x : ∀ᵐ o ∂P₀, o.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ |o.2.2| ≤ 2 := by
    let S : Set (ℝ × Bool × ℝ) := {o | o.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ |o.2.2| ≤ 2}
    have hS : MeasurableSet S :=
      (measurable_fst measurableSet_Ioo).inter
        (measurableSet_le (measurable_snd.comp measurable_snd).norm measurable_const)
    have hnull : ∀ {f : ℝ → ℝ × Bool × ℝ}, Measurable f →
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, f x ∈ S) → (unifIoo.map f) Sᶜ = 0 := by
      intro f hf hsub
      rw [Measure.map_apply hf hS.compl, unifIoo_def, Measure.restrict_apply (hf hS.compl)]
      convert measure_empty (μ := volume)
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hnot hx
      exact hnot (hsub x hx)
    rw [ae_iff]
    change P₀ Sᶜ = 0
    have hn₁ : (unifIoo.map f₁) Sᶜ = 0 := hnull hf₁ fun x hx ↦
      ⟨hx, abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    have hn₂ : (unifIoo.map f₂) Sᶜ = 0 := hnull hf₂ fun x hx ↦
      ⟨hx, abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
    have hn₃ : (unifIoo.map f₃) Sᶜ = 0 := hnull hf₃ fun x hx ↦ ⟨hx, by norm_num [f₃]⟩
    simp [P₀, hn₁, hn₂, hn₃]
  have hfst_eq : P₀.map Prod.fst = unifIoo := by
    ext B hB
    rw [Measure.map_apply measurable_fst hB]
    simp only [P₀, add_apply, smul_apply,
      Measure.map_apply hf₁ (measurable_fst hB),
      Measure.map_apply hf₂ (measurable_fst hB),
      Measure.map_apply hf₃ (measurable_fst hB)]
    have hp₁ : f₁ ⁻¹' (Prod.fst ⁻¹' B) = B := rfl
    have hp₂ : f₂ ⁻¹' (Prod.fst ⁻¹' B) = B := rfl
    have hp₃ : f₃ ⁻¹' (Prod.fst ⁻¹' B) = B := rfl
    rw [hp₁, hp₂, hp₃, ← add_smul, ← add_smul]
    have h4 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [h4, ENNReal.inv_two_add_inv_two, one_smul]
  have hY_lp : MemLp (fun o : ℝ × Bool × ℝ ↦ o.2.2) 2 P₀ :=
    MemLp.of_bound (measurable_snd.comp measurable_snd).aestronglyMeasurable 2
      (hP₀_ae_x.mono fun _ ho ↦ by rw [Real.norm_eq_abs]; exact ho.2)
  have hμ_lp : MemLp (fun o : ℝ × Bool × ℝ ↦ o.1) 2 P₀ :=
    MemLp.of_bound measurable_fst.aestronglyMeasurable 1
      (hP₀_ae_x.mono fun _ ho ↦ by
        rw [Real.norm_eq_abs, abs_of_pos ho.1.1]; exact ho.1.2.le)
  have hce_helper : ∀ {g : ℝ × Bool × ℝ → ℝ} {q : ℝ → ℝ},
      Measurable g → Measurable q →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, ‖g (f₁ x)‖ ≤ 3 ∧ ‖g (f₂ x)‖ ≤ 3 ∧ ‖g (f₃ x)‖ ≤ 3 ∧
        ‖q x‖ ≤ 3 ∧ (1 / 4 : ℝ) * g (f₁ x) + (1 / 4 : ℝ) * g (f₂ x) +
          (1 / 2 : ℝ) * g (f₃ x) = q x) →
      P₀[g | MeasureTheory.covarSigma ℝ] =ᵐ[P₀] fun o ↦ q o.1 := by
    intro g q hg hq hrel
    let S : Set ℝ := Set.Ioo 0 1
    have hS : MeasurableSet S := measurableSet_Ioo
    have hg_int : Integrable g P₀ := by
      refine Integrable.mono' (integrable_const (3 : ℝ)) hg.aestronglyMeasurable ?_
      have hsub : ∀ {f : ℝ → ℝ × Bool × ℝ}, Measurable f →
          (∀ x ∈ S, ‖g (f x)‖ ≤ 3) → (unifIoo.map f) {o | ¬ ‖g o‖ ≤ 3} = 0 := by
        intro f hf hb
        have hm : MeasurableSet {o | ¬ ‖g o‖ ≤ 3} :=
          (measurableSet_le hg.norm measurable_const).compl
        rw [Measure.map_apply hf hm, unifIoo_def, Measure.restrict_apply (hf hm)]
        convert measure_empty (μ := volume); ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_le,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hgt hx
        exact absurd (hb x hx) (not_le_of_gt hgt)
      rw [ae_iff]
      have hn₁ := hsub hf₁ fun x hx ↦ (hrel x hx).1
      have hn₂ := hsub hf₂ fun x hx ↦ (hrel x hx).2.1
      have hn₃ := hsub hf₃ fun x hx ↦ (hrel x hx).2.2.1
      change P₀ {o | ¬ ‖g o‖ ≤ 3} = 0
      simp only [P₀, add_apply, smul_apply, hn₁, hn₂, hn₃, smul_zero, add_zero]
    have hq_int : Integrable (fun o : ℝ × Bool × ℝ ↦ q o.1) P₀ := by
      refine (integrable_map_measure hq.aestronglyMeasurable measurable_fst.aemeasurable).mp ?_
      rw [hfst_eq]
      refine Integrable.of_bound hq.aestronglyMeasurable 3 ?_
      rw [ae_iff]
      change unifIoo {x | ¬ ‖q x‖ ≤ 3} = 0
      have hm_q : MeasurableSet {x | ¬ ‖q x‖ ≤ 3} :=
        (measurableSet_le hq.norm measurable_const).compl
      rw [unifIoo_def, Measure.restrict_apply hm_q]
      convert measure_empty (μ := volume); ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_le, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hgt hx
      exact absurd (hrel x hx).2.2.2.1 (not_le_of_gt hgt)
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le_prod hg_int
      (fun _ _ _ ↦ hq_int.integrableOn) (fun s hs _ ↦ ?_)
      ((hq.comp (comap_measurable Prod.fst)).stronglyMeasurable).aestronglyMeasurable
    rcases hs with ⟨B, hB, rfl⟩
    have ht_meas : MeasurableSet (Prod.fst ⁻¹' B : Set (ℝ × Bool × ℝ)) := measurable_fst hB
    rw [← integral_indicator ht_meas, ← integral_indicator ht_meas]
    have hgB_eq : (Prod.fst ⁻¹' B).indicator g =ᵐ[P₀]
        (Prod.fst ⁻¹' (B ∩ S)).indicator g := by
      filter_upwards [hP₀_ae_x] with o ho
      by_cases hb : o.1 ∈ B
      · have hos : o ∈ Prod.fst ⁻¹' (B ∩ S) := ⟨hb, ho.1⟩
        have hob : o ∈ Prod.fst ⁻¹' B := hb
        rw [Set.indicator_of_mem hob, Set.indicator_of_mem hos]
      · have hos : o ∉ Prod.fst ⁻¹' (B ∩ S) := fun h ↦ hb h.1
        have hob : o ∉ Prod.fst ⁻¹' B := hb
        rw [Set.indicator_of_notMem hob, Set.indicator_of_notMem hos]
    have hqB_eq : (Prod.fst ⁻¹' B).indicator (fun o : ℝ × Bool × ℝ ↦ q o.1) =ᵐ[P₀]
        (Prod.fst ⁻¹' (B ∩ S)).indicator (fun o : ℝ × Bool × ℝ ↦ q o.1) := by
      filter_upwards [hP₀_ae_x] with o ho
      by_cases hb : o.1 ∈ B
      · have hos : o ∈ Prod.fst ⁻¹' (B ∩ S) := ⟨hb, ho.1⟩
        have hob : o ∈ Prod.fst ⁻¹' B := hb
        rw [Set.indicator_of_mem hob, Set.indicator_of_mem hos]
      · have hos : o ∉ Prod.fst ⁻¹' (B ∩ S) := fun h ↦ hb h.1
        have hob : o ∉ Prod.fst ⁻¹' B := hb
        rw [Set.indicator_of_notMem hob, Set.indicator_of_notMem hos]
    rw [integral_congr_ae hgB_eq, integral_congr_ae hqB_eq]
    have hBS : MeasurableSet (Prod.fst ⁻¹' (B ∩ S) : Set (ℝ × Bool × ℝ)) :=
      measurable_fst (hB.inter hS)
    have h₁ := (hmap_int (hg.indicator hBS) fun x ↦ by
      by_cases hx : x ∈ B ∩ S
      · have hr := hrel x hx.2
        have hx₁ : f₁ x ∈ Prod.fst ⁻¹' (B ∩ S) := hx
        have hx₂ : f₂ x ∈ Prod.fst ⁻¹' (B ∩ S) := hx
        have hx₃ : f₃ x ∈ Prod.fst ⁻¹' (B ∩ S) := hx
        rw [Set.indicator_of_mem hx₁, Set.indicator_of_mem hx₂, Set.indicator_of_mem hx₃]
        exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
      · have hx₁ : f₁ x ∉ Prod.fst ⁻¹' (B ∩ S) := hx
        have hx₂ : f₂ x ∉ Prod.fst ⁻¹' (B ∩ S) := hx
        have hx₃ : f₃ x ∉ Prod.fst ⁻¹' (B ∩ S) := hx
        rw [Set.indicator_of_notMem hx₁, Set.indicator_of_notMem hx₂, Set.indicator_of_notMem hx₃]
        norm_num).2
    have h₂ := (hmap_int ((hq.comp measurable_fst).indicator hBS) fun x ↦ by
      by_cases hx : x ∈ B ∩ S
      · have hr := hrel x hx.2
        have hx₁ : f₁ x ∈ Prod.fst ⁻¹' (B ∩ S) := hx
        have hx₂ : f₂ x ∈ Prod.fst ⁻¹' (B ∩ S) := hx
        have hx₃ : f₃ x ∈ Prod.fst ⁻¹' (B ∩ S) := hx
        rw [Set.indicator_of_mem hx₁, Set.indicator_of_mem hx₂, Set.indicator_of_mem hx₃]
        exact ⟨hr.2.2.2.1, hr.2.2.2.1, hr.2.2.2.1⟩
      · have hx₁ : f₁ x ∉ Prod.fst ⁻¹' (B ∩ S) := hx
        have hx₂ : f₂ x ∉ Prod.fst ⁻¹' (B ∩ S) := hx
        have hx₃ : f₃ x ∉ Prod.fst ⁻¹' (B ∩ S) := hx
        rw [Set.indicator_of_notMem hx₁, Set.indicator_of_notMem hx₂, Set.indicator_of_notMem hx₃]
        norm_num).2
    let qfst : ℝ × Bool × ℝ → ℝ := q ∘ Prod.fst
    have hq_simp : ∀ (f : ℝ → ℝ × Bool × ℝ), (∀ x, (f x).1 = x) →
        ∫ x, (Prod.fst ⁻¹' (B ∩ S)).indicator qfst (f x) ∂unifIoo =
          ∫ x, (B ∩ S).indicator q x ∂unifIoo := fun f hf_fst ↦ by
      congr 1; ext x
      by_cases hx : x ∈ B ∩ S
      · have hfx : f x ∈ Prod.fst ⁻¹' (B ∩ S) := by simpa [hf_fst x] using hx
        rw [Set.indicator_of_mem hfx, Set.indicator_of_mem hx]
        simp only [qfst, Function.comp_apply, hf_fst x]
      · have hfx : f x ∉ Prod.fst ⁻¹' (B ∩ S) := by simpa [hf_fst x] using hx
        rw [Set.indicator_of_notMem hfx, Set.indicator_of_notMem hx]
    change ∫ o, (Prod.fst ⁻¹' (B ∩ S)).indicator qfst o ∂P₀ =
      ∫ o, (Prod.fst ⁻¹' (B ∩ S)).indicator g o ∂P₀
    rw [h₁, h₂]
    have hi_f₁ : Integrable (fun x ↦ (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₁ x)) unifIoo :=
      Integrable.of_bound ((hg.indicator hBS).comp hf₁).aestronglyMeasurable 3
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ B ∩ S
          · have hx₁ : f₁ x ∈ Prod.fst ⁻¹' (B ∩ S) := hx
            rw [Set.indicator_of_mem hx₁]
            exact (hrel x hx.2).1
          · have hx₁ : f₁ x ∉ Prod.fst ⁻¹' (B ∩ S) := hx
            rw [Set.indicator_of_notMem hx₁]; norm_num)
    have hi_f₂ : Integrable (fun x ↦ (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₂ x)) unifIoo :=
      Integrable.of_bound ((hg.indicator hBS).comp hf₂).aestronglyMeasurable 3
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ B ∩ S
          · have hx₂ : f₂ x ∈ Prod.fst ⁻¹' (B ∩ S) := hx
            rw [Set.indicator_of_mem hx₂]
            exact (hrel x hx.2).2.1
          · have hx₂ : f₂ x ∉ Prod.fst ⁻¹' (B ∩ S) := hx
            rw [Set.indicator_of_notMem hx₂]; norm_num)
    have hi_f₃ : Integrable (fun x ↦ (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₃ x)) unifIoo :=
      Integrable.of_bound ((hg.indicator hBS).comp hf₃).aestronglyMeasurable 3
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ B ∩ S
          · have hx₃ : f₃ x ∈ Prod.fst ⁻¹' (B ∩ S) := hx
            rw [Set.indicator_of_mem hx₃]
            exact (hrel x hx.2).2.2.1
          · have hx₃ : f₃ x ∉ Prod.fst ⁻¹' (B ∩ S) := hx
            rw [Set.indicator_of_notMem hx₃]; norm_num)
    rw [hq_simp f₁ (fun _ ↦ rfl), hq_simp f₂ (fun _ ↦ rfl), hq_simp f₃ (fun _ ↦ rfl),
      ← add_mul, ← add_mul]
    have h14 : (1 / 4 : ℝ) + 1 / 4 + 1 / 2 = 1 := by norm_num
    rw [h14, one_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    have hadd12 := integral_add (hi_f₁.const_mul (1 / 4 : ℝ)) (hi_f₂.const_mul (1 / 4 : ℝ))
    have hadd123 := integral_add ((hi_f₁.const_mul (1 / 4 : ℝ)).add (hi_f₂.const_mul (1 / 4 : ℝ)))
      (hi_f₃.const_mul (1 / 2 : ℝ))
    calc ∫ x, (B ∩ S).indicator q x ∂unifIoo
        = ∫ x, (1 / 4 : ℝ) * (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₁ x) +
            (1 / 4 : ℝ) * (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₂ x) +
            (1 / 2 : ℝ) * (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₃ x) ∂unifIoo := by
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              dsimp only
              by_cases hx : x ∈ B ∩ S
              · have hx₁ : f₁ x ∈ Prod.fst ⁻¹' (B ∩ S) := hx
                have hx₂ : f₂ x ∈ Prod.fst ⁻¹' (B ∩ S) := hx
                have hx₃ : f₃ x ∈ Prod.fst ⁻¹' (B ∩ S) := hx
                have hi1 : (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₁ x) = g (f₁ x) :=
                  Set.indicator_of_mem hx₁ g
                have hi2 : (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₂ x) = g (f₂ x) :=
                  Set.indicator_of_mem hx₂ g
                have hi3 : (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₃ x) = g (f₃ x) :=
                  Set.indicator_of_mem hx₃ g
                rw [Set.indicator_of_mem hx, hi1, hi2, hi3]
                exact (hrel x hx.2).2.2.2.2.symm
              · have hx₁ : f₁ x ∉ Prod.fst ⁻¹' (B ∩ S) := hx
                have hx₂ : f₂ x ∉ Prod.fst ⁻¹' (B ∩ S) := hx
                have hx₃ : f₃ x ∉ Prod.fst ⁻¹' (B ∩ S) := hx
                have hi1 : (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₁ x) = 0 :=
                  Set.indicator_of_notMem hx₁ g
                have hi2 : (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₂ x) = 0 :=
                  Set.indicator_of_notMem hx₂ g
                have hi3 : (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₃ x) = 0 :=
                  Set.indicator_of_notMem hx₃ g
                rw [Set.indicator_of_notMem hx, hi1, hi2, hi3]
                ring
      _ = (∫ x, (1 / 4 : ℝ) * (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₁ x) +
              (1 / 4 : ℝ) * (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₂ x) ∂unifIoo) +
            ∫ x, (1 / 2 : ℝ) * (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₃ x) ∂unifIoo := hadd123
      _ = ((∫ x, (1 / 4 : ℝ) * (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₁ x) ∂unifIoo) +
              ∫ x, (1 / 4 : ℝ) * (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₂ x) ∂unifIoo) +
            ∫ x, (1 / 2 : ℝ) * (Prod.fst ⁻¹' (B ∩ S)).indicator g (f₃ x) ∂unifIoo := by
              rw [hadd12]
  have hce_A : P₀[MeasureTheory.trtInd | MeasureTheory.covarSigma ℝ] =ᵐ[P₀]
      fun _ ↦ (1 / 2 : ℝ) :=
    hce_helper measurable_trtInd_obs measurable_const fun x _ ↦ by
      simp [f₁, f₂, f₃]; norm_num
  have hce_AY : P₀[fun o ↦ MeasureTheory.trtInd o * o.2.2 | MeasureTheory.covarSigma ℝ] =ᵐ[P₀]
      fun o ↦ (1 / 2 : ℝ) * o.1 :=
    hce_helper (measurable_trtInd_obs.mul (measurable_snd.comp measurable_snd))
      (measurable_id.const_mul (1 / 2)) fun x hx ↦ by
        simp only [f₁, f₂, f₃, MeasureTheory.trtInd_true, MeasureTheory.trtInd_false, one_mul,
          zero_mul, Real.norm_eq_abs]
        refine ⟨abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
          abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩, by norm_num,
          abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
  have hce_AR2 :
      P₀[fun o ↦ MeasureTheory.trtInd o * (o.2.2 - o.1) ^ 2 | MeasureTheory.covarSigma ℝ] =ᵐ[P₀]
        fun _ ↦ (1 / 2 : ℝ) * 1 :=
    hce_helper
      (measurable_trtInd_obs.mul
        (((measurable_snd.comp measurable_snd).sub measurable_fst).pow_const 2))
      measurable_const fun x _ ↦ by
        simp only [f₁, f₂, f₃]
        norm_num
  have hgrad_id : ∀ x : ℝ, ∇ (fun y : ℝ ↦ y) x = 1 := fun x ↦ by
    rw [gradient_eq_deriv', deriv_id'']
  have hgrad_const : ∀ x : ℝ, ∇ (fun _ : ℝ ↦ (1 / 2 : ℝ)) x = 0 := fun x ↦ by
    rw [gradient_eq_deriv', deriv_const]
  refine ⟨P₀, hprob, fun _ ↦ 1 / 2, fun x ↦ x, fun _ ↦ 1, 1 / 2,
    ⟨measurable_const, measurable_id, measurable_const, by norm_num,
      Eventually.of_forall fun _ ↦ le_rfl, hY_lp, hμ_lp, integrable_const 1,
      hce_A, hce_AY, hce_AR2⟩,
    hfst_eq, hgrad_id, fun _ ↦ rfl,
    Eventually.of_forall fun _ ↦ ⟨differentiableAt_id, differentiableAt_const _⟩,
    ?_, ?_⟩
  · simp_rw [hgrad_id]; exact memLp_const 1
  · simp_rw [hgrad_const, smul_zero]; exact memLp_const 0

end LevelVsSlope


end

end Papers.arxiv_2606_04276
