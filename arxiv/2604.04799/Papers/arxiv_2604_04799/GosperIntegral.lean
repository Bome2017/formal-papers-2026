module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu-Brown, "On a
   $_2F_1\big(\frac{1}{4}\big)$-identity due to Gosper", arXiv:2604.04799,
   https://arxiv.org/abs/2604.04799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Transform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Integral-Based Proof of Gosper's $_2F_1(1/4)$-Identity on $(1/2, 5/6)$

This module formalizes the Euler-integral and cyclotomic substitution proof of Gosper's
${}_2F_1(1/4)$-identity on the Beta-integral convergence window $b \in (1/2, 5/6)$ under standard
Lean axioms:

1. **Euler transformation and integral representation**: reduces
   ${}_2F_1(1/2, b; 5/2 - 2b; 1/4)$ to $(3/4)^{2 - 3b} {}_2F_1(2 - 2b, 5/2 - 3b; 5/2 - 2b; 1/4)$
   and represents the latter via Euler's Beta-kernel integral.
2. **Rational and cyclotomic substitutions**: applies $t = 4u / (1 + u)^2$, factors
   $(1 - u)(1 + u + u^2) = 1 - u^3$, and substitutes $v = u^3$ to express the integral in terms
   of the Beta difference $\Delta = \mathrm{B}(5/6 - b, 2b - 1) - \mathrm{B}(7/6 - b, 2b - 1)$.
3. **Reflection and Gauss triplication**: simplifies $\Delta$ via Euler's reflection formula and
   applies Gauss's Gamma triplication formula and Legendre duplication to obtain Gosper's closed
   form for $b \in (1/2, 5/6)$.

## Main declarations

* `Papers.«arxiv-2604.04799».gosper_euler_step`
* `Papers.«arxiv-2604.04799».gosper_euler_integral_step`
* `Papers.«arxiv-2604.04799».integral_gosper_subst_four_mul`
* `Papers.«arxiv-2604.04799».integral_cyclotomic_eq_beta_diff`
* `Papers.«arxiv-2604.04799».gosper_beta_diff_eq`
* `Papers.«arxiv-2604.04799».gosper_hypergeometric_quarter_of_mem_Ioo`

## Source correspondence

* `main.tex` (`arXiv:2604.04799v2`, Section 3):
  - Eq. (13) (`\label{mainGosper}`) and Theorem 1 (`\label{theoremGosper}`, restricted to
    $b \in (1/2, 5/6)$): `gosper_hypergeometric_quarter_of_mem_Ioo`.
  - Proof steps (Euler transform, $t = 4u/(1+u)^2$, cyclotomic factorization, $v = u^3$, and
    reflection formula for $\Delta$): `gosper_euler_step`, `gosper_euler_integral_step`,
    `integral_gosper_subst_four_mul`, `integral_cyclotomic_eq_beta_diff`,
    `gosper_beta_diff_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_04799

open MeasureTheory Set
open scoped Interval

/-! ### 1. Euler Transformation and Integral Representation -/

/-- Euler transformation step reducing `₂F₁(1/2, b; 5/2 - 2b; 1/4)` to
`(3/4)^(2 - 3b) * ₂F₁(2 - 2b, 5/2 - 3b; 5/2 - 2b; 1/4)` whenever `5/2 - 2b ∉ ℤ_{\le 0}`. -/
theorem gosper_euler_step {b : ℝ} (hb : ∀ n : ℕ, (5 / 2 - 2 * b) + n ≠ 0) :
    ₂F₁ (1 / 2 : ℝ) b (5 / 2 - 2 * b) (1 / 4) =
      (3 / 4 : ℝ) ^ (2 - 3 * b) *
        ₂F₁ (2 - 2 * b) (5 / 2 - 3 * b) (5 / 2 - 2 * b) (1 / 4) := by
  have h := Real.ordinaryHypergeometric_euler_transform (1 / 2 : ℝ) b (x := 1 / 4) hb (by norm_num)
  rw [h]
  congr 1
  · congr 1 <;> [norm_num; ring]
  · congr 1 <;> ring

/-- Euler integral representation for `₂F₁(2 - 2b, 5/2 - 3b; 5/2 - 2b; 1/4)` on `0 < b < 5/6`. -/
theorem gosper_euler_integral_step {b : ℝ} (hb0 : 0 < b) (hb1 : b < 5 / 6) :
    ₂F₁ (2 - 2 * b) (5 / 2 - 3 * b) (5 / 2 - 2 * b) (1 / 4) =
      Real.Gamma (5 / 2 - 2 * b) / (Real.Gamma (5 / 2 - 3 * b) * Real.Gamma b) *
        ∫ t in (0 : ℝ)..1,
          t ^ (3 / 2 - 3 * b) * (1 - t) ^ (b - 1) * (1 - t / 4) ^ (2 * b - 2) := by
  have h := Real.ordinaryHypergeometric_eq_euler_integral_right
    (a := 2 - 2 * b) (b := 5 / 2 - 3 * b) (c := 5 / 2 - 2 * b) (x := 1 / 4)
    (by linarith) (by linarith) (by norm_num)
  rw [h]
  have hc_sub : (5 / 2 - 2 * b) - (5 / 2 - 3 * b) = b := by ring
  rw [hc_sub]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show (5 / 2 - 3 * b) - 1 = 3 / 2 - 3 * b by ring,
    show -(2 - 2 * b) = 2 * b - 2 by ring,
    show (1 / 4 : ℝ) * t = t / 4 by ring]

/-! ### 2. Rational Substitution $t = 4u/(1 + u)^2$ and Cyclotomic Reduction -/

private lemma hasDerivAt_gosper_subst {u : ℝ} (hu : u ≠ -1) :
    HasDerivAt (fun x : ℝ ↦ 4 * x / (1 + x) ^ 2) (4 * (1 - u) / (1 + u) ^ 3) u := by
  have h1u : 1 + u ≠ 0 := fun h ↦ hu (by linarith)
  have hnum : HasDerivAt (fun x : ℝ ↦ 4 * x) 4 u := by
    simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + u)) u := by
    simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).fun_pow 2
  refine (hnum.fun_div hden (pow_ne_zero 2 h1u)).congr_deriv ?_
  field_simp [h1u]
  ring

private lemma gosper_subst_integrand_eq {b u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    let t := 4 * u / (1 + u) ^ 2
    (t ^ (3 / 2 - 3 * b) * (1 - t) ^ (b - 1) * (1 - t / 4) ^ (2 * b - 2)) *
        (4 * (1 - u) / (1 + u) ^ 3) =
      (4 : ℝ) ^ (5 / 2 - 3 * b) *
        (u ^ (3 / 2 - 3 * b) * (1 - u) ^ (2 * b - 1) * (1 + u + u ^ 2) ^ (2 * b - 2)) := by
  intro t
  have h1u : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have hcyc : 0 < 1 + u + u ^ 2 := by nlinarith
  have h1mt : 1 - t = (1 - u) ^ 2 / (1 + u) ^ 2 := by
    dsimp [t]; field_simp [h1u.ne']; ring
  have h1mt4 : 1 - t / 4 = (1 + u + u ^ 2) / (1 + u) ^ 2 := by
    dsimp [t]; field_simp [h1u.ne']; ring
  have ht_rpow : t ^ (3 / 2 - 3 * b) =
      (4 : ℝ) ^ (3 / 2 - 3 * b) * u ^ (3 / 2 - 3 * b) / (1 + u) ^ (2 * (3 / 2 - 3 * b)) := by
    dsimp [t]
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) hu0.le, ← Real.rpow_natCast (1 + u) 2,
      ← Real.rpow_mul h1u.le]
    ring_nf
  have h1mt_rpow : (1 - t) ^ (b - 1) =
      (1 - u) ^ (2 * (b - 1)) / (1 + u) ^ (2 * (b - 1)) := by
    rw [h1mt, Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (1 - u) 2, ← Real.rpow_mul h1mu.le,
      ← Real.rpow_natCast (1 + u) 2, ← Real.rpow_mul h1u.le]
    ring_nf
  have h1mt4_rpow : (1 - t / 4) ^ (2 * b - 2) =
      (1 + u + u ^ 2) ^ (2 * b - 2) / (1 + u) ^ (2 * (2 * b - 2)) := by
    rw [h1mt4, Real.div_rpow hcyc.le (by positivity),
      ← Real.rpow_natCast (1 + u) 2, ← Real.rpow_mul h1u.le]
    ring_nf
  have hpow4 : (4 : ℝ) ^ (3 / 2 - 3 * b) * 4 = (4 : ℝ) ^ (5 / 2 - 3 * b) := by
    conv_lhs => rhs; rw [← Real.rpow_one (4 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
    congr 1; ring
  have hpow1mu : (1 - u) ^ (2 * (b - 1)) * (1 - u) = (1 - u) ^ (2 * b - 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one (1 - u)]
    rw [← Real.rpow_add h1mu]
    congr 1; ring
  have hpow1u : (1 + u) ^ (2 * (3 / 2 - 3 * b)) * (1 + u) ^ (2 * (b - 1)) *
      (1 + u) ^ (2 * (2 * b - 2)) * (1 + u) ^ 3 = 1 := by
    rw [← Real.rpow_natCast (1 + u) 3, ← Real.rpow_add h1u, ← Real.rpow_add h1u,
      ← Real.rpow_add h1u]
    have hexp : 2 * (3 / 2 - 3 * b) + 2 * (b - 1) + 2 * (2 * b - 2) + (3 : ℕ) = 0 := by
      push_cast; ring
    rw [hexp, Real.rpow_zero]
  rw [ht_rpow, h1mt_rpow, h1mt4_rpow]
  have hden_ne : (1 + u) ^ (2 * (3 / 2 - 3 * b)) ≠ 0 := (Real.rpow_pos_of_pos h1u _).ne'
  have hden2_ne : (1 + u) ^ (2 * (b - 1)) ≠ 0 := (Real.rpow_pos_of_pos h1u _).ne'
  have hden3_ne : (1 + u) ^ (2 * (2 * b - 2)) ≠ 0 := (Real.rpow_pos_of_pos h1u _).ne'
  have h1u3_ne : (1 + u) ^ 3 ≠ 0 := pow_ne_zero 3 h1u.ne'
  calc
    (4 : ℝ) ^ (3 / 2 - 3 * b) * u ^ (3 / 2 - 3 * b) / (1 + u) ^ (2 * (3 / 2 - 3 * b)) *
        ((1 - u) ^ (2 * (b - 1)) / (1 + u) ^ (2 * (b - 1))) *
        ((1 + u + u ^ 2) ^ (2 * b - 2) / (1 + u) ^ (2 * (2 * b - 2))) *
        (4 * (1 - u) / (1 + u) ^ 3)
      = ((4 : ℝ) ^ (3 / 2 - 3 * b) * 4) * u ^ (3 / 2 - 3 * b) *
          ((1 - u) ^ (2 * (b - 1)) * (1 - u)) * (1 + u + u ^ 2) ^ (2 * b - 2) /
          ((1 + u) ^ (2 * (3 / 2 - 3 * b)) * (1 + u) ^ (2 * (b - 1)) *
            (1 + u) ^ (2 * (2 * b - 2)) * (1 + u) ^ 3) := by
        field_simp [hden_ne, hden2_ne, hden3_ne, h1u3_ne]
    _ = (4 : ℝ) ^ (5 / 2 - 3 * b) *
          (u ^ (3 / 2 - 3 * b) * (1 - u) ^ (2 * b - 1) * (1 + u + u ^ 2) ^ (2 * b - 2)) := by
        rw [hpow4, hpow1mu, hpow1u, div_one]; ring

/-- Substitution `t = 4 * u / (1 + u) ^ 2` on `[0, 1]` for the Euler integral in Gosper's
identity. -/
theorem integral_gosper_subst_four_mul (b : ℝ) :
    ∫ t in (0 : ℝ)..1,
        t ^ (3 / 2 - 3 * b) * (1 - t) ^ (b - 1) * (1 - t / 4) ^ (2 * b - 2) =
      (4 : ℝ) ^ (5 / 2 - 3 * b) *
        ∫ u in (0 : ℝ)..1,
          u ^ (3 / 2 - 3 * b) * (1 - u) ^ (2 * b - 1) * (1 + u + u ^ 2) ^ (2 * b - 2) := by
  let f : ℝ → ℝ := fun u ↦ 4 * u / (1 + u) ^ 2
  let f' : ℝ → ℝ := fun u ↦ 4 * (1 - u) / (1 + u) ^ 3
  let g : ℝ → ℝ := fun t ↦ t ^ (3 / 2 - 3 * b) * (1 - t) ^ (b - 1) * (1 - t / 4) ^ (2 * b - 2)
  have hf_cont : ContinuousOn f [[0, 1]] := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    exact pow_ne_zero 2 (by linarith [hu.1])
  have hf_deriv : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt f (f' u) u := by
    intro u hu
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
    exact hasDerivAt_gosper_subst (fun h ↦ by linarith [hu.1])
  have hf_nonneg : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max 0 1), 0 ≤ f' u := by
    intro u hu
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
    have h1 : 0 ≤ 1 - u := by linarith [hu.2]
    have h2 : 0 < 1 + u := by linarith [hu.1]
    positivity
  have hcov :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hf_cont hf_deriv hf_nonneg
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by norm_num [f]
  rw [hf0, hf1] at hcov
  rw [← hcov, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hcompl : ({1} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact measure_singleton 1
  filter_upwards [hcompl] with u hu1 huIoc
  rw [uIoc_of_le zero_le_one] at huIoc
  have hu_lt : u < 1 := lt_of_le_of_ne huIoc.2 hu1
  exact gosper_subst_integrand_eq huIoc.1 hu_lt

/-- Cyclotomic factorization `(1 - u)(1 + u + u^2) = 1 - u^3` and cube substitution `v = u^3`
evaluating the transformed integral as the Beta difference
`Beta(5/6 - b, 2b - 1) - Beta(7/6 - b, 2b - 1)` for `1/2 < b < 5/6`. -/
theorem integral_cyclotomic_eq_beta_diff {b : ℝ} (hb0 : 1 / 2 < b) (hb1 : b < 5 / 6) :
    ∫ u in (0 : ℝ)..1,
        u ^ (3 / 2 - 3 * b) * (1 - u) ^ (2 * b - 1) * (1 + u + u ^ 2) ^ (2 * b - 2) =
      (1 / 3 : ℝ) *
        (ProbabilityTheory.beta (5 / 6 - b) (2 * b - 1) -
          ProbabilityTheory.beta (7 / 6 - b) (2 * b - 1)) := by
  have ha1 : 0 < 5 / 6 - b := by linarith
  have ha2 : 0 < 7 / 6 - b := by linarith
  have hb_pos : 0 < 2 * b - 1 := by linarith
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hint1 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha1 hb_pos hzero hone
  have hint2 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha2 hb_pos hzero hone
  have hval1 := TauCeti.integral_rpow_mul_one_sub_rpow ha1 hb_pos
  have hval2 := TauCeti.integral_rpow_mul_one_sub_rpow ha2 hb_pos
  let g : ℝ → ℝ := fun v ↦
    (1 / 3 : ℝ) * (v ^ (5 / 6 - b - 1) * (1 - v) ^ (2 * b - 1 - 1) -
      v ^ (7 / 6 - b - 1) * (1 - v) ^ (2 * b - 1 - 1))
  have hg_int : ∫ v in (0 : ℝ)..1, g v =
      (1 / 3 : ℝ) * (ProbabilityTheory.beta (5 / 6 - b) (2 * b - 1) -
        ProbabilityTheory.beta (7 / 6 - b) (2 * b - 1)) := by
    dsimp [g]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2,
      hval1, hval2]
  rw [← hg_int]
  have hf_cont : ContinuousOn (fun u : ℝ ↦ u ^ 3) [[0, 1]] := by fun_prop
  have hf_deriv : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max 0 1),
      HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * u ^ 2) u := fun u _ ↦ by
    simpa using hasDerivAt_pow 3 u
  have hf_nonneg : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max 0 1), 0 ≤ 3 * u ^ 2 := fun u _ ↦ by positivity
  have hcov :=
    intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hf_cont hf_deriv hf_nonneg
  simp only [zero_pow (by decide : 3 ≠ 0), one_pow] at hcov
  rw [← hcov]
  refine intervalIntegral.integral_congr_ae ?_
  have hcompl : ({1} : Set ℝ)ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]
    exact measure_singleton 1
  filter_upwards [hcompl] with u hu1 huIoc
  rw [uIoc_of_le zero_le_one] at huIoc
  have hu0 : 0 < u := huIoc.1
  have hu_lt : u < 1 := lt_of_le_of_ne huIoc.2 hu1
  have h1mu : 0 < 1 - u := by linarith
  have hcyc_pos : 0 < 1 + u + u ^ 2 := by nlinarith
  have h1mu3 : 1 - u ^ 3 = (1 - u) * (1 + u + u ^ 2) := by ring
  have h1mu_split : (1 - u) ^ (2 * b - 1) = (1 - u) * (1 - u) ^ (2 * b - 2) := by
    conv_lhs => rw [show 2 * b - 1 = 1 + (2 * b - 2) by ring, Real.rpow_add h1mu, Real.rpow_one]
  have hcyc_rpow : (1 - u ^ 3) ^ (2 * b - 2) =
      (1 - u) ^ (2 * b - 2) * (1 + u + u ^ 2) ^ (2 * b - 2) := by
    rw [h1mu3, Real.mul_rpow h1mu.le hcyc_pos.le]
  have hp1 : (u ^ 3) ^ (5 / 6 - b - 1) * u ^ 2 = u ^ (3 / 2 - 3 * b) := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 2,
      ← Real.rpow_add hu0]
    congr 1; push_cast; ring
  have hp2 : (u ^ 3) ^ (7 / 6 - b - 1) * u ^ 2 = u ^ (5 / 2 - 3 * b) := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu0.le, ← Real.rpow_natCast u 2,
      ← Real.rpow_add hu0]
    congr 1; push_cast; ring
  have hu_sub : u ^ (5 / 2 - 3 * b) = u * u ^ (3 / 2 - 3 * b) := by
    conv_lhs => rw [show 5 / 2 - 3 * b = 1 + (3 / 2 - 3 * b) by ring, Real.rpow_add hu0,
      Real.rpow_one]
  dsimp [g]
  calc
    u ^ (3 / 2 - 3 * b) * (1 - u) ^ (2 * b - 1) * (1 + u + u ^ 2) ^ (2 * b - 2)
      = u ^ (3 / 2 - 3 * b) * (1 - u) * (1 - u ^ 3) ^ (2 * b - 2) := by
          rw [h1mu_split, hcyc_rpow]; ring
    _ = (u ^ (3 / 2 - 3 * b) - u ^ (5 / 2 - 3 * b)) * (1 - u ^ 3) ^ (2 * b - 1 - 1) := by
          rw [hu_sub, show 2 * b - 1 - 1 = 2 * b - 2 by ring]; ring
    _ = (1 / 3 : ℝ) * ((u ^ 3) ^ (5 / 6 - b - 1) * (1 - u ^ 3) ^ (2 * b - 1 - 1) -
          (u ^ 3) ^ (7 / 6 - b - 1) * (1 - u ^ 3) ^ (2 * b - 1 - 1)) * (3 * u ^ 2) := by
          have h1 : (u ^ 3) ^ (5 / 6 - b - 1) * (1 - u ^ 3) ^ (2 * b - 1 - 1) * (3 * u ^ 2) =
              3 * (u ^ (3 / 2 - 3 * b) * (1 - u ^ 3) ^ (2 * b - 1 - 1)) := by
            linear_combination 3 * (1 - u ^ 3) ^ (2 * b - 1 - 1) * hp1
          have h2 : (u ^ 3) ^ (7 / 6 - b - 1) * (1 - u ^ 3) ^ (2 * b - 1 - 1) * (3 * u ^ 2) =
              3 * (u ^ (5 / 2 - 3 * b) * (1 - u ^ 3) ^ (2 * b - 1 - 1)) := by
            linear_combination 3 * (1 - u ^ 3) ^ (2 * b - 1 - 1) * hp2
          linarith

/-! ### 3. Reflection Formula and Gauss Triplication Simplification -/

/-- Reflection-formula simplification of the Beta difference
`Beta(5/6 - b, 2b - 1) - Beta(7/6 - b, 2b - 1)` on `1/2 < b < 5/6`. -/
theorem gosper_beta_diff_eq {b : ℝ} (hb0 : 1 / 2 < b) (hb1 : b < 5 / 6) :
    ProbabilityTheory.beta (5 / 6 - b) (2 * b - 1) -
        ProbabilityTheory.beta (7 / 6 - b) (2 * b - 1) =
      -(Real.Gamma (2 * b - 1) * Real.Gamma (5 / 6 - b) * Real.Gamma (7 / 6 - b) *
        Real.cos (Real.pi * b) / Real.pi) := by
  have h1 : 0 < b - 1 / 6 := by linarith
  have h2 : 0 < b + 1 / 6 := by linarith
  have hG1_ne : Real.Gamma (b - 1 / 6) ≠ 0 := (Real.Gamma_pos_of_pos h1).ne'
  have hG2_ne : Real.Gamma (b + 1 / 6) ≠ 0 := (Real.Gamma_pos_of_pos h2).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have href1 := Real.Gamma_mul_Gamma_one_sub (b - 1 / 6)
  rw [show 1 - (b - 1 / 6) = 7 / 6 - b by ring] at href1
  have href2 := Real.Gamma_mul_Gamma_one_sub (b + 1 / 6)
  rw [show 1 - (b + 1 / 6) = 5 / 6 - b by ring] at href2
  have hsin1_ne : Real.sin (Real.pi * (b - 1 / 6)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h1)
      (by nlinarith [Real.pi_pos])).ne'
  have hsin2_ne : Real.sin (Real.pi * (b + 1 / 6)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h2)
      (by nlinarith [Real.pi_pos])).ne'
  have hinv1 : (Real.Gamma (b - 1 / 6))⁻¹ =
      Real.Gamma (7 / 6 - b) * Real.sin (Real.pi * (b - 1 / 6)) / Real.pi := by
    rw [eq_div_iff hsin1_ne] at href1
    apply mul_left_cancel₀ hG1_ne
    rw [mul_inv_cancel₀ hG1_ne, ← mul_div_assoc, eq_div_iff hpi_ne]
    linear_combination -href1
  have hinv2 : (Real.Gamma (b + 1 / 6))⁻¹ =
      Real.Gamma (5 / 6 - b) * Real.sin (Real.pi * (b + 1 / 6)) / Real.pi := by
    rw [eq_div_iff hsin2_ne] at href2
    apply mul_left_cancel₀ hG2_ne
    rw [mul_inv_cancel₀ hG2_ne, ← mul_div_assoc, eq_div_iff hpi_ne]
    linear_combination -href2
  have htrig : Real.sin (Real.pi * (b - 1 / 6)) - Real.sin (Real.pi * (b + 1 / 6)) =
      -Real.cos (Real.pi * b) := by
    rw [show Real.pi * (b - 1 / 6) = Real.pi * b - Real.pi / 6 by ring,
      show Real.pi * (b + 1 / 6) = Real.pi * b + Real.pi / 6 by ring,
      Real.sin_sub, Real.sin_add, Real.sin_pi_div_six]
    ring
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta,
    show 5 / 6 - b + (2 * b - 1) = b - 1 / 6 by ring,
    show 7 / 6 - b + (2 * b - 1) = b + 1 / 6 by ring,
    div_eq_mul_inv (Real.Gamma (5 / 6 - b) * _),
    div_eq_mul_inv (Real.Gamma (7 / 6 - b) * _), hinv1, hinv2]
  have hcomb : Real.Gamma (5 / 6 - b) * Real.Gamma (2 * b - 1) *
        (Real.Gamma (7 / 6 - b) * Real.sin (Real.pi * (b - 1 / 6)) / Real.pi) -
      Real.Gamma (7 / 6 - b) * Real.Gamma (2 * b - 1) *
        (Real.Gamma (5 / 6 - b) * Real.sin (Real.pi * (b + 1 / 6)) / Real.pi) =
      Real.Gamma (2 * b - 1) * Real.Gamma (5 / 6 - b) * Real.Gamma (7 / 6 - b) *
        (Real.sin (Real.pi * (b - 1 / 6)) - Real.sin (Real.pi * (b + 1 / 6))) / Real.pi := by ring
  rw [hcomb, htrig]
  ring

private def triplingGamma (s : ℝ) : ℝ :=
  Real.Gamma (s / 3) * Real.Gamma (s / 3 + 1 / 3) * Real.Gamma (s / 3 + 2 / 3) *
    (3 : ℝ) ^ (s - 1 / 2) / (2 * Real.pi)

private lemma triplingGamma_add_one {s : ℝ} (hs : s ≠ 0) :
    triplingGamma (s + 1) = s * triplingGamma s := by
  have hs3 : s / 3 ≠ 0 := div_ne_zero hs (by norm_num)
  dsimp [triplingGamma]
  rw [show (s + 1) / 3 + 2 / 3 = s / 3 + 1 by ring,
    show (s + 1) / 3 + 1 / 3 = s / 3 + 2 / 3 by ring,
    show (s + 1) / 3 = s / 3 + 1 / 3 by ring,
    show s + 1 - 1 / 2 = (s - 1 / 2) + 1 by ring,
    Real.Gamma_add_one hs3, Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  ring

private lemma triplingGamma_one : triplingGamma 1 = 1 := by
  dsimp [triplingGamma]
  rw [show (1 : ℝ) / 3 + 1 / 3 = 2 / 3 by norm_num,
    show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    Real.Gamma_one, mul_one, ← Real.sqrt_eq_rpow]
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring,
    Real.sin_pi_div_three] at href
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [href]
  field_simp [hpi, hs3]

private lemma log_triplingGamma_eq :
    EqOn (Real.log ∘ triplingGamma)
      (fun s ↦ Real.log (Real.Gamma (s / 3)) + Real.log (Real.Gamma (s / 3 + 1 / 3)) +
        Real.log (Real.Gamma (s / 3 + 2 / 3)) + s * Real.log 3 -
        Real.log ((3 : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.pi)))
      (Ioi 0) := by
  intro s hs
  have h1 : Real.Gamma (s / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hs.out])).ne'
  have h2 : Real.Gamma (s / 3 + 1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hs.out])).ne'
  have h3 : Real.Gamma (s / 3 + 2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hs.out])).ne'
  have h4 : (3 : ℝ) ^ (s - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h5 : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h6 : (3 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  rw [Function.comp_apply, triplingGamma,
    Real.log_div (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) h5,
    Real.log_mul (mul_ne_zero (mul_ne_zero h1 h2) h3) h4,
    Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2,
    Real.log_rpow (by norm_num : (0 : ℝ) < 3), Real.log_mul h6 h5,
    Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
  ring

private lemma triplingGamma_log_convex_Ioi :
    ConvexOn ℝ (Ioi (0 : ℝ)) (Real.log ∘ triplingGamma) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ Ioi (0 : ℝ) := (convex_Ioi 0) hx hy ha hb hab
  rw [log_triplingGamma_eq hxy, log_triplingGamma_eq hx, log_triplingGamma_eq hy]
  simp only [smul_eq_mul]
  have hc0 := Real.convexOn_log_Gamma.2
    (mem_Ioi.mpr (by linarith [hx.out] : (0 : ℝ) < x / 3))
    (mem_Ioi.mpr (by linarith [hy.out] : (0 : ℝ) < y / 3)) ha hb hab
  have hc1 := Real.convexOn_log_Gamma.2
    (mem_Ioi.mpr (by linarith [hx.out] : (0 : ℝ) < x / 3 + 1 / 3))
    (mem_Ioi.mpr (by linarith [hy.out] : (0 : ℝ) < y / 3 + 1 / 3)) ha hb hab
  have hc2 := Real.convexOn_log_Gamma.2
    (mem_Ioi.mpr (by linarith [hx.out] : (0 : ℝ) < x / 3 + 2 / 3))
    (mem_Ioi.mpr (by linarith [hy.out] : (0 : ℝ) < y / 3 + 2 / 3)) ha hb hab
  simp only [Function.comp_apply, smul_eq_mul] at hc0 hc1 hc2
  rw [show a * (x / 3) + b * (y / 3) = (a * x + b * y) / 3 by ring] at hc0
  rw [show a * (x / 3 + 1 / 3) + b * (y / 3 + 1 / 3) = (a * x + b * y) / 3 + 1 / 3 by
    linear_combination (1 / 3 : ℝ) * hab] at hc1
  rw [show a * (x / 3 + 2 / 3) + b * (y / 3 + 2 / 3) = (a * x + b * y) / 3 + 2 / 3 by
    linear_combination (2 / 3 : ℝ) * hab] at hc2
  have hlin3 : (a * x + b * y) * Real.log 3 = a * (x * Real.log 3) + b * (y * Real.log 3) := by
    ring
  have hconst : (a + b) * Real.log ((3 : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.pi)) =
      Real.log ((3 : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.pi)) := by rw [hab, one_mul]
  linarith

private lemma gamma_mul_three_eq_of_pos {x : ℝ} (hx : 0 < x) :
    Real.Gamma (3 * x) =
      (3 : ℝ) ^ (3 * x - 1 / 2) / (2 * Real.pi) *
        Real.Gamma x * Real.Gamma (x + 1 / 3) * Real.Gamma (x + 2 / 3) := by
  have heq : triplingGamma (3 * x) = Real.Gamma (3 * x) :=
    Real.eq_Gamma_of_log_convex triplingGamma_log_convex_Ioi
      (fun {y} hy ↦ triplingGamma_add_one hy.ne')
      (fun {y} hy ↦ by
        dsimp [triplingGamma]
        have hy1 : 0 < y / 3 := by linarith
        have hy2 : 0 < y / 3 + 1 / 3 := by linarith
        have hy3 : 0 < y / 3 + 2 / 3 := by linarith
        have hG1 := Real.Gamma_pos_of_pos hy1
        have hG2 := Real.Gamma_pos_of_pos hy2
        have hG3 := Real.Gamma_pos_of_pos hy3
        have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (y - 1 / 2)
        have hpi := Real.pi_pos
        positivity)
      triplingGamma_one (mul_pos (by norm_num : (0 : ℝ) < 3) hx)
  rw [← heq]
  dsimp [triplingGamma]
  rw [show 3 * x / 3 = x by ring]
  ring

/-- Gosper's ${}_2F_1(1/4)$-identity on the Beta-integral convergence window `1/2 < b < 5/6`. -/
theorem gosper_hypergeometric_quarter_of_mem_Ioo {b : ℝ} (hb0 : 1 / 2 < b) (hb1 : b < 5 / 6) :
    ₂F₁ (1 / 2 : ℝ) b (5 / 2 - 2 * b) (1 / 4) =
      ((2 : ℝ) ^ (2 * b) * Real.sqrt Real.pi / 3) *
        (Real.Gamma (5 / 2 - 2 * b) / Real.Gamma (3 / 2 - b) ^ 2) := by
  have hb_pole : ∀ n : ℕ, (5 / 2 - 2 * b) + n ≠ 0 := fun n ↦ by
    have : 0 < 5 / 2 - 2 * b := by linarith
    positivity
  rw [gosper_euler_step hb_pole, gosper_euler_integral_step (by linarith) hb1,
    integral_gosper_subst_four_mul b, integral_cyclotomic_eq_beta_diff hb0 hb1,
    gosper_beta_diff_eq hb0 hb1]
  have htrip := gamma_mul_three_eq_of_pos (x := 5 / 6 - b) (by linarith)
  rw [show 3 * (5 / 6 - b) = 5 / 2 - 3 * b by ring,
    show 5 / 6 - b + 1 / 3 = 7 / 6 - b by ring,
    show 5 / 6 - b + 2 / 3 = 3 / 2 - b by ring,
    show 5 / 2 - 3 * b - 1 / 2 = 2 - 3 * b by ring] at htrip
  have hdupl := Real.Gamma_mul_Gamma_add_half (b - 1 / 2)
  rw [show b - 1 / 2 + 1 / 2 = b by ring,
    show 2 * (b - 1 / 2) = 2 * b - 1 by ring,
    show 1 - (2 * b - 1) = 2 - 2 * b by ring] at hdupl
  have href := Real.Gamma_mul_Gamma_one_sub (b - 1 / 2)
  rw [show 1 - (b - 1 / 2) = 3 / 2 - b by ring,
    show Real.pi * (b - 1 / 2) = Real.pi * b - Real.pi / 2 by ring,
    Real.sin_sub_pi_div_two] at href
  have hG523_ne : Real.Gamma (5 / 2 - 3 * b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGb_ne : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG32b_ne : Real.Gamma (3 / 2 - b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGbmh_ne : Real.Gamma (b - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h3pow_ne : (3 : ℝ) ^ (2 - 3 * b) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hpow34 : (3 / 4 : ℝ) ^ (2 - 3 * b) * (4 : ℝ) ^ (5 / 2 - 3 * b) =
      2 * (3 : ℝ) ^ (2 - 3 * b) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), div_mul_eq_mul_div,
      div_eq_iff (Real.rpow_pos_of_pos (by norm_num) _).ne']
    have h4sqrt : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4 : (4 : ℝ) ^ (5 / 2 - 3 * b) = 2 * (4 : ℝ) ^ (2 - 3 * b) := by
      rw [show 5 / 2 - 3 * b = 1 / 2 + (2 - 3 * b) by ring,
        Real.rpow_add (by norm_num), h4sqrt]
    rw [h4]; ring
  have hpow2 : (2 : ℝ) ^ (2 - 2 * b) * (2 : ℝ) ^ (2 * b) = 4 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 2 - 2 * b + 2 * b = 2 by ring,
      Real.rpow_two]; norm_num
  have hsqrt_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hG56_prod : Real.Gamma (5 / 6 - b) * Real.Gamma (7 / 6 - b) =
      2 * Real.pi * Real.Gamma (5 / 2 - 3 * b) /
        ((3 : ℝ) ^ (2 - 3 * b) * Real.Gamma (3 / 2 - b)) := by
    rw [eq_div_iff (mul_ne_zero h3pow_ne hG32b_ne), htrip]
    have hcancel : 2 * Real.pi * ((3 : ℝ) ^ (2 - 3 * b) / (2 * Real.pi)) =
        (3 : ℝ) ^ (2 - 3 * b) := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hpi_ne)
    linear_combination Real.Gamma (5 / 6 - b) * Real.Gamma (7 / 6 - b) *
      Real.Gamma (3 / 2 - b) * hcancel.symm
  have hG2b1_div : Real.Gamma (2 * b - 1) / Real.Gamma b =
      Real.Gamma (b - 1 / 2) / ((2 : ℝ) ^ (2 - 2 * b) * Real.sqrt Real.pi) := by
    rw [div_eq_div_iff hGb_ne
      (mul_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne' hsqrt_pi_ne)]
    linear_combination -hdupl
  have hcos_ne : -Real.cos (Real.pi * b) ≠ 0 := by
    have hcneg : Real.cos (Real.pi * b) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    linarith
  have hcos_eq : -Real.cos (Real.pi * b) =
      Real.pi / (Real.Gamma (b - 1 / 2) * Real.Gamma (3 / 2 - b)) := by
    rw [eq_div_iff hcos_ne] at href
    rw [eq_div_iff (mul_ne_zero hGbmh_ne hG32b_ne)]
    linear_combination href
  calc
    (3 / 4 : ℝ) ^ (2 - 3 * b) *
        (Real.Gamma (5 / 2 - 2 * b) / (Real.Gamma (5 / 2 - 3 * b) * Real.Gamma b) *
          ((4 : ℝ) ^ (5 / 2 - 3 * b) *
            ((1 / 3 : ℝ) *
              -(Real.Gamma (2 * b - 1) * Real.Gamma (5 / 6 - b) * Real.Gamma (7 / 6 - b) *
                Real.cos (Real.pi * b) / Real.pi))))
      = ((3 / 4 : ℝ) ^ (2 - 3 * b) * (4 : ℝ) ^ (5 / 2 - 3 * b)) *
          (Real.Gamma (5 / 2 - 2 * b) / (3 * Real.Gamma (5 / 2 - 3 * b) * Real.pi)) *
          (Real.Gamma (5 / 6 - b) * Real.Gamma (7 / 6 - b)) *
          (Real.Gamma (2 * b - 1) / Real.Gamma b) * (-Real.cos (Real.pi * b)) := by ring
    _ = (2 * (3 : ℝ) ^ (2 - 3 * b)) *
          (Real.Gamma (5 / 2 - 2 * b) / (3 * Real.Gamma (5 / 2 - 3 * b) * Real.pi)) *
          (2 * Real.pi * Real.Gamma (5 / 2 - 3 * b) /
            ((3 : ℝ) ^ (2 - 3 * b) * Real.Gamma (3 / 2 - b))) *
          (Real.Gamma (b - 1 / 2) / ((2 : ℝ) ^ (2 - 2 * b) * Real.sqrt Real.pi)) *
          (Real.pi / (Real.Gamma (b - 1 / 2) * Real.Gamma (3 / 2 - b))) := by
        rw [hpow34, hG56_prod, hG2b1_div, hcos_eq]
    _ = ((2 : ℝ) ^ (2 * b) * Real.sqrt Real.pi / 3) *
          (Real.Gamma (5 / 2 - 2 * b) / Real.Gamma (3 / 2 - b) ^ 2) := by
        have h2pow_ne : (2 : ℝ) ^ (2 - 2 * b) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        set G522 := Real.Gamma (5 / 2 - 2 * b)
        set G523 := Real.Gamma (5 / 2 - 3 * b)
        set G32 := Real.Gamma (3 / 2 - b)
        set Gbmh := Real.Gamma (b - 1 / 2)
        set p3 := (3 : ℝ) ^ (2 - 3 * b)
        set p2a := (2 : ℝ) ^ (2 - 2 * b)
        set p2b := (2 : ℝ) ^ (2 * b)
        set sp := Real.sqrt Real.pi
        field_simp [h3pow_ne, hG523_ne, hpi_ne, hG32b_ne, h2pow_ne, hsqrt_pi_ne, hGbmh_ne]
        linear_combination G522 * Real.pi * hpow2.symm + G522 * p2a * p2b * hsqrt_sq.symm

end Papers.arxiv_2604_04799

end
