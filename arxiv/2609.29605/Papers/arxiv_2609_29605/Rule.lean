module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puyu Zeng, "A summation rule for the
   four-coupling beta function of four-dimensional nonplanar Euclidean scalar $φ^{4}$ theory
   under factorial coefficient bounds, and a domain on which the summed beta function is well
   defined", arXiv:2609.29605 (v1), https://arxiv.org/abs/2609.29605. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2609_29605.Elementary
public import Papers.arxiv_2609_29605.Prelim
public import Papers.arxiv_2609_29605.RuleBase

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Properties of the Cut Borel--Laplace Summation Rule (`arXiv:2609.29605v1`)

Formalization of Proposition `prop:rule` and Remark `rem:tradeoff` (Section 4) of Puyu Zeng,
*"A summation rule for the four-coupling beta function of four-dimensional nonplanar Euclidean
scalar $\varphi^{4}$ theory under factorial coefficient bounds, and a domain on which the summed
beta function is well defined"* (`arXiv:2609.29605v1`), re-exporting `RuleBase`, under standard
Lean axioms:

- **Integrability and quadratic bound**: `abs_borelIntegrand_le`, `continuousOn_borelIntegrand`,
  `intervalIntegrable_borelIntegrand`, `abs_summationRule_le`.
- **Series and Poisson expectation representations**:
  `summable_abs_regularizedGamma_mul_homogPartReal`, `summable_regularizedGamma_mul_homogPartReal`,
  `sum_abs_regularizedGamma_mul_homogPartReal_le`, `hasSum_summationRule`,
  `hasSum_summationRule_poissonTailWeight`, `summationRule_eq_tsum`,
  `hasSum_summationRule_poisson`, `summationRule_eq_poisson_expectation`.
- **Linearity on polydisc-admissible families**: `summationRule_add`,
  `summationRule_smul_uncond`, `summationRule_smul`, `IsPolydiscAdmissible`,
  `admissibleCoeffSubmodule`, `summationRule_add_of_polydiscAdmissible`,
  `summationRuleLinearMap`.
- **Single-monomial tradeoff**: `singleMonomialBeta`, `isAdmissibleCoeff_singleMonomialBeta`,
  `homogPartReal_singleMonomialBeta`, `summationRule_singleMonomialBeta`,
  `summationRule_singleMonomialBeta_lt`, `summationRule_singleMonomialBeta_ne`.
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Topology
open scoped ENNReal Interval NNReal

namespace Papers.arxiv_2609_29605

/-! ### Proposition `prop:rule`: Well-Definedness, Poisson Form, Linearity, and Tradeoff -/

section PropRule

/-- On $[0, T(\mathbf{c})]$, $C \|\mathbf{c}\|_\infty \tau \le \vartheta$. -/
theorem mul_norm_mul_le_theta_of_mem_Icc {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ : 0 ≤ θ) (c : Fin 4 → ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 (cutHeight C k θ c)) :
    C * ‖c‖ * τ ≤ θ :=
  (mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg hC.le (norm_nonneg c))).trans
    (mul_norm_mul_cutHeight_le hC hk hθ c)

/-- Pointwise bound $|\text{integrand}(\tau)| \le 10 \Lambda(\vartheta) C \|\mathbf{c}\|_\infty^2
\tau e^{-\tau}$ for $\tau \in [0, T(\mathbf{c})]$. -/
theorem abs_borelIntegrand_le {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 (cutHeight C k θ c)) :
    |borelIntegrand β c τ| ≤
      10 * lambdaMajorant θ * C * ‖c‖ ^ 2 * τ * Real.exp (-τ) := by
  by_cases hτ0 : τ = 0
  · subst hτ0; simp
  · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
    have hτθ : C * ‖c‖ * ‖(τ : ℂ)‖ ≤ θ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hτ.1]
      exact mul_norm_mul_le_theta_of_mem_Icc hC hk hθ₀.le c hτ
    have hrad := norm_borelTransform_radial_le hC hβ c (τ : ℂ) hθ₀.le hθ₁ hτθ
    rw [← ofRealPi_smul τ c, Complex.norm_real, Real.norm_of_nonneg hτ.1] at hrad
    have hre := (Complex.abs_re_le_norm _).trans hrad
    rw [borelIntegrand_def, abs_div, abs_mul, abs_of_pos (Real.exp_pos (-τ)),
      abs_of_pos hτ_pos]
    calc
      Real.exp (-τ) * |(borelTransform β (ofRealPi (τ • c))).re| / τ
          ≤ Real.exp (-τ) * (10 * lambdaMajorant θ * C * ‖c‖ ^ 2 * τ ^ 2) / τ := by gcongr
      _ = 10 * lambdaMajorant θ * C * ‖c‖ ^ 2 * τ * Real.exp (-τ) := by
            field_simp [hτ_pos.ne']

/-- Continuity of `borelIntegrand β c` on $[0, T(\mathbf{c})]$. -/
theorem continuousOn_borelIntegrand {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) :
    ContinuousOn (borelIntegrand β c) (Set.Icc 0 (cutHeight C k θ c)) := by
  intro τ hτ
  by_cases hτ0 : τ = 0
  · subst hτ0
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let M : ℝ := 10 * lambdaMajorant θ * C * ‖c‖ ^ 2
    have hM_nn : 0 ≤ M := by have := lambdaMajorant_nonneg hθ₀.le hθ₁; positivity
    have hcont0 : Continuous fun s : ℝ ↦ M * s * Real.exp (-s) :=
      (continuous_const.mul continuous_id).mul (Real.continuous_exp.comp continuous_neg)
    have htend : Filter.Tendsto (fun s : ℝ ↦ M * s * Real.exp (-s)) (𝓝 0) (𝓝 0) := by
      simpa using hcont0.tendsto 0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp htend ε hε)
    refine ⟨δ, hδ, fun s hs_mem hs_dist ↦ ?_⟩
    rw [borelIntegrand_zero_right, Real.dist_eq, sub_zero]
    have h1 := hball hs_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity [hs_mem.1])] at h1
    exact (abs_borelIntegrand_le hC hk hθ₀ hθ₁ hβ c hs_mem).trans_lt h1
  · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
    let U : Set ℝ := {s : ℝ | 0 < s ∧ C * ‖c‖ * s < 1}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const continuous_id |>.inter
        (isOpen_lt (continuous_const.mul continuous_id) continuous_const)
    have hτU : τ ∈ U :=
      ⟨hτ_pos, (mul_norm_mul_le_theta_of_mem_Icc hC hk hθ₀.le c hτ).trans_lt hθ₁⟩
    have hmaps : Set.MapsTo (fun s : ℝ ↦ (s : ℂ) • ofRealPi c) U (polydisc C) := by
      intro s hs
      rw [mem_polydisc_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1.le,
        norm_ofRealPi, lt_div_iff₀' hC]
      have hmul : C * ‖c‖ * s < 1 := hs.2
      linarith
    have h1 : ContinuousOn (fun s : ℝ ↦ borelTransform β (ofRealPi (s • c))) U := by
      have hcomp0 : ContinuousOn (fun s : ℝ ↦ borelTransform β ((s : ℂ) • ofRealPi c)) U :=
        (borelTransform_differentiableOn hC hβ).continuousOn.comp
          (Complex.continuous_ofReal.smul continuous_const).continuousOn hmaps
      simpa only [ofRealPi_smul] using hcomp0
    have hre : ContinuousOn (fun s : ℝ ↦ (borelTransform β (ofRealPi (s • c))).re) U :=
      Complex.continuous_re.continuousOn.comp h1 (fun _ _ ↦ Set.mem_univ _)
    have hcomp : ContinuousOn
        (fun s : ℝ ↦ Real.exp (-s) * (borelTransform β (ofRealPi (s • c))).re / s) U :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.mul hre).div
        continuousOn_id fun _ hs ↦ hs.1.ne'
    have hcontAt : ContinuousAt (borelIntegrand β c) τ := by
      rw [show borelIntegrand β c =
        fun s : ℝ ↦ Real.exp (-s) * (borelTransform β (ofRealPi (s • c))).re / s from
        funext (borelIntegrand_def β c)]
      exact hcomp.continuousAt (hU_open.mem_nhds hτU)
    exact hcontAt.continuousWithinAt

/-- Interval integrability of `borelIntegrand β c` on $[0, T(\mathbf{c})]$. -/
theorem intervalIntegrable_borelIntegrand {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) :
    IntervalIntegrable (borelIntegrand β c) MeasureTheory.volume 0 (cutHeight C k θ c) :=
  (continuousOn_borelIntegrand hC hk hθ₀ hθ₁ hβ c).intervalIntegrable_of_Icc
    (cutHeight_nonneg hC.le k hθ₀.le c)

private lemma integral_id_mul_exp_neg (T : ℝ) :
    (∫ τ in (0 : ℝ)..T, τ * Real.exp (-τ)) = 1 - (T + 1) * Real.exp (-T) := by
  have hF : ∀ τ ∈ Set.uIcc 0 T,
      HasDerivAt (fun s : ℝ ↦ -(s + 1) * Real.exp (-s)) (τ * Real.exp (-τ)) τ := by
    intro τ _
    have hm := (((hasDerivAt_id τ).add_const 1).neg).mul ((hasDerivAt_neg τ).exp)
    have hderiv : (-1 : ℝ) * Real.exp (-τ) + -(τ + 1) * (Real.exp (-τ) * -1) =
        τ * Real.exp (-τ) := by ring
    exact hderiv ▸ hm
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_id.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 T)
  rw [hint]; simp; ring

/-- Proposition `prop:rule(i)`: global quadratic bound
$|\mathcal{S} B(\mathbf{c})| \le 10 \Lambda(\vartheta) C \|\mathbf{c}\|_\infty^2$ for all
$\mathbf{c} \in \mathbb{R}^4$. -/
theorem abs_summationRule_le {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) :
    |summationRule C k θ β c| ≤ 10 * lambdaMajorant θ * C * ‖c‖ ^ 2 := by
  rw [summationRule_eq_integral C hk θ β c]
  set T : ℝ := cutHeight C k θ c
  have hT_nn : 0 ≤ T := cutHeight_nonneg hC.le k hθ₀.le c
  let M : ℝ := 10 * lambdaMajorant θ * C * ‖c‖ ^ 2
  have hM_nn : 0 ≤ M := by have := lambdaMajorant_nonneg hθ₀.le hθ₁; positivity
  have hint_le : (∫ τ in (0 : ℝ)..T, |borelIntegrand β c τ|) ≤
      ∫ τ in (0 : ℝ)..T, M * (τ * Real.exp (-τ)) :=
    intervalIntegral.integral_mono_on hT_nn
      (intervalIntegrable_borelIntegrand hC hk hθ₀ hθ₁ hβ c).norm
      ((continuous_const.mul (continuous_id.mul
        (Real.continuous_exp.comp continuous_neg))).intervalIntegrable 0 T)
      fun τ hτ ↦ (abs_borelIntegrand_le hC hk hθ₀ hθ₁ hβ c hτ).trans_eq (by dsimp [M]; ring)
  have htail_le : (∫ τ in (0 : ℝ)..T, τ * Real.exp (-τ)) ≤ 1 := by
    rw [integral_id_mul_exp_neg T]
    linarith [show 0 ≤ (T + 1) * Real.exp (-T) by positivity]
  calc
    |∫ τ in (0 : ℝ)..T, borelIntegrand β c τ|
        ≤ ∫ τ in (0 : ℝ)..T, |borelIntegrand β c τ| := by
          simpa [Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_integral_norm hT_nn
              (f := borelIntegrand β c) (μ := MeasureTheory.volume))
    _ ≤ ∫ τ in (0 : ℝ)..T, M * (τ * Real.exp (-τ)) := hint_le
    _ = M * ∫ τ in (0 : ℝ)..T, τ * Real.exp (-τ) := intervalIntegral.integral_const_mul _ _
    _ ≤ M * 1 := mul_le_mul_of_nonneg_left htail_le hM_nn
    _ = 10 * lambdaMajorant θ * C * ‖c‖ ^ 2 := by simp [M]

private lemma summable_choose_ge_two_div {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    Summable (fun p : {p : ℕ // 2 ≤ p} ↦
      (Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ p.1 / (p.1 : ℝ)) := by
  let e : {p : ℕ // 1 < p} ≃ {p : ℕ // 2 ≤ p} :=
    { toFun := fun p ↦ ⟨p.1, by omega⟩, invFun := fun p ↦ ⟨p.1, by omega⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  have hbase : Summable (fun p : {p : ℕ // 2 ≤ p} ↦
      θ * ((Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ (p.1 - 1))) :=
    (e.summable_iff (f := fun p : {p : ℕ // 2 ≤ p} ↦
      θ * ((Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ (p.1 - 1)))).mp
      ((summable_choose_add_three_mul_pow_gt 1 hθ₀.le hθ₁).mul_left θ)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hbase
  have hp2 := p.2
  have hp_ge1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ p.1)
  have hpow : θ ^ p.1 = θ * θ ^ (p.1 - 1) := by
    conv_lhs => rw [show p.1 = (p.1 - 1) + 1 by omega, pow_succ']
  rw [hpow, div_eq_mul_inv]
  calc
    (Nat.choose (p.1 + 3) 3 : ℝ) * (θ * θ ^ (p.1 - 1)) * (p.1 : ℝ)⁻¹
        ≤ (Nat.choose (p.1 + 3) 3 : ℝ) * (θ * θ ^ (p.1 - 1)) * 1 := by
          gcongr; exact inv_le_one_of_one_le₀ hp_ge1
    _ = θ * ((Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ (p.1 - 1)) := by ring

private lemma abs_regularizedGamma_mul_homogPartReal_le {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) (p : {p : ℕ // 2 ≤ p}) :
    TauCeti.regularizedGamma (p.1 : ℝ) (cutHeight C k θ c) * |homogPartReal β p.1 c| ≤
      (1 / C) * ((Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ p.1 / (p.1 : ℝ)) := by
  by_cases hc : c = 0
  · subst hc
    simp only [cutHeight_zero C hk θ, TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl,
      zero_mul]
    positivity
  · set T : ℝ := cutHeight C k θ c
    have hT : 0 < T := cutHeight_pos hC hk hθ₀ hc
    have hp := p.2
    have hP_le : TauCeti.regularizedGamma (p.1 : ℝ) T ≤ T ^ p.1 / (p.1.factorial : ℝ) :=
      (regularizedGamma_nat_le_min (by omega) hT).trans (min_le_right _ _)
    have hfac : (p.1.factorial : ℝ) = (p.1 : ℝ) * ((p.1 - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
    have hpowC : C ^ p.1 = C * C ^ (p.1 - 1) := by
      conv_lhs => rw [show p.1 = (p.1 - 1) + 1 by omega, pow_succ']
    have hprod_eq : (T ^ p.1 / (p.1.factorial : ℝ)) *
        (((p.1 - 1).factorial : ℝ) * C ^ (p.1 - 1) *
          (Nat.choose (p.1 + 3) 3 : ℝ) * ‖c‖ ^ p.1) =
        (1 / C) * ((Nat.choose (p.1 + 3) 3 : ℝ) * (C * ‖c‖ * T) ^ p.1 / (p.1 : ℝ)) := by
      have hfac_ne : ((p.1 - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp_ne : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hfac, mul_pow, mul_pow, hpowC]; field_simp [hC.ne', hfac_ne, hp_ne]
    have hxT_le : C * ‖c‖ * T ≤ θ := mul_norm_mul_cutHeight_le hC hk hθ₀.le c
    calc
      TauCeti.regularizedGamma (p.1 : ℝ) T * |homogPartReal β p.1 c|
          ≤ (T ^ p.1 / (p.1.factorial : ℝ)) *
              (((p.1 - 1).factorial : ℝ) * C ^ (p.1 - 1) *
                (Nat.choose (p.1 + 3) 3 : ℝ) * ‖c‖ ^ p.1) :=
            mul_le_mul hP_le (abs_homogPartReal_le hβ hp c) (abs_nonneg _)
              (div_nonneg (pow_nonneg hT.le _) (Nat.cast_nonneg _))
      _ = (1 / C) * ((Nat.choose (p.1 + 3) 3 : ℝ) * (C * ‖c‖ * T) ^ p.1 / (p.1 : ℝ)) := hprod_eq
      _ ≤ (1 / C) * ((Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ p.1 / (p.1 : ℝ)) := by
            have hpow_le : (C * ‖c‖ * T) ^ p.1 ≤ θ ^ p.1 :=
              pow_le_pow_left₀ (by positivity [hT.le]) hxT_le _
            gcongr

/-- Absolute summability of $\sum_{p \ge 2} P(p, T(\mathbf{c})) |b_p(\mathbf{c})|$ for all
$\mathbf{c} \in \mathbb{R}^4$. -/
theorem summable_abs_regularizedGamma_mul_homogPartReal {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) :
    Summable (fun p : {p : ℕ // 2 ≤ p} ↦
      TauCeti.regularizedGamma (p.1 : ℝ) (cutHeight C k θ c) * |homogPartReal β p.1 c|) :=
  Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (TauCeti.regularizedGamma_nonneg (p.1 : ℝ) (cutHeight C k θ c))
      (abs_nonneg _))
    (abs_regularizedGamma_mul_homogPartReal_le hC hk hθ₀ hβ c)
    ((summable_choose_ge_two_div hθ₀ hθ₁).mul_left (1 / C))

/-- Summability of $\sum_{p \ge 2} P(p, T(\mathbf{c})) b_p(\mathbf{c})$ for all
$\mathbf{c} \in \mathbb{R}^4$. -/
theorem summable_regularizedGamma_mul_homogPartReal {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) :
    Summable (fun p : {p : ℕ // 2 ≤ p} ↦
      TauCeti.regularizedGamma (p.1 : ℝ) (cutHeight C k θ c) * homogPartReal β p.1 c) := by
  refine Summable.of_norm ?_
  refine (summable_abs_regularizedGamma_mul_homogPartReal hC hk hθ₀ hθ₁ hβ c).congr fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (TauCeti.regularizedGamma_nonneg (p.1 : ℝ) (cutHeight C k θ c))]

/-- Majorant bound $\sum_{p \ge 2} P(p, T(\mathbf{c})) |b_p(\mathbf{c})| \le
\frac{1}{C} \sum_{p \ge 2} \binom{p+3}{3} \frac{\vartheta^p}{p}$. -/
theorem sum_abs_regularizedGamma_mul_homogPartReal_le {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) :
    (∑' p : {p : ℕ // 2 ≤ p},
        TauCeti.regularizedGamma (p.1 : ℝ) (cutHeight C k θ c) * |homogPartReal β p.1 c|) ≤
      (1 / C) * ∑' p : {p : ℕ // 2 ≤ p},
        (Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ p.1 / (p.1 : ℝ) := by
  rw [← tsum_mul_left]
  exact (summable_abs_regularizedGamma_mul_homogPartReal hC hk hθ₀ hθ₁ hβ c).tsum_le_tsum
    (abs_regularizedGamma_mul_homogPartReal_le hC hk hθ₀ hβ c)
    ((summable_choose_ge_two_div hθ₀ hθ₁).mul_left (1 / C))

/-- Pointwise term bound for the Borel--Laplace integrand series on $[0, T(\mathbf{c})]$. -/
theorem abs_borelTermReal_le {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) {p : ℕ} (hp2 : 2 ≤ p) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 (cutHeight C k θ c)) :
    |Real.exp (-τ) * τ ^ (p - 1) * homogPartReal β p c / ((p - 1).factorial : ℝ)| ≤
      ‖c‖ * ((Nat.choose (p + 3) 3 : ℝ) * θ ^ (p - 1)) := by
  have hfac_pos : (0 : ℝ) < ((p - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow : ‖c‖ ^ p = ‖c‖ * ‖c‖ ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  have hexp1 : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hτ.1])
  have hw_le : C * ‖c‖ * τ ≤ θ := mul_norm_mul_le_theta_of_mem_Icc hC hk hθ₀.le c hτ
  have hmul_le : Real.exp (-τ) * τ ^ (p - 1) * |homogPartReal β p c| ≤
      1 * τ ^ (p - 1) * (((p - 1).factorial : ℝ) * C ^ (p - 1) *
        (Nat.choose (p + 3) 3 : ℝ) * ‖c‖ ^ p) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hexp1 (pow_nonneg hτ.1 _))
      (abs_homogPartReal_le hβ hp2 c) (abs_nonneg _) (by positivity [hτ.1])
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-τ)),
    abs_of_nonneg (pow_nonneg hτ.1 _), abs_of_pos hfac_pos]
  calc
    Real.exp (-τ) * τ ^ (p - 1) * |homogPartReal β p c| / ((p - 1).factorial : ℝ)
        ≤ (1 * τ ^ (p - 1) * (((p - 1).factorial : ℝ) * C ^ (p - 1) *
            (Nat.choose (p + 3) 3 : ℝ) * ‖c‖ ^ p)) / ((p - 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right hmul_le hfac_pos.le
    _ = ‖c‖ * ((Nat.choose (p + 3) 3 : ℝ) * (C * ‖c‖ * τ) ^ (p - 1)) := by
          rw [hpow, mul_pow, mul_pow]
          have hne : ((p - 1).factorial : ℝ) ≠ 0 := hfac_pos.ne'
          rw [show 1 * τ ^ (p - 1) * (((p - 1).factorial : ℝ) * C ^ (p - 1) *
              (Nat.choose (p + 3) 3 : ℝ) * (‖c‖ * ‖c‖ ^ (p - 1))) =
              (‖c‖ * ((Nat.choose (p + 3) 3 : ℝ) *
                (C ^ (p - 1) * ‖c‖ ^ (p - 1) * τ ^ (p - 1)))) *
                ((p - 1).factorial : ℝ) by ring,
            mul_div_cancel_right₀ _ hne]
    _ ≤ ‖c‖ * ((Nat.choose (p + 3) 3 : ℝ) * θ ^ (p - 1)) := by
          have hpow_le : (C * ‖c‖ * τ) ^ (p - 1) ≤ θ ^ (p - 1) :=
            pow_le_pow_left₀ (by positivity [hτ.1]) hw_le _
          gcongr

private lemma hasSum_integral_mul_div {ι : Type*} [Countable ι] (T : ℝ) (hT_nn : 0 ≤ T)
    (deg : ι → ℕ) (num den : ι → ℝ) (bound : ι → ℝ)
    (h_pt : ∀ i τ, τ ∈ Set.Icc 0 T → |Real.exp (-τ) * τ ^ deg i * num i / den i| ≤ bound i)
    (hsum_bound : Summable bound) :
    HasSum (fun i ↦ (∫ τ in (0 : ℝ)..T, Real.exp (-τ) * τ ^ deg i) * num i / den i)
      (∫ τ in (0 : ℝ)..T, ∑' i, Real.exp (-τ) * τ ^ deg i * num i / den i) := by
  have hhas := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := T)
    (F := fun i τ ↦ Real.exp (-τ) * τ ^ deg i * num i / den i)
    (fun i _ ↦ bound i)
    (fun i ↦ (((Real.continuous_exp.comp continuous_neg).mul
      (continuous_pow (deg i))).mul_const _).div_const _ |>.aestronglyMeasurable)
    (fun i ↦ Filter.Eventually.of_forall fun τ hτ ↦ by
      rw [Set.uIoc_of_le hT_nn] at hτ
      exact (Real.norm_eq_abs _).trans_le (h_pt i τ ⟨hτ.1.le, hτ.2⟩))
    (Filter.Eventually.of_forall fun _ _ ↦ hsum_bound)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun τ hτ ↦ by
      rw [Set.uIoc_of_le hT_nn] at hτ
      exact (Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun i ↦ (Real.norm_eq_abs _).trans_le (h_pt i τ ⟨hτ.1.le, hτ.2⟩))
        hsum_bound)).hasSum)
  refine hhas.congr_fun fun i ↦ ?_
  have hrew : (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ deg i * num i / den i) =
      fun τ : ℝ ↦ (Real.exp (-τ) * τ ^ deg i) * (num i / den i) := by
    ext τ; ring
  rw [hrew, intervalIntegral.integral_mul_const (num i / den i)
    (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ deg i)]
  ring

/-- Dominated-convergence integration of filtered Borel--Laplace series over
$[0, T(\mathbf{c})]$. -/
theorem hasSum_integral_borelTerm_of_pred {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) (P : ℕ → Prop) :
    HasSum (fun p : {p : ℕ // 2 ≤ p ∧ P p} ↦
        TauCeti.regularizedGamma (p.1 : ℝ) (cutHeight C k θ c) * homogPartReal β p.1 c)
      (∫ τ in (0 : ℝ)..cutHeight C k θ c, ∑' p : {p : ℕ // 2 ≤ p ∧ P p},
        Real.exp (-τ) * τ ^ (p.1 - 1) * homogPartReal β p.1 c /
          ((p.1 - 1).factorial : ℝ)) := by
  let ι : {p : ℕ // 2 ≤ p ∧ P p} → {p : ℕ // 1 < p} := fun p ↦ ⟨p.1, by have := p.2.1; omega⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hsum_bound : Summable (fun p : {p : ℕ // 2 ≤ p ∧ P p} ↦
      ‖c‖ * ((Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ (p.1 - 1))) :=
    (((summable_choose_add_three_mul_pow_gt 1 hθ₀.le hθ₁).mul_left ‖c‖).comp_injective hι).congr
      fun _ ↦ rfl
  have h_pt : ∀ (p : {p : ℕ // 2 ≤ p ∧ P p}) τ, τ ∈ Set.Icc 0 (cutHeight C k θ c) →
      |Real.exp (-τ) * τ ^ (p.1 - 1) * homogPartReal β p.1 c / ((p.1 - 1).factorial : ℝ)| ≤
        ‖c‖ * ((Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ (p.1 - 1)) :=
    fun p τ hτ ↦ abs_borelTermReal_le hC hk hθ₀ hβ c p.2.1 hτ
  have hT_nn : 0 ≤ cutHeight C k θ c := cutHeight_nonneg hC.le k hθ₀.le c
  generalize cutHeight C k θ c = T at h_pt hT_nn ⊢
  exact (hasSum_integral_mul_div T hT_nn
    (fun p : {p : ℕ // 2 ≤ p ∧ P p} ↦ p.1 - 1)
    (fun p : {p : ℕ // 2 ≤ p ∧ P p} ↦ homogPartReal β p.1 c)
    (fun p : {p : ℕ // 2 ≤ p ∧ P p} ↦ ((p.1 - 1).factorial : ℝ))
    (fun p : {p : ℕ // 2 ≤ p ∧ P p} ↦ ‖c‖ * ((Nat.choose (p.1 + 3) 3 : ℝ) * θ ^ (p.1 - 1)))
    h_pt hsum_bound).congr_fun fun p ↦ by
      rw [regularizedGamma_nat_eq_integral (by have := p.2.1; omega) hT_nn, mul_div_right_comm]

/-- Proposition `prop:rule(ii)` (series representation):
$\mathcal{S} B(\mathbf{c}) = \sum_{p \ge 2} P(p, T(\mathbf{c})) b_p(\mathbf{c})$ for all
$\mathbf{c} \in \mathbb{R}^4$. -/
theorem hasSum_summationRule {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) :
    HasSum (fun p : {p : ℕ // 2 ≤ p} ↦
        TauCeti.regularizedGamma (p.1 : ℝ) (cutHeight C k θ c) * homogPartReal β p.1 c)
      (summationRule C k θ β c) := by
  let e : {p : ℕ // 2 ≤ p ∧ True} ≃ {p : ℕ // 2 ≤ p} :=
    { toFun := fun p ↦ ⟨p.1, p.2.1⟩, invFun := fun p ↦ ⟨p.1, ⟨p.2, trivial⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  have hhas := hasSum_integral_borelTerm_of_pred hC hk hθ₀ hθ₁ hβ c (fun _ ↦ True)
  have hint_eq : (∫ τ in (0 : ℝ)..cutHeight C k θ c, ∑' p : {p : ℕ // 2 ≤ p ∧ True},
      Real.exp (-τ) * τ ^ (p.1 - 1) * homogPartReal β p.1 c / ((p.1 - 1).factorial : ℝ)) =
      summationRule C k θ β c := by
    rw [summationRule_eq_integral C hk θ β c]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [borelIntegrand_eq_tsum β c τ]
    exact e.tsum_eq fun p : {p : ℕ // 2 ≤ p} ↦
      Real.exp (-τ) * τ ^ (p.1 - 1) * homogPartReal β p.1 c / ((p.1 - 1).factorial : ℝ)
  rw [hint_eq] at hhas
  exact (e.hasSum_iff).mp hhas

/-- Series representation of `summationRule` using `poissonTailWeight` on all of
$\mathbb{R}^4$. -/
theorem hasSum_summationRule_poissonTailWeight {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) :
    HasSum (fun p : {p : ℕ // 2 ≤ p} ↦
        poissonTailWeight C k θ c p.1 * homogPartReal β p.1 c)
      (summationRule C k θ β c) := by
  by_cases hc : c = 0
  · subst hc; rw [summationRule_zero]
    exact hasSum_zero.congr_fun fun p ↦ by
      have hp := p.2; simp [homogPartReal_zero_of_pos β (by omega : 0 < p.1)]
  · exact (hasSum_summationRule hC hk hθ₀ hθ₁ hβ c).congr_fun fun p ↦ by
      rw [poissonTailWeight_of_ne_zero C k θ hc p.1]

/-- `tsum` form of `hasSum_summationRule`. -/
theorem summationRule_eq_tsum {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    (c : Fin 4 → ℝ) :
    summationRule C k θ β c =
      ∑' p : {p : ℕ // 2 ≤ p},
        TauCeti.regularizedGamma (p.1 : ℝ) (cutHeight C k θ c) * homogPartReal β p.1 c :=
  (hasSum_summationRule hC hk hθ₀ hθ₁ hβ c).tsum_eq.symm

/-- Poisson series identity $\mathcal{S} B(\mathbf{c}) =
\sum_{K = 0}^{\infty} e^{-T} \frac{T^K}{K!} \sum_{p = 2}^{K} b_p(\mathbf{c})$ for
$\mathbf{c} \neq 0$. -/
theorem hasSum_summationRule_poisson {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    HasSum (fun K : ℕ ↦
        (Real.exp (-cutHeight C k θ c) * cutHeight C k θ c ^ K / (K.factorial : ℝ)) *
          ∑ p ∈ Finset.Icc 2 K, homogPartReal β p c)
      (summationRule C k θ β c) := by
  set T : ℝ := cutHeight C k θ c
  have hT : 0 < T := cutHeight_pos hC hk hθ₀ hc
  let r : ℝ≥0 := Real.toNNReal T
  have hr : (r : ℝ) = T := Real.coe_toNNReal T hT.le
  let w : ℕ → ℝ := fun K ↦ Real.exp (-T) * T ^ K / (K.factorial : ℝ)
  have hw_nn : ∀ K, 0 ≤ w K := fun K ↦ by dsimp [w]; positivity
  have hw_sum : HasSum w 1 := by
    simpa [w, hr] using ProbabilityTheory.hasSum_one_poissonMeasure r
  have hw_tail : ∀ p : {p : ℕ // 2 ≤ p},
      HasSum (fun K : ℕ ↦ if p.1 ≤ K then w K else 0)
        (TauCeti.regularizedGamma (p.1 : ℝ) T) := by
    intro p
    have hsub : Summable (fun K : ℕ ↦ if p.1 ≤ K then w K else 0) :=
      Summable.of_nonneg_of_le (fun K ↦ by split_ifs <;> [exact hw_nn K; exact le_rfl])
        (fun K ↦ by split_ifs <;> [exact le_rfl; exact hw_nn K]) hw_sum.summable
    have htsum_eq : (∑' K : ℕ, if p.1 ≤ K then w K else 0) = ∑' m : ℕ, w (m + p.1) := by
      let e : ℕ ≃ {K : ℕ // p.1 ≤ K} :=
        { toFun := fun m ↦ ⟨m + p.1, by omega⟩, invFun := fun K ↦ K.1 - p.1
          left_inv := fun m ↦ by dsimp; omega,
          right_inv := fun K ↦ Subtype.ext (by dsimp; omega) }
      have hs1 : (∑' K : ℕ, if p.1 ≤ K then w K else 0) =
          ∑' K : ℕ, ({K : ℕ | p.1 ≤ K}).indicator w K :=
        tsum_congr fun K ↦ by by_cases hK : p.1 ≤ K <;> simp [Set.indicator, hK]
      have h1 : (∑' K : ℕ, ({K : ℕ | p.1 ≤ K}).indicator w K) =
          ∑' K : {K : ℕ // p.1 ≤ K}, w K.1 :=
        (_root_.tsum_subtype {K : ℕ | p.1 ≤ K} w).symm
      rw [hs1, h1, ← e.tsum_eq]; rfl
    have hnat := hw_sum.summable.sum_add_tsum_nat_add p.1
    rw [hw_sum.tsum_eq, ← htsum_eq] at hnat
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by have := p.2; positivity
    have hQ : (∑ K ∈ Finset.range p.1, w K) = Real.regularizedUpperGamma (p.1 : ℝ) T := by
      rw [Real.regularizedUpperGamma_natCast (by have := p.2; omega) hT.le, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
    have hval : (∑' K : ℕ, if p.1 ≤ K then w K else 0) =
        TauCeti.regularizedGamma (p.1 : ℝ) T := by
      linarith [Real.regularizedGamma_add_regularizedUpperGamma hp_pos T]
    exact hval ▸ hsub.hasSum
  let G : {p : ℕ // 2 ≤ p} → ℕ → ℝ :=
    fun p K ↦ if p.1 ≤ K then w K * |homogPartReal β p.1 c| else 0
  have hG_sum : Summable (Function.uncurry G) := by
    rw [summable_prod_of_nonneg (fun ⟨p, K⟩ ↦ by dsimp [G]; split_ifs <;> positivity)]
    refine ⟨fun p ↦ ((hw_tail p).summable.mul_right |homogPartReal β p.1 c|).congr fun K ↦ by
      dsimp [G]; split_ifs <;> simp, ?_⟩
    refine (summable_abs_regularizedGamma_mul_homogPartReal hC hk hθ₀ hθ₁ hβ c).congr fun p ↦ ?_
    change TauCeti.regularizedGamma (p.1 : ℝ) T * |homogPartReal β p.1 c| = ∑' K : ℕ, G p K
    have heq : (fun K ↦ G p K) = fun K ↦
        (if p.1 ≤ K then w K else 0) * |homogPartReal β p.1 c| := by
      ext K; dsimp [G]; split_ifs <;> simp
    rw [heq, tsum_mul_right, (hw_tail p).tsum_eq]
  let F : ℕ × {p : ℕ // 2 ≤ p} → ℝ :=
    fun x ↦ if x.2.1 ≤ x.1 then w x.1 * homogPartReal β x.2.1 c else 0
  have hF_prod : Summable F := by
    refine Summable.of_norm ?_
    have hswap : Summable (fun x : ℕ × {p : ℕ // 2 ≤ p} ↦ G x.2 x.1) :=
      (Equiv.prodComm ℕ {p : ℕ // 2 ≤ p}).summable_iff.mpr hG_sum
    refine hswap.congr fun x ↦ ?_
    dsimp [F, G]; split_ifs <;> simp [abs_mul, abs_of_nonneg (hw_nn x.1)]
  have hhas_fib := hF_prod.hasSum.prod_fiberwise fun K ↦ (hF_prod.prod_factor K).hasSum
  have htsum_eq : (∑' x : ℕ × {p : ℕ // 2 ≤ p}, F x) = summationRule C k θ β c := by
    have hF_unc : Summable (Function.uncurry fun K (p : {p : ℕ // 2 ≤ p}) ↦ F (K, p)) :=
      hF_prod
    rw [hF_prod.tsum_prod, ← hF_unc.tsum_comm]
    calc
      ∑' p : {p : ℕ // 2 ≤ p}, ∑' K : ℕ, F (K, p)
          = ∑' p : {p : ℕ // 2 ≤ p},
              TauCeti.regularizedGamma (p.1 : ℝ) T * homogPartReal β p.1 c := by
            refine tsum_congr fun p ↦ ?_
            have heq : (fun K ↦ F (K, p)) =
                fun K ↦ (if p.1 ≤ K then w K else 0) * homogPartReal β p.1 c := by
              ext K; dsimp [F]; split_ifs <;> simp
            rw [heq, tsum_mul_right, (hw_tail p).tsum_eq]
      _ = summationRule C k θ β c := (summationRule_eq_tsum hC hk hθ₀ hθ₁ hβ c).symm
  rw [htsum_eq] at hhas_fib
  refine hhas_fib.congr_fun fun K ↦ ?_
  let sK : Finset {p : ℕ // 2 ≤ p} :=
    (Finset.Icc 2 K).attach.map
      ⟨fun p ↦ ⟨p.1, (Finset.mem_Icc.mp p.2).1⟩,
       fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hsupp : ∀ p ∉ sK, F (K, p) = 0 := fun p hp ↦ by
    have hnot : ¬ (p.1 ≤ K) := fun hle ↦ hp (Finset.mem_map.mpr
      ⟨⟨p.1, Finset.mem_Icc.mpr ⟨p.2, hle⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
    simp [F, hnot]
  rw [tsum_eq_sum hsupp, Finset.mul_sum, Finset.sum_map,
    ← Finset.sum_attach (Finset.Icc 2 K) fun p ↦ w K * homogPartReal β p c]
  exact Finset.sum_congr rfl fun p _ ↦ by
    have hle : p.1 ≤ K := (Finset.mem_Icc.mp p.2).2
    dsimp only [F, w]
    split_ifs with h
    · rfl
    · exact absurd hle h

/-- Proposition `prop:rule(ii)` (Poisson expectation identity):
$\mathcal{S} B(\mathbf{c}) = \mathbb{E}_{K \sim \mathrm{Poi}(T(\mathbf{c}))}
\left[\sum_{p = 2}^{K} b_p(\mathbf{c})\right]$ for $\mathbf{c} \neq 0$. -/
theorem summationRule_eq_poisson_expectation {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β : MultiIndex 4 → ℝ} (hβ : IsAdmissibleCoeff C β)
    {c : Fin 4 → ℝ} (hc : c ≠ 0) :
    summationRule C k θ β c =
      ∫ K : ℕ, (∑ p ∈ Finset.Icc 2 K, homogPartReal β p c)
        ∂(ProbabilityTheory.poissonMeasure (Real.toNNReal (cutHeight C k θ c))) := by
  set T : ℝ := cutHeight C k θ c
  have hr : ((Real.toNNReal T : ℝ≥0) : ℝ) = T :=
    Real.coe_toNNReal T (cutHeight_pos hC hk hθ₀ hc).le
  rw [ProbabilityTheory.integral_poissonMeasure]
  symm
  simpa [hr, smul_eq_mul] using (hasSum_summationRule_poisson hC hk hθ₀ hθ₁ hβ hc).tsum_eq

private lemma summationRule_congr_ge_two (C : ℝ) (k : ℕ) (θ : ℝ)
    {β₁ β₂ : MultiIndex 4 → ℝ} (h : ∀ m : MultiIndex 4, 2 ≤ m.degree → β₁ m = β₂ m)
    (c : Fin 4 → ℝ) :
    summationRule C k θ β₁ c = summationRule C k θ β₂ c := by
  have hhom : ∀ p : {p : ℕ // 2 ≤ p}, ∀ x, homogPartReal β₁ p.1 x = homogPartReal β₂ p.1 x :=
    fun p x ↦ by
      rw [homogPartReal_def, homogPartReal_def]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [h m ((mem_multiIndexDegFinset_iff.mp hm).symm ▸ p.2)]
  have hb : ∀ x, (borelTransform β₁ (ofRealPi x)).re = (borelTransform β₂ (ofRealPi x)).re :=
    fun x ↦ by
      rw [borelTransform_ofRealPi_re, borelTransform_ofRealPi_re]
      exact tsum_congr fun p ↦ by rw [hhom p x]
  rw [summationRule_def, summationRule_def]
  split_ifs with hc
  · rfl
  · exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [borelIntegrand_def, hb]

/-- Proposition `prop:rule(iii)` (additivity):
$\mathcal{S}(B_1 + B_2)(\mathbf{c}) = \mathcal{S} B_1(\mathbf{c}) + \mathcal{S} B_2(\mathbf{c})$. -/
theorem summationRule_add {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β₁ β₂ : MultiIndex 4 → ℝ}
    (hβ₁ : IsAdmissibleCoeff C β₁) (hβ₂ : IsAdmissibleCoeff C β₂) (c : Fin 4 → ℝ) :
    summationRule C k θ (β₁ + β₂) c = summationRule C k θ β₁ c + summationRule C k θ β₂ c := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [summationRule_def, summationRule_def, summationRule_def]
    simp only [hc, ↓reduceIte]
    have hint1 := intervalIntegrable_borelIntegrand hC hk hθ₀ hθ₁ hβ₁ c
    have hint2 := intervalIntegrable_borelIntegrand hC hk hθ₀ hθ₁ hβ₂ c
    rw [← intervalIntegral.integral_add hint1 hint2]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le (cutHeight_nonneg hC.le k hθ₀.le c)] at hτ
    by_cases hτ0 : τ = 0
    · subst hτ0; simp
    · have hpoly : ofRealPi (τ • c) ∈ polydisc C := by
        rw [mem_polydisc_iff, norm_ofRealPi, norm_smul, Real.norm_of_nonneg hτ.1,
          mul_comm, lt_div_iff₀' hC]
        have hmul : C * ‖c‖ * τ < 1 :=
          (mul_norm_mul_le_theta_of_mem_Icc hC hk hθ₀.le c hτ).trans_lt hθ₁
        linarith
      have hs1 := borelTransform_summable hC hβ₁ hpoly
      have hs2 := borelTransform_summable hC hβ₂ hpoly
      have hborel : borelTransform (β₁ + β₂) (ofRealPi (τ • c)) =
          borelTransform β₁ (ofRealPi (τ • c)) + borelTransform β₂ (ofRealPi (τ • c)) := by
        rw [borelTransform_def, borelTransform_def, borelTransform_def, ← hs1.tsum_add hs2]
        exact tsum_congr fun p ↦ by rw [homogPart_add, add_div]
      simp only [borelIntegrand_def, hborel, Complex.add_re]; ring

/-- Unconditional homogeneity $\mathcal{S}(a B)(\mathbf{c}) = a \, \mathcal{S} B(\mathbf{c})$
for all $a \in \mathbb{R}$. -/
theorem summationRule_smul_uncond (C : ℝ) (k : ℕ) (θ a : ℝ) (β : MultiIndex 4 → ℝ)
    (c : Fin 4 → ℝ) :
    summationRule C k θ (a • β) c = a * summationRule C k θ β c := by
  have hint : ∀ τ : ℝ, borelIntegrand (a • β) c τ = a * borelIntegrand β c τ := fun τ ↦ by
    have hre : (borelTransform (a • β) (ofRealPi (τ • c))).re =
        a * (borelTransform β (ofRealPi (τ • c))).re := by
      rw [borelTransform_ofRealPi_re, borelTransform_ofRealPi_re, ← tsum_mul_left]
      exact tsum_congr fun p ↦ by rw [homogPartReal_const_smul, mul_div_assoc]
    simp only [borelIntegrand_def, hre]; ring
  rw [summationRule_def, summationRule_def]
  split_ifs
  · simp
  · simp_rw [hint]; exact intervalIntegral.integral_const_mul a _

/-- Proposition `prop:rule(iii)` (homogeneity):
$\mathcal{S}(a B)(\mathbf{c}) = a \, \mathcal{S} B(\mathbf{c})$. -/
theorem summationRule_smul {C : ℝ} (_ : 0 < C) {k : ℕ} (_ : 1 ≤ k)
    {θ : ℝ} (_ : 0 < θ) (_ : θ < 1) (a : ℝ) {β : MultiIndex 4 → ℝ}
    (_ : IsAdmissibleCoeff C β) (c : Fin 4 → ℝ) :
    summationRule C k θ (a • β) c = a * summationRule C k θ β c :=
  summationRule_smul_uncond C k θ a β c

/-- Scaled factorial admissibility:
$|\beta(\mathbf{m})| \le M (|\mathbf{m}| - 1)! \, C^{|\mathbf{m}| - 1}$ for some $M \ge 0$ and
all $|\mathbf{m}| \ge 2$. -/
def IsPolydiscAdmissible (C : ℝ) (β : MultiIndex 4 → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ m : MultiIndex 4, 2 ≤ m.degree →
    |β m| ≤ M * ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1)

/-- Definitional unfolding of `IsPolydiscAdmissible`. -/
theorem isPolydiscAdmissible_def (C : ℝ) (β : MultiIndex 4 → ℝ) :
    IsPolydiscAdmissible C β ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ m : MultiIndex 4, 2 ≤ m.degree →
      |β m| ≤ M * ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) := Iff.rfl

/-- Characterization of `IsPolydiscAdmissible`. -/
@[simp, grind =]
theorem isPolydiscAdmissible_iff (C : ℝ) (β : MultiIndex 4 → ℝ) :
    IsPolydiscAdmissible C β ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ m : MultiIndex 4, 2 ≤ m.degree →
      |β m| ≤ M * ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) := Iff.rfl

/-- Every family satisfying `IsAdmissibleCoeff C β` also satisfies `IsPolydiscAdmissible C β`
(with $M = 1$). -/
theorem IsAdmissibleCoeff.isPolydiscAdmissible {C : ℝ} {β : MultiIndex 4 → ℝ}
    (hβ : IsAdmissibleCoeff C β) : IsPolydiscAdmissible C β :=
  ⟨1, zero_le_one, fun m hm ↦ by simpa using hβ m hm⟩

/-- The real vector subspace of coefficient families satisfying `IsPolydiscAdmissible C`. -/
def admissibleCoeffSubmodule (C : ℝ) : Submodule ℝ (MultiIndex 4 → ℝ) where
  carrier := {β : MultiIndex 4 → ℝ | IsPolydiscAdmissible C β}
  zero_mem' := ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro β₁ β₂ ⟨M₁, hM₁, h₁⟩ ⟨M₂, hM₂, h₂⟩
    refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun m hm ↦ ?_⟩
    calc
      |(β₁ + β₂) m| ≤ |β₁ m| + |β₂ m| := abs_add_le (β₁ m) (β₂ m)
      _ ≤ M₁ * ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) +
            M₂ * ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) :=
          add_le_add (h₁ m hm) (h₂ m hm)
      _ = (M₁ + M₂) * ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) := by ring
  smul_mem' := by
    rintro a β ⟨M, hM, hβ⟩
    refine ⟨|a| * M, mul_nonneg (abs_nonneg a) hM, fun m hm ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    calc
      |a| * |β m| ≤ |a| * (M * ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1)) :=
          mul_le_mul_of_nonneg_left (hβ m hm) (abs_nonneg a)
      _ = (|a| * M) * ((m.degree - 1).factorial : ℝ) * C ^ (m.degree - 1) := by ring

/-- Definitional unfolding of `admissibleCoeffSubmodule`. -/
theorem admissibleCoeffSubmodule_def (C : ℝ) :
    (admissibleCoeffSubmodule C : Set (MultiIndex 4 → ℝ)) =
      {β : MultiIndex 4 → ℝ | IsPolydiscAdmissible C β} := rfl

/-- Membership characterization for `admissibleCoeffSubmodule C`. -/
@[simp, grind =]
theorem mem_admissibleCoeffSubmodule_iff {C : ℝ} {β : MultiIndex 4 → ℝ} :
    β ∈ admissibleCoeffSubmodule C ↔ IsPolydiscAdmissible C β := Iff.rfl

private lemma exists_admissible_rep {C : ℝ} (hC : 0 ≤ C) {β : MultiIndex 4 → ℝ}
    (hβ : IsPolydiscAdmissible C β) :
    ∃ (M : ℝ) (β' : MultiIndex 4 → ℝ), 0 ≤ M ∧ IsAdmissibleCoeff C β' ∧
      ∀ m : MultiIndex 4, 2 ≤ m.degree → β m = M * β' m := by
  obtain ⟨M, hM, hβM⟩ := hβ
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · refine ⟨0, 0, le_rfl, isAdmissibleCoeff_zero hC, fun m hm ↦ ?_⟩
    have hle := hβM m hm
    simp only [zero_mul] at hle
    exact (le_antisymm (abs_le.mp hle).2 (by linarith [(abs_le.mp hle).1])).trans (by simp)
  · refine ⟨M, M⁻¹ • β, hM_pos.le, fun m hm ↦ ?_, fun m _ ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      exact (inv_mul_le_iff₀ hM_pos).mpr ((hβM m hm).trans_eq (mul_assoc M _ _))
    · simp [mul_inv_cancel_left₀ hM_pos.ne']

/-- Additivity of `summationRule` on `IsPolydiscAdmissible` coefficient families. -/
theorem summationRule_add_of_polydiscAdmissible {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {β₁ β₂ : MultiIndex 4 → ℝ}
    (hβ₁ : IsPolydiscAdmissible C β₁) (hβ₂ : IsPolydiscAdmissible C β₂) (c : Fin 4 → ℝ) :
    summationRule C k θ (β₁ + β₂) c = summationRule C k θ β₁ c + summationRule C k θ β₂ c := by
  obtain ⟨M₁, β₁', hM₁, h₁', hrep₁⟩ := exists_admissible_rep hC.le hβ₁
  obtain ⟨M₂, β₂', hM₂, h₂', hrep₂⟩ := exists_admissible_rep hC.le hβ₂
  have hs1 : summationRule C k θ β₁ c = M₁ * summationRule C k θ β₁' c := by
    rw [summationRule_congr_ge_two C k θ hrep₁ c, ← summationRule_smul_uncond]; rfl
  have hs2 : summationRule C k θ β₂ c = M₂ * summationRule C k θ β₂' c := by
    rw [summationRule_congr_ge_two C k θ hrep₂ c, ← summationRule_smul_uncond]; rfl
  rw [hs1, hs2]
  by_cases hM : M₁ + M₂ = 0
  · have hM1_0 : M₁ = 0 := by linarith
    have hM2_0 : M₂ = 0 := by linarith
    have hzero : ∀ m : MultiIndex 4, 2 ≤ m.degree → (β₁ + β₂) m = (0 : MultiIndex 4 → ℝ) m :=
      fun m hm ↦ by simp [hrep₁ m hm, hrep₂ m hm, hM1_0, hM2_0]
    rw [summationRule_congr_ge_two C k θ hzero c, summationRule_zero_coeff, hM1_0, hM2_0]; ring
  · have hM_pos : 0 < M₁ + M₂ := lt_of_le_of_ne (add_nonneg hM₁ hM₂) (Ne.symm hM)
    let t₁ : ℝ := M₁ / (M₁ + M₂)
    let t₂ : ℝ := M₂ / (M₁ + M₂)
    have ht1_nn : 0 ≤ t₁ := div_nonneg hM₁ hM_pos.le
    have ht2_nn : 0 ≤ t₂ := div_nonneg hM₂ hM_pos.le
    have ht1_le : t₁ ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
    have ht2_le : t₂ ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
    have hγ₁ : IsAdmissibleCoeff C (t₁ • β₁') := fun m hm ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht1_nn]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1_le).trans (h₁' m hm)
    have hγ₂ : IsAdmissibleCoeff C (t₂ • β₂') := fun m hm ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht2_nn]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht2_le).trans (h₂' m hm)
    have hrep_sum : ∀ m : MultiIndex 4, 2 ≤ m.degree →
        (β₁ + β₂) m = ((M₁ + M₂) • (t₁ • β₁' + t₂ • β₂')) m := fun m hm ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t₁, t₂]
      rw [hrep₁ m hm, hrep₂ m hm]; field_simp [hM_pos.ne']
    rw [summationRule_congr_ge_two C k θ hrep_sum c, summationRule_smul_uncond,
      summationRule_add hC hk hθ₀ hθ₁ hγ₁ hγ₂ c,
      summationRule_smul_uncond, summationRule_smul_uncond]
    dsimp [t₁, t₂]; field_simp [hM_pos.ne']

/-- Proposition `prop:rule(iii)`: bundled $\mathbb{R}$-linear map
$\beta \mapsto \mathcal{S} B$ on `admissibleCoeffSubmodule C`. -/
noncomputable def summationRuleLinearMap {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    admissibleCoeffSubmodule C →ₗ[ℝ] (Fin 4 → ℝ) → ℝ where
  toFun β := summationRule C k θ β.1
  map_add' β₁ β₂ := funext fun c ↦
    summationRule_add_of_polydiscAdmissible hC hk hθ₀ hθ₁ β₁.2 β₂.2 c
  map_smul' a β := funext fun c ↦ summationRule_smul_uncond C k θ a β.1 c

/-- Definitional unfolding of `summationRuleLinearMap`. -/
theorem summationRuleLinearMap_def {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (β : admissibleCoeffSubmodule C) :
    summationRuleLinearMap hC hk hθ₀ hθ₁ β = summationRule C k θ β.1 := rfl

/-- Evaluation of `summationRuleLinearMap` at $\mathbf{c} \in \mathbb{R}^4$. -/
@[simp, grind =]
theorem summationRuleLinearMap_apply {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (β : admissibleCoeffSubmodule C) (c : Fin 4 → ℝ) :
    summationRuleLinearMap hC hk hθ₀ hθ₁ β c = summationRule C k θ β.1 c := rfl

/-! ### Remark `rem:tradeoff`: Non-Regularity on a Single Monomial -/

/-- Single-monomial coefficient family $\beta(2 e_0) = C$, and $0$ otherwise. -/
def singleMonomialBeta (C : ℝ) : MultiIndex 4 → ℝ :=
  fun m ↦ if m = Pi.single 0 2 then C else 0

/-- Definitional unfolding of `singleMonomialBeta`. -/
theorem singleMonomialBeta_def (C : ℝ) (m : MultiIndex 4) :
    singleMonomialBeta C m = if m = Pi.single 0 2 then C else 0 := rfl

/-- Evaluation of `singleMonomialBeta C` at $2 e_0$. -/
@[simp, grind =]
theorem singleMonomialBeta_self (C : ℝ) : singleMonomialBeta C (Pi.single 0 2) = C := by
  simp [singleMonomialBeta_def]

/-- Vanishing of `singleMonomialBeta C` away from $2 e_0$. -/
@[simp, grind =]
theorem singleMonomialBeta_of_ne {C : ℝ} {m : MultiIndex 4} (hm : m ≠ Pi.single 0 2) :
    singleMonomialBeta C m = 0 := by simp [singleMonomialBeta_def, hm]

/-- `singleMonomialBeta C` satisfies `IsAdmissibleCoeff C` for any $C \ge 0$. -/
theorem isAdmissibleCoeff_singleMonomialBeta {C : ℝ} (hC : 0 ≤ C) :
    IsAdmissibleCoeff C (singleMonomialBeta C) := by
  intro m _
  rw [singleMonomialBeta_def]
  split_ifs with hm
  · subst hm; simp [MultiIndex.degree_single, abs_of_nonneg hC]
  · simp only [abs_zero]; positivity

/-- Homogeneous part of `singleMonomialBeta C`: $b_2(\mathbf{c}) = C c_0^2$, and
$b_p(\mathbf{c}) = 0$ for $p \neq 2$. -/
@[simp, grind =]
theorem homogPartReal_singleMonomialBeta (C : ℝ) (p : ℕ) (c : Fin 4 → ℝ) :
    homogPartReal (singleMonomialBeta C) p c = if p = 2 then C * c 0 ^ 2 else 0 := by
  rw [homogPartReal_def]
  split_ifs with hp
  · subst hp
    let m0 : MultiIndex 4 := Pi.single 0 2
    rw [Finset.sum_eq_single m0]
    · simp [m0, MultiIndex.monomial_single]
    · intro m _ hm; simp [m0, hm]
    · intro hmem
      exact absurd (mem_multiIndexDegFinset_iff.mpr (MultiIndex.degree_single 0 2)) hmem
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hne : m ≠ Pi.single 0 2 := by
      rintro rfl
      exact hp (by simpa [MultiIndex.degree_single] using (mem_multiIndexDegFinset_iff.mp hm).symm)
    simp [hne]

/-- Exact evaluation of `summationRule` on `singleMonomialBeta C` for $\mathbf{c} \neq 0$:
$\mathcal{S} B(\mathbf{c}) = C c_0^2 \big(1 - e^{-T(\mathbf{c})} (1 + T(\mathbf{c}))\big)$. -/
theorem summationRule_singleMonomialBeta_of_ne_zero {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {c : Fin 4 → ℝ} (_hc : c ≠ 0) :
    summationRule C k θ (singleMonomialBeta C) c =
      C * c 0 ^ 2 * (1 - Real.exp (-cutHeight C k θ c) * (1 + cutHeight C k θ c)) := by
  rw [summationRule_eq_tsum hC hk hθ₀ hθ₁ (isAdmissibleCoeff_singleMonomialBeta hC.le)]
  have hsingle : (∑' p : {p : ℕ // 2 ≤ p},
      TauCeti.regularizedGamma (p.1 : ℝ) (cutHeight C k θ c) *
        homogPartReal (singleMonomialBeta C) p.1 c) =
      TauCeti.regularizedGamma (2 : ℝ) (cutHeight C k θ c) * (C * c 0 ^ 2) := by
    rw [tsum_eq_single ⟨2, le_rfl⟩]
    · simp
    · intro p hp; simp [show p.1 ≠ 2 from fun h ↦ hp (Subtype.ext h)]
  rw [hsingle, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    TauCeti.regularizedGamma_natCast (n := 2) (by decide) (cutHeight_nonneg hC.le k hθ₀.le c),
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num; ring

/-- Exact evaluation of `summationRule` on `singleMonomialBeta C` for all
$\mathbf{c} \in \mathbb{R}^4$. -/
theorem summationRule_singleMonomialBeta {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (c : Fin 4 → ℝ) :
    summationRule C k θ (singleMonomialBeta C) c =
      if c = 0 then 0
      else C * c 0 ^ 2 * (1 - Real.exp (-cutHeight C k θ c) * (1 + cutHeight C k θ c)) := by
  split_ifs with hc
  · subst hc; simp
  · exact summationRule_singleMonomialBeta_of_ne_zero hC hk hθ₀ hθ₁ hc

/-- Strict defect $\mathcal{S} B(\mathbf{c}) < b_2(\mathbf{c})$ on `singleMonomialBeta C`
whenever $c_0 \neq 0$. -/
theorem summationRule_singleMonomialBeta_lt {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {c : Fin 4 → ℝ} (hc0 : c 0 ≠ 0) :
    summationRule C k θ (singleMonomialBeta C) c <
      homogPartReal (singleMonomialBeta C) 2 c := by
  have hc : c ≠ 0 := fun h ↦ hc0 (by simp [h])
  rw [summationRule_eq_tsum hC hk hθ₀ hθ₁ (isAdmissibleCoeff_singleMonomialBeta hC.le)]
  have hsingle : (∑' p : {p : ℕ // 2 ≤ p},
      TauCeti.regularizedGamma (p.1 : ℝ) (cutHeight C k θ c) *
        homogPartReal (singleMonomialBeta C) p.1 c) =
      TauCeti.regularizedGamma (2 : ℝ) (cutHeight C k θ c) *
        homogPartReal (singleMonomialBeta C) 2 c :=
    tsum_eq_single (⟨2, le_rfl⟩ : {p : ℕ // 2 ≤ p}) fun p hp ↦ by
      rw [homogPartReal_singleMonomialBeta]
      split_ifs with h
      · exact absurd (Subtype.ext h) hp
      · ring
  rw [hsingle]
  have hval_pos : 0 < homogPartReal (singleMonomialBeta C) 2 c := by
    simp only [homogPartReal_singleMonomialBeta, ↓reduceIte]; positivity
  simpa using mul_lt_mul_of_pos_right
    (TauCeti.regularizedGamma_lt_one (2 : ℝ) (cutHeight C k θ c)) hval_pos

/-- Remark `rem:tradeoff`: non-regularity on `singleMonomialBeta C` whenever $c_0 \neq 0$. -/
theorem summationRule_singleMonomialBeta_ne {C : ℝ} (hC : 0 < C) {k : ℕ} (hk : 1 ≤ k)
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {c : Fin 4 → ℝ} (hc0 : c 0 ≠ 0) :
    summationRule C k θ (singleMonomialBeta C) c ≠
      homogPartReal (singleMonomialBeta C) 2 c :=
  (summationRule_singleMonomialBeta_lt hC hk hθ₀ hθ₁ hc0).ne

end PropRule

end Papers.arxiv_2609_29605
