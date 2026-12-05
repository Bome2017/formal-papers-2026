module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Xie, Yijin Gao, "Joint Pricing and
   Innovation Control in Regulated Recycling-Rate Diffusion", arXiv:2604.01402,
   https://arxiv.org/abs/2604.01402. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Papers.arxiv_2604_01402.HJB
public import Papers.arxiv_2604_01402.Model
public import Papers.arxiv_2604_01402.ShootingODE.Profile
public import Papers.arxiv_2604_01402.ShootingODE.System
public import Papers.arxiv_2604_01402.Verification

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2604_01402.Control
import Papers.arxiv_2604_01402.ShootingODE.Bounds

/-!
# Section 5 Numerical Examples and Formalized Source Discrepancy Disproofs

This module formalizes the mathematical content of Section 5 (`Example 1–3`) together with
compiling intended-domain counterexamples to the three verified mathematical discrepancies in
Bowen Xie and Yijin Gao, *Joint Pricing and Innovation Control in Regulated Recycling-Rate
Diffusion* (`arXiv:2604.01402v1`), under standard Lean axioms.

## Main declarations

* Section 5 examples:
  * `tendsto_extG_atTop_one`, `not_exists_unconstrainedHJBSolution`,
    `example1_not_exists_unconstrainedHJBSolution`: blowup of `extG` and non-existence of any
    unconstrained (`p > 0`) `C²([0, 1])` HJB solution whenever `a₁ > 1` (including `Example 1`
    parameters `C_L = 0.5, σ² = 2, γ = 5, a₁ = 1.1, a₂ = 5, δ = 0.5, cᵥ = 0.2, α = 0.25`).
  * `example2_hjb_and_optimal_control`, `example2_closed_optimal_control`: complete non-vacuity
    and optimality witness instantiating `exists_hjb_solution`, `solution_profile_shooting`, and
    `optimal_control` on the `Example 2` bounded-price parameters (`a₁ = 0.3 ≤ 1`, `cᵥ ≤ p₀`).
  * `example3_shooting_sandwich`, `example3_closed_bounds_example2`: strict parameter comparison
    sandwich for `k₁ < k* < k₃` (`Example 3`) and concrete bounds `-10 < optShootParam < 2` on the
    `Example 2` parameter set.
* Source discrepancy counterexamples (on valid intended-domain parameter sets):
  * Erratum 1 (`eq: equations for u and p`, `eq: function G`, `eq: optimal u^* and p^*`):
    `not_exists_unconstrainedHJBSolution` and `example1_not_exists_unconstrainedHJBSolution`.
  * Erratum 2 (`lemma: comparison lemma` endpoint equality `W_{k₁}(1) = W_{k₂}(1)`):
    `erratum2_comparison_endpoint_strict`.
  * Erratum 3 (`lemma: large k` local maximum & `(eq: k^*)`):
    `erratum3_strictMonoOn_of_pos`, `erratum3_deriv_zero_neg`, and `erratum3_large_k_no_local_max`
    (on strictly interior parameters `σ = √2, γ = 2, δ = 1/100, a₀ = 1/100, a₁ = 1/2, a₂ = 1,
    cᵥ = 1, p₀ = 4, α = 1, C_L = 1`).

## Source correspondence

* `main.tex` (`arXiv:2604.01402v1`):
  * Section 3.3 (`eq: equations for u and p`, `eq: function G`) and Section 4
    (`eq: optimal u^* and p^*`): `not_exists_unconstrainedHJBSolution`, `tendsto_extG_atTop_one`.
  * Section 5: `Example 1` (`example1`), `Example 2`, `Example 3`.
  * Appendix A: `lemma: comparison lemma`, `lemma: large k`, `(eq: k^*)`.
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2604_01402

/-! ### 1. Section 5 Examples and Unconstrained `a₁ > 1` Singularity (Erratum 1) -/

section Section5Examples

/-- In the unconstrained regime `a₁ > 1` with `a₀, cᵥ > 0`, the ODE source term `extG(r, a₁)`
blows up to `+∞` as `r → 1⁻` (so Proposition `prop: solution to HJB` cannot admit a bounded `C²`
solution on `[0, 1]` with `a₁ > 1`). -/
theorem tendsto_extG_atTop_one {a₀ a₁ a₂ cᵥ p₀ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 1 < a₁) (hcᵥ : 0 < cᵥ) :
    Tendsto (extG a₀ a₁ a₂ cᵥ p₀) (𝓝[<] 1) atTop := by
  have h1r_tend : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero ?_
    rw [tendsto_nhdsWithin_iff]
    have hsub : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (continuous_id.continuousAt (x := (1 : ℝ))).tendsto
    exact ⟨hsub.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun r hr ↦ sub_pos.mpr hr⟩
  have hpow : Tendsto (fun r : ℝ ↦ ((1 - r)⁻¹) ^ (a₁ - 1)) (𝓝[<] 1) atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ha₁)).comp h1r_tend
  have hmul1 : Tendsto (fun r : ℝ ↦ constC a₀ a₁ cᵥ * ((1 - r)⁻¹) ^ (a₁ - 1)) (𝓝[<] 1) atTop :=
    hpow.const_mul_atTop (constC_pos ha₀ ha₁ hcᵥ)
  have hr2 : Tendsto (fun r : ℝ ↦ r ^ a₂) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ r ^ a₂) 1 :=
      Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    simpa [Real.one_rpow] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : ∀ r ∈ Iio (1 : ℝ),
      extG a₀ a₁ a₂ cᵥ p₀ r = constC a₀ a₁ cᵥ * ((1 - r)⁻¹) ^ (a₁ - 1) * r ^ a₂ := by
    intro r hr
    rw [extG_of_gt_one ha₁]
    have h1r : 0 ≤ 1 - r := (sub_pos.mpr hr).le
    rw [Real.inv_rpow h1r, ← Real.rpow_neg h1r, neg_sub]
  refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun r hr ↦ (heq r hr).symm) ?_
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ),
      constC a₀ a₁ cᵥ * ((1 - r)⁻¹) ^ (a₁ - 1) * (1 / 2) ≤
        constC a₀ a₁ cᵥ * ((1 - r)⁻¹) ^ (a₁ - 1) * r ^ a₂ := by
    filter_upwards [hmul1.eventually_ge_atTop 0,
      hr2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with r hr_nn hr_gt
    exact mul_le_mul_of_nonneg_left hr_gt.le hr_nn
  exact tendsto_atTop_mono' _ hev (hmul1.atTop_mul_const (by norm_num))

/-- **Erratum 1 (General Unconstrained HJB Non-Existence when `a₁ > 1`)**: for any model
parameters with `a₀ > 0` and `a₁ > 1`, the unconstrained Hamiltonian at `r = 1`, `u = 0` diverges
as `p → 0⁺`, so no function `Q : ℝ → ℝ` satisfies `IsUnconstrainedHJBSolution`. -/
theorem not_exists_unconstrainedHJBSolution (σ γ δ a₀ a₁ a₂ cᵥ α C_L : ℝ)
    (ha₀ : 0 < a₀) (ha₁ : 1 < a₁) :
    ¬ ∃ Q : ℝ → ℝ, IsUnconstrainedHJBSolution σ γ δ a₀ a₁ a₂ cᵥ α C_L Q := by
  rintro ⟨Q, hQ⟩
  obtain ⟨_, _, _, hQ_lub⟩ := isUnconstrainedHJBSolution_iff.mp hQ
  have hlub := (hQ_lub 1 ⟨zero_le_one, le_rfl⟩).1
  let q₁ := derivWithin Q (Icc 0 1) 1
  let q₂ := derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) 1
  let B : ℝ := α * Q 1 - (1 / 2) * σ ^ 2 * q₂ + δ * q₁
  let target : ℝ := max B 0 + 1
  have htarget_pos : 0 < target := by positivity
  have hexp_neg : 1 - a₁ < 0 := sub_neg.mpr ha₁
  let p : ℝ := (target / a₀) ^ (1 / (1 - a₁))
  have hp_pos : 0 < p := Real.rpow_pos_of_pos (div_pos htarget_pos ha₀) _
  have hp_pow : p ^ (1 - a₁) = target / a₀ := by
    dsimp only [p]
    rw [← Real.rpow_mul (div_pos htarget_pos ha₀).le,
      one_div_mul_cancel hexp_neg.ne, Real.rpow_one]
  have hmem : (1 / 2) * σ ^ 2 * q₂ + q₁ * recyclingDrift γ δ 0 1 +
      profitFn a₀ a₁ a₂ cᵥ p 0 1 ≤ α * Q 1 :=
    hlub ⟨0, p, le_rfl, hp_pos, rfl⟩
  have hdrift0 : recyclingDrift γ δ 0 1 = -δ := by
    rw [recyclingDrift_def]; ring
  have hprof0 : profitFn a₀ a₁ a₂ cᵥ p 0 1 = a₀ * p ^ (1 - a₁) := by
    rw [profitFn_def, cobbDouglasDemand_def, Real.one_rpow]
    have hpow : p * p ^ (-a₁) = p ^ (1 - a₁) := by
      nth_rw 1 [← Real.rpow_one p]; rw [← Real.rpow_add hp_pos]; ring_nf
    calc
      (p - (1 - 1) * cᵥ) * (a₀ * p ^ (-a₁) * 1) - 0 = a₀ * (p * p ^ (-a₁)) := by ring
      _ = a₀ * p ^ (1 - a₁) := by rw [hpow]
  rw [hdrift0, hprof0, hp_pow, mul_div_cancel₀ _ ha₀.ne'] at hmem
  have : target ≤ B := by dsimp only [B]; linarith
  dsimp only [target] at this
  linarith [le_max_left B 0]

/-- **Section 5 `Example 1` + Erratum 1 specialization**: for the exact `Example 1` parameters
(`C_L = 0.5, σ² = 2, γ = 5, a₁ = 1.1, a₂ = 5, δ = 0.5, cᵥ = 0.2, α = 0.25`) and any `a₀ > 0`,
`extG` diverges as `r → 1⁻` and no unconstrained HJB solution exists. -/
theorem example1_not_exists_unconstrainedHJBSolution {a₀ p₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto (extG a₀ (11 / 10) 5 (1 / 5) p₀) (𝓝[<] 1) atTop ∧
      ¬ ∃ Q : ℝ → ℝ,
        IsUnconstrainedHJBSolution (Real.sqrt 2) 5 (1 / 2) a₀ (11 / 10) 5 (1 / 5) (1 / 4) (1 / 2)
          Q :=
  ⟨tendsto_extG_atTop_one ha₀ (by norm_num) (by norm_num),
    not_exists_unconstrainedHJBSolution (Real.sqrt 2) 5 (1 / 2) a₀ (11 / 10) 5 (1 / 5) (1 / 4)
      (1 / 2) ha₀ (by norm_num)⟩

/-- **Section 5 `Example 2` (Bounded-Price Regime `0 < a₁ ≤ 1`, `a₁ = 0.3`)**: for `Example 2`
parameters (`r₀ = 0.5, C_L = 0.5, σ = √2, γ = 5, a₁ = 0.3, a₂ = 5, δ = 0.5, cᵥ = 0.2, α = 0.25`,
any `a₀ > 0` and price cap `p₀ ≥ cᵥ`), there exists a `C²([0, 1])` HJB solution `Q = Y_{k*}` and an
admissible optimal feedback diffusion attaining `Q(r₀) = valueFn r₀ (some p₀)` with constant
optimal price `p*(t) = p₀`. -/
theorem example2_hjb_and_optimal_control {a₀ p₀ : ℝ} (ha₀ : 0 < a₀) (hp₀ : (1 / 5 : ℝ) ≤ p₀) :
    ∃ Q : ℝ → ℝ, ∃ M > 0,
      ContDiffOn ℝ 2 Q (Icc 0 1) ∧
      StrictMonoOn Q (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ derivWithin Q (Icc 0 1) x ∧ derivWithin Q (Icc 0 1) x ≤ M) ∧
      IsHJBSolution (Real.sqrt 2) 5 (1 / 2) a₀ (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) p₀ Q ∧
      (let u_fb : ℝ → ℝ := fun r ↦ ((1 - r) * derivWithin Q (Icc 0 1) r) ^ ((5 : ℝ) / (5 - 1))
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (P : Measure Ω) (W u p r L U : ℝ≥0 → Ω → ℝ),
        IsAdmissibleControl ℱ P W (1 / 2) (some p₀) 5 (1 / 2) (Real.sqrt 2)
          a₀ (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) u p r L U ∧
          (∀ t ω, u t ω = u_fb (r t ω) ∧ p t ω = p₀) ∧
          HasObjectiveValue P a₀ (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) u p r L (Q (1 / 2)) ∧
          objectiveValue P a₀ (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) u p r L =
            valueFn (1 / 2) (some p₀) 5 (1 / 2) (Real.sqrt 2)
              a₀ (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) ∧
          valueFn (1 / 2) (some p₀) 5 (1 / 2) (Real.sqrt 2)
            a₀ (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) = Q (1 / 2)) := by
  have hσ : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hγ : (1 : ℝ) < 5 := by norm_num
  have hδ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have ha₁ : (0 : ℝ) < 3 / 10 := by norm_num
  have ha₁_le : (3 / 10 : ℝ) ≤ 1 := by norm_num
  have ha₂ : (0 : ℝ) < 5 := by norm_num
  have hcᵥ : (0 : ℝ) < 1 / 5 := by norm_num
  have hα : (0 : ℝ) < 1 / 4 := by norm_num
  have hCL : (0 : ℝ) < 1 / 2 := by norm_num
  have hr₀ : (1 / 2 : ℝ) ∈ Icc 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Q, M, hM_pos, hQ_cd, hQ_bd, hQ_hjb⟩ :=
    exists_hjb_solution hσ hγ hδ ha₀ ha₁ ha₁_le ha₂ hcᵥ hp₀ hα hCL
  have hQ_eq := isHJBSolution_eq_shootY hσ hγ hδ ha₀ ha₁ ha₁_le ha₂ hcᵥ hp₀ hα hCL.le hQ_hjb
  obtain ⟨_, hshoot_mono, _, _, _, _⟩ :=
    solution_profile_shooting hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL
  have hQ_mono : StrictMonoOn Q (Icc 0 1) := by
    intro x hx y hy hxy
    rw [(hQ_eq x hx).1, (hQ_eq y hy).1]
    exact hshoot_mono hx hy hxy
  obtain ⟨Ω, mΩ, ℱ, P, W, u, p, r, L, U, hadm, hfb, hobj, hobj_eq, hval_eq⟩ :=
    optimal_control hr₀ hσ hγ hδ ha₀ ha₁ ha₁_le ha₂ hcᵥ hp₀ hα hCL hQ_hjb
  exact ⟨Q, M, hM_pos, hQ_cd, hQ_mono, hQ_bd, hQ_hjb, Ω, mΩ, ℱ, P, W, u, p, r, L, U,
    hadm, hfb, hobj, hobj_eq, hval_eq⟩

/-- Closed-parameter specialization of `example2_hjb_and_optimal_control` at `a₀ = 1, p₀ = 1`,
exhibiting intended-domain joint non-vacuity of the full optimal stochastic control theorem. -/
theorem example2_closed_optimal_control :
    ∃ Q : ℝ → ℝ, ∃ M : ℝ, 0 < M ∧
      ContDiffOn ℝ 2 Q (Icc 0 1) ∧
      StrictMonoOn Q (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ derivWithin Q (Icc 0 1) x ∧ derivWithin Q (Icc 0 1) x ≤ M) ∧
      IsHJBSolution (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 Q ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
        (P : Measure Ω) (W u p r L U : ℝ≥0 → Ω → ℝ),
        IsAdmissibleControl ℱ P W (1 / 2) (some 1) 5 (1 / 2) (Real.sqrt 2)
          1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) u p r L U ∧
          (∀ t ω, u t ω = ((1 - r t ω) * derivWithin Q (Icc 0 1) (r t ω)) ^ ((5 : ℝ) / (5 - 1)) ∧
            p t ω = 1) ∧
          HasObjectiveValue P 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) u p r L (Q (1 / 2)) ∧
          valueFn (1 / 2) (some 1) 5 (1 / 2) (Real.sqrt 2)
            1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) = Q (1 / 2) := by
  obtain ⟨Q, M, hM_pos, hQ_cd, hQ_mono, hQ_bd, hQ_hjb, Ω, mΩ, ℱ, P, W, u, p, r, L, U,
    hadm, hfb, hobj, _, hval_eq⟩ :=
    example2_hjb_and_optimal_control (a₀ := 1) (p₀ := 1) one_pos (by norm_num)
  exact ⟨Q, M, hM_pos, hQ_cd, hQ_mono, hQ_bd, hQ_hjb, Ω, mΩ, ℱ, P, W, u, p, r, L, U,
    hadm, hfb, hobj, hval_eq⟩

/-- **Section 5 `Example 3` (Variation of Shooting Parameter `k₁ < k* < k₃`)**: for any valid
bounded-price parameters and `k₁ < optShootParam < k₃`, `(W_k, Y_k)` and the positive-regime
feedback investment `((1 - x) * W_k(x))^(γ/(γ-1))` are strictly ordered between `k₁`, `k*`,
and `k₃`. -/
theorem example3_shooting_sandwich {σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁ k₃ : ℝ}
    (hσ : σ ≠ 0) (hγ : 1 < γ) (hδ : 0 ≤ δ) (ha₀ : 0 < a₀) (ha₁_le : a₁ ≤ 1)
    (ha₂ : 0 < a₂) (hcᵥ : 0 < cᵥ) (hp₀ : cᵥ ≤ p₀) (hα : 0 < α)
    (hk₁ : k₁ < optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀)
    (hk₃ : optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ < k₃) :
    let k_star := optShootParam σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀
    (∀ x ∈ Ioc (0 : ℝ) 1,
      shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁ x < shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star x ∧
      shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star x < shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₃ x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁ x < shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star x ∧
      shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star x < shootY σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₃ x) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      0 ≤ shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁ x →
        ((1 - x) * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁ x) ^ (γ / (γ - 1)) <
          ((1 - x) * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star x) ^ (γ / (γ - 1)) ∧
        ((1 - x) * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star x) ^ (γ / (γ - 1)) <
          ((1 - x) * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₃ x) ^ (γ / (γ - 1))) := by
  intro k_star
  have hc1 := shoot_comparison (C_L := C_L) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hk₁
  have hc3 := shoot_comparison (C_L := C_L) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hk₃
  refine ⟨fun x hx ↦ ⟨hc1.1 x hx, hc3.1 x hx⟩, fun x hx ↦ ⟨hc1.2 x hx, hc3.2 x hx⟩,
    fun x hx hw1 ↦ ?_⟩
  have hpos : 0 < γ / (γ - 1) := div_pos (by linarith) (sub_pos.mpr hγ)
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx_ioc : x ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self hx
  have hlt1 : (1 - x) * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₁ x <
      (1 - x) * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star x :=
    mul_lt_mul_of_pos_left (hc1.1 x hx_ioc) h1x
  have hlt2 : (1 - x) * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k_star x <
      (1 - x) * shootW σ γ δ a₀ a₁ a₂ cᵥ α C_L p₀ k₃ x :=
    mul_lt_mul_of_pos_left (hc3.1 x hx_ioc) h1x
  exact ⟨Real.rpow_lt_rpow (mul_nonneg h1x.le hw1) hlt1 hpos,
    Real.rpow_lt_rpow (mul_nonneg h1x.le (hw1.trans (hc1.1 x hx_ioc).le)) hlt2 hpos⟩

/-- Explicit concrete `k₁ < k* < k₃` sandwich witness on the closed `Example 2` parameter set
with `k₁ = -10` and `k₃ = 2`. -/
theorem example3_closed_bounds_example2 :
    let k_star := optShootParam (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1
    (-10 < k_star ∧ k_star < 2) ∧
    (∀ x ∈ Ioc (0 : ℝ) 1,
      shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 (-10) x <
        shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 k_star x ∧
      shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 k_star x <
        shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 2 x) := by
  intro k_star
  have hσ : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hσ2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hγ : (1 : ℝ) < 5 := by norm_num
  have hδ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have ha₀ : (0 : ℝ) < 1 := one_pos
  have ha₁_le : (3 / 10 : ℝ) ≤ 1 := by norm_num
  have ha₂ : (0 : ℝ) < 5 := by norm_num
  have hcᵥ : (0 : ℝ) < 1 / 5 := by norm_num
  have hp₀ : (1 / 5 : ℝ) ≤ 1 := by norm_num
  have hα : (0 : ℝ) < 1 / 4 := by norm_num
  have hCL : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hk_star_zero : shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1
      k_star 1 = 0 :=
    shootW_optShootParam_one_eq_zero hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL
  have hW_pos_two : 0 < shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1
      2 1 := by
    have h1 := shoot_large_k (C_L := 1 / 2) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hCL
    have hgt : (2 / (Real.sqrt 2) ^ 2) * (1 * (1 : ℝ) ^ (1 - (3 / 10 : ℝ))) < 2 := by
      rw [hσ2, Real.one_rpow]; norm_num
    let W := shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 2
    let W' := shootWDeriv (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 2
    obtain ⟨k₂, hk₂_pos, hlarge⟩ := h1
    by_contra hle
    push Not at hle
    have hW0 : W 0 = 1 / 2 := shootW_zero _ _ _ _ _ _ _ _ _ _ 2
    have hW'0 : W' 0 = 2 := shootWDeriv_zero hσ ha₁_le ha₂ hα 2
    have hW'_cont0 : ContinuousWithinAt W' (Icc 0 1) 0 :=
      (continuousOn_shootWDeriv hγ ha₁_le ha₂ 2) 0 ⟨le_rfl, zero_le_one⟩
    have hnear : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, 0 < W' t :=
      hW'_cont0.eventually (Ioi_mem_nhds (by rw [hW'0]; norm_num))
    obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhdsWithin_iff.mp hnear
    let δ₀ : ℝ := min (1 / 2) (η / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (half_pos hη_pos)
    have hδ₀_le : δ₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hW_gt : ∀ t ∈ Ioc (0 : ℝ) δ₀, (1 / 2 : ℝ) < W t := by
      intro t ht
      have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (ht.2.trans hδ₀_le)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope W W' ht.1
        ((continuousOn_shootW hγ ha₁_le ha₂ 2).mono hsub)
        (fun s hs ↦ hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
          ⟨hs.1, hs.2.trans_le (ht.2.trans hδ₀_le)⟩)
      have hc_dist : dist c 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
        exact hc.2.trans_le (ht.2.trans ((min_le_right _ _).trans (half_lt_self hη_pos).le))
      have hWc_pos : 0 < W' c := hη ⟨hc_dist, hsub (Ioo_subset_Icc_self hc)⟩
      rw [hW0, sub_zero] at hslope
      have : 0 < (W t - 1 / 2) / t := hslope ▸ hWc_pos
      linarith [(div_pos_iff_of_pos_right ht.1).mp this]
    let S : Set ℝ := {x ∈ Icc δ₀ 1 | W x ≤ 1 / 2}
    have hS_ne : S.Nonempty := ⟨1, ⟨hδ₀_le, le_rfl⟩, hle.trans (by norm_num)⟩
    have hS_closed : IsClosed S :=
      ((continuousOn_shootW hγ ha₁_le ha₂ 2).mono (Icc_subset_Icc_left hδ₀_pos.le))
        |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨δ₀, fun _ hx ↦ hx.1.1⟩
    let a : ℝ := sInf S
    have ha_mem : a ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ha_ioc : a ∈ Ioc (0 : ℝ) 1 := ⟨hδ₀_pos.trans_le ha_mem.1.1, ha_mem.1.2⟩
    have hge_before : ∀ s ∈ Ico (0 : ℝ) a, (1 / 2 : ℝ) ≤ W s := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · rw [hW0]
      · by_cases hs_d : s ≤ δ₀
        · exact (hW_gt s ⟨hs_pos, hs_d⟩).le
        · push Not at hs_d
          by_contra hs_lt
          push Not at hs_lt
          exact (csInf_le hS_bdd ⟨⟨hs_d.le, hs.2.le.trans ha_ioc.2⟩, hs_lt.le⟩).not_gt hs.2
    have hWa_ge : (1 / 2 : ℝ) ≤ W a := by
      have htend : ContinuousWithinAt W (Ico 0 a) a :=
        ((continuousOn_shootW hγ ha₁_le ha₂ 2) a (Ioc_subset_Icc_self ha_ioc)).mono
          fun t ht ↦ ⟨ht.1, ht.2.le.trans ha_ioc.2⟩
      have : (𝓝[Ico (0 : ℝ) a] a).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ha_ioc.1.ne]
        exact ⟨ha_ioc.1.le, le_rfl⟩
      exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hge_before)
    have hWa_eq : W a = 1 / 2 := le_antisymm ha_mem.2 hWa_ge
    have hW'a_nonpos : W' a ≤ 0 := by
      have hd_sub : HasDerivWithinAt W (W' a) (Icc 0 a) a :=
        (hasDerivWithinAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
          (Ioc_subset_Icc_self ha_ioc)).mono (Icc_subset_Icc_right ha_ioc.2)
      have htend : Tendsto (slope W a) (𝓝[Ico (0 : ℝ) a] a) (𝓝 (W' a)) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp hd_sub).mono_left
          (nhdsWithin_mono a fun t ht ↦ ⟨⟨ht.1, ht.2.le⟩, ht.2.ne⟩)
      have : (𝓝[Ico (0 : ℝ) a] a).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ha_ioc.1.ne]
        exact ⟨ha_ioc.1.le, le_rfl⟩
      exact le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        rw [slope_def_field, hWa_eq]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hge_before t ht))
          (sub_neg.mpr ht.2).le)
    have hint := shootW_integral_eq (σ := Real.sqrt 2) (γ := 5) (δ := 1 / 2) (a₀ := 1)
      (a₁ := 3 / 10) (a₂ := 5) (cᵥ := 1 / 5) (α := 1 / 4) (C_L := 1 / 2) (p₀ := 1) (k := 2)
      hσ hγ ha₁_le ha₂ (Ioc_subset_Icc_self ha_ioc)
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..a, W s :=
      intervalIntegral.integral_nonneg ha_ioc.1.le fun s hs ↦ by
        rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
        · linarith
        · linarith [hge_before s ⟨hs.1, hs_lt⟩]
    have hinit : (1 / 4 : ℝ) * shootInitY (Real.sqrt 2) 5 (1 / 4) (1 / 2) 2 =
        2 + 4 * extF 5 (1 / 2) := by
      rw [shootInitY_def, hσ2]; ring
    have h1a : (1 - a) ^ ((5 : ℝ) / (5 - 1)) ≤ 1 :=
      Real.rpow_le_one (sub_nonneg.mpr ha_ioc.2) (by linarith [ha_ioc.1]) (by positivity)
    have hF_le : (5 - 1) * (1 - a) ^ ((5 : ℝ) / (5 - 1)) * extF 5 (1 / 2) ≤
        4 * extF 5 (1 / 2) := by
      have := mul_le_mul_of_nonneg_left h1a (show (0 : ℝ) ≤ 4 by norm_num)
      have := mul_le_mul_of_nonneg_right this (extF_nonneg 5 (1 / 2))
      linarith
    have hG_le : extG 1 (3 / 10) 5 (1 / 5) 1 a ≤ 1 := by
      simpa using extG_le_of_le_one (r := a) zero_le_one ha₁_le (by norm_num)
        (by norm_num) one_pos (Ioc_subset_Icc_self ha_ioc)
    have hδ_nn : 0 ≤ (1 / 2 : ℝ) * a * (1 / 2) := by linarith [ha_ioc.1]
    have hW'a_nn : W' a ≤ 0 := hW'a_nonpos
    dsimp only [W] at hWa_eq
    change shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 2 a =
      1 / 2 at hWa_eq
    rw [hWa_eq, hσ2, hinit] at hint
    change (∫ s in (0 : ℝ)..a,
      shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 2 s) ≥ 0 at hint_nn
    linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) hint_nn]
  have hW_neg_ten : shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1
      (-10) 1 < 0 := by
    let B : ℝ := (1 / 4 + 1 / 2) * max (1 / 2 : ℝ) 0 + (5 - 1) * extF 5 (1 / 2) +
      ((Real.sqrt 2) ^ 2 / 2) * (max (1 / 2 : ℝ) 0 + 1)
    have hF_le : extF 5 (1 / 2) ≤ 1 := by
      rw [extF_of_nonneg (by norm_num)]
      exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have hB_lt : B < 8 := by
      have hmax : max (1 / 2 : ℝ) 0 = 1 / 2 := max_eq_left (by norm_num)
      dsimp only [B]; rw [hσ2, hmax]; linarith [hF_le]
    have hk_bound : ((Real.sqrt 2) ^ 2 / 2) * (-10 : ℝ) + B < 0 := by
      rw [hσ2]; linarith
    let W := shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 (-10)
    let W' := shootWDeriv (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 (-10)
    have hW'_bd : ∀ x ∈ Icc (0 : ℝ) 1,
        (∀ s ∈ Icc (0 : ℝ) x, W s ≤ 1 / 2) → W' x < -(1 / 2 + 1) := by
      intro x hx hle
      have hint := shootW_integral_eq (σ := Real.sqrt 2) (γ := 5) (δ := 1 / 2) (a₀ := 1)
        (a₁ := 3 / 10) (a₂ := 5) (cᵥ := 1 / 5) (α := 1 / 4) (C_L := 1 / 2) (p₀ := 1)
        (k := -10) hσ hγ ha₁_le ha₂ hx
      have hint_le : ∫ s in (0 : ℝ)..x, W s ≤ 1 / 2 := by
        have hi1 : IntervalIntegrable W volume 0 x :=
          ((continuousOn_shootW hγ ha₁_le ha₂ (-10)).mono
            (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable
        calc
          ∫ s in (0 : ℝ)..x, W s ≤ ∫ _ in (0 : ℝ)..x, (1 / 2 : ℝ) :=
            intervalIntegral.integral_mono_on hx.1 hi1 intervalIntegrable_const
              fun s hs ↦ hle s hs
          _ = x * (1 / 2) := by simp
          _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right hx.2 (by norm_num)
          _ = 1 / 2 := one_mul _
      have hF_nn : 0 ≤ (5 - 1) * (1 - x) ^ ((5 : ℝ) / (5 - 1)) * extF 5 (W x) :=
        mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _))
          (extF_nonneg 5 _)
      have hG_nn : 0 ≤ extG 1 (3 / 10) 5 (1 / 5) 1 x :=
        extG_nonneg_of_le_one zero_le_one ha₁_le (by norm_num) (by norm_num) hx
      have hδ_le : (1 / 2 : ℝ) * x * W x ≤ (1 / 2 : ℝ) * (1 / 2) := by
        calc
          (1 / 2 : ℝ) * x * W x ≤ (1 / 2 : ℝ) * x * (1 / 2) :=
            mul_le_mul_of_nonneg_left (hle x ⟨hx.1, le_rfl⟩) (by linarith [hx.1])
          _ ≤ (1 / 2 : ℝ) * 1 * (1 / 2) := by nlinarith [hx.2]
          _ = (1 / 2 : ℝ) * (1 / 2) := by rw [mul_one]
      have hinit : (1 / 4 : ℝ) * shootInitY (Real.sqrt 2) 5 (1 / 4) (1 / 2) (-10) =
          -10 + 4 * extF 5 (1 / 2) := by
        rw [shootInitY_def, hσ2]; ring
      rw [hinit] at hint
      dsimp only [W, W'] at hint_le ⊢
      dsimp only [B] at hk_bound
      rw [hσ2] at hint hk_bound
      linarith
    have hT_empty : ¬ ∃ x ∈ Icc (0 : ℝ) 1, 0 ≤ W' x := by
      rintro ⟨x₀, hx₀, hx₀_nn⟩
      let T : Set ℝ := {x ∈ Icc 0 1 | 0 ≤ W' x}
      have hT_closed : IsClosed T :=
        (continuousOn_shootWDeriv hγ ha₁_le ha₂ (-10)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      have hT_bdd : BddBelow T := ⟨0, fun _ hx ↦ hx.1.1⟩
      let t₀ : ℝ := sInf T
      have ht₀_mem : t₀ ∈ T := hT_closed.csInf_mem ⟨x₀, hx₀, hx₀_nn⟩ hT_bdd
      have ht₀_pos : 0 < t₀ := by
        refine lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ ?_
        have := ht₀_mem.2
        rw [← h0, show W' 0 = -10 from shootWDeriv_zero hσ ha₁_le ha₂ hα (-10)] at this
        linarith
      have hW'_neg : ∀ s ∈ Ioo (0 : ℝ) t₀, W' s < 0 := fun s hs ↦ by
        by_contra h
        push Not at h
        exact (csInf_le hT_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩, h⟩).not_gt hs.2
      have hW_anti : AntitoneOn W (Icc 0 t₀) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀)
          ((continuousOn_shootW hγ ha₁_le ha₂ (-10)).mono (Icc_subset_Icc_right ht₀_mem.1.2))
          (fun s hs ↦ (hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
            ⟨(interior_Icc (a := (0 : ℝ)) (b := t₀) ▸ hs).1,
              (interior_Icc (a := (0 : ℝ)) (b := t₀) ▸ hs).2.trans_le ht₀_mem.1.2⟩
              |>.differentiableAt.differentiableWithinAt))
          fun s hs ↦ by
            have hs' := interior_Icc (a := (0 : ℝ)) (b := t₀) ▸ hs
            rw [(hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
              ⟨hs'.1, hs'.2.trans_le ht₀_mem.1.2⟩).deriv]
            exact (hW'_neg s hs').le
      have := hW'_bd t₀ ht₀_mem.1 fun s hs ↦
        (hW_anti ⟨le_rfl, ht₀_pos.le⟩ hs hs.1).trans (by simp [W])
      have := ht₀_mem.2
      linarith
    have hW'_all : ∀ x ∈ Ioo (0 : ℝ) 1, W' x < 0 := fun x hx ↦ by
      by_contra h; push Not at h; exact hT_empty ⟨x, Ioo_subset_Icc_self hx, h⟩
    have hanti : AntitoneOn W (Icc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (continuousOn_shootW hγ ha₁_le ha₂ (-10))
        (fun x hx ↦ (hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
          (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          have hx' := interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hx
          rw [(hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hx').deriv]
          exact (hW'_all x hx').le
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope W W' zero_lt_one
      (continuousOn_shootW hγ ha₁_le ha₂ (-10))
      (fun s hs ↦ hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hs)
    have hW'_ξ := hW'_bd ξ (Ioo_subset_Icc_self hξ)
      fun s hs ↦ (hanti ⟨le_rfl, zero_le_one⟩ ⟨hs.1, hs.2.trans hξ.2.le⟩ hs.1).trans (by simp [W])
    rw [show W 0 = 1 / 2 from shootW_zero _ _ _ _ _ _ _ _ _ _ (-10), sub_zero] at hslope
    change W 1 < 0; linarith
  have hk1 : (-10 : ℝ) < k_star := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hk_eq | hlt
    · rw [hk_eq] at hk_star_zero; linarith
    · have := (shoot_comparison (C_L := 1 / 2) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hlt).1
        1 ⟨zero_lt_one, le_rfl⟩
      linarith
  have hk3 : k_star < (2 : ℝ) := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hk_eq | hlt
    · rw [← hk_eq] at hk_star_zero; linarith
    · have := (shoot_comparison (C_L := 1 / 2) hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hlt).1
        1 ⟨zero_lt_one, le_rfl⟩
      linarith
  exact ⟨⟨hk1, hk3⟩, (example3_shooting_sandwich hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hk1 hk3).1⟩

end Section5Examples

/-! ### 2. Formalized Counterexamples for Source Discrepancies 2 and 3 -/

section SourceErrata

/-- **Erratum 2 (`lemma: comparison lemma` endpoint equality)**: in `main.tex`,
`lemma: comparison lemma` asserts `W_{k₁}(1) = W_{k₂}(1)` for `k₂ < k₁`. On valid `Example 2`
parameters (`C_L = 0.5, σ = √2, γ = 5, a₀ = 1, a₁ = 0.3, a₂ = 5, δ = 0.5, cᵥ = 0.2, p₀ = 1,
α = 0.25`) with `k₂ = 0 < k₁ = 1`, `W₀(1) < W₁(1)` holds strictly. -/
theorem erratum2_comparison_endpoint_strict :
    shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 0 1 <
      shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 1 1 ∧
    shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 1 1 ≠
      shootW (Real.sqrt 2) 5 (1 / 2) 1 (3 / 10) 5 (1 / 5) (1 / 4) (1 / 2) 1 0 1 := by
  have hlt := (shoot_comparison (σ := Real.sqrt 2) (γ := 5) (δ := 1 / 2) (a₀ := 1)
    (a₁ := 3 / 10) (a₂ := 5) (cᵥ := 1 / 5) (α := 1 / 4) (C_L := 1 / 2) (p₀ := 1)
    (k₂ := 0) (k₁ := 1) (by positivity) (by norm_num) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one).1 1 ⟨zero_lt_one, le_rfl⟩
  exact ⟨hlt, hlt.ne'⟩

private lemma erratum3_four_neg_half : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num

private lemma erratum3_extG_eq {x : ℝ} :
    extG (1 / 100) (1 / 2) 1 1 4 x = (3 * x + x ^ 2) / 200 := by
  rw [extG_of_le_one (by norm_num), erratum3_four_neg_half, Real.rpow_one]
  ring

private lemma erratum3_extGDeriv_eq {x : ℝ} (hx : 0 < x) :
    extGDeriv (1 / 100) (1 / 2) 1 1 4 x = (3 + 2 * x) / 200 := by
  rw [extGDeriv_of_le_one (by norm_num), erratum3_four_neg_half, Real.rpow_one]
  field_simp [hx.ne']
  ring

/-- **Erratum 3 (`lemma: large k` local maximum & `(eq: k^*)`) — Step 1**: for the valid
strictly interior bounded-price parameters `σ = √2, γ = 2, δ = 1/100, a₀ = 1/100, a₁ = 1/2,
a₂ = 1, cᵥ = 1, p₀ = 4, α = 1, C_L = 1`, **every** `k > 0` satisfies `0 < W_k'(x)` for all
`x ∈ [0, 1]`, hence `W_k` is strictly increasing on `[0, 1]`. -/
theorem erratum3_strictMonoOn_of_pos {k : ℝ} (hk : 0 < k) :
    let W := shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k
    let W' := shootWDeriv (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k
    (∀ x ∈ Icc (0 : ℝ) 1, 0 < W' x) ∧ StrictMonoOn W (Icc 0 1) := by
  intro W W'
  have hσ : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hσ2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hγ : (1 : ℝ) < 2 := one_lt_two
  have hδ : (0 : ℝ) ≤ 1 / 100 := by norm_num
  have ha₀ : (0 : ℝ) < 1 / 100 := by positivity
  have ha₁_le : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have ha₂ : (0 : ℝ) < 1 := one_pos
  have hcᵥ : (0 : ℝ) < 1 := one_pos
  have hp₀ : (1 : ℝ) ≤ 4 := by norm_num
  have hα : (0 : ℝ) < 1 := one_pos
  have hW'_cont : ContinuousOn W' (Icc 0 1) := continuousOn_shootWDeriv hγ ha₁_le ha₂ k
  have hW'_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < W' x := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₀, hx₀, hx₀_le⟩ := hcon
    let S : Set ℝ := {x ∈ Icc 0 1 | W' x ≤ 0}
    have hS_closed : IsClosed S := hW'_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
    let a : ℝ := sInf S
    have ha_mem : a ∈ S := hS_closed.csInf_mem ⟨x₀, hx₀, hx₀_le⟩ hS_bdd
    have ha_ne0 : a ≠ 0 := fun h0 ↦ by
      have := ha_mem.2
      rw [h0, show W' 0 = k from shootWDeriv_zero hσ ha₁_le ha₂ hα k] at this
      linarith
    have ha_ioc : a ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ha_mem.1.1 ha_ne0.symm, ha_mem.1.2⟩
    have hpos_before : ∀ t ∈ Ico (0 : ℝ) a, 0 < W' t := fun t ht ↦ by
      by_contra hle; push Not at hle
      exact (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ha_ioc.2⟩, hle⟩).not_gt ht.2
    have hW_mono : StrictMonoOn W (Icc 0 a) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 a)
        ((continuousOn_shootW hγ ha₁_le ha₂ k).mono (Icc_subset_Icc_right ha_ioc.2))
        fun t ht ↦ by
          have ht' := interior_Icc (a := (0 : ℝ)) (b := a) ▸ ht
          rw [(hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα
            ⟨ht'.1, ht'.2.trans_le ha_ioc.2⟩).deriv]
          exact hpos_before t ⟨ht'.1.le, ht'.2⟩
    have hW_ge1 : ∀ t ∈ Icc (0 : ℝ) a, 1 ≤ W t := fun t ht ↦ by
      rw [show (1 : ℝ) = W 0 from (shootW_zero _ _ _ _ _ _ _ _ _ _ k).symm]
      exact hW_mono.monotoneOn ⟨le_rfl, ha_ioc.1.le⟩ ht ht.1
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..a, W s :=
      intervalIntegral.integral_nonneg ha_ioc.1.le fun s hs ↦ by linarith [hW_ge1 s hs]
    have hinit : (1 : ℝ) * shootInitY (Real.sqrt 2) 2 1 1 k = k + 1 := by
      rw [shootInitY_def, hσ2, extF_of_nonneg zero_le_one]
      norm_num
    have hint_eq := shootW_integral_eq (σ := Real.sqrt 2) (γ := 2) (δ := 1 / 100)
      (a₀ := 1 / 100) (a₁ := 1 / 2) (a₂ := 1) (cᵥ := 1) (α := 1) (C_L := 1) (p₀ := 4) (k := k)
      hσ hγ ha₁_le ha₂ ha_mem.1
    have hWa_ge1 : 1 ≤ W a := hW_ge1 a ⟨ha_ioc.1.le, le_rfl⟩
    have hFa : extF 2 (W a) = (W a) ^ 2 := by
      rw [extF_of_nonneg (by linarith), show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two]
    dsimp only [W, W'] at hint_nn hWa_ge1 hFa
    rw [hσ2, erratum3_extG_eq, hinit] at hint_eq
    have ha_lt1 : a < 1 := by
      refine lt_of_le_of_ne ha_ioc.2 fun ha1 ↦ ?_
      rw [ha1] at hint_eq
      have hpow0 : (1 - (1 : ℝ)) ^ ((2 : ℝ) / (2 - 1)) = 0 := by
        rw [sub_self, Real.zero_rpow (by norm_num)]
      rw [hpow0] at hint_eq
      have hW'a : shootWDeriv (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k 1 ≤ 0 := by
        have htmp := ha_mem.2
        rw [ha1] at htmp
        exact htmp
      have hW1 : 1 ≤ shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k 1 := by
        have htmp := hWa_ge1
        rw [ha1] at htmp
        exact htmp
      rw [ha1] at hint_nn
      linarith
    have ha_ioo : a ∈ Ioo (0 : ℝ) 1 := ⟨ha_ioc.1, ha_lt1⟩
    have hW'a_ge : 0 ≤ W' a := by
      have htend : ContinuousWithinAt W' (Ico 0 a) a :=
        (hW'_cont a ha_mem.1).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans ha_ioc.2⟩
      have : (𝓝[Ico (0 : ℝ) a] a).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ha_ioo.1.ne]
        exact ⟨ha_ioo.1.le, le_rfl⟩
      exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin
        fun t ht ↦ (hpos_before t ht).le)
    have hW'a_zero : W' a = 0 := le_antisymm ha_mem.2 hW'a_ge
    have haWa_nn : 0 ≤ (1 / 100 : ℝ) * a * W a := by
      have : 0 ≤ W a := by linarith [hWa_ge1]
      exact mul_nonneg (mul_nonneg (by norm_num) ha_ioo.1.le) this
    have hprod_gt : (49 / 50 : ℝ) < (1 - a) ^ 2 * (W a) ^ 2 := by
      have hrp : (1 - a) ^ ((2 : ℝ) / (2 - 1)) = (1 - a) ^ 2 := by
        rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two]
      have ha2_le : (3 * a + a ^ 2) / 200 ≤ 4 / 200 := by
        nlinarith [ha_ioo.1, ha_ioo.2]
      dsimp only [W, W'] at hW'a_zero haWa_nn
      rw [hrp, hFa, hW'a_zero] at hint_eq
      linarith
    have hprod_lin : (49 / 50 : ℝ) < (1 - a) * (W a) ^ 2 := by
      have hsq_le : (1 - a) ^ 2 ≤ 1 - a := by nlinarith [ha_ioo.1, ha_ioo.2]
      exact hprod_gt.trans_le (mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _))
    have hd2 := hasDerivAt_shootWDeriv (σ := Real.sqrt 2) (γ := 2) (δ := 1 / 100)
      (a₀ := 1 / 100) (a₁ := 1 / 2) (a₂ := 1) (cᵥ := 1) (α := 1) (C_L := 1) (p₀ := 4) (k := k)
      hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα ha_ioo
    let d : ℝ := 2 * (1 - a) * (W a) ^ 2 - (3 + 2 * a) / 200 + (1 + 1 / 100) * W a
    have hd_eq : (2 / (Real.sqrt 2) ^ 2) * (2 * (1 - a) ^ (1 / (2 - 1 : ℝ)) *
          extF 2 (W a) -
        (2 - 1) * (1 - a) ^ (2 / (2 - 1 : ℝ)) * extFDeriv 2 (W a) * W' a +
        (1 / 100) * a * W' a - extGDeriv (1 / 100) (1 / 2) 1 1 4 a +
        (1 + 1 / 100) * W a) = d := by
      dsimp only [W, W', d] at hW'a_zero hFa ⊢
      rw [hσ2, hW'a_zero, hFa, erratum3_extGDeriv_eq ha_ioo.1,
        show (1 : ℝ) / (2 - 1) = 1 by norm_num, Real.rpow_one]
      ring
    dsimp only [W, W'] at hd_eq
    rw [hd_eq] at hd2
    have hd_pos : 0 < d := by
      dsimp only [d]; linarith [ha_ioo.1, ha_ioo.2]
    have hd_nonpos : d ≤ 0 := by
      have htend : Tendsto (slope W' a) (𝓝[Ico (0 : ℝ) a] a) (𝓝 d) :=
        hd2.tendsto_slope.mono_left (nhdsWithin_mono a fun t ht ↦ ne_of_lt ht.2)
      have : (𝓝[Ico (0 : ℝ) a] a).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ha_ioo.1.ne]
        exact ⟨ha_ioo.1.le, le_rfl⟩
      exact le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        rw [slope_def_field, hW'a_zero, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hpos_before t ht).le (sub_neg.mpr ht.2).le)
    linarith
  refine ⟨hW'_pos, strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuousOn_shootW hγ ha₁_le ha₂ k) fun x hx ↦ ?_⟩
  have hx' := interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hx
  rw [(hasDerivAt_shootW hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα hx').deriv]
  exact hW'_pos x (Ioo_subset_Icc_self hx')

/-- **Erratum 3 — Step 2**: even on the same strictly interior parameter set where
`W_k''(0) = 599 / 200 - 2 k < 0` for `k > 3 / 2` (reproducing the derivative sign calculation in
`main.tex:2262-2264`), `W_k` has no local maximum at `0` (nor anywhere in `[0, 1)`). -/
theorem erratum3_deriv_zero_neg {k : ℝ} (hk : 3 / 2 < k) :
    let W' := shootWDeriv (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k
    HasDerivWithinAt W' (599 / 200 - 2 * k) (Icc 0 1) 0 ∧ 599 / 200 - 2 * k < 0 := by
  intro W'
  have hσ : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hσ2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hγ : (1 : ℝ) < 2 := one_lt_two
  have hδ : (0 : ℝ) ≤ 1 / 100 := by norm_num
  have ha₀ : (0 : ℝ) < 1 / 100 := by positivity
  have ha₁_le : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have ha₂ : (0 : ℝ) < 1 := one_pos
  have hcᵥ : (0 : ℝ) < 1 := one_pos
  have hp₀ : (1 : ℝ) ≤ 4 := by norm_num
  have hα : (0 : ℝ) < 1 := one_pos
  let W := shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k
  let Y := shootY (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k
  have hW_ge1 : ∀ x ∈ Icc (0 : ℝ) 1, 1 ≤ W x := by
    have hmono := (erratum3_strictMonoOn_of_pos (k := k) (by linarith)).2
    intro x hx
    rw [show (1 : ℝ) = W 0 from (shootW_zero _ _ _ _ _ _ _ _ _ _ k).symm]
    exact hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1
  have hEq : EqOn W'
      (fun x : ℝ ↦ -(1 - x) ^ 2 * (W x) ^ 2 + (1 / 100) * x * W x -
        (3 * x + x ^ 2) / 200 + Y x)
      (Icc 0 1) := by
    intro x hx
    have hWx : 0 ≤ W x := by linarith [hW_ge1 x hx]
    dsimp only [W']
    rw [shootWDeriv_def, shootRHS_def, hσ2, erratum3_extG_eq, extF_of_nonneg hWx,
      show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two, Real.rpow_two]
    dsimp only [W, Y]; ring
  have hW_d := hasDerivWithinAt_shootW (C_L := 1) (k := k)
    hσ hγ hδ ha₀ ha₁_le ha₂ hcᵥ hp₀ hα ⟨le_rfl, zero_le_one⟩
  have hY_d := hasDerivWithinAt_shootY (σ := Real.sqrt 2) (γ := 2) (δ := 1 / 100)
    (a₀ := 1 / 100) (a₁ := 1 / 2) (a₂ := 1) (cᵥ := 1) (α := 1) (C_L := 1) (p₀ := 4) (k := k)
    hγ ha₁_le ha₂ ⟨le_rfl, zero_le_one⟩
  have h1x : HasDerivWithinAt (fun x : ℝ ↦ -(1 - x) ^ 2) 2 (Icc 0 1) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
    exact ((h1.pow 2).neg.congr_deriv (by norm_num)).hasDerivWithinAt
  have hW2 : HasDerivWithinAt (fun x : ℝ ↦ (W x) ^ 2) (2 * k) (Icc 0 1) 0 := by
    refine (hW_d.pow 2).congr_deriv ?_
    rw [shootW_zero, shootWDeriv_zero hσ ha₁_le ha₂ hα k]
    norm_num
  have hxW : HasDerivWithinAt (fun x : ℝ ↦ (1 / 100 : ℝ) * x * W x) (1 / 100) (Icc 0 1) 0 := by
    refine (((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).const_mul (1 / 100)).mul hW_d).congr_deriv ?_
    rw [shootW_zero]
    simp only [id_eq, mul_zero, zero_mul, add_zero]
    norm_num
  have hx2 : HasDerivWithinAt (fun x : ℝ ↦ (3 * x + x ^ 2) / 200) (3 / 200) (Icc 0 1) 0 := by
    have hd := (hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).const_mul 3 |>.add
      ((hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).pow 2) |>.div_const 200
    exact hd.congr_deriv (by simp)
  have hcomb : HasDerivWithinAt
      (fun x : ℝ ↦ -(1 - x) ^ 2 * (W x) ^ 2 + (1 / 100) * x * W x -
        (3 * x + x ^ 2) / 200 + Y x)
      (599 / 200 - 2 * k) (Icc 0 1) 0 := by
    refine ((((h1x.mul hW2).add hxW).sub hx2).add hY_d).congr_deriv ?_
    dsimp only [W]
    rw [shootW_zero, show -(1 - (0 : ℝ)) ^ 2 = -1 by norm_num]
    ring
  refine ⟨hcomb.congr hEq (hEq ⟨le_rfl, zero_le_one⟩), by linarith⟩

/-- **Erratum 3 (`lemma: large k` local maximum disproof)**: on the valid strictly interior
bounded-price parameter set `σ = √2, γ = 2, δ = 1/100, a₀ = 1/100, a₁ = 1/2, a₂ = 1, cᵥ = 1,
p₀ = 4, α = 1, C_L = 1`, no `k > 0` admits a local maximum of `W_k` on `[0, 1)` (neither at `0` nor
in `(0, 1)`), refuting the existential `k₂ > 0` local-maximum assertion of `lemma: large k`. -/
theorem erratum3_large_k_no_local_max :
    (∀ k > 0,
      (∀ x ∈ Ico (0 : ℝ) 1,
        ¬ IsLocalMaxOn
          (shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k) (Icc 0 1) x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        ¬ IsLocalMax
          (shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k) x)) ∧
    ¬ ∃ k₂ : ℝ, 0 < k₂ ∧ ∀ k > k₂,
      (∀ x ∈ Icc (0 : ℝ) 1,
        0 < shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k x) ∧
      ∃ x ∈ Ico (0 : ℝ) 1,
        IsLocalMaxOn
          (shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k) (Icc 0 1) x := by
  have hno : ∀ k > 0,
      (∀ x ∈ Ico (0 : ℝ) 1,
        ¬ IsLocalMaxOn
          (shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k) (Icc 0 1) x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        ¬ IsLocalMax
          (shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k) x) := by
    intro k hk
    have hmono := (erratum3_strictMonoOn_of_pos hk).2
    have hco : ∀ x ∈ Ico (0 : ℝ) 1,
        ¬ IsLocalMaxOn
          (shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k) (Icc 0 1) x := by
      intro x hx hmax
      obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp hmax
      let y : ℝ := min (x + δ / 2) 1
      have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨le_min (by linarith [hx.1]) zero_le_one, min_le_right _ _⟩
      have hxy : x < y := lt_min (by linarith) hx.2
      have hydist : dist y x < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
        have : y ≤ x + δ / 2 := min_le_left _ _
        linarith
      have hle : shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k y ≤
          shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k x :=
        hδ_mem ⟨hydist, hy_mem⟩
      have hlt : shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k x <
          shootW (Real.sqrt 2) 2 (1 / 100) (1 / 100) (1 / 2) 1 1 1 1 4 k y :=
        hmono (Ico_subset_Icc_self hx) hy_mem hxy
      linarith
    refine ⟨hco, fun x hx hmax ↦ hco x (Ioo_subset_Ico_self hx) (hmax.isLocalMaxOn (Icc 0 1))⟩
  refine ⟨hno, ?_⟩
  rintro ⟨k₂, hk₂_pos, hlarge⟩
  have hmem := (hlarge (k₂ + 1) (by linarith)).2
  obtain ⟨x, hx, hmax⟩ := hmem
  exact (hno (k₂ + 1) (by linarith)).1 x hx hmax

end SourceErrata

end Papers.arxiv_2604_01402
