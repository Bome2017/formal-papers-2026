module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06525.InExpectationFixedN
public import Papers.arxiv_2604_06525.InExpectationAnytime
public import Papers.arxiv_2604_06525.HighProbability
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Compiling Counterexamples for Source Discrepancies

Provides compiling Lean 4 counterexamples on genuine canonical carriers (real Hilbert spaces,
smooth convex quadratics, finite probability spaces satisfying all standing and local
assumptions of `arXiv:2604.06525`), corresponding one-to-one with every entry in
`README.md#formalization-notes`:

* `counterexample_descent_one_step_equality` (`\label{lem:descent-one-step-equality}`)
* `counterexample_prop_main_recursion` (`\label{prop:main-recursion}`)
* `counterexample_stepsizeAnytime_lowerbound` and
  `counterexample_stepsizeAnytime_lowerbound_asymptotic`
  (`\label{lem:remark-stepsize-lowerbound-beta}`)
* `counterexample_squared_v_normalization` (`\label{eqn:max-var-n}`, `\label{prop:exp}`)
* `counterexample_noise_sum_relaxed` (`\label{eqn:intermedia-noise-e_k'}`,
  `\label{eqn:intermedia-noise-e_k}`, `\label{eqn:intermedia-noise-e_k-n}`)
* `counterexample_conditional_expectation_AN` (`\label{cor:remove variance}`)
* `counterexample_highProb_martingale_diff` (`\label{eqn:martingale-difference}`,
  `\label{eqn:martingale-diff}`)
* `counterexample_fixedN_missing_eta1_in_L` (`\label{cor:main-fixed-T-const}`)
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2604_06525

section QuadHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Closed-form anchored proximal step when `X = Set.univ` and `h = 0`. -/
theorem anchoredProxStep_univ_zero (yPrev y₀ g : E) {η γ : ℝ} (hη : 0 < η) (hγ : 0 ≤ γ) :
    anchoredProxStep (Set.univ : Set E) (fun _ ↦ 0) yPrev y₀ g η γ =
      (1 / (1 + γ)) • (yPrev + γ • y₀ - η • g) := by
  set z := anchoredProxStep (Set.univ : Set E) (fun _ ↦ 0) yPrev y₀ g η γ
  set v : E := g + η⁻¹ • (z - yPrev) + (γ / η) • (z - y₀)
  have hv0 : v = 0 := by
    have h1 := anchoredProxStep_optimality (X := (Set.univ : Set E)) (h := fun _ ↦ 0)
      (yPrev := yPrev) (y₀ := y₀) (g := g) Set.univ_nonempty isClosed_univ convex_univ
      (convexOn_const 0 convex_univ) continuousOn_const.lowerSemicontinuousOn hη hγ
      (z := z - v) trivial
    simp only [sub_self] at h1
    change 0 ≤ ⟪v, z - v - z⟫ at h1
    rw [sub_sub_cancel_left, inner_neg_right] at h1
    have h2 : ‖v‖ ^ 2 ≤ 0 := by
      rw [real_inner_self_eq_norm_sq] at h1
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _)))
  have hη_ne : η ≠ 0 := hη.ne'
  have h1γ_ne : (1 + γ : ℝ) ≠ 0 := by linarith
  have hscaled : η • v = 0 := by rw [hv0, smul_zero]
  have heq : (1 + γ) • z = yPrev + γ • y₀ - η • g := by
    have hexp : η • g + (z - yPrev) + γ • (z - y₀) = 0 := by
      simpa [v, smul_add, smul_smul, hη_ne, mul_div_cancel₀] using hscaled
    rw [add_smul, one_smul]
    calc z + γ • z = (η • g + (z - yPrev) + γ • (z - y₀)) + (yPrev + γ • y₀ - η • g) := by
          simp only [smul_sub]; abel
      _ = yPrev + γ • y₀ - η • g := by rw [hexp, zero_add]
  calc z = (1 / (1 + γ)) • ((1 + γ) • z) := by
        rw [smul_smul, one_div_mul_cancel h1γ_ne, one_smul]
    _ = (1 / (1 + γ)) • (yPrev + γ • y₀ - η • g) := by rw [heq]

/-- Gradient of the smooth quadratic `u ↦ (1 / 2) * ‖u‖ ^ 2` on a real Hilbert space. -/
theorem hasGradientAt_half_norm_sq (x : E) :
    HasGradientAt (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hdiff : ∀ h : E, (1 / 2 : ℝ) * ‖x + h‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 -
      (InnerProductSpace.toDual ℝ E x) h = (1 / 2 : ℝ) * ‖h‖ ^ 2 := fun h ↦ by
    rw [InnerProductSpace.toDual_apply_apply, norm_add_sq_real]; ring
  simp_rw [hdiff]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < 2 * c by linarith)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

omit [CompleteSpace E] in
/-- Convexity of `u ↦ (1 / 2) * ‖u‖ ^ 2` on `Set.univ`. -/
theorem convexOn_half_norm_sq :
    ConvexOn ℝ (Set.univ : Set E) (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) :=
  (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).smul (by norm_num)

omit [CompleteSpace E] in
/-- Zero is a subgradient of the extended zero regularizer on `Set.univ`. -/
theorem zero_mem_subdiff_hExt_univ_zero (x₀ : E) :
    (0 : E) ∈ TauCeti.subdifferential (innerₗ E) (hExt (Set.univ : Set E) (fun _ ↦ 0)) x₀ := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨by rw [hExt_of_mem trivial]; simp, by rw [hExt_of_mem trivial]; simp, fun x' ↦ ?_⟩
  rw [hExt_of_mem trivial, hExt_of_mem trivial]
  simp [innerₗ]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- Origin minimizes `u ↦ (1 / 2) * ‖u‖ ^ 2 + 0` on `Set.univ`. -/
theorem isMinimizerOn_half_norm_sq :
    IsMinimizerOn (Set.univ : Set E)
      (compositeObj (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (fun _ ↦ 0)) 0 :=
  ⟨trivial, fun x _ ↦ by
    rw [compositeObj_def, compositeObj_def]
    simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
    positivity⟩

omit [CompleteSpace E] in
/-- Exact first-order Taylor remainder of `u ↦ (1 / 2) * ‖u‖ ^ 2`. -/
theorem taylor_rem_half_norm_sq (u v : E) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2 - ⟪v, u - v⟫ =
      (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
  have h := norm_sub_sq_real v u
  have h2 : ⟪v, u - v⟫ = ⟪v, u⟫ - ‖v‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- Elementary numerical lower bound `140 < Real.exp 5` via the 5-term Taylor sum of `exp 1`. -/
theorem exp_five_gt_140 : (140 : ℝ) < Real.exp 5 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  have hpow : (65 / 24 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 :=
    pow_le_pow_left₀ (by norm_num) hsum 5
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  linarith

end QuadHelpers

section ErrataCounterexamples

/-- **Erratum 1 counterexample** (`\label{lem:descent-one-step-equality}`, `main.tex` L912–924):
on `E = ℝ` with `f(x) = x^2 / 2`, `x_{k-2} = 0`, `x_{k-1} = 1`, `τ = 1`, `z_{k-1} = 2`,
`z = 0`, unbiased gradient-difference batch `ΔG ∈ {0, 2}` (fair coin), and exact deterministic
Taylor remainder `T = 1/2` (satisfying Assumptions 1 and 2 everywhere with `ℒ = 4`), the claimed
almost-sure equality fails on the probability-`1/2` event `{ΔG = 0}` where LHS `= 1/2 > 0 =` RHS. -/
theorem counterexample_descent_one_step_equality :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    let f : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
    let gradF : ℝ → ℝ := fun x ↦ x
    let dg : Bool → ℝ := fun b ↦ if b then 2 else 0
    let tRem : Bool → ℝ := fun _ ↦ 1 / 2
    let barL : Bool → ℝ := fun b ↦ empLocalSmooth (dg b) (tRem b)
    IsProbabilityMeasure μ ∧
    (∀ x, HasGradientAt f (gradF x) x) ∧
    (∫ b, dg b ∂μ = gradF 1 - gradF 0) ∧
    (∀ b, ‖dg b‖ ^ 2 / (2 * (4 : ℝ)) ≤ tRem b ∧ tRem b ≤ (1 / 2 : ℝ) * ‖(1 : ℝ) - 0‖ ^ 2) ∧
    (0 < μ.real {b | ⟪gradF 1, (2 : ℝ) - 0⟫ - 1 * (f 1 - f 0) - ⟪gradF 1, (1 : ℝ) - 0⟫ ≠
      (1 / 2 : ℝ) * ‖dg b‖ ^ 2 * (μ[fun ω ↦ (barL ω)⁻¹ | (⊤ : MeasurableSpace Bool)] b)}) := by
  intro μ f gradF dg tRem barL
  have hgrad : ∀ x : ℝ, HasGradientAt f (gradF x) x := fun x ↦ by
    simpa [f, gradF, Real.norm_eq_abs, sq_abs] using hasGradientAt_half_norm_sq x
  have hunb : ∫ b, dg b ∂μ = gradF 1 - gradF 0 := by
    rw [integral_bernoulliMeasure]
    simp only [dg, gradF, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    norm_num
  have hass2 : ∀ b, ‖dg b‖ ^ 2 / (2 * (4 : ℝ)) ≤ tRem b ∧
      tRem b ≤ (1 / 2 : ℝ) * ‖(1 : ℝ) - 0‖ ^ 2 := fun b ↦ by
    cases b <;> simp only [dg, tRem, ↓reduceIte, Bool.false_eq_true, Real.norm_eq_abs] <;> norm_num
  have htop : (⊤ : MeasurableSpace Bool) = (inferInstance : MeasurableSpace Bool) :=
    MeasurableSpace.ext fun _ ↦ iff_of_true trivial (MeasurableSet.of_discrete)
  have hce : μ[fun ω ↦ (barL ω)⁻¹ | (⊤ : MeasurableSpace Bool)] = fun ω ↦ (barL ω)⁻¹ := by
    rw [htop]
    exact condExp_of_stronglyMeasurable le_rfl (measurable_of_countable _).stronglyMeasurable
      Integrable.of_finite
  have hfalse : ({false} : Set Bool) ⊆
      {b | ⟪gradF 1, (2 : ℝ) - 0⟫ - 1 * (f 1 - f 0) - ⟪gradF 1, (1 : ℝ) - 0⟫ ≠
        (1 / 2 : ℝ) * ‖dg b‖ ^ 2 * (μ[fun ω ↦ (barL ω)⁻¹ | (⊤ : MeasurableSpace Bool)] b)} := by
    intro b hb
    rw [Set.mem_singleton_iff] at hb
    subst hb
    rw [hce]
    simp only [Set.mem_ofPred_eq, f, gradF, dg, Bool.false_eq_true, ↓reduceIte, norm_zero, sq,
      mul_zero, zero_mul, RCLike.inner_apply, conj_trivial]
    norm_num
  have hpos : 0 < μ.real {false} := by
    have hval : μ.real {false} = 1 - (1 / 2 : ℝ) :=
      bernoulliMeasure_real_apply_of_notMem_of_mem (p := ⟨1 / 2, by constructor <;> norm_num⟩)
        (measurableSet_singleton false) (by decide) (Set.mem_singleton false)
    linarith
  exact ⟨inferInstance, hgrad, hunb, hass2, lt_of_lt_of_le hpos (measureReal_mono hfalse)⟩

/-- **Erratum 2 counterexample** (`\label{prop:main-recursion}`, `main.tex` L1082–1101):
on `E = ℝ` with `f(x) = x^2 / 2`, `h = 0`, `β = 1/2`, `γ = 0`, `ζ = 1`, `τ = 1`,
`η_{k-1} = 1`, `η_k = 1/80`, `tRem = 1/20` (so `Ltilde = 1/10 < 1 = Lpop`, `barL = 10`,
`η_k barL = 1/8 = ζ τ / 8`), all hypotheses of Lemma `\label{prop:main-recursion}` hold, yet
omitting the factor `1/2` on `η_k τ_{k-1} (Ltilde - Lpop) ‖x_{k-1} - x_{k-2}‖^2` makes the paper's
RHS strictly smaller than the LHS at `z = 1`. -/
theorem counterexample_prop_main_recursion :
    let f : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
    let h : ℝ → ℝ := fun _ ↦ 0
    let Ψ := compositeObj f h
    let β : ℝ := 1 / 2
    let ζ : ℝ := 1
    let τ : ℝ := 1
    let ηPrev : ℝ := 1
    let ηCurr : ℝ := 1 / 80
    let xPrev2 : ℝ := 0; let zPrev : ℝ := 2; let xPrev : ℝ := 1
    let yPrev2 : ℝ := 2; let yPrev : ℝ := 2
    let gPrev : ℝ := 0; let gCurr : ℝ := 1
    let zCurr : ℝ := 2 - 1 / 80; let yCurr : ℝ := 2 - 1 / 160
    let tRem : ℝ := 1 / 20; let Ltilde : ℝ := 1 / 10; let Lpop : ℝ := 1
    let z : ℝ := 1
    (xPrev = (τ / (1 + τ)) * xPrev2 + (1 / (1 + τ)) * zPrev) ∧
    (yPrev = (1 - β) * yPrev2 + β * zPrev) ∧
    (yCurr = (1 - β) * yPrev + β * zCurr) ∧
    (zPrev = anchoredProxStep Set.univ h yPrev2 yPrev2 gPrev ηPrev 0) ∧
    (zCurr = anchoredProxStep Set.univ h yPrev yPrev2 gCurr ηCurr 0) ∧
    (ηCurr ≤ 2 * (1 - β) ^ 2 * ηPrev) ∧
    (ηCurr * empLocalSmooth (gCurr - gPrev) tRem ≤ ζ * τ / 8) ∧
    (Ltilde * ‖xPrev - xPrev2‖ ^ 2 = 2 * tRem) ∧
    (Lpop * ‖xPrev - xPrev2‖ ^ 2 = 2 * (f xPrev2 - f xPrev - ⟪xPrev, xPrev2 - xPrev⟫)) ∧
    ((1 / (2 * β)) * ‖yPrev - z‖ ^ 2 - (1 / (2 * β)) * ‖yCurr - z‖ ^ 2 +
      (ζ * (1 - β) ^ 2 / 4) * ‖zPrev - yPrev2‖ ^ 2 -
      (1 / 2 - ζ / 4) * ‖zCurr - yPrev‖ ^ 2 +
      ηCurr * τ * (Ltilde - Lpop) * ‖xPrev - xPrev2‖ ^ 2 <
      ηCurr * ((τ + 1) * (Ψ xPrev - Ψ z) - τ * (Ψ xPrev2 - Ψ z))) := by
  intro f h Ψ β ζ τ ηPrev ηCurr xPrev2 zPrev xPrev yPrev2 yPrev gPrev gCurr zCurr yCurr
    tRem Ltilde Lpop z
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [anchoredProxStep_univ_zero _ _ _ (by norm_num) le_rfl]; simp [zPrev, yPrev2, gPrev, ηPrev]
  · rw [anchoredProxStep_univ_zero _ _ _ (by norm_num) le_rfl]
    simp only [zCurr, yPrev, yPrev2, gCurr, ηCurr, smul_eq_mul]; norm_num
  · rw [empLocalSmooth_def]
    simp only [gCurr, gPrev, tRem, ηCurr, ζ, τ, Real.norm_eq_abs]; norm_num
  · simp [Ltilde, xPrev, xPrev2, tRem]; norm_num
  · simp [Lpop, xPrev, xPrev2, f]; norm_num
  · simp only [Ψ, compositeObj_def, f, h, β, ζ, τ, ηCurr, xPrev2, zPrev, xPrev, yPrev2, yPrev,
      zCurr, yCurr, Ltilde, Lpop, z, Real.norm_eq_abs, sq_abs]
    norm_num

/-- **Erratum 3 counterexample (base step)** (`\label{lem:remark-stepsize-lowerbound-beta}`,
`main.tex` L1353–1361): for any `β ∈ (0, 1/8)` and `η₁ > 0` with `barL ≡ 0`, the claimed bound
`η_N ≥ (15 / 16) * N / (32 * hatL_{N-1})` fails already at `N = 2`. -/
theorem counterexample_stepsizeAnytime_lowerbound {β η₁ : ℝ}
    (hβ0 : 0 < β) (hβ : β < 1 / 8) (hη₁ : 0 < η₁) :
    stepsizeAnytime β η₁ (fun _ ↦ 0) 2 <
      (2 : ℝ) / (32 * hatLAnytime β η₁ (fun _ ↦ 0) 1) * (15 / 16) := by
  rw [stepsizeAnytime_two, guardedMin_def, hatLAnytime_def, hatLSeq_succ]
  have h0 : hatLSeq (1 / (64 * (1 - β) * η₁)) (fun _ ↦ 0) 0 = 1 / (64 * (1 - β) * η₁) := rfl
  rw [h0]
  simp only [le_refl, ↓reduceIte, max_eq_left
    (div_nonneg zero_le_one (by nlinarith : (0 : ℝ) ≤ 64 * (1 - β) * η₁))]
  have h1β : 0 < 1 - β := by linarith
  have h3β : 0 < 3 - β := by linarith
  have hrhs : (2 : ℝ) / (32 * (1 / (64 * (1 - β) * η₁))) * (15 / 16) =
      (15 / 4) * (1 - β) * η₁ := by field_simp [h1β.ne', hη₁.ne']; ring
  rw [hrhs]
  have hcoef : 2 / (3 - β) < 15 / 4 := by
    rw [div_lt_div_iff₀ h3β (by norm_num)]; linarith
  calc 2 * (1 - β) / (3 - β) * η₁ = (2 / (3 - β)) * ((1 - β) * η₁) := by ring
    _ < (15 / 4) * ((1 - β) * η₁) :=
        mul_lt_mul_of_pos_right hcoef (mul_pos h1β hη₁)
    _ = (15 / 4) * (1 - β) * η₁ := by ring

/-- **Erratum 3 counterexample (asymptotic failure on unit smoothness `barL ≡ 1`)**
(`\label{lem:remark-stepsize-lowerbound-beta}`): for any `β ∈ (0, 1/8)` and arbitrary constant
`C > 0`, on `barL ≡ 1` with `η₁ = 1` (so `hatL_{N-1} = 1`), there exists `N ≥ 2` such that
`stepsizeAnytime β 1 (fun _ ↦ 1) N < C * N / hatLAnytime β 1 (fun _ ↦ 1) (N - 1)`. -/
theorem counterexample_stepsizeAnytime_lowerbound_asymptotic {β C : ℝ}
    (hβ0 : 0 < β) (hβ : β < 1 / 8) (hC : 0 < C) :
    ∃ N : ℕ, 2 ≤ N ∧
      stepsizeAnytime β 1 (fun _ ↦ 1) N <
        C * (N : ℝ) / hatLAnytime β 1 (fun _ ↦ 1) (N - 1) := by
  have hβ1 : β < 1 := by linarith
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 2 ((1 / (16 * C)) ^ (1 / β) * 3))
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast this.le
  refine ⟨N, hN2, ?_⟩
  have hbase_le : 1 / (64 * (1 - β) * (1 : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hhatL : hatLAnytime β 1 (fun _ ↦ 1) (N - 1) = 1 := by
    rw [hatLAnytime_def]
    refine le_antisymm (hatLSeq_le hbase_le fun _ _ ↦ le_rfl) ?_
    have h1N1 : 1 ≤ N - 1 := by omega
    exact le_hatLSeq (base := 1 / (64 * (1 - β) * 1)) (barL := fun _ ↦ 1) (j := 1) le_rfl h1N1
  have hη2 : stepsizeAnytime β 1 (fun _ ↦ 1) 2 ≤ 1 / 16 := by
    rw [stepsizeAnytime_two]
    have hm := guardedMin_mul_le (cap := 1 / 16) (barL := 1) (growth := 2 * (1 - β) / (3 - β) * 1)
      (by norm_num) (by norm_num)
    linarith
  have hub := stepsizeAnytime_upper_bound_rpow hβ0 hβ1 hη2 hN2
  have hΓu := gammaProd_inv_nat_upper hβ0 hβ1 (k := N) (by omega)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN2_r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have h1N : (1 + (N : ℝ)⁻¹) ≤ 3 / 2 := by
    have : (N : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hN_pos (by norm_num)]; linarith
    linarith
  have hstep1 : stepsizeAnytime β 1 (fun _ ↦ 1) N ≤
      (1 / 16 : ℝ) * (3 / ((N : ℝ) + 2)) ^ β * (N : ℝ) := by
    have h4 : 4 / ((3 - β) * (4 - β)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
    have hfac : (1 + (N : ℝ)⁻¹) * (((N : ℝ) + 2 - β) / 2) ≤ 2 * (N : ℝ) := by
      have hmid : (((N : ℝ) + 2 - β) / 2) ≤ (N : ℝ) := by linarith
      nlinarith [show (0 : ℝ) < 1 + (N : ℝ)⁻¹ by positivity]
    have hfac_nn : 0 ≤ (1 + (N : ℝ)⁻¹) * (((N : ℝ) + 2 - β) / 2) :=
      mul_nonneg (by positivity) (by linarith)
    have hΓp : 0 ≤ gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) N :=
      (gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) N).le
    have hrp : 0 ≤ (3 / ((N : ℝ) + 2)) ^ β := by positivity
    calc stepsizeAnytime β 1 (fun _ ↦ 1) N
        ≤ (1 / 16) * (4 / ((3 - β) * (4 - β))) *
            (gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) N *
              ((1 + (N : ℝ)⁻¹) * (((N : ℝ) + 2 - β) / 2))) := by
          simpa [mul_assoc] using hub
      _ ≤ (1 / 16) * (1 / 2) * ((3 / ((N : ℝ) + 2)) ^ β * (2 * (N : ℝ))) := by
          gcongr
      _ = (1 / 16 : ℝ) * (3 / ((N : ℝ) + 2)) ^ β * (N : ℝ) := by ring
  have hrat : (3 / ((N : ℝ) + 2)) ^ β < 16 * C := by
    have hbig : (1 / (16 * C)) ^ (1 / β) * 3 < N := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have hdiv : (1 / (16 * C)) ^ (1 / β) < ((N : ℝ) + 2) / 3 := by linarith
    have hpow := rpow_lt_rpow (by positivity) hdiv hβ0
    rw [← rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', rpow_one] at hpow
    rw [show (3 / ((N : ℝ) + 2)) ^ β = ((((N : ℝ) + 2) / 3) ^ β)⁻¹ by
      rw [← inv_rpow (by positivity), inv_div]]
    exact (inv_lt_comm₀ (by positivity) (by positivity)).mp (by simpa [one_div] using hpow)
  rw [hhatL, div_one]
  calc stepsizeAnytime β 1 (fun _ ↦ 1) N
      ≤ (1 / 16 : ℝ) * (3 / ((N : ℝ) + 2)) ^ β * (N : ℝ) := hstep1
    _ < (1 / 16 : ℝ) * (16 * C) * (N : ℝ) := by gcongr
    _ = C * (N : ℝ) := by ring

/-- **Erratum 4 counterexample** (`\label{eqn:max-var-n}`, `\label{prop:exp}`, `main.tex` L1383):
when `0 < v_i < 1` (here `v_0 = v_1 = 1/4`), defining `a_{k-1} = max_{0 ≤ i ≤ k-1} (c̃ v_i^2 / β)`
as printed in `(eqn:max-var-n)` makes the LHS of `(eqn:normalize)` strictly larger than the RHS
(by a factor `1 / v_1 = 4`). -/
theorem counterexample_squared_v_normalization :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    let β : ℝ := 1 / 8
    let ctilde : ℝ := ctildeFixedN
    let v : ℝ := 1 / 4
    let aSq : ℝ := ctilde * v ^ 2 / β
    let Ldiff : Bool → ℝ := fun b ↦ if b then 1 / 2 else -1 / 2
    (∫ b, Ldiff b ^ 2 ∂μ = v) ∧
    (9 * β ^ 3 * 1 / (ctilde * (1 / 2 : ℝ) ^ 2) * (1 / aSq) <
      ∫ b, 9 * (1 : ℝ) * β ^ 2 * 1 * Ldiff b ^ 2 / (aSq * (1 / 2 : ℝ) ^ 2) * (1 / aSq) ∂μ) := by
  intro μ β ctilde v aSq Ldiff
  have hsq : ∀ b, Ldiff b ^ 2 = (1 / 4 : ℝ) := fun b ↦ by cases b <;> simp [Ldiff] <;> norm_num
  refine ⟨by simp_rw [hsq, integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl, ?_⟩
  simp_rw [hsq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp only [β, ctilde, ctildeFixedN_def, v, aSq]
  norm_num

/-- **Erratum 5 counterexample** (`\label{eqn:intermedia-noise-e_k'}`,
`\label{eqn:intermedia-noise-e_k}`, `\label{eqn:intermedia-noise-e_k-n}`, `main.tex` L1437, L1697,
L1875): when `barL_1` is large so `η_2 = 1 / (16 barL_1) ≪ η_1`, the batch size `m_2 = 1`
satisfies both `(eqn:batch-size-cor1-const)` and `(eqn:mini-batch-N-free)`, yet the relaxed term
`8 η_1^2 ‖g_2 - ∇f(x_1)‖^2 / (a_1 β)` exceeds `32 β tildeD^2 / (c a_0)`. -/
theorem counterexample_noise_sum_relaxed :
    let β : ℝ := 1 / 8
    let η₁ : ℝ := 1
    let tildeD : ℝ := 1
    let v₀ : ℝ := 1
    let a₀ : ℝ := ctildeFixedN / β * v₀
    let σ₁ : ℝ := 10
    let barL : ℕ → ℝ := fun _ ↦ 10000
    let η₂ : ℝ := stepsizeFixedN β η₁ barL 2
    (((1 : ℕ) : ℝ) + 2) * η₂ ^ 2 * cFixedN * σ₁ ^ 2 / (β ^ 2 * tildeD ^ 2) ≤ (1 : ℕ) ∧
    32 * β * tildeD ^ 2 / (cFixedN * a₀) < 8 * η₁ ^ 2 * σ₁ ^ 2 / (a₀ * β) := by
  intro β η₁ tildeD v₀ a₀ σ₁ barL η₂
  have hη₂ : η₂ ≤ 1 / (16 * 10000) := by
    have hmul := guardedMin_mul_le (cap := 1 / 16) (barL := 10000)
      (growth := min (2 * (1 - β) * η₁) (2 * η₁ / β)) (by norm_num) (by norm_num)
    have hle : η₂ * 10000 ≤ 1 / 16 := by simpa [η₂, stepsizeFixedN_two, barL] using hmul
    linarith
  have hη₂_nn : 0 ≤ η₂ := (stepsizeFixedN_pos (barL := barL) (by norm_num) (by norm_num)
    (by norm_num) 2).le
  refine ⟨?_, ?_⟩
  · have hsq : η₂ ^ 2 ≤ (1 / 160000 : ℝ) ^ 2 := by nlinarith
    simp only [Nat.cast_one, β, cFixedN_def, σ₁, tildeD]
    norm_num at hsq ⊢
    linarith
  · simp only [β, η₁, tildeD, v₀, a₀, σ₁, cFixedN_def, ctildeFixedN_def]
    norm_num

/-- **Erratum 6 counterexample** (`\label{cor:remove variance}`, `main.tex` L744–759):
for `N = 1`, `E = ℝ`, `f(x) = x^2 / 2`, `h = 0`, `x_0 = x^* = 0`, `β = 1/8`, `η₁ = 1`,
`tildeD = 1`, `v_0 = 1`, `ℒ = 1`, and a 3-point zero-mean stochastic gradient `g_1` taking values
`± M` on an event `A_1` of small probability `p` (with `p M^2 = σ_0^2 = 1 / 2000`, so `m_1 = 1`
satisfies `(eqn:m1')`), the conditional expectation `𝔼[Ψ(x_1) - Ψ(x^*) | A_1]` strictly exceeds
`20 ℒ D_0^2 / (β N^2)`, demonstrating that the factor `(μ.real A_N)⁻¹` in
`theorem_variance_adaptive_expectation` is necessary. -/
theorem counterexample_conditional_expectation_AN :
    let p : ℝ := 1 / 10000000000
    let M : ℝ := 1 / (Real.sqrt (2000 * p))
    let β : ℝ := 1 / 8
    let η₁ : ℝ := 1
    let tildeD : ℝ := 1
    let σ₀ : ℝ := Real.sqrt (1 / 2000)
    let τ₁ : ℝ := (1 + 2 - β) / 2
    let f : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
    let D0Sq : ℝ := D0SqAnytime η₁ 0 0 tildeD
    let x₁_on_A : ℝ := (1 / (1 + τ₁)) * (-M / 2)
    (p * M ^ 2 = σ₀ ^ 2) ∧
    (((1 : ℕ) : ℝ) + 2) * η₁ ^ 2 * cAnytime * σ₀ ^ 2 / (β ^ 2 * tildeD ^ 2) ≤ (1 : ℕ) ∧
    20 * (1 : ℝ) * D0Sq / (β * (1 : ℝ) ^ 2) < f x₁_on_A := by
  intro p M β η₁ tildeD σ₀ τ₁ f D0Sq x₁_on_A
  have hM2 : M ^ 2 = 1 / (2000 * p) := by
    dsimp only [M]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hσ2 : σ₀ ^ 2 = 1 / 2000 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [hM2, hσ2]; dsimp only [p]; norm_num
  · rw [hσ2]; simp only [Nat.cast_one, η₁, cAnytime_def, β, tildeD]; norm_num
  · have hfx : f x₁_on_A = M ^ 2 / (8 * (1 + τ₁) ^ 2) := by
      dsimp only [f, x₁_on_A]; ring
    rw [hfx, hM2]
    simp only [p, β, τ₁, D0Sq, D0SqAnytime_def, η₁, tildeD]
    norm_num

/-- **Erratum 7 counterexample** (`\label{eqn:martingale-difference}`,
`\label{eqn:martingale-diff}`, `main.tex` L1983, L1999–2013): when `ν_k` is defined without the
factor `β` as printed in `(eqn:martingale-difference)`, the sum of squared scales
`∑_{k=2}^{K+1} s_k^2` lacks the `β^2` factor and grows as `Ω(log K)` for small `β`, so at `Λ = 5`
the threshold squared is strictly less than `(1 / 2) * ∑ s_k^2` while
`exp(-Λ^2/3) + 3 exp(-Λ) < 1 / 24` (below the Paley–Zygmund lower bound `1 / 24` for symmetric
independent Rademacher sums exceeding `√(V / 2)`). -/
theorem counterexample_highProb_martingale_diff :
    ∃ (K : ℕ) (β : ℝ), 1 ≤ K ∧ 0 < β ∧ β < 1 / 8 ∧
      let Λ : ℝ := 5
      let D0Sq : ℝ := 30
      let tildeD : ℝ := 1
      let a₀ : ℝ := 1
      let s : ℕ → ℝ := fun k ↦
        2 * Real.sqrt D0Sq * tildeD /
          (Real.sqrt (cLambda Λ) * a₀ * Real.sqrt ((k : ℝ) + 2) *
            gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹))
      let thresh : ℝ := 3 * Λ / (2 * Real.sqrt (cLambda Λ)) * (((K : ℝ) + 2) / 2) ^ β * D0Sq / a₀
      Real.exp (-Λ ^ 2 / 3) + 3 * Real.exp (-Λ) < 1 / 24 ∧
      thresh ^ 2 < (1 / 2) * ∑ k ∈ Icc 2 (K + 1), s k ^ 2 := by
  set Λ : ℝ := 5
  have hexp_lt : Real.exp (-Λ ^ 2 / 3) + 3 * Real.exp (-Λ) < 1 / 24 := by
    have he5 := exp_five_gt_140
    have hterm2 : 3 * Real.exp (-Λ) < 3 / 140 := by
      rw [show -Λ = -(5 : ℝ) from rfl, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 5)]
      linarith
    have hterm1 : Real.exp (-Λ ^ 2 / 3) < 1 / 140 := by
      have hle : -Λ ^ 2 / 3 ≤ -(5 : ℝ) := by dsimp only [Λ]; norm_num
      exact (Real.exp_le_exp.mpr hle).trans_lt (by
        rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith))
    linarith
  have hdiv : ∀ M : ℝ, ∃ K : ℕ, 1 ≤ K ∧ M < ∑ k ∈ Icc 2 (K + 1), ((k : ℝ) + 2)⁻¹ := by
    intro M
    have hnot : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 4)⁻¹) := by
      have := Real.not_summable_natCast_inv
      rw [← summable_nat_add_iff 4] at this
      simpa [Nat.cast_add] using this
    rw [summable_iff_not_tendsto_nat_atTop_of_nonneg (fun _ ↦ by positivity)] at hnot
    push Not at hnot
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp hnot (M + 1)).exists_forall_of_atTop
    refine ⟨max n 1, le_max_right _ _, ?_⟩
    have h1 : M + 1 ≤ ∑ i ∈ range (max n 1), ((i : ℝ) + 4)⁻¹ := hn (max n 1) (le_max_left _ _)
    have h2 : ∑ i ∈ range (max n 1), ((i : ℝ) + 4)⁻¹ =
        ∑ k ∈ Icc 2 (max n 1 + 1), ((k : ℝ) + 2)⁻¹ := by
      refine Finset.sum_bij (fun i _ ↦ i + 2) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 2, ?_, by rw [mem_Icc] at hk; omega⟩) (fun i _ ↦ by push_cast; ring)
      · rw [mem_range] at hi; rw [mem_Icc]; omega
      · rw [mem_Icc] at hk; rw [mem_range]; omega
    linarith
  obtain ⟨K, hK1, hharm⟩ := hdiv 20000
  have hbase_pos : (0 : ℝ) < ((K : ℝ) + 2) / 2 := by positivity
  have htend : Tendsto (fun β : ℝ ↦ (((K : ℝ) + 2) / 2) ^ β) (nhds 0) (nhds 1) := by
    simpa [rpow_zero] using (continuous_const_rpow (a := ((K : ℝ) + 2) / 2) hbase_pos.ne').tendsto 0
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp htend 1 zero_lt_one)
  set β : ℝ := min (1 / 16) (δ / 2)
  have hβ0 : 0 < β := lt_min (by norm_num) (by linarith)
  have hβ18 : β < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  have hβ1 : β < 1 := by linarith
  have hrpow_lt : (((K : ℝ) + 2) / 2) ^ β < 2 := by
    have hd : dist β 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hβ0]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hdist := hδ hd
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  refine ⟨K, β, hK1, hβ0, hβ18, hexp_lt, ?_⟩
  dsimp only
  have hcΛ : (0 : ℝ) < cLambda Λ := by rw [cLambda_def]; dsimp only [Λ]; norm_num
  have hterm_ge : ∀ k ∈ Icc 2 (K + 1),
      (4 * 30 / (cLambda Λ * (9 / 4 : ℝ))) * ((k : ℝ) + 2)⁻¹ ≤
        (2 * Real.sqrt 30 * 1 / (Real.sqrt (cLambda Λ) * 1 * Real.sqrt ((k : ℝ) + 2) *
          gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹))) ^ 2 := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hΓp : 0 < gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k :=
      gammaProd_pos (fun _ ↦ hβ1) (fun _ ↦ by positivity) k
    have hΓle : gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k ≤ 1 :=
      gammaProd_le_one (fun _ ↦ hβ0.le) (fun _ ↦ hβ1) (fun _ ↦ by positivity) k
    have h1kp : (0 : ℝ) < 1 + (k : ℝ)⁻¹ := by positivity
    have h1kle : (1 + (k : ℝ)⁻¹) ≤ 3 / 2 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have : (k : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hprod_le : gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹) ≤ 3 / 2 :=
      (mul_le_mul_of_nonneg_right hΓle h1kp.le).trans (by linarith)
    have hprod_sq : (gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹)) ^ 2 ≤
        9 / 4 := by nlinarith [mul_pos hΓp h1kp]
    have hk2p : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hsq_eq :
        (2 * Real.sqrt 30 * 1 / (Real.sqrt (cLambda Λ) * 1 * Real.sqrt ((k : ℝ) + 2) *
          gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹))) ^ 2 =
        (4 * 30 / (cLambda Λ * (gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k *
          (1 + (k : ℝ)⁻¹)) ^ 2)) * ((k : ℝ) + 2)⁻¹ := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt hcΛ.le, Real.sq_sqrt hk2p.le]
      field_simp [hcΛ.ne', hk2p.ne', hΓp.ne', h1kp.ne']
      norm_num
    rw [hsq_eq]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num)
      (mul_pos hcΛ (sq_pos_of_pos (mul_pos hΓp h1kp)))
      (mul_le_mul_of_nonneg_left hprod_sq hcΛ.le)) (by positivity)
  have hsum_ge : (1 / 2 : ℝ) * (4 * 30 / (cLambda Λ * (9 / 4 : ℝ)) * 20000) <
      (1 / 2 : ℝ) * ∑ k ∈ Icc 2 (K + 1),
        (2 * Real.sqrt 30 * 1 / (Real.sqrt (cLambda Λ) * 1 * Real.sqrt ((k : ℝ) + 2) *
          gammaProd (fun _ ↦ β) (fun j ↦ (j : ℝ)⁻¹) k * (1 + (k : ℝ)⁻¹))) ^ 2 := by
    have h1 := Finset.sum_le_sum hterm_ge
    rw [← Finset.mul_sum] at h1
    have h2 := mul_lt_mul_of_pos_left hharm (show 0 < 4 * 30 / (cLambda Λ * (9 / 4 : ℝ)) by
      positivity)
    linarith
  have hth_le : (3 * Λ / (2 * Real.sqrt (cLambda Λ)) * (((K : ℝ) + 2) / 2) ^ β * 30 / 1) ^ 2 <
      (1 / 2 : ℝ) * (4 * 30 / (cLambda Λ * (9 / 4 : ℝ)) * 20000) := by
    have hr2 : ((((K : ℝ) + 2) / 2) ^ β) ^ 2 < 4 := by
      nlinarith [rpow_nonneg (show (0 : ℝ) ≤ ((K : ℝ) + 2) / 2 by positivity) β]
    have hsq_lhs : (3 * Λ / (2 * Real.sqrt (cLambda Λ)) * (((K : ℝ) + 2) / 2) ^ β * 30 / 1) ^ 2 =
        ((3 * Λ) ^ 2 * 30 ^ 2 / (4 * cLambda Λ)) * ((((K : ℝ) + 2) / 2) ^ β) ^ 2 := by
      rw [div_one, mul_pow, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hcΛ.le]; ring
    rw [hsq_lhs]
    have hnum : ((3 * Λ) ^ 2 * 30 ^ 2 / (4 * cLambda Λ)) * ((((K : ℝ) + 2) / 2) ^ β) ^ 2 <
        ((3 * Λ) ^ 2 * 30 ^ 2 / (4 * cLambda Λ)) * 4 := by
      have hpos : 0 < (3 * Λ) ^ 2 * 30 ^ 2 / (4 * cLambda Λ) := by dsimp only [Λ]; positivity
      nlinarith
    refine hnum.trans ?_
    have hcmp : (3 * Λ) ^ 2 * 30 ^ 2 < (1 / 2 : ℝ) * (4 * 30 / (9 / 4 : ℝ) * 20000) := by
      dsimp only [Λ]; norm_num
    have heq1 : ((3 * Λ) ^ 2 * 30 ^ 2 / (4 * cLambda Λ)) * 4 =
        ((3 * Λ) ^ 2 * 30 ^ 2) / cLambda Λ := by ring
    have heq2 : (1 / 2 : ℝ) * (4 * 30 / (cLambda Λ * (9 / 4 : ℝ)) * 20000) =
        ((1 / 2 : ℝ) * (4 * 30 / (9 / 4 : ℝ) * 20000)) / cLambda Λ := by ring
    rw [heq1, heq2]
    exact div_lt_div_of_pos_right hcmp hcΛ
  exact hth_le.trans hsum_ge

/-- Helper mutual recurrence for the deterministic quadratic trajectory in
`counterexample_fixedN_missing_eta1_in_L`. -/
private def detQuadState (β η₁ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | 1 =>
      let z1 := 1 - stepsizeFixedN β η₁ (fun _ ↦ 1) 1 * 1
      let x1 := ((1 / 2 : ℝ) / (1 + 1 / 2)) * 1 + (1 / (1 + 1 / 2)) * z1
      (x1, 1)
  | k + 2 =>
      let prev := detQuadState β η₁ (k + 1)
      let zk2 := prev.2 - stepsizeFixedN β η₁ (fun _ ↦ 1) (k + 2) * prev.1
      let τk2 : ℝ := ((k + 2 : ℕ) : ℝ) / 2
      let xk2 := (τk2 / (1 + τk2)) * prev.1 + (1 / (1 + τk2)) * zk2
      let yk2 := (1 - β) * prev.2 + β * zk2
      (xk2, yk2)

/-- **Erratum 8 counterexample** (`\label{cor:main-fixed-T-const}`, `main.tex` L496–553):
on `E = ℝ`, `f(x) = x^2 / 2`, `h = 0`, `x_0 = 1`, `x^* = 0`, deterministic oracle (`barL_k = 1`),
`β = 1/8`, `tildeD = 1`, `v_0 = 1`, `N = 200`, choosing `η₁ = 10⁻⁶ > 0` makes
`Ψ(x_N) - Ψ(x^*) > 32 * ℒ * D_0^2 / (β * N^2)` when `ℒ = 1` is not replaced by
`ℒ₀ = max (1 / (32 * (1 - β) * η₁)) ℒ`. -/
theorem counterexample_fixedN_missing_eta1_in_L :
    let β : ℝ := 1 / 8
    let η₁ : ℝ := 1 / 1000000
    let tildeD : ℝ := 1
    let N : ℕ := 200
    let f : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
    let η : ℕ → ℝ := stepsizeFixedN β η₁ (fun _ ↦ 1)
    ∃ (xSeq ySeq zSeq : ℕ → ℝ),
      xSeq 0 = 1 ∧ ySeq 0 = 1 ∧ ySeq 1 = 1 ∧
      (∀ k ∈ Icc 1 (N + 1), zSeq k = ySeq (k - 1) - η k * xSeq (k - 1)) ∧
      (∀ k ∈ Icc 1 N, xSeq k = (((k : ℝ) / 2) / (1 + (k : ℝ) / 2)) * xSeq (k - 1) +
        (1 / (1 + (k : ℝ) / 2)) * zSeq k) ∧
      (∀ k ∈ Icc 2 (N + 1), ySeq k = (1 - β) * ySeq (k - 1) + β * zSeq k) ∧
      32 * (1 : ℝ) * D0SqFixedN η₁ 1 1 tildeD / (β * (N : ℝ) ^ 2) < f (xSeq N) - f 0 := by
  intro β η₁ tildeD N f η
  let xSeq : ℕ → ℝ := fun k ↦ (detQuadState β η₁ k).1
  let ySeq : ℕ → ℝ := fun k ↦ (detQuadState β η₁ k).2
  let zSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else ySeq (k - 1) - η k * xSeq (k - 1)
  have hη_le : ∀ k : ℕ, 1 ≤ k → η k ≤ (k : ℝ) * η₁ := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      match m with
      | 0 => simp [η]
      | 1 =>
        have h := guardedMin_le_growth (1 / 16) 1 (min (2 * (1 - β) * η₁) (2 * η₁ / β))
        have hle : η 2 ≤ 2 * (1 - β) * η₁ := h.trans (min_le_left _ _)
        dsimp only [β, η₁] at hle ⊢; push_cast; linarith
      | r + 2 =>
        have h := guardedMin_le_growth (((r + 2 : ℕ) : ℝ) / 16) 1
          ((((r + 3 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ)) * η (r + 2))
        have hrec : η (r + 3) ≤ (((r + 3 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ)) * η (r + 2) := by
          simpa [η, stepsizeFixedN_succ_succ_succ] using h
        have hih := ih (by omega)
        have hpos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
        calc η (r + 3) ≤ (((r + 3 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ)) * (((r + 2 : ℕ) : ℝ) * η₁) :=
              hrec.trans (mul_le_mul_of_nonneg_left hih (by positivity))
          _ = ((r + 3 : ℕ) : ℝ) * η₁ := by field_simp [hpos.ne']
  have hη_nn : ∀ k : ℕ, 1 ≤ k → 0 ≤ η k := fun k _ ↦
    (stepsizeFixedN_pos (barL := fun _ ↦ 1) (by norm_num) (by norm_num) (by norm_num) k).le
  have hbound : ∀ k ≤ N,
      1 - (k : ℝ) * (200 * η₁) ≤ xSeq k ∧ xSeq k ≤ 1 ∧
      1 - (k : ℝ) * (200 * η₁) ≤ ySeq k ∧ ySeq k ≤ 1 := by
    intro k hk
    induction k with
    | zero => simp [xSeq, ySeq, detQuadState]
    | succ m ih =>
      match m with
      | 0 =>
        have h1 : η 1 = η₁ := by simp [η]
        have hx1 : xSeq 1 = 1 - (2 / 3) * η₁ := by
          dsimp only [xSeq, detQuadState]
          rw [show stepsizeFixedN β η₁ (fun _ ↦ 1) 1 = η₁ from h1]; ring
        have hy1 : ySeq 1 = 1 := rfl
        rw [hx1, hy1]; dsimp only [η₁]; norm_num
      | r + 1 =>
        obtain ⟨hxl, hxu, hyl, hyu⟩ := ih (by omega)
        have hηr : η (r + 2) ≤ 200 * η₁ :=
          (hη_le (r + 2) (by omega)).trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast hk) (by norm_num))
        have hηr_nn : 0 ≤ η (r + 2) := hη_nn (r + 2) (by omega)
        have hx_pos : 0 ≤ xSeq (r + 1) := by
          have : ((r + 1 : ℕ) : ℝ) ≤ 200 := by exact_mod_cast (show r + 1 ≤ N by omega)
          dsimp only [η₁] at hxl ⊢; nlinarith
        have hzl : 1 - ((r + 2 : ℕ) : ℝ) * (200 * η₁) ≤
            ySeq (r + 1) - η (r + 2) * xSeq (r + 1) := by
          have hcast : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]; nlinarith
        have hzu : ySeq (r + 1) - η (r + 2) * xSeq (r + 1) ≤ 1 := by nlinarith
        set τ : ℝ := ((r + 2 : ℕ) : ℝ) / 2
        have hτ : 0 ≤ τ := by positivity
        have h1τ : 0 < 1 + τ := by linarith
        have hx_eq : xSeq (r + 2) = (τ / (1 + τ)) * xSeq (r + 1) +
            (1 / (1 + τ)) * (ySeq (r + 1) - η (r + 2) * xSeq (r + 1)) := rfl
        have hy_eq : ySeq (r + 2) = (1 - β) * ySeq (r + 1) +
            β * (ySeq (r + 1) - η (r + 2) * xSeq (r + 1)) := rfl
        have hxl' : 1 - ((r + 2 : ℕ) : ℝ) * (200 * η₁) ≤ xSeq (r + 1) := by
          have hcast : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]; dsimp only [η₁] at hxl ⊢; linarith
        have hyl' : 1 - ((r + 2 : ℕ) : ℝ) * (200 * η₁) ≤ ySeq (r + 1) := by
          have hcast : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]; dsimp only [η₁] at hyl ⊢; linarith
        have hw1 : τ / (1 + τ) + 1 / (1 + τ) = 1 := by field_simp [h1τ.ne']; ring
        set L : ℝ := 1 - ((r + 2 : ℕ) : ℝ) * (200 * η₁)
        change L ≤ xSeq (r + 2) ∧ xSeq (r + 2) ≤ 1 ∧ L ≤ ySeq (r + 2) ∧ ySeq (r + 2) ≤ 1
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hx_eq]
          calc L = (τ / (1 + τ)) * L + (1 / (1 + τ)) * L := by rw [← add_mul, hw1, one_mul]
            _ ≤ (τ / (1 + τ)) * xSeq (r + 1) +
                (1 / (1 + τ)) * (ySeq (r + 1) - η (r + 2) * xSeq (r + 1)) := by
              have h1 := mul_le_mul_of_nonneg_left hxl' (div_nonneg hτ h1τ.le)
              have h2 := mul_le_mul_of_nonneg_left hzl (div_nonneg zero_le_one h1τ.le)
              linarith
        · rw [hx_eq]
          calc (τ / (1 + τ)) * xSeq (r + 1) +
                (1 / (1 + τ)) * (ySeq (r + 1) - η (r + 2) * xSeq (r + 1))
              ≤ (τ / (1 + τ)) * 1 + (1 / (1 + τ)) * 1 := by
                have h1 := mul_le_mul_of_nonneg_left hxu (div_nonneg hτ h1τ.le)
                have h2 := mul_le_mul_of_nonneg_left hzu (div_nonneg zero_le_one h1τ.le)
                linarith
            _ = 1 := by rw [mul_one, mul_one, hw1]
        · rw [hy_eq]
          calc L = (1 - β) * L + β * L := by ring
            _ ≤ (1 - β) * ySeq (r + 1) + β * (ySeq (r + 1) - η (r + 2) * xSeq (r + 1)) := by
              have h1 := mul_le_mul_of_nonneg_left hyl' (show 0 ≤ 1 - β by dsimp only [β]; norm_num)
              have h2 := mul_le_mul_of_nonneg_left hzl (show 0 ≤ β by dsimp only [β]; norm_num)
              linarith
        · rw [hy_eq]; dsimp only [β]; nlinarith
  refine ⟨xSeq, ySeq, zSeq, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro k hk; have hk1 : k ≠ 0 := by rw [mem_Icc] at hk; omega
    simp [zSeq, hk1]
  · intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    match k with
    | 1 => simp [xSeq, ySeq, zSeq, detQuadState, η]
    | r + 2 => simp [xSeq, ySeq, zSeq, detQuadState, η]
  · intro k hk
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    match k with
    | r + 2 => simp [xSeq, ySeq, zSeq, detQuadState, η]
  · obtain ⟨hxl, _, _, _⟩ := hbound N le_rfl
    have hxN : (3 / 4 : ℝ) ≤ xSeq N := by
      dsimp only [N, η₁] at hxl ⊢; norm_num at hxl ⊢; linarith
    have hfN : (9 / 32 : ℝ) ≤ f (xSeq N) - f 0 := by dsimp only [f]; nlinarith
    have hrhs : 32 * (1 : ℝ) * D0SqFixedN η₁ 1 1 tildeD / (β * (N : ℝ) ^ 2) < 9 / 32 := by
      simp only [D0SqFixedN_def, β, η₁, tildeD, N]; norm_num
    linarith

end ErrataCounterexamples

end Papers.arxiv_2604_06525
