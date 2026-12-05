module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives",
   arXiv:2605.02319 (v2), https://arxiv.org/abs/2605.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2605_02319.CardioidModel
public import Papers.arxiv_2605_02319.CardioidPhasor
public import Papers.arxiv_2605_02319.Defs
public import Papers.arxiv_2605_02319.FunctionalRisks
public import Papers.arxiv_2605_02319.GroupInvariantPUT

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Privacy-Preserving Parametric Estimation (Discrete Cardioid Model)

Formalization of Section IV-B (`\label{sec:priv_PE}`) of `arXiv:2605.02319v2`:
closed-form optimal Bayesian risk and optimality of `cardioidBayesRule` on cyclic single-orbit
staircase channels `orbitStaircaseChannel`, closed-form optimal Bayesian PUT via contiguous-$k$-arc
phasor maximization, constancy of the frequentist risk $R(\theta, Q, P^*_{A|Y}) = 1 -
L_{\mathcal{O}} / 2$ in both the $\|Z_y\| = 0$ and $\|Z_y\| > 0$ regimes, equality between
minimax and Bayesian PUT via the equalizer rule, and closed-form optimal minimax PUT.

## Main declarations

- `Papers.«arxiv-2605.02319».bayesRiskOfRule_orbitStaircaseChannel_ge`,
  `Papers.«arxiv-2605.02319».bayesRiskOfRule_orbitStaircaseChannel_cardioidBayesRule`,
  `Papers.«arxiv-2605.02319».optBayesRisk_orbitStaircaseChannel`: optimal Bayesian risk of
  cyclic single-orbit staircase channels and attainment by `cardioidBayesRule`.
- `Papers.«arxiv-2605.02319».cardioidPEScenario_exists_optimalBayes`,
  `Papers.«arxiv-2605.02319».cardioidPEScenario_putBayes`: optimal contiguous-$k$-arc Bayesian
  $\varepsilon$-LDP channel and closed-form $\mathrm{PUT}_{\mathrm{B}}$.
- `Papers.«arxiv-2605.02319».cardioidPEScenario_risk_cardioidBayesRule_const`,
  `Papers.«arxiv-2605.02319».optMinimaxRisk_orbitStaircaseChannel`: frequentist risk constancy of
  `cardioidBayesRule` across $\theta \in [0, 2\pi)$ and equalizer rule
  $R_{\mathrm{M}}^*(Q) = R_{\mathrm{B}}^*(Q; \lambda)$.
- `Papers.«arxiv-2605.02319».cardioidPEScenario_putMinimax_eq_putBayes`,
  `Papers.«arxiv-2605.02319».cardioidPEScenario_putMinimax`,
  `Papers.«arxiv-2605.02319».cardioidPEScenario_exists_optimalMinimax`: equality
  $\mathrm{PUT}_{\mathrm{M}} = \mathrm{PUT}_{\mathrm{B}}$, closed-form minimax PUT, and optimal
  contiguous-$k$-arc minimax $\varepsilon$-LDP channel.

## Source correspondence

From `2611_main_single.tex` (`arXiv:2605.02319v2`), Section IV-B
(`\label{sec:priv_PE}`):

- Bayesian risk on $Q = w_{\mathcal{O}} S_{\mathcal{X}, \mathcal{O}, \varepsilon}$ and
  $\mathrm{PUT}_{\mathrm{B}}$: `bayesRiskOfRule_orbitStaircaseChannel_ge`,
  `bayesRiskOfRule_orbitStaircaseChannel_cardioidBayesRule`, `optBayesRisk_orbitStaircaseChannel`,
  `cardioidPEScenario_exists_optimalBayes`, `cardioidPEScenario_putBayes`.
- Frequentist risk constancy, equalizer rule, and $\mathrm{PUT}_{\mathrm{M}}$:
  `cardioidPEScenario_risk_cardioidBayesRule_const`, `optMinimaxRisk_orbitStaircaseChannel`,
  `cardioidPEScenario_putMinimax_eq_putBayes`, `cardioidPEScenario_putMinimax`,
  `cardioidPEScenario_exists_optimalMinimax`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_02319

open MeasureTheory ProbabilityTheory
open scoped BigOperators Real

/-! ### 1. Optimal Bayesian risk on cyclic single-orbit staircase channels -/

private lemma integral_finset_sum {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi_int := hf i (Finset.mem_insert_self i s)
    have ih' := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi_int.add ih'.1, by rw [integral_add hi_int ih'.1, ih'.2]⟩

private lemma integral_cardioidModel_mul_cosineLoss (m : ℕ) (γ : ℝ) (x : ZMod m)
    (a : AngleParam) :
    ∫ θ : AngleParam, cardioidModel m γ θ x * cosineLoss θ a ∂uniformAnglePrior =
      (1 / (m : ℝ)) * (1 - (γ / 2) * Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1)) := by
  have hfn : (fun θ : AngleParam ↦ cardioidModel m γ θ x * cosineLoss θ a) =
      fun θ ↦ (1 / (m : ℝ)) * (1 + γ * Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1)) *
        (1 - Real.cos (θ.1 - a.1)) := by
    ext θ
    rw [cardioidModel_def, cosineLoss_def]
  have hf_cont : Continuous fun θ : AngleParam ↦
      (1 / (m : ℝ)) * (1 + γ * Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1)) *
        (1 - Real.cos (θ.1 - a.1)) :=
    (continuous_const.mul (continuous_const.add (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.sub continuous_subtype_val))))).mul
      (continuous_const.sub (Real.continuous_cos.comp
        (continuous_subtype_val.sub continuous_const)))
  rw [hfn, integral_uniformAnglePrior hf_cont.measurable.aestronglyMeasurable, smul_eq_mul]
  have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi),
      (1 / (m : ℝ)) * (1 + γ * Real.cos (2 * Real.pi * (x.val : ℝ) / m -
          toIcoMod Real.two_pi_pos 0 t)) *
        (1 - Real.cos (toIcoMod Real.two_pi_pos 0 t - a.1)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (1 / (m : ℝ)) * (1 + γ * Real.cos (2 * Real.pi * (x.val : ℝ) / m - t)) *
          (1 - Real.cos (t - a.1)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    let k : ℤ := toIcoDiv Real.two_pi_pos 0 t
    have hs := toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 t
    have hk : toIcoMod Real.two_pi_pos 0 t = t - (k : ℝ) * (2 * Real.pi) := by linarith
    have hcos1 : Real.cos (2 * Real.pi * (x.val : ℝ) / m - toIcoMod Real.two_pi_pos 0 t) =
        Real.cos (2 * Real.pi * (x.val : ℝ) / m - t) := by
      have harg : 2 * Real.pi * (x.val : ℝ) / m - toIcoMod Real.two_pi_pos 0 t =
          (2 * Real.pi * (x.val : ℝ) / m - t) + (k : ℝ) * (2 * Real.pi) := by rw [hk]; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    have hcos2 : Real.cos (toIcoMod Real.two_pi_pos 0 t - a.1) = Real.cos (t - a.1) := by
      have harg : toIcoMod Real.two_pi_pos 0 t - a.1 =
          (t - a.1) - (k : ℝ) * (2 * Real.pi) := by rw [hk]; ring
      rw [harg, Real.cos_sub_int_mul_two_pi]
    rw [hcos1, hcos2]
  rw [hcongr]
  exact cardioid_cosineLoss_intervalIntegral m γ x a.1

private lemma cardioidPEScenario_bayesRiskOfRule_eq {m : ℕ} (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {Y : Type*} [Fintype Y]
    (Q : Matrix Y (ZMod m) ℝ) (rule : DecisionRule Y AngleParam) :
    let _ : NeZero m := ⟨by omega⟩
    (cardioidPEScenario m hm hγ₀ hγ₁).bayesRiskOfRule uniformAnglePrior Q rule =
      ∑ y : Y, ∫ a : AngleParam, ∑ x : ZMod m,
        Q y x * ((1 / (m : ℝ)) * (1 - (γ / 2) * Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1)))
        ∂(rule y).1 := by
  intro hm_nz
  rw [DecisionScenario.bayesRiskOfRule_apply]
  have hr : ∀ θ : AngleParam, (cardioidPEScenario m hm hγ₀ hγ₁).risk θ Q rule =
      ∑ y : Y, ∑ x : ZMod m, Q y x *
        (cardioidModel m γ θ x * ∫ a, cosineLoss θ a ∂(rule y).1) := fun θ ↦ by
    rw [DecisionScenario.risk_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [cardioidPEScenario_model_apply, cardioidPEScenario_loss_apply]
    ring
  simp_rw [hr]
  let S := cardioidPEScenario m hm hγ₀ hγ₁
  have hint_xy : ∀ (y : Y) (x : ZMod m), Integrable
      (fun θ : AngleParam ↦ Q y x * (cardioidModel m γ θ x * ∫ a, cosineLoss θ a ∂(rule y).1))
      uniformAnglePrior := fun y x ↦ by
    have := (rule y).2
    have hfun : (fun θ : AngleParam ↦
          Q y x * (cardioidModel m γ θ x * ∫ a, cosineLoss θ a ∂(rule y).1)) =
        fun θ ↦ Q y x * (S.model θ x * ∫ a, S.loss θ a ∂(rule y).1) := by
      ext θ
      simp only [S, cardioidPEScenario_model_apply, cardioidPEScenario_loss_apply]
    have hmeas : StronglyMeasurable
        (fun θ : AngleParam ↦ Q y x * (S.model θ x * ∫ a, S.loss θ a ∂(rule y).1)) :=
      stronglyMeasurable_const.mul ((S.model_measurable x).stronglyMeasurable.mul
        (S.loss_measurable.stronglyMeasurable.integral_prod_right (ν := (rule y).1)))
    rw [hfun]
    refine Integrable.of_bound hmeas.aestronglyMeasurable
        (|Q y x| * (1 * S.lossBound)) (Filter.Eventually.of_forall fun θ ↦ ?_)
    have hloss_bd : |∫ a, S.loss θ a ∂(rule y).1| ≤ S.lossBound := by
      calc |∫ a, S.loss θ a ∂(rule y).1|
          = ‖∫ a, S.loss θ a ∂(rule y).1‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, ‖S.loss θ a‖ ∂(rule y).1 := norm_integral_le_integral_norm _
        _ ≤ ∫ _, S.lossBound ∂(rule y).1 :=
            integral_mono (S.integrable_loss θ (rule y).1).norm (integrable_const _) fun a ↦ by
              rw [Real.norm_eq_abs]; exact S.abs_loss_le_lossBound θ a
        _ = S.lossBound := by simp
    have hm_nn : 0 ≤ S.model θ x := S.model_nonneg θ x
    have hm_le : S.model θ x ≤ 1 := S.model_le_one θ x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hm_nn]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hm_le hloss_bd (abs_nonneg _) zero_le_one) (abs_nonneg _)
  have hint_y : ∀ y ∈ (Finset.univ : Finset Y), Integrable
      (fun θ : AngleParam ↦ ∑ x : ZMod m,
        Q y x * (cardioidModel m γ θ x * ∫ a, cosineLoss θ a ∂(rule y).1))
      uniformAnglePrior := fun y _ ↦
    (integral_finset_sum Finset.univ _ fun x _ ↦ hint_xy y x).1
  rw [(integral_finset_sum Finset.univ _ hint_y).2]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have := (rule y).2
  rw [(integral_finset_sum Finset.univ _ fun x _ ↦ hint_xy y x).2]
  have hterm : ∀ x : ZMod m,
      ∫ θ : AngleParam, Q y x * (cardioidModel m γ θ x * ∫ a, cosineLoss θ a ∂(rule y).1)
        ∂uniformAnglePrior =
      ∫ a : AngleParam, Q y x *
        ((1 / (m : ℝ)) * (1 - (γ / 2) * Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1)))
        ∂(rule y).1 := fun x ↦ by
    rw [integral_const_mul]
    have hf_int : Integrable (Function.uncurry fun θ a : AngleParam ↦
        cardioidModel m γ θ x * cosineLoss θ a) (uniformAnglePrior.prod (rule y).1) := by
      have hfn : (Function.uncurry fun θ a : AngleParam ↦ cardioidModel m γ θ x * cosineLoss θ a) =
          fun p : AngleParam × AngleParam ↦
            (1 / (m : ℝ)) * (1 + γ * Real.cos (2 * Real.pi * (x.val : ℝ) / m - p.1.1)) *
              (1 - Real.cos (p.1.1 - p.2.1)) := by
        funext p
        rw [Function.uncurry_apply_pair, cardioidModel_def, cosineLoss_def]
      have hmeas : Continuous fun p : AngleParam × AngleParam ↦
          (1 / (m : ℝ)) * (1 + γ * Real.cos (2 * Real.pi * (x.val : ℝ) / m - p.1.1)) *
            (1 - Real.cos (p.1.1 - p.2.1)) :=
        (continuous_const.mul (continuous_const.add (continuous_const.mul
          (Real.continuous_cos.comp
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))))).mul
          (continuous_const.sub (Real.continuous_cos.comp
            ((continuous_subtype_val.comp continuous_fst).sub
              (continuous_subtype_val.comp continuous_snd))))
      refine Integrable.of_bound (hfn ▸ hmeas.measurable.aestronglyMeasurable) 2
        (Filter.Eventually.of_forall fun p ↦ ?_)
      have hm_nn : 0 ≤ cardioidModel m γ p.1 x := by
        rw [← cardioidPEScenario_model_apply m hm hγ₀ hγ₁]
        exact S.model_nonneg p.1 x
      have hm_le : cardioidModel m γ p.1 x ≤ 1 := by
        rw [← cardioidPEScenario_model_apply m hm hγ₀ hγ₁]
        exact S.model_le_one p.1 x
      have hm_bd : |cardioidModel m γ p.1 x| ≤ 1 := (abs_of_nonneg hm_nn).symm ▸ hm_le
      have hl_bd : |cosineLoss p.1 p.2| ≤ 2 := by
        rw [cosineLoss_def]
        have hc := abs_le.mp (Real.abs_cos_le_one (p.1.1 - p.2.1))
        rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, Function.uncurry_apply_pair, abs_mul]
      exact (mul_le_mul hm_bd hl_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
    have hmul : ∀ θ : AngleParam,
        cardioidModel m γ θ x * ∫ a, cosineLoss θ a ∂(rule y).1 =
          ∫ a, cardioidModel m γ θ x * cosineLoss θ a ∂(rule y).1 :=
      fun θ ↦ (integral_const_mul _ _).symm
    simp_rw [hmul]
    rw [MeasureTheory.integral_integral_swap hf_int]
    simp_rw [integral_cardioidModel_mul_cosineLoss m γ x, ← integral_const_mul]
  simp_rw [hterm]
  rw [← (integral_finset_sum Finset.univ _ fun x _ ↦ ?_).2]
  have hcont : Continuous fun a : AngleParam ↦
      Q y x * ((1 / (m : ℝ)) * (1 - (γ / 2) * Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1))) :=
    continuous_const.mul (continuous_const.mul (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.sub continuous_subtype_val)))))
  refine Integrable.of_bound hcont.measurable.aestronglyMeasurable
    (|Q y x| * ((1 / (m : ℝ)) * (1 + γ / 2))) (Filter.Eventually.of_forall fun a ↦ ?_)
  have hc' := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * (x.val : ℝ) / m - a.1))
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (a := (1 : ℝ) / m) (one_div_nonneg.mpr (Nat.cast_nonneg m))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    (one_div_nonneg.mpr (Nat.cast_nonneg m))) (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith

private lemma sum_zmod_staircaseMatrix_eq {m : ℕ} [NeZero m] (ε : ℝ)
    (y : ProperSubset (ZMod m)) :
    ∑ x : ZMod m, staircaseMatrix (ZMod m) ε y x =
      (y.1.card : ℝ) * Real.exp ε + (m : ℝ) - (y.1.card : ℝ) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod m)) (· ∈ y.1)]
  have h1 : ∑ x ∈ Finset.univ.filter (· ∈ y.1), staircaseMatrix (ZMod m) ε y x =
      (y.1.card : ℝ) * Real.exp ε := by
    have hfilt : Finset.univ.filter (· ∈ y.1) = y.1 := by ext x; simp
    rw [hfilt, Finset.sum_congr rfl fun x hx ↦ staircaseMatrix_of_mem ε hx,
      Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ x ∈ Finset.univ.filter (· ∉ y.1), staircaseMatrix (ZMod m) ε y x =
      (m : ℝ) - (y.1.card : ℝ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ staircaseMatrix_of_notMem ε (Finset.mem_filter.mp hx).2,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum1 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (ZMod m)) (· ∈ y.1) (fun _ ↦ (1 : ℝ))
    have hfilt : Finset.univ.filter (· ∈ y.1) = y.1 := by ext x; simp
    simp only [Finset.sum_const, hfilt, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card]
      at hsum1
    linarith
  rw [h1, h2]
  ring

private lemma sum_zmod_staircaseMatrix_mul_cos_eq {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (ε : ℝ) (y : ProperSubset (ZMod m)) (a : ℝ) :
    ∑ x : ZMod m, staircaseMatrix (ZMod m) ε y x * Real.cos (2 * Real.pi * (x.val : ℝ) / m - a) =
      (Real.exp ε - 1) * ∑ x ∈ y.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a) := by
  classical
  have hpt : ∀ x : ZMod m,
      staircaseMatrix (ZMod m) ε y x * Real.cos (2 * Real.pi * (x.val : ℝ) / m - a) =
      Real.cos (2 * Real.pi * (x.val : ℝ) / m - a) +
        (if x ∈ y.1 then (Real.exp ε - 1) * Real.cos (2 * Real.pi * (x.val : ℝ) / m - a)
         else 0) := fun x ↦ by
    by_cases hx : x ∈ y.1
    · rw [staircaseMatrix_of_mem ε hx]; simp [hx]; ring
    · rw [staircaseMatrix_of_notMem ε hx]; simp [hx]
  simp_rw [hpt, Finset.sum_add_distrib]
  have hzero : ∑ x : ZMod m, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a) = 0 := by
    simpa [sub_eq_add_neg] using sum_zmod_cos_eq_zero hm (-a)
  rw [hzero, zero_add, ← Finset.sum_filter,
    show Finset.univ.filter (· ∈ y.1) = y.1 by ext x; simp, ← Finset.mul_sum]

private lemma sum_x_orbitStaircase_mul_cardioid {m : ℕ} (hm : 3 ≤ m) {ε : ℝ} (hε : 0 ≤ ε) :
    let _ : NeZero m := ⟨by omega⟩
    ∀ (O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m))
      (y : ProperSubsetOrbitMem O) (c a : ℝ),
      ∑ x : ZMod m,
          (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O).matrix y x *
            ((1 / (m : ℝ)) * (1 + c * Real.cos (2 * Real.pi * (x.val : ℝ) / m - a))) =
        (1 / (orbitCard O : ℝ)) *
          (1 + (c * (Real.exp ε - 1) /
            ((orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O)) *
            ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a)) := by
  intro hm_nz O y c a
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hoc_pos : (0 : ℝ) < orbitCard O := Nat.cast_pos.mpr (orbitCard_pos O)
  have hk_eq : y.1.1.card = orbitSubsetSize O := by
    rw [← orbitSubsetSize_mk (G := Multiplicative (ZMod m)), y.2]
  have hk₁ : (1 : ℝ) ≤ orbitSubsetSize O := by exact_mod_cast one_le_orbitSubsetSize O
  have hk₂ : (orbitSubsetSize O : ℝ) < m := by
    simpa [ZMod.card] using (Nat.cast_lt (α := ℝ)).mpr (orbitSubsetSize_lt_card O)
  have hden_pos : 0 < (orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O := by
    nlinarith [Real.exp_pos ε]
  have hw : transitiveOrbitWeight (Multiplicative (ZMod m)) ε O =
      (m : ℝ) / ((orbitCard O : ℝ) *
        ((orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O)) := by
    rw [transitiveOrbitWeight_def, ZMod.card]
  have hterm : ∀ x : ZMod m,
      (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O).matrix y x *
          ((1 / (m : ℝ)) * (1 + c * Real.cos (2 * Real.pi * (x.val : ℝ) / m - a))) =
        (transitiveOrbitWeight (Multiplicative (ZMod m)) ε O / m) *
          (staircaseMatrix (ZMod m) ε y.1 x +
            c * (staircaseMatrix (ZMod m) ε y.1 x *
              Real.cos (2 * Real.pi * (x.val : ℝ) / m - a))) := fun x ↦ by
    rw [orbitStaircaseChannel_matrix_apply]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_zmod_staircaseMatrix_eq ε y.1, sum_zmod_staircaseMatrix_mul_cos_eq (by omega) ε y.1 a,
    hk_eq, hw]
  field_simp [hm0, hoc_pos.ne', hden_pos.ne']

private lemma sum_x_cardioidModel_mul_orbitStaircase {m : ℕ} (hm : 3 ≤ m) {γ : ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) :
    let _ : NeZero m := ⟨by omega⟩
    ∀ (O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m))
      (y : ProperSubsetOrbitMem O) (θ : AngleParam),
      ∑ x : ZMod m, cardioidModel m γ θ x *
          (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O).matrix y x =
        (1 / (orbitCard O : ℝ)) *
          (1 + (γ * (Real.exp ε - 1) /
            ((orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O)) *
            ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1)) := by
  intro hm_nz O y θ
  have h := sum_x_orbitStaircase_mul_cardioid hm hε O y γ θ.1
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans h
  rw [cardioidModel_def, mul_comm]

private lemma bayesRiskOfRule_orbitStaircaseChannel_eq {m : ℕ} (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    let _ : NeZero m := ⟨by omega⟩
    ∀ (O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m))
      (rule : DecisionRule (ProperSubsetOrbitMem O) AngleParam),
      (cardioidPEScenario m hm hγ₀ hγ₁).bayesRiskOfRule uniformAnglePrior
          (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O).matrix rule =
        (1 / (orbitCard O : ℝ)) * ∑ y : ProperSubsetOrbitMem O,
          ∫ a : AngleParam,
            (1 - (γ * (Real.exp ε - 1) /
              (2 * ((orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O))) *
              ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1))
            ∂(rule y).1 := by
  intro hm_nz O rule
  rw [cardioidPEScenario_bayesRiskOfRule_eq hm hγ₀ hγ₁
    (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O).matrix rule, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  dsimp only
  have h := sum_x_orbitStaircase_mul_cardioid hm hε O y (-(γ / 2)) a.1
  have hlhs : ∑ x : ZMod m,
      (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O).matrix y x *
        ((1 / (m : ℝ)) * (1 - (γ / 2) * Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1))) =
      ∑ x : ZMod m,
        (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O).matrix y x *
          ((1 / (m : ℝ)) * (1 + (-(γ / 2)) * Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1))) :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hlhs, h]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Lower bound on the Bayesian risk of any decision rule for a single-orbit staircase channel on
$\mathbb{Z}_m$ (Section IV-B, `\label{sec:priv_PE}`). -/
theorem bayesRiskOfRule_orbitStaircaseChannel_ge (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    let _ : NeZero m := ⟨by omega⟩
    ∀ (O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m))
      (rule : DecisionRule (ProperSubsetOrbitMem O) AngleParam),
      1 - γ * (Real.exp ε - 1) /
          (2 * ((orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O)) *
          orbitPhasorNorm m O ≤
        (cardioidPEScenario m hm hγ₀ hγ₁).bayesRiskOfRule uniformAnglePrior
          (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O).matrix rule := by
  intro hm_nz O rule
  rw [bayesRiskOfRule_orbitStaircaseChannel_eq hm hγ₀ hγ₁ hε O rule]
  have hoc_pos : (0 : ℝ) < orbitCard O := Nat.cast_pos.mpr (orbitCard_pos O)
  have hk₁ : (1 : ℝ) ≤ orbitSubsetSize O := by exact_mod_cast one_le_orbitSubsetSize O
  have hk₂ : (orbitSubsetSize O : ℝ) < m := by
    simpa [ZMod.card] using (Nat.cast_lt (α := ℝ)).mpr (orbitSubsetSize_lt_card O)
  have hden_pos : 0 < (orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O := by
    nlinarith [Real.exp_pos ε]
  let c : ℝ := γ * (Real.exp ε - 1) /
    (2 * ((orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O))
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg hγ₀.le (sub_nonneg.mpr (Real.one_le_exp hε)))
    (mul_nonneg two_pos.le hden_pos.le)
  have hterm : ∀ y : ProperSubsetOrbitMem O,
      1 - c * orbitPhasorNorm m O ≤
        ∫ a : AngleParam,
          (1 - c * ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1))
          ∂(rule y).1 := fun y ↦ by
    have := (rule y).2
    have hmeas : Measurable fun a : AngleParam ↦
        1 - c * ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1) :=
      measurable_const.sub (measurable_const.mul (Finset.measurable_sum _ fun x _ ↦
        (Real.continuous_cos.comp (continuous_const.sub continuous_subtype_val)).measurable))
    have hint : Integrable (fun a : AngleParam ↦
        1 - c * ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1)) (rule y).1 :=
      Integrable.of_bound hmeas.aestronglyMeasurable
        (1 + c * (y.1.1.card : ℝ)) (Filter.Eventually.of_forall fun a ↦ by
          have hsum_bd : |∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1)| ≤
              (y.1.1.card : ℝ) := by
            calc |∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1)|
                ≤ ∑ x ∈ y.1.1, |Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _x ∈ y.1.1, (1 : ℝ) :=
                  Finset.sum_le_sum fun x _ ↦ Real.abs_cos_le_one _
              _ = (y.1.1.card : ℝ) := by simp
          rw [Real.norm_eq_abs]
          have := abs_le.mp hsum_bd
          rw [abs_le]
          constructor <;> nlinarith)
    calc 1 - c * orbitPhasorNorm m O
        = ∫ _ : AngleParam, (1 - c * orbitPhasorNorm m O) ∂(rule y).1 := by simp
      _ ≤ ∫ a : AngleParam,
            (1 - c * ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1)) ∂(rule y).1 := by
          refine integral_mono (integrable_const (1 - c * orbitPhasorNorm m O)) hint fun a ↦ ?_
          rw [← orbitPhasorNorm_eq_norm_phasorSum y]
          exact sub_le_sub_left
            (mul_le_mul_of_nonneg_left (sum_cos_le_norm_phasorSum m y.1.1 a.1) hc_nn) 1
  have hsum : (orbitCard O : ℝ) * (1 - c * orbitPhasorNorm m O) ≤
      ∑ y : ProperSubsetOrbitMem O,
        ∫ a : AngleParam,
          (1 - c * ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1))
          ∂(rule y).1 := by
    calc (orbitCard O : ℝ) * (1 - c * orbitPhasorNorm m O)
        = ∑ _y : ProperSubsetOrbitMem O, (1 - c * orbitPhasorNorm m O) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← orbitCard_def]
      _ ≤ _ := Finset.sum_le_sum fun y _ ↦ hterm y
  calc 1 - c * orbitPhasorNorm m O
      = (1 / (orbitCard O : ℝ)) * ((orbitCard O : ℝ) * (1 - c * orbitPhasorNorm m O)) := by
        field_simp [hoc_pos.ne']
    _ ≤ (1 / (orbitCard O : ℝ)) * _ :=
        mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hoc_pos.le)

/-- `cardioidBayesRule m O` attains the closed-form Bayesian risk on `orbitStaircaseChannel`. -/
theorem bayesRiskOfRule_orbitStaircaseChannel_cardioidBayesRule (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    let _ : NeZero m := ⟨by omega⟩
    ∀ O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m),
      (cardioidPEScenario m hm hγ₀ hγ₁).bayesRiskOfRule uniformAnglePrior
          (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O).matrix
          (cardioidBayesRule m O) =
        1 - γ * (Real.exp ε - 1) /
          (2 * ((orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O)) *
          orbitPhasorNorm m O := by
  intro hm_nz O
  rw [bayesRiskOfRule_orbitStaircaseChannel_eq hm hγ₀ hγ₁ hε O (cardioidBayesRule m O)]
  have hoc_pos : (0 : ℝ) < orbitCard O := Nat.cast_pos.mpr (orbitCard_pos O)
  let c : ℝ := γ * (Real.exp ε - 1) /
    (2 * ((orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O))
  have hterm : ∀ y : ProperSubsetOrbitMem O,
      ∫ a : AngleParam,
          (1 - c * ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1))
          ∂(cardioidBayesRule m O y).1 = 1 - c * orbitPhasorNorm m O := fun y ↦ by
    rw [cardioidBayesRule_apply]
    split_ifs with hpos
    · rw [integral_dirac, sum_cos_sub_optAngle, orbitPhasorNorm_eq_norm_phasorSum y]
    · have hnorm0 : ‖phasorSum m y.1.1‖ = 0 := le_antisymm (not_lt.mp hpos) (norm_nonneg _)
      have hZ0 : phasorSum m y.1.1 = 0 := norm_eq_zero.mp hnorm0
      have hO0 : orbitPhasorNorm m O = 0 := (orbitPhasorNorm_eq_norm_phasorSum y).symm.trans hnorm0
      have hcos0 : ∀ a : AngleParam,
          ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1) = 0 := fun a ↦ by
        rw [sum_cos_eq_re_exp_mul_phasorSum, hZ0, mul_zero, Complex.zero_re]
      simp_rw [hcos0]
      simp [hO0]
  have hsum : ∑ y : ProperSubsetOrbitMem O,
      ∫ a : AngleParam,
          (1 - c * ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1))
          ∂(cardioidBayesRule m O y).1 =
      (orbitCard O : ℝ) * (1 - c * orbitPhasorNorm m O) := by
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← orbitCard_def]
  change (1 / (orbitCard O : ℝ)) * (∑ y : ProperSubsetOrbitMem O,
      ∫ a : AngleParam,
        (1 - c * ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a.1))
        ∂(cardioidBayesRule m O y).1) = 1 - c * orbitPhasorNorm m O
  rw [hsum]
  field_simp [hoc_pos.ne']

/-- Closed-form optimal Bayesian risk of a single-orbit staircase channel on $\mathbb{Z}_m$
(Section IV-B). -/
theorem optBayesRisk_orbitStaircaseChannel (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    let _ : NeZero m := ⟨by omega⟩
    ∀ O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m),
      (cardioidPEScenario m hm hγ₀ hγ₁).optBayesRisk uniformAnglePrior
          (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O) =
        1 - γ * (Real.exp ε - 1) /
          (2 * ((orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O)) *
          orbitPhasorNorm m O := by
  intro hm_nz O
  have _ : Nonempty AngleParam := ⟨⟨0, le_rfl, Real.two_pi_pos⟩⟩
  have _ := DecisionRule.nonempty (ProperSubsetOrbitMem O) AngleParam
  rw [DecisionScenario.optBayesRisk_apply]
  refine le_antisymm ?_ ?_
  · refine (ciInf_le ((cardioidPEScenario m hm hγ₀ hγ₁).bddBelow_bayesRiskOfRule
      uniformAnglePrior _) (cardioidBayesRule m O)).trans_eq ?_
    exact bayesRiskOfRule_orbitStaircaseChannel_cardioidBayesRule m hm hγ₀ hγ₁ hε O
  · exact le_ciInf (bayesRiskOfRule_orbitStaircaseChannel_ge m hm hγ₀ hγ₁ hε O)

/-! ### 2. Optimal Bayesian PUT via contiguous-$k$-arc maximization -/

/-- Existence of an optimal contiguous-$k$-arc orbit staircase channel attaining
`putBayes` and closed-form optimal Bayesian PUT (Section IV-B). -/
theorem cardioidPEScenario_exists_optimalBayes (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let _ : NeZero m := ⟨by omega⟩
    ∃ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k < m),
      let O := Quotient.mk (@MulAction.orbitRel (Multiplicative (ZMod m))
        (ProperSubset (ZMod m)) _ (instMulActionProperSubset (Multiplicative (ZMod m)) (ZMod m)))
        (contiguousZModSubset m k hk₁ hk₂)
      (cardioidPEScenario m hm hγ₀ hγ₁).IsOptimalBayesLDPChannel ε uniformAnglePrior
        (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε.le O) ∧
      (cardioidPEScenario m hm hγ₀ hγ₁).putBayes ε uniformAnglePrior =
        1 - (γ * (Real.exp ε - 1) / (2 * Real.sin (Real.pi / m))) *
          (Finset.Icc 1 (m - 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
            (fun j ↦ Real.sin (Real.pi * j / m) / (j * Real.exp ε + m - j)) := by
  intro hm_nz
  have _ : Nonempty AngleParam := ⟨⟨0, le_rfl, Real.two_pi_pos⟩⟩
  have _ : Nontrivial (ZMod m) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [ZMod.card]; omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (Real.pi / m) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm_pos)
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m)))
  have hne : (Finset.Icc 1 (m - 1)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  let obj : ℕ → ℝ := fun j ↦ Real.sin (Real.pi * j / m) / (j * Real.exp ε + m - j)
  obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_mem_eq_sup' hne obj
  have hk₁ : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hk₂ : k < m := by have := (Finset.mem_Icc.mp hk_mem).2; omega
  let O_k := Quotient.mk (@MulAction.orbitRel (Multiplicative (ZMod m))
    (ProperSubset (ZMod m)) _ (instMulActionProperSubset (Multiplicative (ZMod m)) (ZMod m)))
    (contiguousZModSubset m k hk₁ hk₂)
  let Q_k := orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε.le O_k
  have hS_inv := cardioidPEScenario_isGInvariant m hm hγ₀ hγ₁
  have hpr_inv := uniformAnglePrior_isGInvariantPrior m
  have _ : MulAction.IsPretransitive (Multiplicative (ZMod m)) (ZMod m) :=
    isPretransitive_multiplicativeZMod m
  obtain ⟨O_opt, hO_opt⟩ := exists_orbitStaircaseChannel_eq_sInf
    (G := Multiplicative (ZMod m)) hε
    ((cardioidPEScenario m hm hγ₀ hγ₁).optBayesRisk_satisfiesDPI uniformAnglePrior)
    ((cardioidPEScenario m hm hγ₀ hγ₁).optBayesRisk_isGInvariantMap hS_inv hpr_inv)
    ((cardioidPEScenario m hm hγ₀ hγ₁).optBayesRisk_satisfiesDSQCVX uniformAnglePrior)
    ((cardioidPEScenario m hm hγ₀ hγ₁).optBayesRisk_satisfiesCCV uniformAnglePrior)
  have hput_eq_opt : (cardioidPEScenario m hm hγ₀ hγ₁).putBayes ε uniformAnglePrior =
      (cardioidPEScenario m hm hγ₀ hγ₁).optBayesRisk uniformAnglePrior
        (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε.le O_opt) := by
    rw [DecisionScenario.putBayes_apply, hO_opt]
  have hk_val : (cardioidPEScenario m hm hγ₀ hγ₁).optBayesRisk uniformAnglePrior Q_k =
      1 - (γ * (Real.exp ε - 1) / (2 * Real.sin (Real.pi / m))) *
        (Finset.Icc 1 (m - 1)).sup' hne obj := by
    rw [optBayesRisk_orbitStaircaseChannel m hm hγ₀ hγ₁ hε.le O_k]
    have hsz : orbitSubsetSize O_k = k := by
      dsimp [O_k]; rw [orbitSubsetSize_mk, card_contiguousZModSubset]
    have hph : orbitPhasorNorm m O_k = Real.sin (Real.pi * k / m) / Real.sin (Real.pi / m) := by
      dsimp [O_k]; rw [orbitPhasorNorm_mk, norm_phasorSum_contiguousZModSubset]
    have hk_den : (k : ℝ) * Real.exp ε + m - k ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
      have : (k : ℝ) < m := by exact_mod_cast hk₂
      nlinarith [Real.one_le_exp hε.le]
    rw [hsz, hph, hk_max]
    dsimp [obj]
    field_simp [hsin_pos.ne', hk_den]
  have hle_put : (cardioidPEScenario m hm hγ₀ hγ₁).putBayes ε uniformAnglePrior ≤
      1 - (γ * (Real.exp ε - 1) / (2 * Real.sin (Real.pi / m))) *
        (Finset.Icc 1 (m - 1)).sup' hne obj := by
    rw [← hk_val, DecisionScenario.putBayes_apply]
    exact csInf_le ((cardioidPEScenario m hm hγ₀ hγ₁).bddBelow_optBayesRisk uniformAnglePrior _)
      ⟨Q_k, mem_epsLDPChannels_iff.mpr (orbitStaircaseChannel_isEpsLDP hε.le O_k), rfl⟩
  have hge_put : 1 - (γ * (Real.exp ε - 1) / (2 * Real.sin (Real.pi / m))) *
        (Finset.Icc 1 (m - 1)).sup' hne obj ≤
      (cardioidPEScenario m hm hγ₀ hγ₁).putBayes ε uniformAnglePrior := by
    rw [hput_eq_opt, optBayesRisk_orbitStaircaseChannel m hm hγ₀ hγ₁ hε.le O_opt]
    let j := orbitSubsetSize O_opt
    have hj₁ : 1 ≤ j := one_le_orbitSubsetSize O_opt
    have hj₂ : j < m := by simpa [ZMod.card] using orbitSubsetSize_lt_card O_opt
    have hj_mem : j ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨hj₁, by omega⟩
    have hj_sup : obj j ≤ (Finset.Icc 1 (m - 1)).sup' hne obj := Finset.le_sup' obj hj_mem
    have hj_den : 0 < (j : ℝ) * Real.exp ε + m - j := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj₁
      have : (j : ℝ) < m := by exact_mod_cast hj₂
      nlinarith [Real.exp_pos ε]
    have hcoeff : 0 ≤ γ * (Real.exp ε - 1) / (2 * ((j : ℝ) * Real.exp ε + m - j)) :=
      div_nonneg (mul_nonneg hγ₀.le (sub_nonneg.mpr (Real.one_le_exp hε.le)))
        (mul_nonneg two_pos.le hj_den.le)
    have hstep1 := mul_le_mul_of_nonneg_left (orbitPhasorNorm_le m (by omega) O_opt) hcoeff
    have hcoeff2 : 0 ≤ γ * (Real.exp ε - 1) / (2 * Real.sin (Real.pi / m)) :=
      div_nonneg (mul_nonneg hγ₀.le (sub_nonneg.mpr (Real.one_le_exp hε.le)))
        (mul_nonneg two_pos.le hsin_pos.le)
    have hstep2 := mul_le_mul_of_nonneg_left hj_sup hcoeff2
    have hEq : γ * (Real.exp ε - 1) / (2 * ((j : ℝ) * Real.exp ε + m - j)) *
        (Real.sin (Real.pi * j / m) / Real.sin (Real.pi / m)) =
        γ * (Real.exp ε - 1) / (2 * Real.sin (Real.pi / m)) * obj j := by
      dsimp [obj]; field_simp [hsin_pos.ne', hj_den.ne']
    linarith [hstep1, hstep2, hEq]
  have hput_eq : (cardioidPEScenario m hm hγ₀ hγ₁).putBayes ε uniformAnglePrior =
      1 - (γ * (Real.exp ε - 1) / (2 * Real.sin (Real.pi / m))) *
        (Finset.Icc 1 (m - 1)).sup' hne obj := le_antisymm hle_put hge_put
  refine ⟨k, hk₁, hk₂, ?_, hput_eq⟩
  rw [DecisionScenario.isOptimalBayesLDPChannel_iff]
  exact ⟨mem_epsLDPChannels_iff.mpr (orbitStaircaseChannel_isEpsLDP hε.le O_k),
    hk_val.trans hput_eq.symm⟩

/-- Closed-form optimal Bayesian privacy-utility trade-off for discrete cardioid parametric
estimation (Section IV-B). -/
theorem cardioidPEScenario_putBayes (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let _ : NeZero m := ⟨by omega⟩
    (cardioidPEScenario m hm hγ₀ hγ₁).putBayes ε uniformAnglePrior =
      1 - (γ * (Real.exp ε - 1) / (2 * Real.sin (Real.pi / m))) *
        (Finset.Icc 1 (m - 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
          (fun k ↦ Real.sin (Real.pi * k / m) / (k * Real.exp ε + m - k)) := by
  intro hm_nz
  obtain ⟨_, _, _, _, hput⟩ := cardioidPEScenario_exists_optimalBayes m hm hγ₀ hγ₁ hε
  exact hput

/-! ### 3. Frequentist risk constancy, Equalizer Rule, and $\mathrm{PUT}_{\mathrm{M}}$ -/

/-- Frequentist risk constancy across both the $\|Z_y\| = 0$ and $\|Z_y\| > 0$ regimes
(Section IV-B): for every $\theta \in [0, 2\pi)$ and orbit $\mathcal{O}$, the frequentist
risk of `cardioidBayesRule m O` under `orbitStaircaseChannel` equals the $\theta$-independent
constant $1 - \frac{\gamma (e^\varepsilon - 1) \|Z_y\|}{2 (k_{\mathcal{O}} e^\varepsilon + m -
k_{\mathcal{O}})}$. -/
theorem cardioidPEScenario_risk_cardioidBayesRule_const (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    let _ : NeZero m := ⟨by omega⟩
    ∀ (O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)) (θ : AngleParam),
      (cardioidPEScenario m hm hγ₀ hγ₁).risk θ
          (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O).matrix
          (cardioidBayesRule m O) =
        1 - γ * (Real.exp ε - 1) /
          (2 * ((orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O)) *
          orbitPhasorNorm m O := by
  intro hm_nz O θ
  have hoc_pos : (0 : ℝ) < orbitCard O := Nat.cast_pos.mpr (orbitCard_pos O)
  let α : ℝ := γ * (Real.exp ε - 1) /
    ((orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O)
  let L : ℝ := α * orbitPhasorNorm m O
  let Qm : Matrix (ProperSubsetOrbitMem O) (ZMod m) ℝ :=
    (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O).matrix
  change (cardioidPEScenario m hm hγ₀ hγ₁).risk θ Qm (cardioidBayesRule m O) = _
  rw [DecisionScenario.risk_eq_sum_out]
  have hmodel : ∀ y : ProperSubsetOrbitMem O,
      ∑ x : ZMod m, (cardioidPEScenario m hm hγ₀ hγ₁).model θ x * Qm y x =
        (1 / (orbitCard O : ℝ)) *
          (1 + α * ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1)) := fun y ↦ by
    simp only [cardioidPEScenario_model_apply]
    simpa [α, Qm] using sum_x_cardioidModel_mul_orbitStaircase hm hε O y θ
  simp_rw [cardioidPEScenario_loss_apply, hmodel]
  by_cases hO : 0 < orbitPhasorNorm m O
  · have hterm : ∀ y : ProperSubsetOrbitMem O,
        (1 / (orbitCard O : ℝ)) *
            (1 + α * ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1)) *
            ∫ a, cosineLoss θ a ∂(cardioidBayesRule m O y).1 =
          (1 / (orbitCard O : ℝ)) *
            (1 + (L - 1) * Real.cos ((optAngle m y.1.1).1 - θ.1) -
              L * Real.cos ((optAngle m y.1.1).1 - θ.1) ^ 2) := fun y ↦ by
      have hy_pos : 0 < ‖phasorSum m y.1.1‖ := by rwa [orbitPhasorNorm_eq_norm_phasorSum y]
      have hrule : (cardioidBayesRule m O y).1 = Measure.dirac (optAngle m y.1.1) := by
        rw [cardioidBayesRule_apply, ite_eq_left_iff.mpr fun h ↦ absurd hy_pos h]
      have hloss : ∫ a, cosineLoss θ a ∂(cardioidBayesRule m O y).1 =
          1 - Real.cos ((optAngle m y.1.1).1 - θ.1) := by
        rw [hrule, integral_dirac, cosineLoss_def, ← Real.cos_neg (θ.1 - _), neg_sub]
      have hsum : ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1) =
          orbitPhasorNorm m O * Real.cos ((optAngle m y.1.1).1 - θ.1) := by
        rw [sum_cos_eq_norm_phasorSum_mul_cos, orbitPhasorNorm_eq_norm_phasorSum y]
      rw [hloss, hsum]
      dsimp only [L]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_cos_optAngle_sub_eq_zero hm hO θ.1,
      sum_cos_sq_optAngle_sub_eq hm hO θ.1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← orbitCard_def, mul_one, mul_zero, add_zero]
    dsimp only [L, α]
    field_simp [hoc_pos.ne']
  · obtain ⟨y₀⟩ := instNonemptyProperSubsetOrbitMem O
    have hO0 : orbitPhasorNorm m O = 0 := by
      have hnn : 0 ≤ orbitPhasorNorm m O := by
        rw [← orbitPhasorNorm_eq_norm_phasorSum y₀]; exact norm_nonneg _
      exact le_antisymm (not_lt.mp hO) hnn
    have hterm : ∀ y : ProperSubsetOrbitMem O,
        (1 / (orbitCard O : ℝ)) *
            (1 + α * ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1)) *
            ∫ a, cosineLoss θ a ∂(cardioidBayesRule m O y).1 =
          1 / (orbitCard O : ℝ) := fun y ↦ by
      have hy0 : ‖phasorSum m y.1.1‖ = 0 :=
        (orbitPhasorNorm_eq_norm_phasorSum y).trans hO0
      have hnot : ¬ 0 < ‖phasorSum m y.1.1‖ := by linarith
      have hrule : (cardioidBayesRule m O y).1 = uniformAnglePrior := by
        rw [cardioidBayesRule_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      have hsum0 : ∑ x ∈ y.1.1, Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1) = 0 := by
        rw [sum_cos_eq_norm_phasorSum_mul_cos, hy0, zero_mul]
      rw [hrule, integral_uniformAnglePrior_cosineLoss θ, hsum0, mul_zero, add_zero, mul_one,
        mul_one]
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← orbitCard_def, hO0, mul_zero, sub_zero]
    field_simp [hoc_pos.ne']

/-- Equalizer Rule for cyclic single-orbit staircase channels in cardioid parametric estimation:
$R_{\mathrm{M}}^*(Q) = R_{\mathrm{B}}^*(Q; \lambda)$. -/
theorem optMinimaxRisk_orbitStaircaseChannel (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    let _ : NeZero m := ⟨by omega⟩
    ∀ O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m),
      (cardioidPEScenario m hm hγ₀ hγ₁).optMinimaxRisk
          (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O) =
        (cardioidPEScenario m hm hγ₀ hγ₁).optBayesRisk uniformAnglePrior
          (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O) := by
  intro hm_nz O
  have _ : Nonempty AngleParam := ⟨⟨0, le_rfl, Real.two_pi_pos⟩⟩
  have hAtt : (cardioidPEScenario m hm hγ₀ hγ₁).bayesRiskOfRule uniformAnglePrior
      (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O).matrix
      (cardioidBayesRule m O) =
      (cardioidPEScenario m hm hγ₀ hγ₁).optBayesRisk uniformAnglePrior
        (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O) :=
    (bayesRiskOfRule_orbitStaircaseChannel_cardioidBayesRule m hm hγ₀ hγ₁ hε O).trans
      (optBayesRisk_orbitStaircaseChannel m hm hγ₀ hγ₁ hε O).symm
  exact ((cardioidPEScenario m hm hγ₀ hγ₁).equalizer_optMinimaxRisk_eq_optBayesRisk
    uniformAnglePrior (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε O)
    (cardioidBayesRule m O)
    (1 - γ * (Real.exp ε - 1) /
      (2 * ((orbitSubsetSize O : ℝ) * Real.exp ε + m - orbitSubsetSize O)) *
      orbitPhasorNorm m O)
    hAtt (cardioidPEScenario_risk_cardioidBayesRule_const m hm hγ₀ hγ₁ hε O)).1

/-- Equality of minimax and Bayesian optimal PUTs for discrete cardioid parametric estimation
(Section IV-B): $\mathrm{PUT}_{\mathrm{M}}(\mathbb{Z}_m, \varepsilon) =
\mathrm{PUT}_{\mathrm{B}}(\mathbb{Z}_m, \varepsilon; \lambda)$. -/
theorem cardioidPEScenario_putMinimax_eq_putBayes (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let _ : NeZero m := ⟨by omega⟩
    (cardioidPEScenario m hm hγ₀ hγ₁).putMinimax ε =
      (cardioidPEScenario m hm hγ₀ hγ₁).putBayes ε uniformAnglePrior := by
  intro hm_nz
  have _ : Nonempty AngleParam := ⟨⟨0, le_rfl, Real.two_pi_pos⟩⟩
  let S := cardioidPEScenario m hm hγ₀ hγ₁
  obtain ⟨k, hk₁, hk₂, hoptB, _⟩ := cardioidPEScenario_exists_optimalBayes m hm hγ₀ hγ₁ hε
  let O_k := Quotient.mk (@MulAction.orbitRel (Multiplicative (ZMod m))
    (ProperSubset (ZMod m)) _ (instMulActionProperSubset (Multiplicative (ZMod m)) (ZMod m)))
    (contiguousZModSubset m k hk₁ hk₂)
  let Q_k := orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε.le O_k
  have hle : S.putMinimax ε ≤ S.putBayes ε uniformAnglePrior := by
    calc S.putMinimax ε
        ≤ S.optMinimaxRisk Q_k := by
          rw [S.putMinimax_apply]
          exact csInf_le (S.bddBelow_optMinimaxRisk _)
            ⟨Q_k, mem_epsLDPChannels_iff.mpr (orbitStaircaseChannel_isEpsLDP hε.le O_k), rfl⟩
      _ = S.optBayesRisk uniformAnglePrior Q_k :=
          optMinimaxRisk_orbitStaircaseChannel m hm hγ₀ hγ₁ hε.le O_k
      _ = S.putBayes ε uniformAnglePrior :=
          (S.isOptimalBayesLDPChannel_iff.mp hoptB).2
  exact le_antisymm hle (S.putBayes_le_putMinimax hε.le uniformAnglePrior)

/-- Closed-form optimal minimax privacy-utility trade-off for discrete cardioid parametric
estimation (Section IV-B). -/
theorem cardioidPEScenario_putMinimax (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let _ : NeZero m := ⟨by omega⟩
    (cardioidPEScenario m hm hγ₀ hγ₁).putMinimax ε =
      1 - (γ * (Real.exp ε - 1) / (2 * Real.sin (Real.pi / m))) *
        (Finset.Icc 1 (m - 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
          (fun k ↦ Real.sin (Real.pi * k / m) / (k * Real.exp ε + m - k)) := by
  intro hm_nz
  rw [cardioidPEScenario_putMinimax_eq_putBayes m hm hγ₀ hγ₁ hε,
    cardioidPEScenario_putBayes m hm hγ₀ hγ₁ hε]

/-- Existence of an optimal contiguous-$k$-arc orbit staircase channel attaining `putMinimax` and
closed-form optimal minimax PUT. -/
theorem cardioidPEScenario_exists_optimalMinimax (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let _ : NeZero m := ⟨by omega⟩
    ∃ (k : ℕ) (hk₁ : 1 ≤ k) (hk₂ : k < m),
      let O := Quotient.mk (@MulAction.orbitRel (Multiplicative (ZMod m))
        (ProperSubset (ZMod m)) _ (instMulActionProperSubset (Multiplicative (ZMod m)) (ZMod m)))
        (contiguousZModSubset m k hk₁ hk₂)
      (cardioidPEScenario m hm hγ₀ hγ₁).IsOptimalMinimaxLDPChannel ε
        (orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε.le O) ∧
      (cardioidPEScenario m hm hγ₀ hγ₁).putMinimax ε =
        1 - (γ * (Real.exp ε - 1) / (2 * Real.sin (Real.pi / m))) *
          (Finset.Icc 1 (m - 1)).sup' (Finset.nonempty_Icc.mpr (by omega))
            (fun j ↦ Real.sin (Real.pi * j / m) / (j * Real.exp ε + m - j)) := by
  intro hm_nz
  obtain ⟨k, hk₁, hk₂, hoptB, hputB⟩ := cardioidPEScenario_exists_optimalBayes m hm hγ₀ hγ₁ hε
  let O_k := Quotient.mk (@MulAction.orbitRel (Multiplicative (ZMod m))
    (ProperSubset (ZMod m)) _ (instMulActionProperSubset (Multiplicative (ZMod m)) (ZMod m)))
    (contiguousZModSubset m k hk₁ hk₂)
  let S := cardioidPEScenario m hm hγ₀ hγ₁
  let Q_k := orbitStaircaseChannel (G := Multiplicative (ZMod m)) hε.le O_k
  refine ⟨k, hk₁, hk₂, ?_, ?_⟩
  · rw [DecisionScenario.isOptimalMinimaxLDPChannel_iff]
    refine ⟨(S.isOptimalBayesLDPChannel_iff.mp hoptB).1, ?_⟩
    rw [optMinimaxRisk_orbitStaircaseChannel m hm hγ₀ hγ₁ hε.le O_k,
      cardioidPEScenario_putMinimax_eq_putBayes m hm hγ₀ hγ₁ hε]
    exact (S.isOptimalBayesLDPChannel_iff.mp hoptB).2
  · rw [cardioidPEScenario_putMinimax_eq_putBayes m hm hγ₀ hγ₁ hε, hputB]

end Papers.arxiv_2605_02319

end
