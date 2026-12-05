module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Qingyue Zhao, Quanquan Gu,
   "High-Probability Regret Bounds for Feel-Good Thompson Sampling", arXiv:2610.19513 (v1),
   https://arxiv.org/abs/2610.19513v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_19513.TypeAFGTS
public import Papers.arxiv_2610_19513.TypeBFGTS
public import Papers.arxiv_2610_19513.LinearBandit

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Prod

/-!
# End-to-End Linear Contextual Bandit Regret Bounds and Sequential Non-Vacuity Witnesses

This module proves the end-to-end linear contextual bandit regret bounds (`Sections 4.2–4.3`
of `arXiv:2610.19513v1`) and constructs sequential realizations for Type-A and Type-B FGTS:

* `linear_contextual_bandit_regret_typeA`, `linear_contextual_bandit_regret_typeB`: unit-ball
  linear bandit bounds with uniform prior `p_0`.
* `exists_nondegenerate_typeA_linear_bandit`, `exists_nondegenerate_typeB_linear_bandit`:
  sequential witnesses on `(Fin T → EuclideanSpace ℝ (Fin d)) × (Fin T → Bool)` (`d, T ≥ 1`).
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_19513

attribute [local instance] ContextualBandit.hp₀_prob ContextualBandit.hℙ_prob

/-! ### End-to-end linear contextual bandit regret bounds (Sections 4.2 & 4.3) -/

section LinearBanditRegret

private lemma log_two_mul_gt_half {T : ℕ} (hT : 1 ≤ T) : (1 / 2 : ℝ) < Real.log (2 * T) :=
  half_lt_log_two.trans_le (Real.log_le_log (by norm_num)
    (by linarith [(by exact_mod_cast hT : (1 : ℝ) ≤ T)]))

private lemma linear_priorBall_specs {𝒳 𝒜 : Type*} {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} (hφ : ∀ x a, ‖φ x a‖ ≤ 1)
    {θStar : EuclideanSpace ℝ (Fin d)} (hθ : θStar ∈ unitBall d) :
    0 < (uniformBallPrior d (priorBall (linearEval φ) (unitBall d) θStar (1 / (T : ℝ)))).toReal ∧
      Real.log (1 / (uniformBallPrior d (priorBall (linearEval φ) (unitBall d) θStar
        (1 / (T : ℝ)))).toReal) ≤ (d : ℝ) * Real.log (2 * (T : ℝ)) :=
  ⟨lt_of_lt_of_le (by positivity) (uniformBallPrior_priorBall_ge hd hφ hθ (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast hT) (by positivity))),
    log_inv_uniformBallPrior_le hd hφ hθ hT⟩

/-- **High-probability regret bound for Type-A FGTS in linear contextual bandits** (Section 4.2,
"Implications for linear bandits", of `arXiv:2610.19513v1`). -/
theorem linear_contextual_bandit_regret_typeA {𝒳 𝒜 Ω : Type*} [MeasurableSpace 𝒜]
    [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    (cb : ContextualBandit 𝒳 𝒜 (EuclideanSpace ℝ (Fin d)) Ω)
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} (hℱ : cb.ℱ = unitBall d)
    (heval : cb.eval = linearEval φ) (hp₀ : cb.p₀ = uniformBallPrior d)
    (hφ : ∀ x a, ‖φ x a‖ ≤ 1) (hφ_meas : ∀ x, Measurable (φ x))
    (hsg : cb.IsCondSubgaussianNoise) (heval_ℋ : cb.EvalℋMeasurable)
    {η lam δ : ℝ} (hη : η = 0.2)
    (hlam : lam = Real.sqrt ((d : ℝ) * Real.log (2 * (cb.T : ℝ)) / (5 * (cb.T : ℝ) * (d : ℝ))))
    (hpost : cb.IsTypeAPosterior η lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ cb.ℙ.real {ω | cb.regret ω ≤
      2 * Real.sqrt 5 * (d : ℝ) * Real.sqrt ((cb.T : ℝ) * Real.log (2 * (cb.T : ℝ))) +
      4 * Real.sqrt ((cb.T : ℝ) * Real.log (2 * (cb.T : ℝ)) / 5) +
      (4 * Real.sqrt 2 + 2 / Real.sqrt 5) * Real.sqrt ((cb.T : ℝ) * Real.log (3 / δ)) +
      Real.sqrt 5 * Real.sqrt ((cb.T : ℝ) / Real.log (2 * (cb.T : ℝ))) * Real.log (3 / δ) +
      Real.sqrt (2 / 5) + 1} := by
  have ⟨hd0, hT0⟩ : (0 : ℝ) < d ∧ (0 : ℝ) < cb.T := ⟨Nat.cast_pos.mpr hd, Nat.cast_pos.mpr cb.hT⟩
  obtain ⟨hcov0, hlog_le⟩ := linear_priorBall_specs hd cb.hT hφ (hℱ ▸ cb.hfStar)
  have hlog2T := log_two_mul_gt_half cb.hT; rw [← hp₀, ← heval, ← hℱ] at hcov0 hlog_le
  have hmain := cb.regret_high_prob_typeA_of_bounds hsg heval_ℋ hd0 (by
      rw [heval, hℱ]; exact isDecouplingCoeffA_linear hφ hφ_meas Subset.rfl (hℱ ▸ cb.hfStar))
    hcov0 (mul_pos hd0 (by linarith)) hlog_le hη hlam hpost (by positivity : 0 < δ / 3)
    (by linarith)
  rw [show 1 - 3 * (δ / 3) = 1 - δ by ring] at hmain
  refine hmain.trans (measureReal_mono fun _ hω ↦ ?_); simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 : 2 * Real.sqrt (5 * (cb.T : ℝ) * d * (d * Real.log (2 * cb.T))) =
      2 * Real.sqrt 5 * d * Real.sqrt (cb.T * Real.log (2 * cb.T)) := by
    rw [show 5 * (cb.T : ℝ) * d * (d * Real.log (2 * cb.T)) = 5 * (d : ℝ) ^ 2 *
      (cb.T * Real.log (2 * cb.T)) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hd0.le]; ring
  have h2 : 4 * Real.sqrt ((cb.T : ℝ) * (d * Real.log (2 * cb.T)) / (5 * d)) = 4 * Real.sqrt
      (cb.T * Real.log (2 * cb.T) / 5) := congrArg (4 * Real.sqrt ·) (by field_simp [hd0.ne'])
  have h3 : (4 * Real.sqrt cb.T + Real.sqrt (d / (5 * (d * Real.log (2 * cb.T))))) *
      Real.sqrt (2 * Real.log (1 / (δ / 3))) ≤
      (4 * Real.sqrt 2 + 2 / Real.sqrt 5) * Real.sqrt (cb.T * Real.log (3 / δ)) := by
    rw [one_div_div, Real.sqrt_mul (by norm_num), Real.sqrt_mul hT0.le,
      ← mul_assoc (4 * Real.sqrt cb.T + _), ← mul_assoc (4 * Real.sqrt 2 + _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hsub : Real.sqrt (d / (5 * (d * Real.log (2 * cb.T)))) * Real.sqrt 2 ≤
        2 / Real.sqrt 5 := by
      rw [← Real.sqrt_mul (by positivity), div_mul_eq_mul_div, ← Real.sqrt_sq (by positivity :
        (0 : ℝ) ≤ 2 / Real.sqrt 5), div_pow, Real.sq_sqrt (by positivity)]
      exact Real.sqrt_le_sqrt <| (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 2 / Real.sqrt 5)
      (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast cb.hT : (1 : ℝ) ≤ cb.T))]
  have h4 : Real.sqrt (5 * cb.T * d / (d * Real.log (2 * cb.T))) * Real.log (1 / (δ / 3)) =
      Real.sqrt 5 * Real.sqrt (cb.T / Real.log (2 * cb.T)) * Real.log (3 / δ) := by
    rw [one_div_div, show 5 * (cb.T : ℝ) * d / (d * Real.log (2 * cb.T)) = 5 * (cb.T /
      Real.log (2 * cb.T)) by field_simp [hd0.ne', (by linarith : 0 < Real.log (2 * cb.T)).ne'],
      Real.sqrt_mul (by norm_num)]
  have h5 : Real.sqrt (d / (5 * cb.T * (d * Real.log (2 * cb.T)))) ≤ Real.sqrt (2 / 5) :=
    Real.sqrt_le_sqrt <| (div_le_iff₀ (by positivity)).mpr <| by
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast cb.hT : (1 : ℝ) ≤ cb.T)
        hlog2T.le (by norm_num) (by positivity)) hd0.le]
  linarith

/-- **High-probability regret bound for Type-B FGTS in linear contextual bandits** (Section 4.3,
"Implications for linear bandits", of `arXiv:2610.19513v1`). -/
theorem linear_contextual_bandit_regret_typeB {𝒳 𝒜 Ω : Type*} [MeasurableSpace 𝒜]
    [MeasurableSpace Ω] {d : ℕ} (hd : 1 ≤ d)
    (cb : ContextualBandit 𝒳 𝒜 (EuclideanSpace ℝ (Fin d)) Ω)
    {φ : 𝒳 → 𝒜 → EuclideanSpace ℝ (Fin d)} (hℱ : cb.ℱ = unitBall d)
    (heval : cb.eval = linearEval φ) (hp₀ : cb.p₀ = uniformBallPrior d)
    (hφ : ∀ x a, ‖φ x a‖ ≤ 1) (hsg : cb.IsCondSubgaussianNoise)
    {η lam δ : ℝ} (hη : η = 0.5)
    (hlam : lam = max (1 / 4 : ℝ) (Real.sqrt ((cb.T : ℝ) * ((d : ℝ) * Real.log (2 * (cb.T : ℝ))) /
      (64 * (d : ℝ) * Real.log (2 * (cb.T : ℝ))))))
    (hpost : cb.IsTypeBPosterior η lam) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ cb.ℙ.real {ω | cb.regret ω ≤
      24 * (d : ℝ) * Real.sqrt (cb.T : ℝ) * Real.log (2 * (cb.T : ℝ)) +
        8 * Real.sqrt (cb.T : ℝ) * Real.log ((cb.T : ℝ) / δ) + 3} := by
  have ⟨hd0, hT0⟩ : (0 : ℝ) < d ∧ (0 : ℝ) < cb.T := ⟨Nat.cast_pos.mpr hd, Nat.cast_pos.mpr cb.hT⟩
  have hlog2T := log_two_mul_gt_half cb.hT
  have hlogTδ : 0 < Real.log ((cb.T : ℝ) / δ) :=
    Real.log_pos (by rw [one_lt_div hδ0]; linarith [(by exact_mod_cast cb.hT : (1 : ℝ) ≤ cb.T)])
  let dcTBar := 64 * (d : ℝ) * Real.log (2 * cb.T); by_cases hdc_le : dcTBar ≤ 8 * (cb.T : ℝ)
  · obtain ⟨hcov0, hlog_le⟩ := linear_priorBall_specs hd cb.hT hφ (hℱ ▸ cb.hfStar)
    rw [← hp₀, ← heval, ← hℱ] at hcov0 hlog_le
    have hmain := cb.regret_high_prob_typeB_of_bounds (by dsimp only [dcTBar]; positivity) hdc_le
      (by rw [heval, hℱ]; exact isDecouplingCoeffB_linear hd hφ .rfl (hℱ ▸ cb.hfStar) cb.hT)
      hcov0 (mul_pos hd0 (by linarith)) hlog_le hη hlam hpost hsg hδ0 hδ1
    refine hmain.trans (measureReal_mono fun _ hω ↦ ?_); simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : 2 * Real.sqrt (cb.T * dcTBar * (d * Real.log (2 * cb.T))) =
        16 * d * Real.sqrt cb.T * Real.log (2 * cb.T) := by
      rw [show cb.T * dcTBar * (d * Real.log (2 * cb.T)) = cb.T * (8 * d * Real.log (2 * cb.T)) ^ 2
        by dsimp only [dcTBar]; ring, Real.sqrt_mul hT0.le, Real.sqrt_sq (by positivity)]; ring
    have h2 : Real.sqrt (cb.T * dcTBar / (d * Real.log (2 * cb.T))) * Real.log (cb.T / δ) =
        8 * Real.sqrt cb.T * Real.log (cb.T / δ) := by
      rw [show (cb.T : ℝ) * dcTBar / (d * Real.log (2 * cb.T)) = (cb.T * 8 ^ 2) *
          (d * Real.log (2 * cb.T)) / (d * Real.log (2 * cb.T)) by dsimp only [dcTBar]; ring,
        mul_div_cancel_right₀ _ (mul_pos hd0 (by linarith)).ne',
        Real.sqrt_mul hT0.le, Real.sqrt_sq (by norm_num)]; ring
    linarith [show (0 : ℝ) ≤ 8 * d * Real.sqrt cb.T * Real.log (2 * cb.T) by positivity]
  · push Not at hdc_le
    refine (show 1 - δ ≤ cb.ℙ.real Set.univ by rw [probReal_univ]; linarith).trans
      (measureReal_mono fun ω _ ↦ ?_); simp only [Set.mem_ofPred_eq]
    have hsqT : 1 ≤ Real.sqrt cb.T := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast cb.hT)
    have h2T : 2 * (cb.T : ℝ) < 16 * d * Real.sqrt cb.T * Real.log (2 * cb.T) := by
      dsimp only [dcTBar] at hdc_le; nlinarith [mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right hT0.le hsqT) zero_le_two, Real.sqrt_pos.mpr hT0]
    linarith [cb.regret_le_two_mul_T ω, show 0 ≤ 8 * (d : ℝ) * Real.sqrt cb.T * Real.log (2 * cb.T)
      by positivity, show 0 ≤ 8 * Real.sqrt cb.T * Real.log (cb.T / δ) by positivity]

end LinearBanditRegret

/-! ### Concrete sequential linear contextual bandit instantiation and joint non-vacuity -/

section SequentialWitness

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private instance (d : ℕ) : IsProbabilityMeasure (uniformBallPrior d) :=
  uniformBallPrior_isProbabilityMeasure d
private noncomputable def e0 (d : ℕ) (hd : 1 ≤ d) : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
private noncomputable def φ0 (d : ℕ) (hd : 1 ≤ d) (_ : Unit) (a : Bool) : Euc d :=
  cond a (e0 d hd) (-e0 d hd)
private noncomputable def θ0 (d : ℕ) (hd : 1 ≤ d) : Euc d := (1 / 2 : ℝ) • e0 d hd
private lemma norm_e0 (d : ℕ) (hd : 1 ≤ d) : ‖e0 d hd‖ = 1 := by simp [e0, PiLp.norm_single]
private lemma norm_φ0_le (d : ℕ) (hd : 1 ≤ d) (x : Unit) (a : Bool) : ‖φ0 d hd x a‖ ≤ 1 := by
  cases a <;> simp [φ0, norm_e0]
private lemma θ0_mem (d : ℕ) (hd : 1 ≤ d) : θ0 d hd ∈ unitBall d := by
  rw [mem_unitBall_iff, θ0, norm_smul, Real.norm_eq_abs, norm_e0]; norm_num
@[simp] private lemma eval_φ0_true (d : ℕ) (hd : 1 ≤ d) (θ : Euc d) :
    linearEval (φ0 d hd) θ () true = inner ℝ θ (e0 d hd) := rfl
@[simp] private lemma eval_φ0_false (d : ℕ) (hd : 1 ≤ d) (θ : Euc d) :
    linearEval (φ0 d hd) θ () false = -inner ℝ θ (e0 d hd) := inner_neg_right _ _
private lemma meas_inner0 (d : ℕ) (hd : 1 ≤ d) : Measurable (inner ℝ · (e0 d hd)) :=
  (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable
private lemma meas_eval {α : Type*} {m : MeasurableSpace α} {d : ℕ} (hd : 1 ≤ d) {g : α → Euc d}
    (hg : @Measurable α _ m _ g) {b : α → Bool} (hb : @Measurable α _ m _ b) :
    @Measurable α ℝ m _ fun a ↦ linearEval (φ0 d hd) (g a) () (b a) := by
  have hm := (meas_inner0 d hd).comp hg
  rw [show (fun a ↦ linearEval (φ0 d hd) (g a) () (b a)) = fun a ↦ if b a = true then
    inner ℝ (g a) (e0 d hd) else -inner ℝ (g a) (e0 d hd) from funext fun a ↦ by cases b a <;> simp]
  exact Measurable.ite ((measurableSet_singleton true).preimage hb) hm hm.neg
private noncomputable def fg0 (d : ℕ) (hd : 1 ≤ d) (f : Euc d) : ℝ :=
  |inner ℝ f (e0 d hd)| - linearEval (φ0 d hd) (θ0 d hd) () true
private lemma abs_inner0_le {d : ℕ} (hd : 1 ≤ d) {f : Euc d} (hf : f ∈ unitBall d) :
    |inner ℝ f (e0 d hd)| ≤ 1 := (abs_real_inner_le_norm f (e0 d hd)).trans (by
  simpa [norm_e0] using mul_le_mul_of_nonneg_right (mem_unitBall_iff.mp hf) (norm_nonneg (e0 d hd)))
private lemma measSet_pBall (d : ℕ) (hd : 1 ≤ d) (h : ℝ) :
    MeasurableSet (priorBall (linearEval (φ0 d hd)) (unitBall d) (θ0 d hd) h) := by
  rw [show priorBall (linearEval (φ0 d hd)) (unitBall d) (θ0 d hd) h = unitBall d ∩
      ⋂ x, ⋂ a, {θ | |linearEval (φ0 d hd) θ x a - linearEval (φ0 d hd) (θ0 d hd) x a| ≤ h} by
    ext _; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; rfl]
  exact (measurableSet_unitBall d).inter (MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun a ↦
    (continuous_abs.measurable.comp ((measurable_linearEval (φ0 d hd) x a).sub
      measurable_const)) measurableSet_Iic)
private noncomputable def projBall (d : ℕ) (θ : Euc d) : Euc d := by
  classical exact if θ ∈ unitBall d then θ else 0
private lemma projBall_mem (d : ℕ) (θ : Euc d) : projBall d θ ∈ unitBall d := by
  classical dsimp only [projBall]; split_ifs with h <;> simp [h, mem_unitBall_iff]
private lemma meas_projBall (d : ℕ) : Measurable (projBall d) := by
  classical exact Measurable.ite (measurableSet_unitBall d) measurable_id measurable_const
private noncomputable def gAct (d : ℕ) (hd : 1 ≤ d) (θ : Euc d) : Bool :=
  decide (0 ≤ inner ℝ θ (e0 d hd))
private lemma meas_gAct (d : ℕ) (hd : 1 ≤ d) : Measurable (gAct d hd) :=
  measurable_to_countable' fun b ↦ by cases b <;> simp only [gAct, Set.preimage,
    Set.mem_singleton_iff, decide_eq_false_iff_not, decide_eq_true_eq] <;> first
    | exact (measurableSet_Ici.preimage (meas_inner0 d hd)).compl
    | exact measurableSet_Ici.preimage (meas_inner0 d hd)
private lemma one_le_dcA (d : ℕ) (hd : 1 ≤ d) :
    1 ≤ decouplingCoeffA (linearEval (φ0 d hd)) (unitBall d) (θ0 d hd) := by
  refine le_csInf ⟨(d : ℝ), isDecouplingCoeffA_linear (norm_φ0_le d hd)
    (fun _ ↦ measurable_of_finite _) Set.Subset.rfl (θ0_mem d hd)⟩ fun dc hdc ↦ ?_
  have hP := Measure.dirac_prod_dirac (x := e0 d hd) (y := true)
  have hdec := hdc.2 1 zero_lt_one () ((Measure.dirac (e0 d hd)).prod (Measure.dirac true))
    inferInstance (by rw [hP, Measure.dirac_apply' _ ((measurableSet_unitBall d).prod
      MeasurableSet.univ).compl]; simp [norm_e0])
  rw [Measure.fst_prod, Measure.snd_prod, hP, integral_dirac, integral_dirac, integral_dirac]
    at hdec; simp [θ0, e0, inner_smul_left] at hdec; linarith
private lemma one_le_dcB (d T : ℕ) (hd : 1 ≤ d) (hT : 1 ≤ T) :
    1 ≤ decouplingCoeffB (linearEval (φ0 d hd)) (unitBall d) (θ0 d hd) T := by
  refine le_csInf ⟨64 * d * Real.log (2 * T), isDecouplingCoeffB_linear hd (norm_φ0_le d hd)
    Set.Subset.rfl (θ0_mem d hd) hT⟩ fun dc hdc ↦ ?_
  have hT0 : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdec := (hdc.2 (fun _ : Fin T ↦ ((), true))).2 (1 / (T : ℝ)) (one_div_pos.mpr hT0)
    (div_le_one_of_le₀ (by exact_mod_cast hT) hT0.le) (fun _ ↦ e0 d hd) (fun _ ↦ by simp [norm_e0])
  simp only [eval_φ0_true, θ0, e0, inner_smul_left, EuclideanSpace.inner_single_right, conj_trivial,
    mul_one, PiLp.single_eq_same, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hdec
  have hrhs : (1 / (T : ℝ)) * ∑ k : Fin T, ((Finset.univ.filter
      (fun s : Fin T ↦ s.1 < k.1)).card : ℝ) * (1 - 1 / 2) ^ 2 ≤ T / 4 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin T))) (by norm_num))
      (by positivity)).trans_eq (by simp; field_simp [hT0.ne']; norm_num)
  rw [show dc / (4 * (1 / (T : ℝ))) = (T : ℝ) * dc / 4 by field_simp [hT0.ne']] at hdec
  norm_num at hdec hrhs; exact le_of_mul_le_mul_left (by linarith) hT0
private lemma pBallMass_lt_one (d T : ℕ) (hd : 1 ≤ d) (hT : 1 ≤ T) : (uniformBallPrior d
    (priorBall (linearEval (φ0 d hd)) (unitBall d) (θ0 d hd) (1 / (T : ℝ)))).toReal < 1 := by
  let ball := priorBall (linearEval (φ0 d hd)) (unitBall d) (θ0 d hd) (1 / T)
  have hexcl : Metric.ball (-(3 / 4 : ℝ) • e0 d hd) (1 / 4) ⊆ unitBall d ∩ ballᶜ := by
    intro θ hθ; rw [Metric.mem_ball, dist_eq_norm] at hθ
    refine ⟨mem_unitBall_iff.mpr ?_, fun hθb ↦ ?_⟩
    · have := norm_add_le (θ - -(3 / 4 : ℝ) • e0 d hd) (-(3 / 4 : ℝ) • e0 d hd)
      rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, norm_e0] at this; linarith [hθ.le]
    · have hlip : |inner ℝ θ (e0 d hd) + 3 / 4| < 1 / 4 := by
        simpa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_e0,
          neg_smul, sub_neg_eq_add] using (abs_real_inner_le_norm
          (θ - -(3 / 4 : ℝ) • e0 d hd) (e0 d hd)).trans_lt (by simpa [norm_e0] using hθ)
      have hball := hθb.2 () true; rw [eval_φ0_true, show linearEval (φ0 d hd) (θ0 d hd) () true =
        1 / 2 by simp [θ0, e0, inner_smul_left]] at hball
      linarith [abs_lt.mp hlip, abs_le.mp hball,
        div_le_one_of_le₀ (by exact_mod_cast hT : (1 : ℝ) ≤ T) (by positivity)]
  have hcompl : 0 < (uniformBallPrior d ballᶜ).toReal := by
    change 0 < (ProbabilityTheory.cond volume (unitBall d) ballᶜ).toReal
    rw [ProbabilityTheory.cond_apply (measurableSet_unitBall d), ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    exact mul_pos (inv_pos.mpr (ENNReal.toReal_pos (volume_unitBall_pos d).ne'
      (volume_unitBall_ne_top d))) (ENNReal.toReal_pos ((Metric.isOpen_ball.measure_pos _
      ⟨_, Metric.mem_ball_self (by norm_num)⟩).trans_le (measure_mono hexcl)).ne'
      ((measure_mono Set.inter_subset_left).trans_lt measure_closedBall_lt_top).ne)
  have hu := probReal_add_probReal_compl (measSet_pBall d hd (1 / (T : ℝ)))
    (μ := uniformBallPrior d); simp only [Measure.real] at hu; linarith

private noncomputable def rad (b : Bool) : ℝ := cond b (1 / 2) (-1 / 2)
private lemma abs_rad_le (b : Bool) : |rad b| ≤ 1 / 2 := by cases b <;> simp [rad]; norm_num
private lemma abs_exp_rad_le (t : ℝ) (b : Bool) : |Real.exp (t * rad b)| ≤ Real.exp (|t| / 2) :=
  (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.mpr ((le_abs_self _).trans
    (by rw [abs_mul]; nlinarith [abs_rad_le b, abs_nonneg t])))
private noncomputable def radMeas : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
private instance : IsProbabilityMeasure radMeas := ⟨by simp [radMeas, ENNReal.inv_two_add_inv_two]⟩
private abbrev StepSp (d : ℕ) := Euc d × Bool
private abbrev Traj (d T : ℕ) := Fin T → StepSp d
private abbrev ProdT (d T : ℕ) := (Fin T → Euc d) × (Fin T → Bool)
private noncomputable def sBase (d : ℕ) : Measure (StepSp d) := (uniformBallPrior d).prod radMeas
private noncomputable def tBase (d T : ℕ) : Measure (Traj d T) := Measure.pi fun _ : Fin T ↦ sBase d
private instance (d) : IsProbabilityMeasure (sBase d) := by unfold sBase; infer_instance
private instance (d T) : IsProbabilityMeasure (tBase d T) := by unfold tBase; infer_instance
private lemma int_of_abs_le {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun x ↦ by simpa using hb x)
private lemma ae_unitBall (d : ℕ) : ∀ᵐ f ∂uniformBallPrior d, f ∈ unitBall d :=
  ae_iff.mpr (uniformBallPrior_supp d)

private def tPref {d T : ℕ} (n : ℕ) (ω : Traj d T) (s : {s : Fin T // s.1 < n}) : StepSp d := ω s.1
@[instance_reducible] private def tFil (d T n : ℕ) : MeasurableSpace (Traj d T) :=
  MeasurableSpace.comap (tPref n) inferInstance
@[instance_reducible] private def tGFil (d T : ℕ) (k : Fin T) : MeasurableSpace (Traj d T) :=
  MeasurableSpace.comap (fun ω : Traj d T ↦ (tPref k.1 ω, (ω k).1)) inferInstance
private abbrev mTraj (d T : ℕ) : MeasurableSpace (Traj d T) := inferInstance
private abbrev mProd (d T : ℕ) (k : Fin T) : MeasurableSpace (Traj d T × Euc d) :=
  @Prod.instMeasurableSpace _ _ (tFil d T k.1) _
private lemma meas_tFil_apply (d T : ℕ) {k : Fin T} {n : ℕ} (hkn : k.1 < n) :
    Measurable[tFil d T n] (fun ω : Traj d T ↦ ω k) :=
  show Measurable[tFil d T n] ((fun f : {s : Fin T // s.1 < n} → StepSp d ↦ f ⟨k, hkn⟩) ∘
    tPref n) from (measurable_pi_apply _).comp (measurable_iff_comap_le.mpr le_rfl)
private lemma tFil_mono (d T : ℕ) {i j : ℕ} (hij : i ≤ j) : tFil d T i ≤ tFil d T j := by
  rw [tFil, MeasurableSpace.pi, MeasurableSpace.comap_iSup, iSup_le_iff]; intro s
  rw [MeasurableSpace.comap_comp]
  exact (meas_tFil_apply d T (Nat.lt_of_lt_of_le s.2 hij)).comap_le
private lemma tFil_le (d T n : ℕ) : tFil d T n ≤ mTraj d T :=
  (Measurable.of_eval fun s ↦ measurable_pi_apply s.1).comap_le
private lemma tFil_le_tGFil (d T : ℕ) (k : Fin T) : tFil d T k.1 ≤ tGFil d T k :=
  (show Measurable[tGFil d T k] (tPref k.1) from
    measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl)).comap_le
private lemma tGFil_le_tFil_succ (d T : ℕ) (k : Fin T) : tGFil d T k ≤ tFil d T (k.1 + 1) := by
  let : MeasurableSpace (Traj d T) := tFil d T (k.1 + 1)
  exact ((Measurable.of_eval fun s ↦ meas_tFil_apply d T (Nat.lt_succ_of_lt s.2)).prodMk
    (measurable_fst.comp (meas_tFil_apply d T k.1.lt_succ_self))).comap_le
private lemma meas_proj_coord (d T : ℕ) (k : Fin T) :
    Measurable[tFil d T (k.1 + 1)] (fun ω : Traj d T ↦ projBall d (ω k).1) :=
  (meas_projBall d).comp (measurable_fst.comp (meas_tFil_apply d T k.1.lt_succ_self))
private lemma meas_rad_coord (d T : ℕ) (k : Fin T) :
    Measurable[tFil d T (k.1 + 1)] (fun ω : Traj d T ↦ rad (ω k).2) :=
  (measurable_of_countable rad).comp (measurable_snd.comp (meas_tFil_apply d T k.1.lt_succ_self))

private def sSplit (d T : ℕ) (k : Fin T) :
    Traj d T ≃ᵐ StepSp d × ({s : Fin T // s ≠ k} → StepSp d) :=
  let _ : Unique {s : Fin T // s = k} := ⟨⟨k, rfl⟩, fun s ↦ Subtype.ext s.2⟩
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin T ↦ StepSp d) (· = k)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.piUnique _) (MeasurableEquiv.refl _))
private lemma mp_sSplit (d T : ℕ) (k : Fin T) : MeasurePreserving (sSplit d T k) (tBase d T)
    ((sBase d).prod (Measure.pi fun _ ↦ sBase d)) :=
  let _ : Unique {s : Fin T // s = k} := ⟨⟨k, rfl⟩, fun s ↦ Subtype.ext s.2⟩
  (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin T ↦ sBase d) (· = k)).trans
    ((@measurePreserving_piUnique _ (Subtype.fintype _) _ _ _ _).prod (MeasurePreserving.id _))
private lemma sSplit_self (d T : ℕ) (k : Fin T) (x : StepSp d)
    (r : {s : Fin T // s ≠ k} → StepSp d) : ((sSplit d T k).symm (x, r)) k = x := by
  simp [sSplit]; rfl
private lemma sSplit_ne (d T : ℕ) (k : Fin T) (x : StepSp d) (r : {s : Fin T // s ≠ k} → StepSp d)
    {s : Fin T} (hs : s ≠ k) : ((sSplit d T k).symm (x, r)) s = r ⟨s, hs⟩ := by
  simp [sSplit, hs]; rfl
private lemma tPref_sSplit {d T : ℕ} (k : Fin T) (x : StepSp d)
    (r : {s : Fin T // s ≠ k} → StepSp d) : tPref k.1 ((sSplit d T k).symm (x, r)) =
    fun s ↦ r ⟨s.1, Fin.ne_of_lt s.2⟩ := funext fun s ↦ sSplit_ne d T k x r (Fin.ne_of_lt s.2)
attribute [irreducible] sSplit

private def tEquiv (d T : ℕ) : Traj d T ≃ᵐ ProdT d T :=
  MeasurableEquiv.arrowProdEquivProdArrow (Euc d) Bool (Fin T)
@[simp] private lemma tEquiv_apply (d T : ℕ) (τ : Traj d T) :
    tEquiv d T τ = (fun k ↦ (τ k).1, fun k ↦ (τ k).2) := rfl
@[simp] private lemma tEquiv_symm_apply (d T : ℕ) (ω : ProdT d T) (k : Fin T) :
    (tEquiv d T).symm ω k = (ω.1 k, ω.2 k) := rfl
attribute [irreducible] tEquiv

private lemma comap_eq_of_eq {α β : Type} [MeasurableSpace β] {proj : α → β} {g : α → ℝ}
    (hg : Measurable[MeasurableSpace.comap proj inferInstance] g) {x₁ x₂ : α}
    (h : proj x₁ = proj x₂) : g x₁ = g x₂ := by
  obtain ⟨φ, _, rfl⟩ := hg.exists_eq_measurable_comp; simp [h]
private lemma meas_map_tEquiv {γ : Type} [MeasurableSpace γ] {d T : ℕ}
    (m : MeasurableSpace (Traj d T)) (f : ProdT d T → γ) {g : Traj d T → γ}
    (heq : ∀ τ : Traj d T, f (tEquiv d T τ) = g τ) (hg : Measurable[m] g) :
    Measurable[m.map (tEquiv d T)] f := fun s hs ↦ by
  rw [MeasurableSpace.map_def, show ⇑(tEquiv d T) ⁻¹' (f ⁻¹' s) = g ⁻¹' s from
    Set.ext fun τ ↦ by change f (tEquiv d T τ) ∈ s ↔ g τ ∈ s; rw [heq τ]]; exact hg hs
private lemma ce_map_equiv {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (e : α ≃ᵐ β) (μ : Measure α) [IsProbabilityMeasure μ]
    (proj : α → γ) (hproj : Measurable proj) {g : β → ℝ} (hg : Integrable g (μ.map e)) :
    (μ.map e)[g | (MeasurableSpace.comap proj inferInstance).map e] =ᵐ[μ.map e]
      fun y ↦ μ[g ∘ e | MeasurableSpace.comap proj inferInstance] (e.symm y) := by
  have hm := hproj.comap_le; refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := μ.map e)
    (g := fun y ↦ μ[g ∘ e | MeasurableSpace.comap proj inferInstance] (e.symm y))
    (fun s hs ↦ by convert e.symm.measurable (hm _ hs); ext x; simp) hg
    (fun _ _ _ ↦ (MeasurePreserving.integrable_comp_of_integrable ⟨e.symm.measurable, by
      rw [Measure.map_map e.symm.measurable e.measurable]; simp⟩ integrable_condExp).integrableOn)
    (fun E hE _ ↦ ?_) (Measurable.aestronglyMeasurable
      (m := (MeasurableSpace.comap proj inferInstance).map e) fun s hs ↦ by
      rw [MeasurableSpace.map_def, show ⇑e ⁻¹' (_ ⁻¹' s) =
        μ[g ∘ e | MeasurableSpace.comap proj inferInstance] ⁻¹' s from by ext x; simp]
      exact stronglyMeasurable_condExp.measurable hs)).symm
  rw [e.measurableEmbedding.setIntegral_map, e.measurableEmbedding.setIntegral_map]
  simp only [Function.comp_def, e.symm_apply_apply]; exact setIntegral_condExp hm
    (MeasurePreserving.integrable_comp_of_integrable ⟨e.measurable, rfl⟩ hg) hE

private structure TrajKernel (d T : ℕ) where
  logWt : Fin T → Traj d T → Euc d → ℝ
  hstep_meas : ∀ k : Fin T, @Measurable _ _ (mProd d T k) _ (fun p ↦ logWt k p.1 p.2)
  hstep_bdd : ∀ k : Fin T, ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ∀ f ∈ unitBall d, |logWt k ω f| ≤ C

namespace TrajKernel

private lemma logWt_exp_int {d T : ℕ} (K : TrajKernel d T) (k : Fin T) (ω : Traj d T) {C : ℝ}
    (hC : ∀ ω, ∀ f ∈ unitBall d, |K.logWt k ω f| ≤ C) :
    Integrable (fun f ↦ Real.exp (K.logWt k ω f)) (uniformBallPrior d) :=
  Integrable.of_bound (((K.hstep_meas k).comp (measurable_const.prodMk
    measurable_id)).exp.aestronglyMeasurable) (Real.exp C) ((ae_unitBall d).mono fun f hf ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (abs_le.mp (hC ω f hf)).2)
private noncomputable def sNorm {d T : ℕ} (K : TrajKernel d T) (k : Fin T) (ω : Traj d T) : ℝ :=
  ∫ f, Real.exp (K.logWt k ω f) ∂(uniformBallPrior d)
private lemma sNorm_spec {d T : ℕ} (K : TrajKernel d T) (k : Fin T) : Measurable[tFil d T k.1]
    (K.sNorm k) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, Real.exp (-C) ≤ K.sNorm k ω ∧ K.sNorm k ω ≤ Real.exp C := by
  refine ⟨(@StronglyMeasurable.integral_prod_right' _ _ _ (tFil d T k.1) _ (uniformBallPrior d)
    _ _ _ _ (K.hstep_meas k).exp.stronglyMeasurable).measurable, ?_⟩
  obtain ⟨C, hC0, hC⟩ := K.hstep_bdd k; refine ⟨C, hC0, fun ω ↦ ?_⟩
  have hint := K.logWt_exp_int k ω hC
  have hc (r : ℝ) : ∫ _f, Real.exp r ∂uniformBallPrior d = Real.exp r := by simp [probReal_univ]
  exact ⟨(hc (-C)).symm.trans_le (integral_mono_ae (integrable_const _) hint ((ae_unitBall d).mono
    fun f hf ↦ Real.exp_le_exp.mpr (abs_le.mp (hC ω f hf)).1)), (integral_mono_ae hint
    (integrable_const _) ((ae_unitBall d).mono fun f hf ↦
      Real.exp_le_exp.mpr (abs_le.mp (hC ω f hf)).2)).trans_eq (hc C)⟩
private lemma tilted_prob {d T : ℕ} (K : TrajKernel d T) (k : Fin T) (ω : Traj d T) :
    IsProbabilityMeasure ((uniformBallPrior d).tilted (K.logWt k ω)) :=
  isProbabilityMeasure_tilted (K.logWt_exp_int k ω (K.hstep_bdd k).choose_spec.2)
private noncomputable def stepD {d T : ℕ} (K : TrajKernel d T) (k : Fin T) (ω : Traj d T) : ℝ := by
  classical
  exact if (ω k).1 ∈ unitBall d then Real.exp (K.logWt k ω (ω k).1) / K.sNorm k ω else 0
private lemma stepD_meas_G {d T : ℕ} (K : TrajKernel d T) (k : Fin T) :
    Measurable[tGFil d T k] (K.stepD k) := by classical
  have hωk : Measurable[tGFil d T k] (fun ω : Traj d T ↦ (ω k).1) :=
    measurable_snd.comp (measurable_iff_comap_le.mpr le_rfl)
  exact Measurable.ite ((measurableSet_unitBall d).preimage hωk) (((K.hstep_meas k).comp
    ((measurable_id.mono (tFil_le_tGFil d T k) le_rfl).prodMk hωk)).exp.div
    ((K.sNorm_spec k).1.mono (tFil_le_tGFil d T k) le_rfl)) measurable_const
private lemma stepD_spec {d T : ℕ} (K : TrajKernel d T) (k : Fin T) : Measurable[tFil d T (k.1 + 1)]
    (K.stepD k) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, 0 ≤ K.stepD k ω ∧ K.stepD k ω ≤ M := by classical
  refine ⟨(K.stepD_meas_G k).mono (tGFil_le_tFil_succ d T k) le_rfl, ?_⟩
  obtain ⟨C, _, hC⟩ := K.hstep_bdd k; obtain ⟨C', _, hC'⟩ := (K.sNorm_spec k).2
  refine ⟨Real.exp C / Real.exp (-C'), by positivity, fun ω ↦ ?_⟩
  dsimp only [stepD]; split_ifs with hmem
  · exact ⟨div_nonneg (Real.exp_pos _).le ((Real.exp_pos _).trans_le (hC' ω).1).le, div_le_div₀
      (by positivity) (Real.exp_le_exp.mpr (abs_le.mp (hC ω (ω k).1 hmem)).2)
      (Real.exp_pos _) (hC' ω).1⟩
  · exact ⟨le_rfl, by positivity⟩
private noncomputable def prefD {d T : ℕ} (K : TrajKernel d T) (n : ℕ) (ω : Traj d T) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin T ↦ k.1 < n), K.stepD k ω
private noncomputable def tailD {d T : ℕ} (K : TrajKernel d T) (n : ℕ) (ω : Traj d T) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin T ↦ n ≤ k.1), K.stepD k ω
private lemma prodD_spec {d T : ℕ} (K : TrajKernel d T) (P : Fin T → Prop) [DecidablePred P] :
    (∀ n, (∀ k, P k → k.1 < n) → Measurable[tFil d T n]
      (fun ω ↦ ∏ k ∈ Finset.univ.filter P, K.stepD k ω)) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ ω,
      0 ≤ (∏ k ∈ Finset.univ.filter P, K.stepD k ω) ∧
        (∏ k ∈ Finset.univ.filter P, K.stepD k ω) ≤ M := by
  choose hm hM using fun k : Fin T ↦ K.stepD_spec k; choose M hM0 hb using hM
  refine ⟨fun n hn ↦ Finset.measurable_prod _ fun k hk ↦ (hm k).mono (tFil_mono d T
      (hn k (Finset.mem_filter.mp hk).2)) le_rfl, ∏ k ∈ Finset.univ.filter P, M k,
    Finset.prod_nonneg fun k _ ↦ hM0 k, fun ω ↦ ⟨Finset.prod_nonneg fun k _ ↦ (hb k ω).1,
      Finset.prod_le_prod₀ (fun k _ ↦ (hb k ω).1) (fun k _ ↦ (hb k ω).2)⟩⟩
private lemma prefD_spec {d T : ℕ} (K : TrajKernel d T) (n : ℕ) : Measurable[tFil d T n] (K.prefD n)
    ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, 0 ≤ K.prefD n ω ∧ K.prefD n ω ≤ M :=
  have h := K.prodD_spec (fun k : Fin T ↦ k.1 < n); ⟨h.1 n (fun _ hk ↦ hk), h.2⟩
private lemma tailD_spec {d T : ℕ} (K : TrajKernel d T) (n : ℕ) : Measurable (K.tailD n) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω, 0 ≤ K.tailD n ω ∧ K.tailD n ω ≤ M :=
  have h := K.prodD_spec (fun k : Fin T ↦ n ≤ k.1)
  ⟨(h.1 T (fun k _ ↦ k.2)).mono (tFil_le d T T) le_rfl, h.2⟩
private lemma tailD_split {d T : ℕ} (K : TrajKernel d T) (n : ℕ) :
    K.tailD 0 = fun ω ↦ K.prefD n ω * K.tailD n ω := by
  ext ω; simpa [tailD, prefD, not_lt] using (Finset.prod_filter_mul_prod_filter_not
    Finset.univ (fun s : Fin T ↦ s.1 < n) (K.stepD · ω)).symm
private lemma prefD_succ {d T : ℕ} (K : TrajKernel d T) (k : Fin T) :
    K.prefD (k.1 + 1) = fun ω ↦ K.prefD k.1 ω * K.stepD k ω := by
  ext ω; unfold prefD; rw [show Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1 + 1) = insert k
    (Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1)) by ext s; simp [Fin.ext_iff]; omega,
    Finset.prod_insert (by simp), mul_comm]
private lemma setInt_drop {d T : ℕ} (K : TrajKernel d T) (n : ℕ)
    (ih : ∀ {E : Set (Traj d T)}, MeasurableSet[tFil d T n] E →
      ∫ ω in E, K.tailD n ω ∂(tBase d T) = (tBase d T).real E)
    {g : Traj d T → ℝ} (hg_m : Measurable[tFil d T n] g) {M : ℝ} (hg_b : ∀ ω, |g ω| ≤ M)
    {E : Set (Traj d T)} (hE : MeasurableSet[tFil d T n] E) :
    ∫ ω in E, g ω * K.tailD n ω ∂(tBase d T) = ∫ ω in E, g ω ∂(tBase d T) := by
  have hm := tFil_le d T n; obtain ⟨ht_m, _, _, ht_b⟩ := K.tailD_spec n
  have ht_int := int_of_abs_le (tBase d T) ht_m fun ω ↦ (abs_of_nonneg (ht_b ω).1).symm ▸ (ht_b ω).2
  have hgt_int : Integrable (g * K.tailD n) (tBase d T) := int_of_abs_le _ ((hg_m.mono hm
    le_rfl).mul ht_m) fun ω ↦ by
      rw [Pi.mul_apply, abs_mul, abs_of_nonneg (ht_b ω).1]
      exact mul_le_mul (hg_b ω) (ht_b ω).2 (ht_b ω).1 ((abs_nonneg _).trans (hg_b ω))
  have hce : (tBase d T)[K.tailD n | tFil d T n] =ᵐ[tBase d T] fun _ ↦ (1 : ℝ) :=
    (ae_eq_condExp_of_forall_setIntegral_eq hm ht_int
      (fun _ _ _ ↦ (integrable_const 1).integrableOn)
      (fun E' hE' _ ↦ by rw [setIntegral_const, smul_eq_mul, mul_one]; exact (ih hE').symm)
      (@stronglyMeasurable_const _ _ (tFil d T n) _ _).aestronglyMeasurable).symm
  change ∫ ω in E, (g * K.tailD n) ω ∂_ = _; rw [← setIntegral_condExp hm hgt_int hE]
  exact setIntegral_congr_ae (hm _ hE) (((condExp_mul_of_stronglyMeasurable_left
    hg_m.stronglyMeasurable hgt_int ht_int).trans (hce.mono fun ω hω ↦ by dsimp; rw [hω, mul_one])
    ).mono fun _ h _ ↦ h)
private lemma tiltedInt_spec {d T : ℕ} (K : TrajKernel d T) (k : Fin T)
    {F : Traj d T → Euc d → ℝ} (hFm : @Measurable _ _ (mProd d T k) _ (fun p ↦ F p.1 p.2))
    {CF : ℝ} (hFb : ∀ ω, ∀ f ∈ unitBall d, |F ω f| ≤ CF) :
    Measurable[tFil d T k.1] (fun ω ↦ ∫ f, F ω f ∂((uniformBallPrior d).tilted (K.logWt k ω))) ∧
      ∀ ω, |∫ f, F ω f ∂((uniformBallPrior d).tilted (K.logWt k ω))| ≤ CF := by
  refine ⟨?_, fun ω ↦ ?_⟩
  · rw [show (fun ω ↦ ∫ f, F ω f ∂((uniformBallPrior d).tilted (K.logWt k ω))) = fun ω ↦
        (∫ f, F ω f * Real.exp (K.logWt k ω f) ∂(uniformBallPrior d)) / K.sNorm k ω from
        funext fun ω ↦ by
          rw [integral_tilted, ← integral_div]; exact integral_congr_ae
            (ae_of_all _ fun _ ↦ by dsimp only [sNorm]; rw [smul_eq_mul]; ring)]
    exact (@StronglyMeasurable.integral_prod_right' _ _ _ (tFil d T k.1) _ (uniformBallPrior d)
      _ _ _ _ (hFm.mul (K.hstep_meas k).exp).stronglyMeasurable).measurable.div (K.sNorm_spec k).1
  · have _ := K.tilted_prob k ω
    have hae : ∀ᵐ f ∂((uniformBallPrior d).tilted (K.logWt k ω)), f ∈ unitBall d := ae_iff.mpr
      ((tilted_apply' _ _ (measurableSet_unitBall d).compl).trans
        (setLIntegral_measure_zero _ _ (uniformBallPrior_supp d)))
    exact (abs_integral_le_integral_abs.trans (integral_mono_ae (Integrable.of_bound ((hFm.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable) CF (hae.mono fun f hf ↦ by
        rw [Real.norm_eq_abs]; exact hFb ω f hf)).abs (integrable_const CF)
      (hae.mono (hFb ω)))).trans_eq (by simp [integral_const, probReal_univ])
private lemma int_sSplit {d T : ℕ} (k : Fin T) {f : Traj d T → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ ω, |f ω| ≤ B) : ∫ ω, f ω ∂(tBase d T) =
      ∫ r, ∫ x, f ((sSplit d T k).symm (x, r)) ∂(sBase d)
        ∂(Measure.pi fun _ : {s : Fin T // s ≠ k} ↦ sBase d) := by
  let e := sSplit d T k; conv_lhs => rw [show f = fun ω ↦ f (e.symm (e ω)) from funext fun _ ↦
    by simp, (mp_sSplit d T k).integral_comp' (g := fun z ↦ f (e.symm z))]
  exact integral_prod_symm _ (int_of_abs_le _ (hf.comp e.symm.measurable) fun z ↦ hb _)
private lemma setInt_step {d T : ℕ} (K : TrajKernel d T) (k : Fin T)
    {F : Traj d T → Euc d → ℝ} (hFm : @Measurable _ _ (mProd d T k) _ (fun p ↦ F p.1 p.2))
    {CF : ℝ} (hFb : ∀ ω, ∀ f ∈ unitBall d, |F ω f| ≤ CF)
    {E : Set (Traj d T)} (hE : MeasurableSet[tFil d T k.1] E) :
    ∫ ω in E, F ω (projBall d (ω k).1) * K.stepD k ω ∂(tBase d T) =
      ∫ ω in E, ∫ f, F ω f ∂((uniformBallPrior d).tilted (K.logWt k ω)) ∂(tBase d T) := by
  classical
  let e := sSplit d T k; let L := fun ω ↦ F ω (projBall d (ω k).1) * K.stepD k ω
  let H := fun ω ↦ ∫ f, F ω f ∂((uniformBallPrior d).tilted (K.logWt k ω))
  obtain ⟨hHm, hHb⟩ := K.tiltedInt_spec k hFm hFb; obtain ⟨hs_m, Ms, hMs0, hs_b⟩ := K.stepD_spec k
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hFb (fun _ ↦ (0, false)) 0 (by simp))
  have hm := tFil_le d T k.1; have hE_m := hm _ hE
  have hL_m : Measurable L := (hFm.comp ((measurable_id.mono hm le_rfl).prodMk ((meas_projBall
    d).comp (measurable_fst.comp (measurable_pi_apply k))))).mul (hs_m.mono (tFil_le d T _) le_rfl)
  have hInd_b {g : Traj d T → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hb : ∀ ω, |g ω| ≤ B) ω :
      |E.indicator g ω| ≤ B := by by_cases hω : ω ∈ E <;> simp [hω, hb ω, hB0]
  rw [← integral_indicator hE_m, ← integral_indicator hE_m,
    int_sSplit k (hL_m.indicator hE_m) (hInd_b (mul_nonneg hCF0 hMs0) fun ω ↦ by
      rw [abs_mul, abs_of_nonneg (hs_b _).1]
      exact mul_le_mul (hFb _ _ (projBall_mem d _)) (hs_b _).2 (hs_b _).1 hCF0),
    int_sSplit k ((hHm.mono hm le_rfl).indicator hE_m) (hInd_b hCF0 hHb)]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  change ∫ x, E.indicator L (e.symm (x, r)) ∂(sBase d) =
    ∫ x, E.indicator H (e.symm (x, r)) ∂(sBase d)
  let ω₀ := e.symm ((0, false), r)
  have hpref (x : StepSp d) : tPref k.1 (e.symm (x, r)) = tPref k.1 ω₀ :=
    (tPref_sSplit k x r).trans (tPref_sSplit k (0, false) r).symm
  have hmem_E (x : StepSp d) : e.symm (x, r) ∈ E ↔ ω₀ ∈ E := by
    obtain ⟨S, _, hES⟩ := hE; rw [← hES]; simp only [Set.mem_preimage, hpref x]
  by_cases hω₀ : ω₀ ∈ E
  · have hL_eq (x : StepSp d) : E.indicator L (e.symm (x, r)) = F ω₀ (projBall d x.1) *
        (if x.1 ∈ unitBall d then Real.exp (K.logWt k ω₀ x.1) / K.sNorm k ω₀ else 0) := by
      have hF : F (e.symm (x, r)) (projBall d x.1) = F ω₀ (projBall d x.1) := comap_eq_of_eq
        (hFm.comp (measurable_id.prodMk (measurable_const (a := projBall d x.1)))) (hpref x)
      have hW : K.logWt k (e.symm (x, r)) x.1 = K.logWt k ω₀ x.1 := comap_eq_of_eq
        ((K.hstep_meas k).comp (measurable_id.prodMk (measurable_const (a := x.1)))) (hpref x)
      rw [Set.indicator_of_mem ((hmem_E x).mpr hω₀)]; dsimp only [L, stepD]
      rw [congrArg Prod.fst (sSplit_self d T k x r), comap_eq_of_eq (K.sNorm_spec k).1 (hpref x),
        hF, hW]
    have hR_eq (x : StepSp d) : E.indicator H (e.symm (x, r)) = H ω₀ := by
      rw [Set.indicator_of_mem ((hmem_E x).mpr hω₀)]; exact comap_eq_of_eq hHm (hpref x)
    simp_rw [hL_eq, hR_eq, integral_const, probReal_univ, smul_eq_mul, one_mul, sBase]
    rw [integral_fun_fst (fun θ ↦ F ω₀ (projBall d θ) * if θ ∈ unitBall d
        then Real.exp (K.logWt k ω₀ θ) / K.sNorm k ω₀ else 0), probReal_univ, one_smul]
    simp only [H, integral_tilted]; exact integral_congr_ae ((ae_unitBall d).mono fun f hf ↦ by
      simp only [projBall, hf, ↓reduceIte, sNorm]; ring)
  · simp [Set.indicator_of_notMem, hmem_E, hω₀]
private lemma setInt_tail {d T : ℕ} (K : TrajKernel d T) (n : ℕ) (hn : n ≤ T)
    {E : Set (Traj d T)} (hE : MeasurableSet[tFil d T n] E) :
    ∫ ω in E, K.tailD n ω ∂(tBase d T) = (tBase d T).real E := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn; induction m generalizing n E with
  | zero => simp [show K.tailD n = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by
      unfold tailD
      rw [Finset.filter_false_of_mem (fun s _ ↦ by have := s.2; omega), Finset.prod_empty]]
  | succ m ih =>
    let k : Fin T := ⟨n, by omega⟩; obtain ⟨hstep_m, _, _, hstep_b⟩ := K.stepD_spec k
    have _ := K.tilted_prob k
    rw [show K.tailD n = fun ω ↦ K.stepD k ω * K.tailD (k.1 + 1) ω from funext fun _ ↦ by
        unfold tailD; rw [show Finset.univ.filter (fun s : Fin T ↦ n ≤ s.1) = insert k
          (Finset.univ.filter (fun s : Fin T ↦ k.1 + 1 ≤ s.1)) by
            ext s; simp [k, Fin.ext_iff]; omega, Finset.prod_insert (by simp)],
      K.setInt_drop (k.1 + 1) (fun hE' ↦ ih (n + 1) (by omega) hE' (by omega)) hstep_m
        (fun ω ↦ (abs_of_nonneg (hstep_b ω).1).symm ▸ (hstep_b ω).2)
        (tFil_mono d T (Nat.le_succ k.1) _ hE),
      show (fun ω ↦ K.stepD k ω) = fun ω ↦ (1 : ℝ) * K.stepD k ω by ext; simp,
      K.setInt_step k (F := fun _ _ ↦ (1 : ℝ)) measurable_const (CF := 1)
        (fun _ _ _ ↦ by norm_num) hE]; simp [Measure.real]
private noncomputable def toMeasure {d T : ℕ} (K : TrajKernel d T) : Measure (Traj d T) :=
  (tBase d T).withDensity (fun ω ↦ ENNReal.ofReal (K.tailD 0 ω))
private lemma toMeasure_prob {d T : ℕ} (K : TrajKernel d T) : IsProbabilityMeasure K.toMeasure where
  measure_univ := by
    obtain ⟨hm, _, _, hb⟩ := K.tailD_spec 0
    rw [toMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (int_of_abs_le (tBase d T) hm fun ω ↦
        (abs_of_nonneg (hb ω).1).symm ▸ (hb ω).2) (ae_of_all _ fun ω ↦ (hb ω).1),
      ← setIntegral_univ, K.setInt_tail 0 (Nat.zero_le T) MeasurableSet.univ]; simp [Measure.real]
private lemma setInt_toMeasure {d T : ℕ} (K : TrajKernel d T) {E : Set (Traj d T)}
    (hE : MeasurableSet E) (f : Traj d T → ℝ) :
    ∫ ω in E, f ω ∂K.toMeasure = ∫ ω in E, K.tailD 0 ω * f ω ∂(tBase d T) := by
  obtain ⟨ht_m, _, _, ht_b⟩ := K.tailD_spec 0
  rw [toMeasure, ← integral_indicator hE, integral_withDensity_eq_integral_toReal_smul
    ht_m.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_indicator hE]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    by_cases hω : ω ∈ E <;> simp [hω, ENNReal.toReal_ofReal (ht_b ω).1, smul_eq_mul])
private lemma setInt_pref {d T : ℕ} (K : TrajKernel d T) {n : ℕ} (hn : n ≤ T)
    {g : Traj d T → ℝ} (hg_m : Measurable[tFil d T n] g) {M : ℝ} (hg_b : ∀ ω, |g ω| ≤ M)
    {E : Set (Traj d T)} (hE : MeasurableSet[tFil d T n] E) :
    ∫ ω in E, g ω ∂K.toMeasure = ∫ ω in E, K.prefD n ω * g ω ∂(tBase d T) := by
  obtain ⟨hp_m, Mp, hMp0, hp_b⟩ := K.prefD_spec n
  rw [K.setInt_toMeasure (tFil_le d T n _ hE), show (fun ω ↦ K.tailD 0 ω * g ω) = fun ω ↦
      (K.prefD n ω * g ω) * K.tailD n ω from funext fun _ ↦ by rw [K.tailD_split n]; ring]
  exact K.setInt_drop n (fun hE' ↦ K.setInt_tail n hn hE') (hp_m.fun_mul hg_m) (M := Mp * M)
    (fun ω ↦ by rw [abs_mul, abs_of_nonneg (hp_b ω).1]
                exact mul_le_mul (hp_b ω).2 (hg_b ω) (abs_nonneg _) hMp0) hE
private lemma condExp_step {d T : ℕ} (K : TrajKernel d T) (k : Fin T)
    (G : Traj d T → Euc d → ℝ) (C : ℝ) (hGm : @Measurable _ _ (mProd d T k) _ (fun p ↦ G p.1 p.2))
    (hGb : ∀ ω, ∀ f ∈ unitBall d, |G ω f| ≤ C) :
    K.toMeasure[fun ω ↦ G ω (projBall d (ω k).1) | tFil d T k.1] =ᵐ[K.toMeasure]
      fun ω ↦ ∫ f, G ω f ∂((uniformBallPrior d).tilted (K.logWt k ω)) := by
  obtain ⟨hHm, hHb⟩ := K.tiltedInt_spec k hGm hGb; have _ := K.toMeasure_prob
  have hGm' : Measurable[tFil d T (k.1 + 1)] (fun ω ↦ G ω (projBall d (ω k).1)) := hGm.comp
    ((measurable_id.mono (tFil_mono d T (Nat.le_succ k.1)) le_rfl).prodMk (meas_proj_coord d T k))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (tFil_le d T k.1) (int_of_abs_le K.toMeasure
    (hGm'.mono (tFil_le d T _) le_rfl) fun ω ↦ hGb ω _ (projBall_mem d _)) (fun _ _ _ ↦
    (int_of_abs_le K.toMeasure (hHm.mono (tFil_le d T k.1) le_rfl) hHb).integrableOn)
    (fun E hE _ ↦ ?_) hHm.aestronglyMeasurable).symm
  obtain ⟨hp_m, Mp, hMp0, hp_b⟩ := K.prefD_spec k.1
  rw [K.setInt_pref k.2.le hHm hHb hE, K.setInt_pref k.2 hGm' (fun ω ↦ hGb ω _ (projBall_mem d _))
      (tFil_mono d T (Nat.le_succ k.1) _ hE), show (fun ω ↦ K.prefD (k.1 + 1) ω * G ω
      (projBall d (ω k).1)) = fun ω ↦ (K.prefD k.1 ω * G ω (projBall d (ω k).1)) * K.stepD k ω
      from funext fun _ ↦ by rw [K.prefD_succ k]; ring, K.setInt_step k (F := fun ω f ↦
      K.prefD k.1 ω * G ω f) ((hp_m.comp measurable_fst).fun_mul hGm) (fun ω f hf ↦ by
        rw [abs_mul, abs_of_nonneg (hp_b ω).1]
        exact mul_le_mul (hp_b ω).2 (hGb ω f hf) (abs_nonneg _) hMp0) hE]
  exact setIntegral_congr_ae (tFil_le d T k.1 _ hE)
    (ae_of_all _ fun _ _ ↦ (integral_const_mul _ _).symm)
private lemma condExp_noise {d T : ℕ} (K : TrajKernel d T) (k : Fin T) (t : ℝ) :
    K.toMeasure[fun ω ↦ Real.exp (t * rad (ω k).2) | tGFil d T k] ≤ᵐ[K.toMeasure]
      fun _ ↦ Real.exp (t ^ 2 / 8) := by
  let c_t : ℝ := (Real.exp (t / 2) + Real.exp (-t / 2)) / 2; have _ := K.toMeasure_prob
  let Δ : Traj d T → ℝ := fun ω ↦ Real.exp (t * rad (ω k).2) - c_t
  have hexp_succ : Measurable[tFil d T (k.1 + 1)] (fun ω : Traj d T ↦ Real.exp (t * rad (ω k).2)) :=
    ((meas_rad_coord d T k).const_mul t).exp
  have hΔ_succ : Measurable[tFil d T (k.1 + 1)] Δ := hexp_succ.sub measurable_const
  have hG_le : tGFil d T k ≤ mTraj d T := (tGFil_le_tFil_succ d T k).trans (tFil_le d T (k.1 + 1))
  have hexp_int : Integrable (fun ω ↦ Real.exp (t * rad (ω k).2)) K.toMeasure := int_of_abs_le
    K.toMeasure (hexp_succ.mono (tFil_le d T _) le_rfl) (fun ω ↦ abs_exp_rad_le t (ω k).2)
  have hce_eq : K.toMeasure[fun ω ↦ Real.exp (t * rad (ω k).2) | tGFil d T k]
      =ᵐ[K.toMeasure] fun _ ↦ c_t := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hG_le hexp_int
      (fun _ _ _ ↦ (integrable_const c_t).integrableOn) (fun E hE _ ↦ ?_)
      (@stronglyMeasurable_const _ _ (tGFil d T k) _ _).aestronglyMeasurable).symm
    obtain ⟨_, Mp, hMp0, hp_b⟩ := K.prefD_spec (k.1 + 1); let g_G := E.indicator (K.prefD (k.1 + 1))
    have hp_G : Measurable[tGFil d T k] (K.prefD (k.1 + 1)) := K.prefD_succ k ▸
      ((K.prefD_spec k.1).1.mono (tFil_le_tGFil d T k) le_rfl).fun_mul (K.stepD_meas_G k)
    have hg_G : Measurable[tGFil d T k] g_G := hp_G.indicator hE
    have hgb (ω) : |g_G ω| ≤ Mp := by
      by_cases hω : ω ∈ E <;> simp [g_G, hω, hMp0, abs_of_nonneg (hp_b ω).1, (hp_b ω).2]
    have hΔ_b (b : Bool) : |Real.exp (t * rad b) - c_t| ≤ Real.exp (|t| / 2) + |c_t| :=
      (abs_sub _ _).trans (add_le_add (abs_exp_rad_le t b) le_rfl)
    have hdrop : ∫ ω in E, Δ ω ∂K.toMeasure = 0 := by
      rw [K.setInt_pref k.2 hΔ_succ (fun ω ↦ hΔ_b (ω k).2) (tGFil_le_tFil_succ d T k _ hE),
        ← integral_indicator (hG_le _ hE), show E.indicator (fun ω ↦ K.prefD (k.1 + 1) ω * Δ ω) =
          fun ω ↦ g_G ω * Δ ω from funext fun ω ↦ by by_cases hω : ω ∈ E <;> simp [g_G, hω],
        int_sSplit k ((hg_G.mono hG_le le_rfl).fun_mul (hΔ_succ.mono (tFil_le d T _) le_rfl))
          (fun ω ↦ by rw [abs_mul]; exact mul_le_mul (hgb _) (hΔ_b _) (abs_nonneg _) hMp0)]
      refine integral_eq_zero_of_ae (ae_of_all _ fun r ↦ ?_); let e := sSplit d T k
      change ∫ x, g_G (e.symm (x, r)) * Δ (e.symm (x, r)) ∂(sBase d) = 0
      have hrew (x : StepSp d) : g_G (e.symm (x, r)) * Δ (e.symm (x, r)) =
          g_G (e.symm ((x.1, true), r)) * (Real.exp (t * rad x.2) - c_t) := by
        rw [comap_eq_of_eq hg_G (Prod.ext ((tPref_sSplit k x r).trans
          (tPref_sSplit k (x.1, true) r).symm) (by dsimp only [e]; rw [sSplit_self, sSplit_self]))]
        congr 1; dsimp only [Δ, e]; rw [sSplit_self]
      simp_rw [hrew]; unfold sBase; rw [integral_prod_mul (fun θ ↦ g_G (e.symm ((θ, true), r)))
          (fun b ↦ Real.exp (t * rad b) - c_t),
        show ∫ b, (Real.exp (t * rad b) - c_t) ∂radMeas = 0 by
          rw [radMeas, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
            (integrable_dirac (by simp)), integral_dirac, integral_dirac]; simp [rad, c_t]; ring_nf,
        mul_zero]
    exact (sub_eq_zero.mp ((integral_sub (hexp_int.integrableOn (s := E))
      ((integrable_const c_t).integrableOn (s := E))).symm.trans hdrop)).symm
  filter_upwards [hce_eq] with ω hω; rw [hω]
  exact ((Real.cosh_le_exp_half_sq (t / 2)).trans_eq (by congr 1; ring_nf)).trans_eq'
    (by rw [Real.cosh_eq]; dsimp only [c_t]; ring_nf)

end TrajKernel

/-! #### Concrete linear kernels and joint non-vacuity theorems -/

private noncomputable def trajRoundExp (d T : ℕ) (hd : 1 ≤ d) (η lam : ℝ) (s : Fin T)
    (ω : Traj d T) (f : Euc d) : ℝ :=
  let a := gAct d hd (projBall d (ω s).1)
  let Δ := linearEval (φ0 d hd) f () a - linearEval (φ0 d hd) (θ0 d hd) () a
  2 * η * rad (ω s).2 * Δ - η * Δ ^ 2 + lam * fg0 d hd f
private noncomputable def trajKernelLin (d T : ℕ) (hd : 1 ≤ d) (η lamH lamC : ℝ) :
    TrajKernel d T where
  logWt k ω f := (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1),
    trajRoundExp d T hd η lamH s ω f) + lamC * fg0 d hd f
  hstep_meas k := have hfg : @Measurable _ _ (mProd d T k) _ (fun p ↦ fg0 d hd p.2) :=
    ((continuous_abs.measurable.comp (meas_inner0 d hd)).sub measurable_const).comp measurable_snd
    (Finset.measurable_sum _ fun s hs ↦ by
      have hωs : @Measurable _ _ (mProd d T k) _ (fun p ↦ p.1 s) :=
        (meas_tFil_apply d T (Finset.mem_filter.mp hs).2).comp measurable_fst
      have hact := (meas_gAct d hd).comp ((meas_projBall d).comp (measurable_fst.comp hωs))
      have hdiff := (meas_eval hd measurable_snd hact).sub
        (meas_eval hd (measurable_const (a := θ0 d hd)) hact)
      exact (((((measurable_of_countable rad).comp (measurable_snd.comp hωs)).const_mul
        (2 * η)).mul hdiff).sub ((hdiff.pow_const 2).const_mul η)).add
        (hfg.const_mul lamH)).add (hfg.const_mul lamC)
  hstep_bdd k := by
    refine ⟨(Finset.univ.filter (fun s : Fin T ↦ s.1 < k.1)).card *
      (2 * |η| * (1 / 2) * 2 + |η| * 4 + |lamH| * 2) + |lamC| * 2, by positivity, fun ω f hf ↦ ?_⟩
    have hfg : |fg0 d hd f| ≤ 2 := (abs_sub _ _).trans (by
      simp [θ0, inner_smul_left, norm_e0]; linarith [abs_inner0_le hd hf])
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hfg (abs_nonneg lamC)))
    rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun s _ ↦ ?_
    dsimp only [trajRoundExp]; set a := gAct d hd (projBall d (ω s).1)
    set Δ := linearEval (φ0 d hd) f () a - linearEval (φ0 d hd) (θ0 d hd) () a
    have hdiff : |Δ| ≤ 2 := abs_linearEval_sub_le_two (norm_φ0_le d hd _ _) hf (θ0_mem d hd)
    have hsq : Δ ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg Δ]
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by
      simp only [abs_mul, abs_two, abs_of_nonneg (sq_nonneg Δ)]
      have := abs_rad_le (ω s).2; gcongr))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hfg (abs_nonneg lamH)))
private lemma meas_tGFil_proj {d T : ℕ} (k : Fin T) :
    Measurable[tGFil d T k] (fun ω : Traj d T ↦ projBall d (ω k).1) :=
  (meas_projBall d).comp (measurable_snd.comp (measurable_iff_comap_le.mpr le_rfl))
private lemma meas_tGFil_act {d T : ℕ} (hd : 1 ≤ d) (k : Fin T) :
    Measurable[tGFil d T k] (fun ω : Traj d T ↦ gAct d hd (projBall d (ω k).1)) :=
  (meas_gAct d hd).comp (meas_tGFil_proj k)
private lemma meas_eval_θ0 (d : ℕ) (hd : 1 ≤ d) :
    Measurable (fun b ↦ linearEval (φ0 d hd) (θ0 d hd) () b) := measurable_of_countable _
private noncomputable def mkTrajBandit {d T : ℕ} (K : TrajKernel d T) (hd : 1 ≤ d) (hT : 1 ≤ T) :
    ContextualBandit Unit Bool (Euc d) (ProdT d T) where
  T := T; hT := hT; ℱ := unitBall d; hℱ_meas := measurableSet_unitBall d; fStar := θ0 d hd
  hfStar := θ0_mem d hd; eval := linearEval (φ0 d hd); heval_meas := measurable_linearEval _
  hℱ_bdd f hf x a := abs_le.mp ((abs_real_inner_le_norm f (φ0 d hd x a)).trans (by
    nlinarith [mem_unitBall_iff.mp hf, norm_φ0_le d hd x a, norm_nonneg f]))
  hpriorBall_meas h _ := measSet_pBall d hd h; p₀ := uniformBallPrior d
  hp₀_prob := uniformBallPrior_isProbabilityMeasure d; hp₀_supp := uniformBallPrior_supp d
  ℙ := K.toMeasure.map (tEquiv d T); hℙ_prob := have _ := K.toMeasure_prob; inferInstance
  ℱ_fil n := (tFil d T n).map (tEquiv d T); ℋ_fil k := (tFil d T k.1).map (tEquiv d T)
  𝒢_fil k := (tGFil d T k).map (tEquiv d T); heval_fStar_aStar_meas _ := measurable_const
  hℱ_le_ℋ _ := le_rfl; hℱ_mono _ _ hij := MeasurableSpace.map_mono (tFil_mono d T hij)
  hℱ_le_mΩ n s hs := by convert (tEquiv d T).symm.measurable (tFil_le d T n _ hs); ext _; simp
  hℋ_le_𝒢 k := MeasurableSpace.map_mono (tFil_le_tGFil d T k)
  h𝒢_le_ℱ k := MeasurableSpace.map_mono (tGFil_le_tFil_succ d T k)
  x _ _ := (); actSet _ _ := Set.univ; aStar _ _ := true; haStar_mem _ _ := Set.mem_univ _
  fHat k ω := projBall d (ω.1 k); hfHat_mem k ω := projBall_mem d (ω.1 k)
  hfHat_meas k := meas_map_tEquiv _ _ (fun _ ↦ by simp) (meas_tGFil_proj k)
  a k ω := gAct d hd (projBall d (ω.1 k)); ha_mem _ _ := Set.mem_univ _
  ha_meas k := meas_map_tEquiv _ _ (fun _ ↦ by simp) (meas_tGFil_act hd k)
  r k ω := linearEval (φ0 d hd) (θ0 d hd) () (gAct d hd (projBall d (ω.1 k))) + rad (ω.2 k)
  hr_meas k := meas_map_tEquiv _ _ (fun _ ↦ by simp) ((((meas_eval_θ0 d hd).comp
    (meas_tGFil_act hd k)).mono (tGFil_le_tFil_succ d T k) le_rfl).add (meas_rad_coord d T k))
  eps k ω := rad (ω.2 k); hr_eq _ _ := rfl; maxVal _ _ f := |inner ℝ f (e0 d hd)|
  heps_meas k := meas_map_tEquiv _ _ (fun _ ↦ by simp) (meas_rad_coord d T k)
  hmaxVal_eq_a k ω := if h : 0 ≤ inner ℝ (projBall d (ω.1 k)) (e0 d hd) then
    by simp [gAct, h, abs_of_nonneg h] else by simp [gAct, h, abs_of_neg (not_le.mp h)]
  hmaxVal_eq_aStar _ _ := by simp [θ0, e0, inner_smul_left]
  hmaxVal_ge _ _ f a' _ := by cases a' <;> simp [neg_le_abs, le_abs_self]
  hmaxVal_bdd _ _ f hf := ⟨by linarith [abs_nonneg (inner ℝ f (e0 d hd))], abs_inner0_le hd hf⟩
  hmaxVal_meas _ := continuous_abs.measurable.comp ((meas_inner0 d hd).comp measurable_snd)
  heval_a_meas k := meas_eval hd measurable_snd ((meas_map_tEquiv _ (fun ω : ProdT d T ↦
    gAct d hd (projBall d (ω.1 k))) (fun _ ↦ by simp) (meas_tGFil_act hd k)).comp measurable_fst)
  heval_fStar_a_meas k := meas_map_tEquiv _ _ (fun _ ↦ by simp)
    ((meas_eval_θ0 d hd).comp (meas_tGFil_act hd k))
private lemma mkTrajBandit_subgaussian {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T) (K : TrajKernel d T) :
    (mkTrajBandit K hd hT).IsCondSubgaussianNoise := fun k ↦ by
  let e := tEquiv d T; dsimp only [mkTrajBandit] at k ⊢; have _ := K.toMeasure_prob
  have hint (t : ℝ) : Integrable (fun ω : ProdT d T ↦ Real.exp (t * rad (ω.2 k)))
      (K.toMeasure.map e) := int_of_abs_le _ ((((measurable_of_countable rad).comp
    ((measurable_pi_apply k).comp measurable_snd)).const_mul t).exp) (fun _ ↦ abs_exp_rad_le t _)
  refine ⟨hint, fun t ↦ ?_⟩
  have hce := ce_map_equiv e K.toMeasure (fun ω : Traj d T ↦ (tPref k.1 ω, (ω k).1))
    (measurable_iff_comap_le.mpr ((tGFil_le_tFil_succ d T k).trans (tFil_le d T _))) (hint t)
  rw [show (fun ω : ProdT d T ↦ Real.exp (t * rad (ω.2 k))) ∘ ⇑e =
      fun τ ↦ Real.exp (t * rad (τ k).2) from funext fun _ ↦ by simp [e]] at hce
  exact hce.trans_le ((e.quasiMeasurePreserving_symm K.toMeasure).ae (K.condExp_noise k t))
private lemma mkTrajBandit_step_ce {d T : ℕ} (K : TrajKernel d T) (k : Fin T)
    (G : ProdT d T → Euc d → ℝ) (C : ℝ) (hGm : @Measurable (ProdT d T × Euc d) ℝ
      (@Prod.instMeasurableSpace _ _ ((tFil d T k.1).map (tEquiv d T)) _) _ (fun p ↦ G p.1 p.2))
    (hGb : ∀ ω, ∀ f ∈ unitBall d, |G ω f| ≤ C) :
    (K.toMeasure.map (tEquiv d T))[fun ω ↦ G ω (projBall d (ω.1 k)) |
        (tFil d T k.1).map (tEquiv d T)] =ᵐ[K.toMeasure.map (tEquiv d T)]
      fun ω ↦ ∫ f, G ω f ∂((uniformBallPrior d).tilted (K.logWt k ((tEquiv d T).symm ω))) := by
  let e := tEquiv d T; have _ := K.toMeasure_prob
  have he_m : @Measurable _ _ (tFil d T k.1) ((tFil d T k.1).map e) e := fun _ hs ↦ hs
  have hGm_τ : @Measurable _ _ (mProd d T k) _ (fun p ↦ G (e p.1) p.2) :=
    hGm.comp ((he_m.comp measurable_fst).prodMk measurable_snd)
  have hG_m : Measurable (fun ω ↦ G ω (projBall d (ω.1 k))) := by
    rw [show (fun ω ↦ G ω (projBall d (ω.1 k))) = (fun τ ↦ G (e τ) (projBall d (τ k).1)) ∘ e.symm
      by ext; simp [e]]
    exact ((hGm_τ.comp ((measurable_id.mono (tFil_mono d T (Nat.le_succ k.1)) le_rfl).prodMk
      (meas_proj_coord d T k))).mono (tFil_le d T _) le_rfl).comp e.symm.measurable
  have hce1 := ce_map_equiv e K.toMeasure (tPref k.1) (measurable_iff_comap_le.mpr
    (tFil_le d T k.1)) (int_of_abs_le _ hG_m (fun ω ↦ hGb ω _ (projBall_mem d _)))
  have hce2 := (e.quasiMeasurePreserving_symm K.toMeasure).ae
    (K.condExp_step k (fun τ f ↦ G (e τ) f) C hGm_τ (fun τ f hf ↦ hGb (e τ) f hf))
  rw [show (fun ω ↦ G ω (projBall d (ω.1 k))) ∘ ⇑e =
      fun τ ↦ G (e τ) (projBall d (τ k).1) from funext fun _ ↦ by simp [e]] at hce1
  refine hce1.trans ?_; filter_upwards [hce2] with ω hω; simpa [e, tFil] using hω

/-- **Joint non-vacuity and concrete realization for Type-A linear FGTS**: for every `d ≥ 1`,
`T ≥ 1`, and `δ ∈ (0, 1/3)`, there exists a concrete `ContextualBandit` on the `d`-dimensional
unit ball with uniform prior `p_0`, sequential tilted posteriors, and Rademacher `±1/2` noise
satisfying every hypothesis of `ContextualBandit.regret_high_prob_typeA` and
`linear_contextual_bandit_regret_typeA`, with distinct optimal and suboptimal actions. -/
theorem exists_nondegenerate_typeA_linear_bandit {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 3) :
    ∃ (cb : ContextualBandit Unit Bool (EuclideanSpace ℝ (Fin d))
        ((Fin T → EuclideanSpace ℝ (Fin d)) × (Fin T → Bool))) (lam : ℝ),
      cb.T = T ∧ cb.ℱ = unitBall d ∧
      cb.eval = linearEval (fun (_ : Unit) (a : Bool) ↦
        cond a (EuclideanSpace.single ⟨0, hd⟩ 1) (-EuclideanSpace.single ⟨0, hd⟩ 1)) ∧
      cb.p₀ = uniformBallPrior d ∧ cb.IsCondSubgaussianNoise ∧ cb.EvalℋMeasurable ∧
      cb.IsTypeAPosterior 0.2 lam ∧
      lam = Real.sqrt ((d : ℝ) * Real.log (2 * (cb.T : ℝ)) / (5 * (cb.T : ℝ) * (d : ℝ))) ∧
      {dc : ℝ | IsDecouplingCoeffA cb.eval cb.ℱ cb.fStar dc}.Nonempty ∧
      0 < decouplingCoeffA cb.eval cb.ℱ cb.fStar ∧
      0 < cb.priorBallMass (1 / (cb.T : ℝ)) ∧ cb.priorBallMass (1 / (cb.T : ℝ)) < 1 ∧
      cb.eval cb.fStar () true = 1 / 2 ∧ cb.eval cb.fStar () false = -1 / 2 ∧
      1 - 3 * δ ≤ cb.ℙ.real {ω | cb.regret ω ≤
        2 * Real.sqrt (5 * (cb.T : ℝ) * (d : ℝ) * ((d : ℝ) * Real.log (2 * (cb.T : ℝ)))) +
        4 * Real.sqrt ((cb.T : ℝ) * ((d : ℝ) * Real.log (2 * (cb.T : ℝ))) / (5 * (d : ℝ))) +
        (4 * Real.sqrt (cb.T : ℝ) +
          Real.sqrt ((d : ℝ) / (5 * ((d : ℝ) * Real.log (2 * (cb.T : ℝ)))))) *
          Real.sqrt (2 * Real.log (1 / δ)) +
        Real.sqrt (5 * (cb.T : ℝ) * (d : ℝ) / ((d : ℝ) * Real.log (2 * (cb.T : ℝ)))) *
          Real.log (1 / δ) +
        Real.sqrt ((d : ℝ) / (5 * (cb.T : ℝ) * ((d : ℝ) * Real.log (2 * (cb.T : ℝ))))) + 1} ∧
      1 - δ ≤ cb.ℙ.real {ω | cb.regret ω ≤
        2 * Real.sqrt 5 * (d : ℝ) * Real.sqrt ((cb.T : ℝ) * Real.log (2 * (cb.T : ℝ))) +
        4 * Real.sqrt ((cb.T : ℝ) * Real.log (2 * (cb.T : ℝ)) / 5) +
        (4 * Real.sqrt 2 + 2 / Real.sqrt 5) * Real.sqrt ((cb.T : ℝ) * Real.log (3 / δ)) +
        Real.sqrt 5 * Real.sqrt ((cb.T : ℝ) / Real.log (2 * (cb.T : ℝ))) * Real.log (3 / δ) +
        Real.sqrt (2 / 5) + 1} := by
  let lam := Real.sqrt ((d : ℝ) * Real.log (2 * (T : ℝ)) / (5 * (T : ℝ) * (d : ℝ)))
  let K := trajKernelLin d T hd 0.2 lam 0; let cb := mkTrajBandit K hd hT
  have hsg := mkTrajBandit_subgaussian hd hT K; have hev : cb.EvalℋMeasurable := fun k ↦
    meas_eval hd (measurable_snd.comp measurable_fst) measurable_snd
  have hpost : cb.IsTypeAPosterior 0.2 lam := fun k ↦ by
    let f_act := fun f : Euc d ↦ (f, gAct d hd f)
    have hf_act : Measurable f_act := measurable_id.prodMk (meas_gAct d hd)
    refine ⟨fun ω ↦ (cb.posteriorA 0.2 lam k ω).map f_act,
      fun ω ↦ have _ := cb.posteriorA_isProbabilityMeasure 0.2 lam k ω; inferInstance,
      fun ω ↦ by rw [Measure.fst, Measure.map_map measurable_fst hf_act]; exact Measure.map_id,
      fun ω ↦ ?_, fun G C hGm hGb ↦ ?_⟩
    · rw [show (cb.ℱ ×ˢ cb.actSet k ω)ᶜ = (unitBall d ×ˢ Set.univ)ᶜ from rfl, Measure.map_apply
        hf_act ((measurableSet_unitBall d).prod MeasurableSet.univ).compl, show f_act ⁻¹'
        (unitBall d ×ˢ Set.univ)ᶜ = (unitBall d)ᶜ by ext f; simp [f_act]]
      exact cb.posteriorA_supp 0.2 lam k ω
    · dsimp only [cb, mkTrajBandit] at k G hGm hGb ⊢
      have hG'm : @Measurable (ProdT d T × Euc d) ℝ
          (@Prod.instMeasurableSpace _ _ ((tFil d T k.1).map (tEquiv d T)) _) _
          (fun p ↦ G p.1 p.2 (gAct d hd p.2)) :=
        hGm.comp (measurable_id.prodMk ((meas_gAct d hd).comp measurable_snd))
      filter_upwards [mkTrajBandit_step_ce K k (fun ω f ↦ G ω f (gAct d hd f)) C hG'm
        (fun ω f hf ↦ hGb ω f hf _ (Set.mem_univ _))] with ω hω
      have hGm_f : Measurable (fun z : Euc d × Bool ↦ G ω z.1 z.2) :=
        hGm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      change (Measure.map (tEquiv d T) K.toMeasure)[fun ω ↦ G ω (projBall d (ω.1 k))
          (gAct d hd (projBall d (ω.1 k))) | MeasurableSpace.map (tEquiv d T) (tFil d T ↑k)] ω =
        ∫ p, G ω p.1 p.2 ∂Measure.map f_act ((uniformBallPrior d).tilted _)
      rw [hω, integral_map hf_act.aemeasurable hGm_f.aestronglyMeasurable]; congr 1; congr 1; ext f
      simp only [K, trajKernelLin, trajRoundExp, fg0, tEquiv_symm_apply, zero_mul, add_zero]; rfl
  obtain ⟨hmass0, hlog_le⟩ := linear_priorBall_specs hd hT (norm_φ0_le d hd) (θ0_mem d hd)
  have hdc := isDecouplingCoeffA_linear (norm_φ0_le d hd)
    (fun _ ↦ measurable_of_finite _) Set.Subset.rfl (θ0_mem d hd)
  refine ⟨cb, lam, rfl, rfl, rfl, rfl, hsg, hev, hpost, rfl, ⟨(d : ℝ), hdc⟩,
    lt_of_lt_of_le zero_lt_one (one_le_dcA d hd), hmass0, pBallMass_lt_one d T hd hT,
    by simp [cb, mkTrajBandit, θ0, e0, inner_smul_left],
    by simp [cb, mkTrajBandit, θ0, e0, inner_smul_left]; ring,
    cb.regret_high_prob_typeA_of_bounds hsg hev (Nat.cast_pos.mpr hd) hdc hmass0
      (mul_pos (Nat.cast_pos.mpr hd) (by linarith [log_two_mul_gt_half cb.hT])) hlog_le rfl rfl
      hpost hδ0 hδ1, linear_contextual_bandit_regret_typeA hd cb rfl rfl rfl (norm_φ0_le d hd)
      (fun _ ↦ measurable_of_finite _) hsg hev rfl rfl hpost hδ0 (by linarith)⟩

/-- **Joint non-vacuity and concrete realization for Type-B linear FGTS**: for every `d ≥ 1`,
`T ≥ 1`, and `δ ∈ (0, 1)`, there exists a concrete `ContextualBandit` on the `d`-dimensional
unit ball with uniform prior `p_0`, sequential tilted posteriors, and Rademacher `±1/2` noise
satisfying every hypothesis of `ContextualBandit.regret_high_prob_typeB` and
`linear_contextual_bandit_regret_typeB`, with distinct optimal and suboptimal actions. -/
theorem exists_nondegenerate_typeB_linear_bandit {d T : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (cb : ContextualBandit Unit Bool (EuclideanSpace ℝ (Fin d))
        ((Fin T → EuclideanSpace ℝ (Fin d)) × (Fin T → Bool))) (lam : ℝ),
      cb.T = T ∧ cb.ℱ = unitBall d ∧
      cb.eval = linearEval (fun (_ : Unit) (a : Bool) ↦
        cond a (EuclideanSpace.single ⟨0, hd⟩ 1) (-EuclideanSpace.single ⟨0, hd⟩ 1)) ∧
      cb.p₀ = uniformBallPrior d ∧ cb.IsCondSubgaussianNoise ∧
      cb.IsTypeBPosterior 0.5 lam ∧
      lam = max (1 / 4 : ℝ)
        (Real.sqrt ((cb.T : ℝ) * ((d : ℝ) * Real.log (2 * (cb.T : ℝ))) /
          (64 * (d : ℝ) * Real.log (2 * (cb.T : ℝ))))) ∧
      0 < decouplingCoeffB cb.eval cb.ℱ cb.fStar cb.T ∧
      0 < cb.priorBallMass (1 / (cb.T : ℝ)) ∧ cb.priorBallMass (1 / (cb.T : ℝ)) < 1 ∧
      cb.eval cb.fStar () true = 1 / 2 ∧ cb.eval cb.fStar () false = -1 / 2 ∧
      1 - δ ≤ cb.ℙ.real {ω | cb.regret ω ≤
        24 * (d : ℝ) * Real.sqrt (cb.T : ℝ) * Real.log (2 * (cb.T : ℝ)) +
          8 * Real.sqrt (cb.T : ℝ) * Real.log ((cb.T : ℝ) / δ) + 3} := by
  let lam := max (1 / 4 : ℝ) (Real.sqrt ((T : ℝ) * ((d : ℝ) * Real.log (2 * (T : ℝ))) /
    (64 * (d : ℝ) * Real.log (2 * (T : ℝ)))))
  let K := trajKernelLin d T hd 0.5 0 lam; let cb := mkTrajBandit K hd hT
  have hsg := mkTrajBandit_subgaussian hd hT K
  have hpost : cb.IsTypeBPosterior 0.5 lam := fun k G C hGm hGb ↦ by
    dsimp only [cb, mkTrajBandit] at k G hGm hGb ⊢
    filter_upwards [mkTrajBandit_step_ce K k G C hGm hGb] with ω hω
    change (Measure.map (tEquiv d T) K.toMeasure)[fun ω ↦ G ω (projBall d (ω.1 k)) |
        MeasurableSpace.map (tEquiv d T) (tFil d T ↑k)] ω =
      ∫ f, G ω f ∂((uniformBallPrior d).tilted _)
    rw [hω]; congr 1; congr 1; ext f
    simp only [K, trajKernelLin, trajRoundExp, fg0, tEquiv_symm_apply, zero_mul, add_zero]; rfl
  refine ⟨cb, lam, rfl, rfl, rfl, rfl, hsg, hpost, rfl, lt_of_lt_of_le zero_lt_one
    (one_le_dcB d T hd hT), (linear_priorBall_specs hd hT (norm_φ0_le d hd) (θ0_mem d hd)).1,
    pBallMass_lt_one d T hd hT, by simp [cb, mkTrajBandit, θ0, e0, inner_smul_left],
    by simp [cb, mkTrajBandit, θ0, e0, inner_smul_left]; ring,
    linear_contextual_bandit_regret_typeB hd cb rfl rfl rfl (norm_φ0_le d hd) hsg rfl rfl hpost
      hδ0 hδ1⟩

end SequentialWitness

end Papers.arxiv_2610_19513
