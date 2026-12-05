module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.LocalStochasticRate
public import Papers.arxiv_2610_36097.SharpCoefficients
public import Papers.arxiv_2610_36097.StochasticPopulation
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Main Theorems (`thm:universal-lower`, `thm:main`)

Bundled main theorems `thm:universal-lower` (`thm_universal_lower`) and `thm:main` (`thm_main`)
for Jack J. Mayo, *Minimax-Optimal Small-Loss Bounds for Online Linear Optimisation on $\ell_p$
Balls* (`arXiv:2610.36097v1`, `olo_paper_protocol.tex:95-111`, `olo_paper_p_core.tex:22-55`,
`olo_paper_p_dependence.tex:525-711`), under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

private lemma tendsto_sub_const_div_log' (a b : ℝ) :
    Tendsto (fun p : ℝ ↦ a - b / Real.log p) atTop (𝓝 a) := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := a)).sub
    ((tendsto_const_nhds (x := b)).mul hlog.inv_tendsto_atTop)

private lemma integral_regret_eq_of_eval' {d : ℕ} {p : ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (a θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (heval : ∀ ω t, L.eval ω t θ = a t) :
    ∫ ω, regret p (fun t ↦ L.eval ω t θ) θ T ∂L.prob = regret p a θ T := by
  have heq : (fun ω ↦ regret p (fun t ↦ L.eval ω t θ) θ T) = fun _ ↦ regret p a θ T := by
    ext ω; rw [regret_apply, regret_apply]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [heval ω t]
  rw [heq, MeasureTheory.integral_const, probReal_univ, one_smul]

/-- Theorem `thm:universal-lower` (universal lower bound and exact leading constant `2`):
for every `4096 ≤ p`, `(2 - 40 / Real.log p) * (p / Real.log p) ≤ infSmallLossCoeff p` (and
likewise for any causal learner family `L` with `HasSmallLossCoeffFor p C L`), and matching
the upper bound of `thm:main`, `(Real.log p / p) * infSmallLossCoeff p → 2` as `p → ∞`. -/
theorem thm_universal_lower :
    (∀ p : ℝ, 4096 ≤ p → (2 - 40 / Real.log p) * (p / Real.log p) ≤ infSmallLossCoeff p) ∧
    (∀ p C : ℝ, 4096 ≤ p →
      ∀ L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p),
      HasSmallLossCoeffFor p C L → (2 - 40 / Real.log p) * (p / Real.log p) ≤ C) ∧
    Tendsto (fun p : ℝ ↦ (Real.log p / p) * infSmallLossCoeff p) atTop (𝓝 2) := by
  refine ⟨fun _ hp ↦ universal_lower_coeff_bound hp,
    fun _ _ hp _ hC ↦ hasSmallLossCoeffFor_lower_bound hp hC, ?_⟩
  have hupp_lim : Tendsto (fun p : ℝ ↦ 2 * (oneClockSharpCoeff p * Real.log p / (2 * p)))
      atTop (𝓝 2) := by simpa only [mul_one] using oneClockCoeffAsymp.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_sub_const_div_log' 2 40) hupp_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (4096 : ℝ)] with p hp4096
    have hp_pos : 0 < p := by linarith
    have hlp_pos := Real.log_pos (by linarith : 1 < p)
    have hmul := mul_le_mul_of_nonneg_left (universal_lower_coeff_bound hp4096)
      (div_nonneg hlp_pos.le hp_pos.le)
    linarith [show (Real.log p / p) * ((2 - 40 / Real.log p) * (p / Real.log p)) =
      2 - 40 / Real.log p by field_simp [hlp_pos.ne', hp_pos.ne']]
  · filter_upwards [eventually_ge_atTop (4096 : ℝ)] with p hp4096
    have hp2 : 2 ≤ p := by linarith
    have hp_pos := zero_lt_two.trans_le hp2; have hlp_pos := Real.log_pos (by linarith : 1 < p)
    have hinf_le : infSmallLossCoeff p ≤ oneClockSharpCoeff p := (infSmallLossCoeff_apply p).symm ▸
      csInf_le (bddBelow_hasSmallLossCoeff (by linarith)) ⟨algOneClockFamily p hp2,
        hasSmallLossCoeffFor_algOneClockFamily hp2 fun _ _ hd θ hθ ↦
          algOneClock_sharp_regret hd hp2 θ _ hθ⟩
    have hmul := mul_le_mul_of_nonneg_left hinf_le (div_nonneg hlp_pos.le hp_pos.le)
    linarith [show (Real.log p / p) * oneClockSharpCoeff p =
      2 * (oneClockSharpCoeff p * Real.log p / (2 * p)) by field_simp [hp_pos.ne']]

private lemma leastCoeff_asymp_of_bounds
    (L : ∀ (p : ℝ), 2 ≤ p → ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p)) (sharp : ℝ → ℝ)
    (hsharp_asymp : Tendsto (fun p : ℝ ↦ sharp p * Real.log p / (2 * p)) atTop (𝓝 1))
    (hhas : ∀ (p : ℝ) (hp : 2 ≤ p), HasSmallLossCoeffFor p (sharp p) (L p hp)) :
    Tendsto (fun p : ℝ ↦ if hp : 2 ≤ p then
      leastCoeff p (L p hp) * Real.log p / (2 * p) else 0) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_sub_const_div_log' 1 20)
    hsharp_asymp ?_ ?_
  · filter_upwards [eventually_ge_atTop (4096 : ℝ)] with p hp4096
    have hp2 : 2 ≤ p := by linarith
    have hp_pos := zero_lt_two.trans_le hp2; have hlp_pos := Real.log_pos (by linarith : 1 < p)
    rw [dite_eq_left hp2]
    have hlb := hasSmallLossCoeffFor_lower_bound hp4096
      (hasSmallLossCoeffFor_leastCoeff (by linarith) ⟨sharp p, hhas p hp2⟩)
    have hmul := mul_le_mul_of_nonneg_right hlb (div_nonneg hlp_pos.le (by linarith : 0 ≤ 2 * p))
    have heq : (2 - 40 / Real.log p) * (p / Real.log p) * (Real.log p / (2 * p)) =
        1 - 20 / Real.log p := by field_simp [hlp_pos.ne', hp_pos.ne']; ring
    linarith [show leastCoeff p (L p hp2) * (Real.log p / (2 * p)) =
      leastCoeff p (L p hp2) * Real.log p / (2 * p) by ring]
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp2; rw [dite_eq_left hp2]
    have hm := mul_le_mul_of_nonneg_right
      (leastCoeff_le_of_hasSmallLossCoeffFor (by linarith) (hhas p hp2))
      (div_nonneg (Real.log_pos (by linarith)).le (by linarith : 0 ≤ 2 * p))
    rw [← mul_div_assoc, ← mul_div_assoc] at hm; exact hm

/-- Theorem `thm:main` (unified small-loss regret, finite `[2, P]` coefficients, `p = 2` constants
`71` and `159`, `(2 + o(1)) p / log p` asymptotics, FTL safety, and zero-slack exactness for
Algorithms 1 and 2). -/
theorem thm_main :
    (∀ (p : ℝ) (hp : 2 ≤ p) {d T : ℕ}, 1 ≤ d → ∀ θ : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ t < T, supportFun p (θ t) ≤ 1) →
      regret p (algOneClockAction p θ) θ T ≤
        leastCoeff p (algOneClockFamily p hp) * (1 + widthProfile p (slack p θ T) d) ∧
      regret p (algOneClockAction p θ) θ T ≤
        oneClockSharpCoeff p * (1 + widthProfile p (slack p θ T) d) ∧
      regret p (algLpHybridAction p θ) θ T ≤
        leastCoeff p (algLpHybridFamily p hp) * (1 + widthProfile p (slack p θ T) d) ∧
      regret p (algLpHybridAction p θ) θ T ≤
        hybridSharpCoeff p * (1 + widthProfile p (slack p θ T) d)) ∧
    (∀ P : ℝ, 2 ≤ P →
      (∃ M1 : ℝ, ∀ (p : ℝ) (hp : 2 ≤ p), p ≤ P →
        leastCoeff p (algOneClockFamily p hp) ≤ M1 ∧ oneClockSharpCoeff p ≤ M1) ∧
      (∃ M2 : ℝ, ∀ (p : ℝ) (hp : 2 ≤ p), p ≤ P →
        leastCoeff p (algLpHybridFamily p hp) ≤ M2 ∧ hybridSharpCoeff p ≤ M2)) ∧
    (∀ {d : ℕ}, 1 ≤ d → ∀ (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ),
      (∀ t < T, supportFun 2 (θ t) ≤ 1) →
      regret 2 (algOneClockAction 2 θ) θ T ≤ 71 * (1 + widthProfile 2 (slack 2 θ T) d) ∧
      regret 2 (algLpHybridAction 2 θ) θ T ≤ 159 * (1 + widthProfile 2 (slack 2 θ T) d)) ∧
    (Tendsto (fun p : ℝ ↦ if hp : 2 ≤ p then
        leastCoeff p (algOneClockFamily p hp) * Real.log p / (2 * p) else 0) atTop (𝓝 1) ∧
     Tendsto (fun p : ℝ ↦ if hp : 2 ≤ p then
        leastCoeff p (algLpHybridFamily p hp) * Real.log p / (2 * p) else 0) atTop (𝓝 1)) ∧
    (∀ {d : ℕ} {p : ℝ}, 1 ≤ d → 2 ≤ p → ∀ (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ),
      (∀ t < T, supportFun p (θ t) ≤ 1) →
      regret p (algLpHybridAction p θ) θ T ≤ 2 * ftlRegret p θ T) ∧
    (∀ {d : ℕ} {p : ℝ}, 1 ≤ d → 2 ≤ p → ∀ (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ),
      (∀ t < T, supportFun p (θ t) ≤ 1) → slack p θ T = 0 →
      (∀ t ≤ T, (algLpHybridState p θ t).mode = .ftl ∧
        algLpHybridAction p θ t = ftlSeq p θ t) ∧
      regret p (algLpHybridAction p θ) θ T = ftlRegret p θ T ∧
      regret p (algLpHybridAction p θ) θ T ≤ 1) := by
  have hhas1 : ∀ (p : ℝ) (hp : 2 ≤ p),
      HasSmallLossCoeffFor p (oneClockSharpCoeff p) (algOneClockFamily p hp) := fun p hp ↦
    hasSmallLossCoeffFor_algOneClockFamily hp
      fun _ _ hd θ hθ ↦ algOneClock_sharp_regret hd hp θ _ hθ
  have hhas2 : ∀ (p : ℝ) (hp : 2 ≤ p),
      HasSmallLossCoeffFor p (hybridSharpCoeff p) (algLpHybridFamily p hp) := fun p hp ↦
    hasSmallLossCoeffFor_algLpHybridFamily hp
      fun _ _ hd θ hθ ↦ algLpHybrid_sharp_regret hd hp θ _ hθ
  refine ⟨fun p hp d T hd θ hθ ↦ ?_, fun P hP ↦ ?_,
    fun hd θ T hθ ↦ ⟨algOneClock_regret_two hd θ T hθ, algLpHybrid_regret_two hd θ T hθ⟩,
    ⟨leastCoeff_asymp_of_bounds algOneClockFamily oneClockSharpCoeff oneClockCoeffAsymp hhas1,
     leastCoeff_asymp_of_bounds algLpHybridFamily hybridSharpCoeff hybridCoeffAsymp hhas2⟩,
    fun hd hp θ T hθ ↦ algLpHybrid_regret_le_two_ftlRegret hd hp θ T hθ,
    fun hd hp θ T hθ hΔ ↦ algLpHybrid_of_slack_zero hd hp θ T hθ hΔ⟩
  · have h1 := ((HasSmallLossCoeffFor_iff _ _ _).1 (hasSmallLossCoeffFor_leastCoeff (by linarith)
      ⟨oneClockSharpCoeff p, hhas1 p hp⟩)) d T hd θ hθ
    rw [show algOneClockFamily p hp d T = algOneClockLearner d hd p hp from
      by rw [algOneClockFamily_apply, dite_eq_left hd],
      integral_regret_eq_of_eval' _ (algOneClockAction p θ) θ T
        fun ω t ↦ algOneClockLearner_eval hd hp ω t θ] at h1
    have h2 := ((HasSmallLossCoeffFor_iff _ _ _).1 (hasSmallLossCoeffFor_leastCoeff (by linarith)
      ⟨hybridSharpCoeff p, hhas2 p hp⟩)) d T hd θ hθ
    rw [show algLpHybridFamily p hp d T = algLpHybridLearner d hd p hp from
      by rw [algLpHybridFamily_apply, dite_eq_left hd],
      integral_regret_eq_of_eval' _ (algLpHybridAction p θ) θ T
        fun ω t ↦ algLpHybridLearner_eval hd hp ω t θ] at h2
    exact ⟨h1, algOneClock_sharp_regret hd hp θ T hθ, h2, algLpHybrid_sharp_regret hd hp θ T hθ⟩
  · obtain ⟨M1, hM1⟩ := oneClockSharpCoeff_bdd_on_Icc hP
    obtain ⟨M2, hM2⟩ := hybridSharpCoeff_bdd_on_Icc hP
    exact ⟨⟨M1, fun p hp hpP ↦ ⟨(leastCoeff_le_of_hasSmallLossCoeffFor (by linarith)
        (hhas1 p hp)).trans (hM1 p ⟨hp, hpP⟩), hM1 p ⟨hp, hpP⟩⟩⟩,
      ⟨M2, fun p hp hpP ↦ ⟨(leastCoeff_le_of_hasSmallLossCoeffFor (by linarith)
        (hhas2 p hp)).trans (hM2 p ⟨hp, hpP⟩), hM2 p ⟨hp, hpP⟩⟩⟩⟩

/-- Joint non-vacuity and non-degeneracy witness for the stochastic and minimax hypotheses
(`thm_stochastic_signal`, `prop_local_stochastic`, and `prop:minimax`): on the product measure
over `ℕ → Bool` with biased coins `P(true) = 3/4`, `P(false) = 1/4`, `d = 2`, `p = 3`, and tilted
loss vectors `(1/4, 1/16)` vs `(-1/4, 1/16)`, the mean `μ = (1/8, 1/16)` has nonzero unequal
coordinates, `γ > 0`, and `bias > 0`, jointly satisfying and firing the theorems cleanly. -/
theorem stochastic_hypotheses_nonvacuous_witness :
    let m0 : MeasureTheory.Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨3 / 4, by norm_num⟩
    let P : MeasureTheory.Measure (ℕ → Bool) :=
      MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ m0)
    let vTrue : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 4 : ℝ) else 1 / 16)
    let vFalse : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (-1 / 4 : ℝ) else 1 / 16)
    let θ : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ if ω t then vTrue else vFalse
    IsProbabilityMeasure P ∧ (∀ t, Measurable (θ t)) ∧ ProbabilityTheory.iIndepFun θ P ∧
      (∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P) ∧
      (∀ t, ∀ᵐ ω ∂P, supportFun 3 (θ t ω) ≤ 1) ∧ (∫ ω, θ 0 ω ∂P) ≠ 0 ∧
      (∀ i : Fin 2, (∫ ω, θ 0 ω ∂P).ofLp i ≠ 0) ∧
      0 < (∫ ω, supportFun 3 (θ 0 ω) ∂P) - supportFun 3 (∫ ω, θ 0 ω ∂P) ∧
      (0 : ℝ) < (mp 3 * ((∫ ω, supportFun 3 (θ 0 ω) ∂P) - supportFun 3 (∫ ω, θ 0 ω ∂P)) /
        (2 * capF2 2 3)) * ((ftlSelect 3 (∫ ω, θ 0 ω ∂P)).ofLp ⬝ᵥ
          ((supportHessian 3 (∫ ω, θ 0 ω ∂P)) *ᵥ (ftlSelect 3 (∫ ω, θ 0 ω ∂P)).ofLp)) ∧
      (∀ T : ℕ, ∫ ω, regret 3 (fun t ↦ algOneClockAction 3 (fun s ↦ θ s ω) t)
        (fun s ↦ θ s ω) T ∂P ≤ stochasticSignalCoeff 3 * (1 + widthProfile 3
          (((∫ ω, supportFun 3 (θ 0 ω) ∂P) - supportFun 3 (∫ ω, θ 0 ω ∂P)) * (T : ℝ)) 2)) ∧
      ((1 + widthProfile 3 1 2) / (4 * Real.sqrt 6) ≤ minimaxRegret 2 3 2 2 1) := by
  let q : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num⟩
  let m0 : Measure Bool := ProbabilityTheory.bernoulliMeasure true false q
  have hm0_prob : IsProbabilityMeasure m0 := inferInstance
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ m0)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let vTrue : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 4 : ℝ) else 1 / 16)
  let vFalse : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (-1 / 4 : ℝ) else 1 / 16)
  let dec : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then vTrue else vFalse
  let θ : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ dec (ω t)
  have hm0_true : m0.real {true} = (3 / 4 : ℝ) := by
    rw [measureReal_def, show m0 {true} = ((unitInterval.toNNReal q : ℝ≥0) : ℝ≥0∞) by
      simp [m0, ProbabilityTheory.bernoulliMeasure_apply q (MeasurableSet.singleton true)]]
    norm_num [q]
  have hm0_false : m0.real {false} = (1 / 4 : ℝ) := by
    rw [measureReal_def,
      show m0 {false} = ((unitInterval.toNNReal (unitInterval.symm q) : ℝ≥0) : ℝ≥0∞) by
        simp [m0, ProbabilityTheory.bernoulliMeasure_apply q (MeasurableSet.singleton false)]]
    norm_num [q]
  have hdec_meas : Measurable dec := measurable_of_finite dec
  have hθm : ∀ t, Measurable (θ t) := fun t ↦ hdec_meas.comp (measurable_pi_apply t)
  have hθind : ProbabilityTheory.iIndepFun θ P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ m0) (X := fun _ b ↦ dec b)
      fun _ ↦ hdec_meas
  have hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P := fun t ↦
    { aemeasurable_fst := (hθm t).aemeasurable
      aemeasurable_snd := (hθm 0).aemeasurable
      map_eq := by
        have hmap : ∀ n : ℕ, P.map (θ n) = m0.map dec := fun n ↦ by
          change Measure.map (dec ∘ (fun ω : ℕ → Bool ↦ ω n)) P = m0.map dec
          rw [← Measure.map_map hdec_meas (measurable_pi_apply n),
            Measure.infinitePi_map_eval (fun _ : ℕ ↦ m0) n]
        rw [hmap t, hmap 0] }
  have hsup_bd : ∀ b : Bool, supportFun 3 (dec b) ≤ 1 := fun b ↦ by
    have hd_bd : supportFun 3 (dec b) ≤ (2 : ℝ) ^ (1 / 2 - 1 / 3 : ℝ) * ‖dec b‖ :=
      supportFun_le_dim_mul_norm (d := 2) (p := 3) (by norm_num) (dec b)
    have h2pow : (2 : ℝ) ^ (1 / 2 - 1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 - 1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h14 : ‖dec b‖ ≤ 1 / 2 := by
      have hsq : ‖dec b‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        cases b <;>
        · simp only [dec, vTrue, vFalse, Fin.sum_univ_two, Real.norm_eq_abs]
          norm_num
      nlinarith [norm_nonneg (dec b)]
    nlinarith [norm_nonneg (dec b)]
  have hθb : ∀ t, ∀ᵐ ω ∂P, supportFun 3 (θ t ω) ≤ 1 := fun t ↦
    Eventually.of_forall fun ω ↦ hsup_bd (ω t)
  let μ := ∫ ω, θ 0 ω ∂P
  have hμ_eq : μ = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 8 : ℝ) else 1 / 16) := by
    have heval : Measure.map (fun ω : ℕ → Bool ↦ ω 0) P = m0 :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ m0) 0
    have hcomp : ∫ ω, θ 0 ω ∂P = ∫ b : Bool, dec b ∂m0 := by
      have him := integral_map (μ := P) (φ := fun ω : ℕ → Bool ↦ ω 0) (f := dec)
        (measurable_pi_apply 0).aemeasurable
        (by rw [heval]; exact hdec_meas.aestronglyMeasurable)
      rw [heval] at him
      exact him.symm
    change ∫ ω, θ 0 ω ∂P = _
    rw [hcomp, integral_fintype (Integrable.of_finite), Fintype.sum_bool]
    have htrue : m0.real {true} • dec true + m0.real {false} • dec false =
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 8 : ℝ) else 1 / 16) := by
      rw [hm0_true, hm0_false]
      ext i; fin_cases i <;> simp [dec, vTrue, vFalse] <;> norm_num
    simpa [add_comm] using htrue
  have hμ0 : μ ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h0
    rw [hμ_eq] at this
    norm_num at this
  have hμ_nz : ∀ i : Fin 2, μ.ofLp i ≠ 0 := fun i ↦ by
    rw [hμ_eq]; fin_cases i <;> norm_num
  have hv_norm : supportFun 3 vTrue = supportFun 3 vFalse := by
    rw [supportFun_apply, supportFun_apply, Convex.lpVecNorm_apply, Convex.lpVecNorm_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [vTrue, vFalse, ↓reduceIte, Fin.isValue, one_ne_zero]
    norm_num
  have hE_sup : ∫ ω, supportFun 3 (θ 0 ω) ∂P = supportFun 3 vTrue := by
    have heval : Measure.map (fun ω : ℕ → Bool ↦ ω 0) P = m0 :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ m0) 0
    have hm : AEStronglyMeasurable (fun b : Bool ↦ supportFun 3 (dec b)) m0 :=
      (measurable_of_finite _).aestronglyMeasurable
    have hcomp : ∫ ω, supportFun 3 (θ 0 ω) ∂P = ∫ b : Bool, supportFun 3 (dec b) ∂m0 := by
      have him := integral_map (μ := P) (φ := fun ω : ℕ → Bool ↦ ω 0)
        (f := fun b : Bool ↦ supportFun 3 (dec b))
        (measurable_pi_apply 0).aemeasurable (by rw [heval]; exact hm)
      rw [heval] at him
      exact him.symm
    rw [hcomp, integral_fintype (Integrable.of_finite), Fintype.sum_bool, hm0_true, hm0_false]
    simp only [dec, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, ← hv_norm]
    ring
  have hγ_pos : 0 < (∫ ω, supportFun 3 (θ 0 ω) ∂P) - supportFun 3 μ := by
    rw [hE_sup]
    have hdr : 1 < dualExp 3 := (dualExp_holderConjugate (by norm_num : (1 : ℝ) < 3)).symm.lt
    have hdr_pos : 0 < dualExp 3 := zero_lt_one.trans hdr
    have hlt_pow : ∑ i : Fin 2, |μ.ofLp i| ^ dualExp 3 <
        ∑ i : Fin 2, |vTrue.ofLp i| ^ dualExp 3 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hμ_eq]
      simp only [vTrue, ↓reduceIte, Fin.isValue, one_ne_zero]
      have h18_lt : |(1 / 8 : ℝ)| ^ dualExp 3 < |(1 / 4 : ℝ)| ^ dualExp 3 :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) hdr_pos
      norm_num at h18_lt ⊢
      linarith
    have hsup_lt : supportFun 3 μ < supportFun 3 vTrue := by
      rw [supportFun_apply, Convex.lpVecNorm_apply, supportFun_apply, Convex.lpVecNorm_apply]
      exact Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hlt_pow (one_div_pos.2 hdr_pos)
    linarith
  have hbias_pos : 0 < (mp 3 * ((∫ ω, supportFun 3 (θ 0 ω) ∂P) - supportFun 3 μ) /
      (2 * capF2 2 3)) * ((ftlSelect 3 μ).ofLp ⬝ᵥ
        (supportHessian 3 μ *ᵥ (ftlSelect 3 μ).ofLp)) := by
    have hmp_pos : 0 < mp 3 := lt_of_lt_of_le zero_lt_one (dStar_identities le_rfl (by norm_num)).1
    have hF2_pos : 0 < capF2 2 3 :=
      lt_of_le_of_lt (by positivity) (capF2_bounds (d := 2) (by norm_num) (by norm_num)).1
    have hQ_nn : 0 ≤ (ftlSelect 3 μ).ofLp ⬝ᵥ (supportHessian 3 μ *ᵥ (ftlSelect 3 μ).ofLp) :=
      supportHessian_posSemidef (by norm_num) hμ0 (Or.inr hμ_nz) _
    have hQ_ne : (ftlSelect 3 μ).ofLp ⬝ᵥ (supportHessian 3 μ *ᵥ (ftlSelect 3 μ).ofLp) ≠ 0 := by
      have hloc := prop_local_stochastic P (by norm_num : (2 : ℝ) ≤ 3)
        θ hθm hθind hθid hθb hμ0 (Or.inr hμ_nz)
      intro hq0
      have hbz : (mp 3 * ((∫ ω, supportFun 3 (θ 0 ω) ∂P) - supportFun 3 μ) / (2 * capF2 2 3)) *
          ((ftlSelect 3 μ).ofLp ⬝ᵥ (supportHessian 3 μ *ᵥ (ftlSelect 3 μ).ofLp)) = 0 := by
        rw [hq0, mul_zero]
      rcases hloc.2.2.2.mp hbz with hγ0 | hp2_eq | heq_abs
      · exact hγ_pos.ne' hγ0
      · norm_num at hp2_eq
      · have h01 : |μ.ofLp 0| = |μ.ofLp 1| := heq_abs 0 1
        rw [hμ_eq] at h01
        norm_num at h01
    have hQ_pos : 0 < (ftlSelect 3 μ).ofLp ⬝ᵥ (supportHessian 3 μ *ᵥ (ftlSelect 3 μ).ofLp) :=
      lt_of_le_of_ne hQ_nn hQ_ne.symm
    positivity
  have hsig : ∀ T : ℕ, ∫ ω, regret 3 (fun t ↦ algOneClockAction 3 (fun s ↦ θ s ω) t)
      (fun s ↦ θ s ω) T ∂P ≤ stochasticSignalCoeff 3 * (1 + widthProfile 3
        (((∫ ω, supportFun 3 (θ 0 ω) ∂P) - supportFun 3 μ) * (T : ℝ)) 2) := fun T ↦ by
    have h := (thm_stochastic_signal.2.2 P (by norm_num : 1 ≤ 2) (by norm_num : (2 : ℝ) ≤ 3)
      θ hθm hθind hθid hθb hμ0 T).1
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (stochasticSignalCoeff_nonneg (by norm_num)))
  have hmm := (minimaxRegret_ge_one (d := 2) (p := 3) (T := 2) (Hbar := 2) (Deltabar := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num at hmm
  exact ⟨‹IsProbabilityMeasure P›, hθm, hθind, hθid, hθb, hμ0, hμ_nz, hγ_pos, hbias_pos, hsig,
    hmm⟩

end Papers.arxiv_2610_36097
