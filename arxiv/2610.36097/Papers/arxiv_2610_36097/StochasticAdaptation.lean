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

public import Papers.arxiv_2610_36097.StochasticSignal
public import Papers.arxiv_2610_36097.SharpCoefficients

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stochastic Adaptation, Effective Mean Moments, and `thm:stochastic-signal`

Formalization of `eq:stochastic-counter`, `eq:stochastic-effective-mean`,
`eq:stochastic-effective-moment`, `eq:stochastic-population-cost`, and Theorem
`thm:stochastic-signal` (`eq:stochastic-cancellation-rate`) for Algorithm 1 (`algOneClockAction`),
Algorithm 2 (`algLpHybridAction`), and FTL (`ftlSeq`) from Jack J. Mayo, *Minimax-Optimal
Small-Loss Bounds for Online Linear Optimisation on $\ell_p$ Balls* (`arXiv:2610.36097v1`,
`olo_paper_stochastic_core.tex:21-77` and `olo_paper_stochastic_proofs.tex:104-250`), under
standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2610_36097

/-! ### 0. Shared Private Helpers -/

private lemma algOneClock_mem_lpBall {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (t : ℕ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) : algOneClockAction p θ t ∈ lpBall d p :=
  ((algOneClock_state_spec hd hp θ).1 t).2.2.2

private lemma algLpHybrid_mem_lpBall {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (t : ℕ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) : algLpHybridAction p θ t ∈ lpBall d p :=
  ((algLpHybrid_state_spec hd hp θ).1 t).2.2.2

private lemma ftlSeq_mem_lpBall {d : ℕ} {p : ℝ} (hp : 1 < p) (t : ℕ)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) : ftlSeq p θ t ∈ lpBall d p := by
  rw [ftlSeq_apply]; exact ftlSelect_mem_lpBall hp _

private lemma continuous_transverseProj' {d : ℕ} (p : ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    Continuous (transverseProj p μ) := by
  rw [show transverseProj p μ = fun z ↦ z - (⟪ftlSelect p μ, z⟫_ℝ / supportFun p μ) • μ from
    funext (transverseProj_apply p μ)]
  exact continuous_id.sub
    ((((innerSL ℝ (ftlSelect p μ)).continuous).div_const _).smul continuous_const)

private lemma supportFun_finset_sum_le' {d : ℕ} {p : ℝ} (hp : 1 < p)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    supportFun p (∑ t ∈ Finset.range n, v t) ≤ ∑ t ∈ Finset.range n, supportFun p (v t) := by
  induction n with
  | zero => simp [supportFun_zero hp]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (supportFun_add_le hp _ _).trans (add_le_add ih le_rfl)

private lemma supportFun_empMean_le_one' {d : ℕ} {p : ℝ} (hp : 1 < p)
    {v : ℕ → EuclideanSpace ℝ (Fin d)} {n : ℕ} (hn : 1 ≤ n)
    (hv : ∀ t, supportFun p (v t) ≤ 1) : supportFun p (empMean v n) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [empMean_apply, supportFun_smul hp, abs_of_pos (inv_pos.2 hn_pos)]
  exact (mul_le_mul_of_nonneg_left ((supportFun_finset_sum_le' hp v n).trans
    ((Finset.sum_le_sum fun t _ ↦ hv t).trans_eq (by simp))) (by positivity)).trans_eq
    (inv_mul_cancel₀ hn_pos.ne')

private lemma supportFun_of_mem_lpBall {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ lpBall d p) :
    supportFun p x ≤ (d : ℝ) ^ (1 - 2 / p) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have h1 := supportFun_le_dim_mul_norm hp x
  have h2 := (norm_le_dim_mul_primalNorm hp x).trans
    (mul_le_of_le_one_right (by positivity) (mem_lpBall_iff.1 hx))
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rwa [← Real.rpow_add hd_pos, show (1 / 2 - 1 / p) + (1 / 2 - 1 / p) = 1 - 2 / p by ring] at h3

/-! ### 1. Concavity of `widthProfile` and First-Branch Expected Regret -/

section FirstBranch

private lemma concaveOn_min {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ConcaveOn ℝ s f) (hg : ConcaveOn ℝ s g) :
    ConcaveOn ℝ s (fun x ↦ min (f x) (g x)) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  exact le_min
    ((add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)).trans (hf.2 hx hy ha hb hab))
    ((add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans (hg.2 hx hy ha hb hab))

/-- For `2 ≤ p`, `u ↦ widthProfile p u d` is concave on `[0, ∞)`. -/
theorem widthProfile_concaveOn {d : ℕ} {p : ℝ} (hp : 2 ≤ p) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun u ↦ widthProfile p u d) := by
  obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp
  have hf := Real.concaveOn_rpow (one_div_nonneg.2 (zero_lt_one.trans hr1).le)
    ((div_le_one (zero_lt_one.trans hr1)).2 hr1.le)
  have hg : ConcaveOn ℝ (Set.Ici (0 : ℝ))
      (fun u : ℝ ↦ (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt u) :=
    ((Real.concaveOn_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)).smul
      (Real.rpow_nonneg (Nat.cast_nonneg d) (1 / 2 - 1 / p))).congr fun u _ ↦ by
        dsimp only; rw [smul_eq_mul, Real.sqrt_eq_rpow]
  exact (concaveOn_min hf hg).congr fun u _ ↦ (widthProfile_apply p u d).symm

private lemma continuous_widthProfile (d : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    Continuous (fun u : ℝ ↦ widthProfile p u d) := by
  obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp
  rw [show (fun u : ℝ ↦ widthProfile p u d) =
      fun u ↦ min (u ^ (1 / dualExp p)) ((d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt u) from
    funext fun u ↦ widthProfile_apply p u d]
  exact (continuous_id.rpow_const fun _ ↦
    Or.inr (one_div_pos.2 (zero_lt_one.trans hr1)).le).min
    (continuous_const.mul Real.continuous_sqrt)

private lemma integrable_widthProfile_slack {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t))
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (T : ℕ) :
    Integrable (fun ω ↦ widthProfile p (slack p (fun t ↦ θ t ω) T) d) P := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp
  refine integrable_of_meas_bd
    ((continuous_widthProfile d hp).measurable.comp (measurable_slack hp1 hθm T))
    (C := (2 * (T : ℝ)) ^ (1 / dualExp p)) ?_
  filter_upwards [ae_all_iff.2 hθb] with ω hω
  have hΔ_nn : 0 ≤ slack p (fun t ↦ θ t ω) T := slack_nonneg hp1 _ T
  have hW_nn : 0 ≤ widthProfile p (slack p (fun t ↦ θ t ω) T) d := by
    rw [← realWidthProfile_nat]; exact realWidthProfile_nonneg p hΔ_nn (Nat.cast_nonneg d)
  have hΔ_le : slack p (fun t ↦ θ t ω) T ≤ 2 * (T : ℝ) := by
    rw [slack_apply, cumLossNorm_apply]
    have h1 := (Finset.sum_le_sum fun t _ ↦ hω t).trans_eq (by simp : ∑ _t ∈ range T, (1 : ℝ) = T)
    linarith [supportFun_nonneg p (negCumLoss (fun t ↦ θ t ω) T)]
  rw [abs_of_nonneg hW_nn, widthProfile_apply]
  exact (min_le_left _ _).trans
    (Real.rpow_le_rpow hΔ_nn hΔ_le (one_div_nonneg.2 (zero_lt_one.trans hr1).le))

private lemma expected_slack_le_gamma_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (T : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    ∫ ω, slack p (fun t ↦ θ t ω) T ∂P ≤ γ * (T : ℝ) := by
  have hbi := (stochastic_bregman_information P hp θ hθm hθid hθb).2.2 T
  dsimp only
  have hnn : 0 ≤ (T : ℝ) * ∫ ω, supportBregman p (empMean (fun t ↦ θ t ω) T)
      (∫ ω', θ 0 ω' ∂P) ∂P :=
    mul_nonneg (Nat.cast_nonneg T) (integral_nonneg fun ω ↦ supportBregman_nonneg (by linarith) _ _)
  linarith [hbi.1]

/-- Jensen's inequality for `widthProfile`: `E[W_p(Δ_T, d)] ≤ W_p(γ T, d)`. -/
theorem expected_widthProfile_slack_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (T : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    ∫ ω, widthProfile p (slack p (fun t ↦ θ t ω) T) d ∂P ≤ widthProfile p (γ * (T : ℝ)) d := by
  have hp1 : 1 < p := by linarith
  have hjen := (widthProfile_concaveOn (d := d) hp).le_map_integral
    (continuous_widthProfile d hp).continuousOn isClosed_Ici
    (Eventually.of_forall fun ω ↦ slack_nonneg hp1 _ T)
    (integrable_slack hp1 hθm hθb T) (integrable_widthProfile_slack hp hθm hθb T)
  have hE_le := expected_slack_le_gamma_mul P hp θ hθm hθid hθb T
  dsimp only at hE_le ⊢; rw [← realWidthProfile_nat] at hjen ⊢
  exact hjen.trans (realWidthProfile_mono hp (Nat.cast_nonneg d)
    (integral_nonneg fun ω ↦ slack_nonneg hp1 _ T) hE_le)

private lemma expected_regret_first_branch_of {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    {x : (ℕ → EuclideanSpace ℝ (Fin d)) → ℕ → EuclideanSpace ℝ (Fin d)}
    (hxf : ∀ t θ', x θ' t ∈ lpBall d p) (hxc : IsMeasurableCausalLP p fun t θ' ↦ x θ' t)
    {C : ℝ} (hC : 0 ≤ C)
    (hsharp : ∀ θ' T, (∀ t < T, supportFun p (θ' t) ≤ 1) →
      regret p (x θ') θ' T ≤ C * (1 + widthProfile p (slack p θ' T) d)) (T : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    ∫ ω, regret p (fun t ↦ x (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T ∂P ≤
      C * (1 + widthProfile p (γ * (T : ℝ)) d) := by
  have hint_W := integrable_widthProfile_slack hp hθm hθb T
  have hint_rhs : Integrable (fun ω ↦ C * (1 + widthProfile p (slack p (fun t ↦ θ t ω) T) d)) P :=
    ((integrable_const (1 : ℝ)).add hint_W).const_mul _
  have h1 := integral_mono_ae
    (integrable_regret_of_causal hp hθm hθb (fun t θ' ↦ hxf t θ') (causal_meas_of hθm hxc) T)
    hint_rhs (by filter_upwards [ae_all_iff.2 hθb] with ω hω; exact hsharp _ T fun t _ ↦ hω t)
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hint_W, integral_const,
    smul_eq_mul, probReal_univ, one_mul] at h1
  have hj := expected_widthProfile_slack_le P hp θ hθm hθid hθb T
  dsimp only at hj ⊢
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add_right hj 1) hC)

/-- First-branch expected regret bound for Algorithm 1 (`algOneClockAction`):
`E[Reg_T] ≤ oneClockSharpCoeff p * (1 + W_p(γ T, d))`. -/
theorem algOneClock_expected_regret_first_branch {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (T : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    ∫ ω, regret p (fun t ↦ algOneClockAction p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T ∂P ≤
      oneClockSharpCoeff p * (1 + widthProfile p (γ * (T : ℝ)) d) :=
  expected_regret_first_branch_of P hp θ hθm hθid hθb (algOneClock_mem_lpBall hd hp)
    (algOneClock_isMeasurableCausalLP hd hp) (oneClockSharpCoeff_nonneg hp)
    (algOneClock_sharp_regret hd hp) T

/-- First-branch expected regret bound for Algorithm 2 (`algLpHybridAction`):
`E[Reg_T] ≤ hybridSharpCoeff p * (1 + W_p(γ T, d))`. -/
theorem algLpHybrid_expected_regret_first_branch {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (T : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    ∫ ω, regret p (fun t ↦ algLpHybridAction p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) T ∂P ≤
      hybridSharpCoeff p * (1 + widthProfile p (γ * (T : ℝ)) d) :=
  expected_regret_first_branch_of P hp θ hθm hθid hθb (algLpHybrid_mem_lpBall hd hp)
    (algLpHybrid_isMeasurableCausalLP hd hp) (hybridSharpCoeff_nonneg hp)
    (algLpHybrid_sharp_regret hd hp) T

end FirstBranch

/-! ### 2. Expected Counter Bound (`eq:stochastic-counter`) -/

section ExpectedCounter

/-- Coefficient `C_1(p) = 2 * oneClockSharpCoeff p + 2` for `eq:stochastic-counter`. -/
def stochasticCounterCoeff (p : ℝ) : ℝ := 2 * oneClockSharpCoeff p + 2

/-- Pointwise unfolding of `stochasticCounterCoeff`. -/
theorem stochasticCounterCoeff_apply (p : ℝ) :
    stochasticCounterCoeff p = 2 * oneClockSharpCoeff p + 2 := by rfl

/-- Lower bound `2 ≤ stochasticCounterCoeff p` for `2 ≤ p`. -/
theorem stochasticCounterCoeff_nonneg {p : ℝ} (hp : 2 ≤ p) : 2 ≤ stochasticCounterCoeff p := by
  rw [stochasticCounterCoeff_apply]; linarith [oneClockSharpCoeff_nonneg hp]

/-- Local boundedness of `stochasticCounterCoeff p` on `[2, P]` for every `P ≥ 2`. -/
theorem stochasticCounterCoeff_bdd_on_Icc {P : ℝ} (hP : 2 ≤ P) :
    ∃ M : ℝ, ∀ p ∈ Set.Icc (2 : ℝ) P, stochasticCounterCoeff p ≤ M := by
  obtain ⟨M, hM⟩ := oneClockSharpCoeff_bdd_on_Icc hP
  exact ⟨2 * M + 2, fun p hp ↦ by rw [stochasticCounterCoeff_apply]; linarith [hM p hp]⟩

private lemma algOneClock_shiftedSum_eq {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (algOneClockState p θ n).shiftedSum =
      slack p θ n + regret p (algOneClockAction p θ) θ n := by
  rw [((algOneClock_state_spec hd hp θ).1 n).2.1, shiftedLossSum_eq_slack_add_regret]

private lemma integrable_algOneClock_shiftedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t))
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (n : ℕ) :
    Integrable (fun ω ↦ (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum) P := by
  have hint_sr := (integrable_slack (by linarith) hθm hθb n).add
    (integrable_regret_of_causal hp hθm hθb (algOneClock_mem_lpBall hd hp)
      (causal_meas_of hθm (algOneClock_isMeasurableCausalLP hd hp)) n)
  exact (show (fun ω ↦ (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum) = _ from
    funext fun ω ↦ algOneClock_shiftedSum_eq hd hp _ n) ▸ hint_sr

/-- Expected counter bound `eq:stochastic-counter`:
`E[S_n + 2] ≤ stochasticCounterCoeff p * (1 + γ * n)` for Algorithm 1. -/
theorem algOneClock_expected_counter_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (n : ℕ) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    ∫ ω, ((algOneClockState p (fun s ↦ θ s ω) n).shiftedSum + 2) ∂P ≤
      stochasticCounterCoeff p * (1 + γ * (n : ℝ)) := by
  have hint_s := integrable_slack (by linarith) hθm hθb n
  have hint_r := integrable_regret_of_causal hp hθm hθb (algOneClock_mem_lpBall hd hp)
    (causal_meas_of hθm (algOneClock_isMeasurableCausalLP hd hp)) n
  intro μ γ
  have hgn_nn : 0 ≤ γ * (n : ℝ) :=
    mul_nonneg (stochastic_bregman_information P hp θ hθm hθid hθb).1 (Nat.cast_nonneg n)
  have hint_sr : Integrable (fun ω ↦ slack p (fun s ↦ θ s ω) n +
      regret p (fun t ↦ algOneClockAction p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) n) P :=
    hint_s.add hint_r
  rw [show (fun ω ↦ (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum + 2) = fun ω ↦
      (slack p (fun s ↦ θ s ω) n +
        regret p (fun t ↦ algOneClockAction p (fun s ↦ θ s ω) t) (fun s ↦ θ s ω) n) + 2 from
      funext fun ω ↦ by rw [algOneClock_shiftedSum_eq hd hp _ n],
    integral_add hint_sr (integrable_const (2 : ℝ)), integral_add hint_s hint_r,
    integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hE_s := expected_slack_le_gamma_mul P hp θ hθm hθid hθb n
  have hE_r := algOneClock_expected_regret_first_branch P hd hp θ hθm hθid hθb n
  dsimp only at hE_s hE_r
  obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp
  have hrpow_le : (γ * (n : ℝ)) ^ (1 / dualExp p) ≤ 1 + γ * (n : ℝ) := by
    rcases le_or_gt (γ * (n : ℝ)) 1 with h1 | h1
    · exact (Real.rpow_le_one hgn_nn h1 (one_div_nonneg.2 (zero_lt_one.trans hr1).le)).trans
        (by linarith)
    · exact ((Real.rpow_le_rpow_of_exponent_le h1.le
        ((div_le_one (zero_lt_one.trans hr1)).2 hr1.le)).trans_eq (Real.rpow_one _)).trans
        (by linarith)
  have hW_le : widthProfile p (γ * (n : ℝ)) d ≤ 1 + γ * (n : ℝ) := by
    rw [widthProfile_apply]; exact (min_le_left _ _).trans hrpow_le
  have hC1_nn := oneClockSharpCoeff_nonneg hp
  have hR_le : ∫ ω, regret p (fun t ↦ algOneClockAction p (fun s ↦ θ s ω) t)
      (fun s ↦ θ s ω) n ∂P ≤ (2 * oneClockSharpCoeff p) * (1 + γ * (n : ℝ)) := by
    calc ∫ ω, regret p (fun t ↦ algOneClockAction p (fun s ↦ θ s ω) t)
          (fun s ↦ θ s ω) n ∂P
        ≤ oneClockSharpCoeff p * (1 + widthProfile p (γ * (n : ℝ)) d) := hE_r
      _ ≤ oneClockSharpCoeff p * (2 * (1 + γ * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hC1_nn
      _ = (2 * oneClockSharpCoeff p) * (1 + γ * (n : ℝ)) := by ring
  rw [stochasticCounterCoeff_apply]; linarith

end ExpectedCounter

/-! ### 3. Effective Mean and Transverse Moment (`eq:stochastic-effective-mean`,
  `eq:stochastic-effective-moment`) -/

section EffectiveMeanAndMoment

/-- Exact effective-mean representation `eq:stochastic-effective-mean` for Algorithm 1:
for `1 ≤ n` and `a_n = empMean θ n + (q_{n+1} / n) • x_{n+1}`,
`x_{n+1} = -(1 - exp(-n * h(a_n) / b_{n+1})) • ftlSelect p (a_n)`. -/
theorem algOneClock_effective_mean_action {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n) :
    let S := (algOneClockState p θ n).shiftedSum
    let b := beta1 d p S
    let q := beta2 d p S
    let x := algOneClockAction p θ n
    let a := empMean θ n + (q / (n : ℝ)) • x
    x = -(1 - Real.exp (-(n : ℝ) * supportFun p a / b)) • ftlSelect p a := by
  have hp1 : 1 < p := by linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsp := (algOneClock_state_spec hd hp θ).1 n
  obtain ⟨hb1, hq2, _⟩ := beta_pos_and_actionOf_mem hd hp hsp.2.2.1 (negCumLoss θ n)
  have heff := potBQ_effective_dual_point hp1 hb1 hq2 (negCumLoss θ n)
  intro S b q x a
  have hx_rad : x = radialAction p b (negCumLoss θ n - q • x) := by
    rw [show x = actionOf p S (negCumLoss θ n) by dsimp [x, S]; rw [algOneClockAction_apply, hsp.1],
      actionOf_apply]
    exact heff.1
  have hy_eq : negCumLoss θ n - q • x = -((n : ℝ) • a) := by
    dsimp [a]
    rw [negCumLoss_apply, smul_add, empMean_apply, smul_smul, mul_inv_cancel₀ hn_pos.ne',
      one_smul, smul_smul, mul_div_cancel₀ _ hn_pos.ne']
    abel
  rw [hx_rad, hy_eq, radialAction_apply, supportFun_neg, supportFun_smul hp1, abs_of_pos hn_pos,
    ftlSelect_neg, ftlSelect_smul_pos hp1 hn_pos, smul_neg, neg_smul, neg_mul]

/-- Coefficient `C_2(p) = 2 * (8 * (p - 1) + 8 * mp p * stochasticCounterCoeff p)` for
`eq:stochastic-effective-moment`. -/
def stochasticMomentCoeff (p : ℝ) : ℝ :=
  2 * (8 * (p - 1) + 8 * mp p * stochasticCounterCoeff p)

/-- Pointwise unfolding of `stochasticMomentCoeff`. -/
theorem stochasticMomentCoeff_apply (p : ℝ) :
    stochasticMomentCoeff p =
      2 * (8 * (p - 1) + 8 * mp p * stochasticCounterCoeff p) := by rfl

/-- Nonnegativity of `stochasticMomentCoeff p` for `2 ≤ p`. -/
theorem stochasticMomentCoeff_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ stochasticMomentCoeff p := by
  have hm1 := zero_le_one.trans (dStar_identities le_rfl hp).1
  have hC1 := zero_le_two.trans (stochasticCounterCoeff_nonneg hp)
  rw [stochasticMomentCoeff_apply]
  exact mul_nonneg zero_le_two
    (add_nonneg (mul_nonneg (by norm_num) (by linarith))
      (mul_nonneg (mul_nonneg (by norm_num) hm1) hC1))

/-- Local boundedness of `stochasticMomentCoeff p` on `[2, P]` for every `P ≥ 2`. -/
theorem stochasticMomentCoeff_bdd_on_Icc {P : ℝ} (hP : 2 ≤ P) :
    ∃ M : ℝ, ∀ p ∈ Set.Icc (2 : ℝ) P, stochasticMomentCoeff p ≤ M := by
  obtain ⟨M1, hM1⟩ := stochasticCounterCoeff_bdd_on_Icc hP
  refine ⟨2 * (8 * (P - 1) + 8 * P * M1), fun p ⟨hp2, hpP⟩ ↦ ?_⟩
  have hm1 := zero_le_one.trans (dStar_identities le_rfl hp2).1
  have hm_le : mp p ≤ P := (dStar_identities le_rfl hp2).2.1.trans
    ((one_le_barKappa_lt hp2).2.le.trans hpP)
  have hC1_nn := zero_le_two.trans (stochasticCounterCoeff_nonneg hp2)
  have hle := hM1 p ⟨hp2, hpP⟩
  rw [stochasticMomentCoeff_apply]; gcongr

private lemma transverseProj_add' {d : ℕ} (p : ℝ) (μ x y : EuclideanSpace ℝ (Fin d)) :
    transverseProj p μ (x + y) = transverseProj p μ x + transverseProj p μ y := by
  simp only [transverseProj_apply, inner_add_right, add_div, add_smul]; abel

private lemma supportFun_add_rpow_le {d : ℕ} {p r : ℝ} (hp1 : 1 < p) (hr1 : 1 ≤ r)
    (hr2 : r ≤ 2) (u v : EuclideanSpace ℝ (Fin d)) :
    supportFun p (u + v) ^ r ≤ 2 * (supportFun p u ^ r + supportFun p v ^ r) := by
  have hu := supportFun_nonneg p u
  have hv := supportFun_nonneg p v
  have hpow := Real.rpow_le_rpow (supportFun_nonneg p (u + v)) (supportFun_add_le hp1 u v)
    (zero_lt_one.trans_le hr1).le
  have hcv := (convexOn_rpow hr1).2 (Set.mem_Ici.2 hu) (Set.mem_Ici.2 hv)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hcv
  have hmul := mul_le_mul_of_nonneg_left hcv (Real.rpow_nonneg zero_le_two r)
  have h2u : (2 : ℝ) ^ r * (1 / 2 * supportFun p u + 1 / 2 * supportFun p v) ^ r =
      (supportFun p u + supportFun p v) ^ r := by
    rw [← Real.mul_rpow zero_le_two (by linarith)]; congr 1; ring
  have h2r : (2 : ℝ) ^ r ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr2).trans_eq (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right h2r
    (add_nonneg (Real.rpow_nonneg hu r) (Real.rpow_nonneg hv r))]

private lemma measurable_beta2 {d : ℕ} (p : ℝ) : Measurable (beta2 d p) := by
  rw [show beta2 d p = fun u ↦ if dStar d p ≤ u then
      Real.sqrt (mp p * (u + 2) / capF2 d p) else 0 from funext fun u ↦ beta2_apply d p u]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (Real.continuous_sqrt.measurable.comp
      ((measurable_const.mul (measurable_id.add measurable_const)).div_const _))
    measurable_const

private lemma algOneClock_shiftedSum_measurable {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t)) (n : ℕ) :
    Measurable (fun ω ↦ (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum) := by
  have hp1 : 1 < p := by linarith
  have hxm := fun t ↦ causal_meas_of hθm (algOneClock_isMeasurableCausalLP hd hp) t
  rw [show (fun ω ↦ (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum) =
      fun ω ↦ slack p (fun s ↦ θ s ω) n +
        ((∑ t ∈ Finset.range n, ⟪algOneClockAction p (fun s ↦ θ s ω) t, θ t ω⟫_ℝ) +
          supportFun p (- ∑ t ∈ Finset.range n, θ t ω)) from
    funext fun ω ↦ by rw [algOneClock_shiftedSum_eq hd hp _ n, regret_apply, negCumLoss_apply]]
  exact (measurable_slack hp1 hθm n).add ((Finset.measurable_sum _ fun t _ ↦
    (continuous_inner (𝕜 := ℝ)).measurable.comp ((hxm t).prodMk (hθm t))).add
    ((continuous_supportFun hp1).measurable.comp (Finset.measurable_sum _ fun t _ ↦ hθm t).neg))

private lemma dualExp_dim_identity {p : ℝ} (hp : 2 ≤ p) :
    dualExp p * (1 - 2 / p) / 2 = 1 - dualExp p / 2 := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  rw [dualExp_apply]; field_simp; ring

/-- Integrability of `h(Π_μ (empMean θ n))^r` for bounded losses. -/
theorem integrable_transverseProj_empMean_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t))
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (μ : EuclideanSpace ℝ (Fin d))
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) n)) ^
      dualExp p) P := by
  have hp1 : 1 < p := by linarith
  have hr_pos : 0 < dualExp p := zero_lt_one.trans (one_lt_dualExp_le_two hp).1
  have hemp_m : Measurable (fun ω ↦ empMean (fun t ↦ θ t ω) n) := by
    simp_rw [empMean_apply]
    exact (measurable_const_smul _).comp (Finset.measurable_sum _ fun t _ ↦ hθm t)
  refine integrable_of_meas_bd (((continuous_supportFun hp1).measurable.comp
    ((continuous_transverseProj' p μ).measurable.comp hemp_m)).pow_const (dualExp p))
    (C := (2 : ℝ) ^ dualExp p) ?_
  filter_upwards [ae_all_iff.2 hθb] with ω hω
  rw [abs_of_nonneg (Real.rpow_nonneg (supportFun_nonneg p _) _)]
  exact Real.rpow_le_rpow (supportFun_nonneg p _)
    ((supportFun_transverseProj_le hp1 μ _).trans
      (by linarith [supportFun_empMean_le_one' hp1 hn hω])) hr_pos.le

private lemma integrable_transverseProj_qAction_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t))
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (μ : EuclideanSpace ℝ (Fin d))
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ supportFun p (transverseProj p μ
      ((beta2 d p (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum / (n : ℝ)) •
        algOneClockAction p (fun s ↦ θ s ω) n)) ^ dualExp p) P := by
  have hp1 : 1 < p := by linarith
  have hr_pos : 0 < dualExp p := zero_lt_one.trans (one_lt_dualExp_le_two hp).1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hq_m := (measurable_beta2 (d := d) p).comp (algOneClock_shiftedSum_measurable hd hp hθm n)
  have hx_m := causal_meas_of hθm (algOneClock_isMeasurableCausalLP hd hp) n
  let Qmax : ℝ := Real.sqrt (mp p / capF2 d p) * Real.sqrt (2 * (n : ℝ) + 2)
  have hQmax_nn : 0 ≤ Qmax := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine integrable_of_meas_bd
    (((continuous_supportFun hp1).measurable.comp ((continuous_transverseProj' p μ).measurable.comp
      ((hq_m.div_const (n : ℝ)).smul hx_m))).pow_const (dualExp p))
    (C := (2 * (Qmax / (n : ℝ)) * (d : ℝ) ^ (1 - 2 / p)) ^ dualExp p) ?_
  filter_upwards [ae_all_iff.2 hθb] with ω hω
  have hq_nn : 0 ≤ beta2 d p (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum := by
    rw [beta2_apply]; split_ifs <;> positivity
  rw [abs_of_nonneg (Real.rpow_nonneg (supportFun_nonneg p _) _)]
  refine Real.rpow_le_rpow (supportFun_nonneg p _)
    ((supportFun_transverseProj_le hp1 μ _).trans ?_) hr_pos.le
  rw [supportFun_smul hp1, abs_of_nonneg (div_nonneg hq_nn hn_pos.le)]
  have hmul := mul_le_mul
    (div_le_div_of_nonneg_right ((algOneClock_temp_bounds hd hp (fun t ↦ θ t ω) hω).2.1 n)
      hn_pos.le)
    (supportFun_of_mem_lpBall hd hp (algOneClock_mem_lpBall hd hp n (fun s ↦ θ s ω)))
    (supportFun_nonneg p _) (div_nonneg hQmax_nn hn_pos.le)
  linarith

/-- Integrability of `h(Π_μ (empMean θ n + (q_{n+1} / n) • x_{n+1}))^r` for bounded losses. -/
theorem integrable_transverseProj_effMean_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hθm : ∀ t, Measurable (θ t))
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) (μ : EuclideanSpace ℝ (Fin d))
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) n +
      (beta2 d p (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum / (n : ℝ)) •
        algOneClockAction p (fun s ↦ θ s ω) n)) ^ dualExp p) P := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp; set r := dualExp p
  have hq_m := (measurable_beta2 (d := d) p).comp (algOneClock_shiftedSum_measurable hd hp hθm n)
  have hx_m := causal_meas_of hθm (algOneClock_isMeasurableCausalLP hd hp) n
  have hemp_m : Measurable (fun ω ↦ empMean (fun t ↦ θ t ω) n) := by
    simp_rw [empMean_apply]
    exact (measurable_const_smul _).comp (Finset.measurable_sum _ fun t _ ↦ hθm t)
  have hm : Measurable (fun ω ↦ supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) n +
      (beta2 d p (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum / (n : ℝ)) •
        algOneClockAction p (fun s ↦ θ s ω) n)) ^ r) :=
    ((continuous_supportFun hp1).measurable.comp ((continuous_transverseProj' p μ).measurable.comp
      (hemp_m.add ((hq_m.div_const (n : ℝ)).smul hx_m)))).pow_const r
  refine (((integrable_transverseProj_empMean_rpow hp hθm hθb μ hn).add
    (integrable_transverseProj_qAction_rpow hd hp hθm hθb μ hn)).const_mul 2).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (supportFun_nonneg p _) _), transverseProj_add']
  exact supportFun_add_rpow_le hp1 hr1.le hr2 _ _

private lemma algOneClock_q_rpow_moment_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    let S := fun ω ↦ (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum
    let q := fun ω ↦ beta2 d p (S ω)
    let x := fun ω ↦ algOneClockAction p (fun s ↦ θ s ω) n
    ∫ ω, supportFun p (transverseProj p μ ((q ω / (n : ℝ)) • x ω)) ^ dualExp p ∂P ≤
      8 * mp p * stochasticCounterCoeff p * (d : ℝ) ^ (1 - dualExp p / 2) *
        ((n : ℝ) ^ (-dualExp p) + γ ^ (dualExp p / 2) * (n : ℝ) ^ (-(dualExp p / 2))) := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp; set r := dualExp p
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hr_hpos : 0 < r / 2 := half_pos hr_pos
  have hr_hnn : 0 ≤ r / 2 := hr_hpos.le
  have hr_hle : r / 2 ≤ 1 := by linarith
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  intro μ γ S q x
  have hm1 : 1 ≤ mp p := (dStar_identities hd hp).1
  have hm_nn : 0 ≤ mp p := zero_le_one.trans hm1
  have hC1_nn : 0 ≤ stochasticCounterCoeff p := zero_le_two.trans (stochasticCounterCoeff_nonneg hp)
  have hF2_pos : 0 < capF2 d p := lt_of_le_of_lt (by positivity) (capF2_bounds hd hp).1
  have hd_pow_pos : 0 < (d : ℝ) ^ (1 - 2 / p) := Real.rpow_pos_of_pos hd_pos _
  have hS_m := algOneClock_shiftedSum_measurable hd hp hθm n
  have hq_nn : ∀ ω, 0 ≤ q ω := fun ω ↦ by dsimp [q]; rw [beta2_apply]; split_ifs <;> positivity
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ ((algOneClock_state_spec hd hp _).1 n).2.2.1
  have hγ_nn : 0 ≤ γ := (stochastic_bregman_information P hp θ hθm hθid hθb).1
  have hS_bd : ∀ᵐ ω ∂P, S ω ≤ 2 * (n : ℝ) := by
    filter_upwards [ae_all_iff.2 hθb] with ω hω
    exact (algOneClock_temp_bounds hd hp (fun t ↦ θ t ω) hω).1 n
  let fQ : Ω → ℝ := fun ω ↦ supportFun p (transverseProj p μ ((q ω / (n : ℝ)) • x ω)) ^ r
  have hfQ_int : Integrable fQ P := integrable_transverseProj_qAction_rpow hd hp hθm hθb μ hn
  have hq2_le : ∀ ω, q ω ^ 2 ≤ (2 * mp p / (d : ℝ) ^ (1 - 2 / p)) * (S ω + 2) := fun ω ↦ by
    dsimp [q]; rw [beta2_apply]; split_ifs
    · rw [Real.sq_sqrt (div_nonneg (mul_nonneg hm_nn (by linarith [hS_nn ω])) hF2_pos.le)]
      have hcap : (capF2 d p)⁻¹ ≤ 2 / (d : ℝ) ^ (1 - 2 / p) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hF2_pos hd_pow_pos]; linarith [(capF2_bounds hd hp).1]
      calc mp p * (S ω + 2) / capF2 d p = mp p * (S ω + 2) * (capF2 d p)⁻¹ := div_eq_mul_inv _ _
        _ ≤ mp p * (S ω + 2) * (2 / (d : ℝ) ^ (1 - 2 / p)) :=
            mul_le_mul_of_nonneg_left hcap (mul_nonneg hm_nn (by linarith [hS_nn ω]))
        _ = _ := by ring
    · rw [zero_pow two_ne_zero]
      exact mul_nonneg (div_nonneg (by linarith) hd_pow_pos.le) (by linarith [hS_nn ω])
  have hfQ_pt : ∀ ω, fQ ω ≤ (2 : ℝ) ^ r * (n : ℝ) ^ (-r) * (d : ℝ) ^ (r * (1 - 2 / p)) *
      ((2 * mp p / (d : ℝ) ^ (1 - 2 / p)) ^ (r / 2) * (S ω + 2) ^ (r / 2)) := fun ω ↦ by
    have h1 : supportFun p (transverseProj p μ ((q ω / (n : ℝ)) • x ω)) ≤
        2 * (q ω / (n : ℝ)) * (d : ℝ) ^ (1 - 2 / p) := by
      refine (supportFun_transverseProj_le hp1 μ _).trans ?_
      rw [supportFun_smul hp1, abs_of_nonneg (div_nonneg (hq_nn ω) hn_pos.le)]
      have := mul_le_mul_of_nonneg_left
        (supportFun_of_mem_lpBall hd hp (algOneClock_mem_lpBall hd hp n (fun s ↦ θ s ω)))
        (div_nonneg (hq_nn ω) hn_pos.le)
      linarith
    have h2 := Real.rpow_le_rpow (supportFun_nonneg p _) h1 hr_pos.le
    rw [mul_assoc (2 : ℝ), Real.mul_rpow zero_le_two
        (mul_nonneg (div_nonneg (hq_nn ω) hn_pos.le) hd_pow_pos.le),
      Real.mul_rpow (div_nonneg (hq_nn ω) hn_pos.le) hd_pow_pos.le,
      Real.div_rpow (hq_nn ω) hn_pos.le, ← Real.rpow_mul hd_pos.le,
      show (1 - 2 / p) * r = r * (1 - 2 / p) by ring,
      show q ω ^ r / (n : ℝ) ^ r = (n : ℝ) ^ (-r) * q ω ^ r by
        rw [div_eq_mul_inv, Real.rpow_neg hn_pos.le, mul_comm]] at h2
    have hqr_le : q ω ^ r ≤ (2 * mp p / (d : ℝ) ^ (1 - 2 / p)) ^ (r / 2) *
        (S ω + 2) ^ (r / 2) := by
      rw [show q ω ^ r = (q ω ^ 2) ^ (r / 2) by
          rw [← Real.rpow_natCast (q ω) 2, ← Real.rpow_mul (hq_nn ω),
            show ((2 : ℕ) : ℝ) * (r / 2) = r by norm_num; ring],
        ← Real.mul_rpow (div_nonneg (by linarith) hd_pow_pos.le) (by linarith [hS_nn ω])]
      exact Real.rpow_le_rpow (sq_nonneg _) (hq2_le ω) hr_hnn
    calc fQ ω ≤ (2 : ℝ) ^ r * ((n : ℝ) ^ (-r) * q ω ^ r * (d : ℝ) ^ (r * (1 - 2 / p))) := h2
      _ ≤ (2 : ℝ) ^ r * ((n : ℝ) ^ (-r) * ((2 * mp p / (d : ℝ) ^ (1 - 2 / p)) ^ (r / 2) *
          (S ω + 2) ^ (r / 2)) * (d : ℝ) ^ (r * (1 - 2 / p))) := by gcongr
      _ = _ := by ring
  have hint_S : Integrable (fun ω ↦ S ω + 2) P :=
    (integrable_algOneClock_shiftedSum hd hp hθm hθb n).add (integrable_const (2 : ℝ))
  have hint_Sr : Integrable (fun ω ↦ (S ω + 2) ^ (r / 2)) P :=
    integrable_of_meas_bd ((hS_m.add measurable_const).pow_const (r / 2))
      (C := (2 * (n : ℝ) + 2) ^ (r / 2)) (by
        filter_upwards [hS_bd] with ω hω
        rw [abs_of_nonneg (Real.rpow_nonneg (by linarith [hS_nn ω]) _)]
        exact Real.rpow_le_rpow (by linarith [hS_nn ω]) (by linarith) hr_hnn)
  have hjen := (Real.concaveOn_rpow hr_hnn hr_hle).le_map_integral
    (continuous_id.rpow_const fun _ ↦ Or.inr hr_hnn).continuousOn isClosed_Ici
    (Eventually.of_forall fun ω ↦ add_nonneg (hS_nn ω) zero_le_two) hint_S hint_Sr
  have hE_S := algOneClock_expected_counter_le P hd hp θ hθm hθid hθb n; dsimp only at hE_S
  have hE_Sr : ∫ ω, (S ω + 2) ^ (r / 2) ∂P ≤
      stochasticCounterCoeff p ^ (r / 2) * (1 + (γ * (n : ℝ)) ^ (r / 2)) := by
    have h1 := hjen.trans (Real.rpow_le_rpow
      (integral_nonneg fun ω ↦ add_nonneg (hS_nn ω) zero_le_two) hE_S hr_hnn)
    rw [Real.mul_rpow hC1_nn (add_nonneg zero_le_one (mul_nonneg hγ_nn (Nat.cast_nonneg n)))] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((rpow_add_le_add_rpow zero_le_one (mul_nonneg hγ_nn (Nat.cast_nonneg n))
        hr_hpos hr_hle).trans_eq (by rw [Real.one_rpow])) (Real.rpow_nonneg hC1_nn _))
  let K : ℝ := (2 : ℝ) ^ r * (n : ℝ) ^ (-r) * (d : ℝ) ^ (r * (1 - 2 / p)) *
    (2 * mp p / (d : ℝ) ^ (1 - 2 / p)) ^ (r / 2)
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (Real.rpow_nonneg hn_pos.le _)) (Real.rpow_nonneg hd_pos.le _))
    (Real.rpow_nonneg (div_nonneg (by linarith) hd_pow_pos.le) _)
  have hE_bound : ∫ ω, fQ ω ∂P ≤ K * (stochasticCounterCoeff p ^ (r / 2) *
      (1 + (γ * (n : ℝ)) ^ (r / 2))) := by
    have h1 := integral_mono hfQ_int (hint_Sr.const_mul K)
      fun ω ↦ (hfQ_pt ω).trans_eq (by dsimp [K]; ring)
    rw [integral_const_mul] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hE_Sr hK_nn)
  have hd_pow : (d : ℝ) ^ (r * (1 - 2 / p)) / ((d : ℝ) ^ (1 - 2 / p)) ^ (r / 2) =
      (d : ℝ) ^ (1 - r / 2) := by
    rw [← Real.rpow_mul hd_pos.le, ← Real.rpow_sub hd_pos,
      show r * (1 - 2 / p) - (1 - 2 / p) * (r / 2) = r * (1 - 2 / p) / 2 by ring,
      dualExp_dim_identity hp]
  have hK_simp : K * (stochasticCounterCoeff p ^ (r / 2) * (1 + (γ * (n : ℝ)) ^ (r / 2))) =
      ((2 : ℝ) ^ r * (2 * mp p) ^ (r / 2) * stochasticCounterCoeff p ^ (r / 2)) *
        (d : ℝ) ^ (1 - r / 2) * ((n : ℝ) ^ (-r) + γ ^ (r / 2) * (n : ℝ) ^ (-(r / 2))) := by
    dsimp [K]
    rw [Real.div_rpow (by linarith) hd_pow_pos.le, Real.mul_rpow hγ_nn (Nat.cast_nonneg n)]
    have hfrac : (d : ℝ) ^ (r * (1 - 2 / p)) *
        ((2 * mp p) ^ (r / 2) / ((d : ℝ) ^ (1 - 2 / p)) ^ (r / 2)) =
        (2 * mp p) ^ (r / 2) * (d : ℝ) ^ (1 - r / 2) := by rw [← hd_pow]; ring
    have hn_split : (n : ℝ) ^ (-r) * (1 + γ ^ (r / 2) * (n : ℝ) ^ (r / 2)) =
        (n : ℝ) ^ (-r) + γ ^ (r / 2) * (n : ℝ) ^ (-(r / 2)) := by
      rw [mul_add, mul_one, ← mul_assoc, mul_comm ((n : ℝ) ^ (-r)), mul_assoc,
        ← Real.rpow_add hn_pos, show -r + r / 2 = -(r / 2) by ring]
    calc _ = (2 : ℝ) ^ r * (n : ℝ) ^ (-r) * ((d : ℝ) ^ (r * (1 - 2 / p)) *
          ((2 * mp p) ^ (r / 2) / ((d : ℝ) ^ (1 - 2 / p)) ^ (r / 2))) *
          (stochasticCounterCoeff p ^ (r / 2) * (1 + γ ^ (r / 2) * (n : ℝ) ^ (r / 2))) := by ring
      _ = _ := by rw [hfrac, ← hn_split]; ring
  have hcoeff_le : (2 : ℝ) ^ r * (2 * mp p) ^ (r / 2) * stochasticCounterCoeff p ^ (r / 2) ≤
      8 * mp p * stochasticCounterCoeff p := by
    have h2r : (2 : ℝ) ^ r ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr2).trans_eq (by norm_num)
    have h2mp : (2 * mp p) ^ (r / 2) ≤ 2 * mp p :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hr_hle).trans_eq (Real.rpow_one _)
    have hC1 : stochasticCounterCoeff p ^ (r / 2) ≤ stochasticCounterCoeff p :=
      (Real.rpow_le_rpow_of_exponent_le
        (one_le_two.trans (stochasticCounterCoeff_nonneg hp)) hr_hle).trans_eq (Real.rpow_one _)
    exact (mul_le_mul (mul_le_mul h2r h2mp (Real.rpow_nonneg (by linarith) _) zero_le_four) hC1
      (Real.rpow_nonneg hC1_nn _) (by linarith)).trans_eq (by ring)
  exact hE_bound.trans ((hK_simp ▸ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg hd_pos.le _))
    (add_nonneg (Real.rpow_nonneg hn_pos.le _)
      (mul_nonneg (Real.rpow_nonneg hγ_nn _) (Real.rpow_nonneg hn_pos.le _)))))

/-- Effective-mean transverse moment bound `eq:stochastic-effective-moment`:
for `1 ≤ n`, `a_n = empMean θ n + (q_{n+1} / n) • x_{n+1}`,
`E[h(Π_μ a_n)^r] ≤ stochasticMomentCoeff p * d^(1 - r/2) * (n^(-r) + γ^(r/2) * n^(-r/2))`. -/
theorem algOneClock_effective_mean_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 ≤ p)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hθm : ∀ t, Measurable (θ t))
    (hθind : ProbabilityTheory.iIndepFun θ P)
    (hθid : ∀ t, ProbabilityTheory.IdentDistrib (θ t) (θ 0) P P)
    (hθb : ∀ t, ∀ᵐ ω ∂P, supportFun p (θ t ω) ≤ 1)
    (hμ : (∫ ω, θ 0 ω ∂P) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    let μ := ∫ ω, θ 0 ω ∂P
    let γ := (∫ ω, supportFun p (θ 0 ω) ∂P) - supportFun p μ
    let S := fun ω ↦ (algOneClockState p (fun s ↦ θ s ω) n).shiftedSum
    let q := fun ω ↦ beta2 d p (S ω)
    let x := fun ω ↦ algOneClockAction p (fun s ↦ θ s ω) n
    let a := fun ω ↦ empMean (fun t ↦ θ t ω) n + (q ω / (n : ℝ)) • x ω
    ∫ ω, supportFun p (transverseProj p μ (a ω)) ^ dualExp p ∂P ≤
      stochasticMomentCoeff p * (d : ℝ) ^ (1 - dualExp p / 2) *
        ((n : ℝ) ^ (-dualExp p) + γ ^ (dualExp p / 2) * (n : ℝ) ^ (-(dualExp p / 2))) := by
  have hp1 : 1 < p := by linarith
  obtain ⟨hr1, hr2⟩ := one_lt_dualExp_le_two hp; set r := dualExp p
  intro μ γ S q x a
  let fA : Ω → ℝ := fun ω ↦ supportFun p (transverseProj p μ (a ω)) ^ r
  let fE : Ω → ℝ := fun ω ↦ supportFun p (transverseProj p μ (empMean (fun t ↦ θ t ω) n)) ^ r
  let fQ : Ω → ℝ := fun ω ↦ supportFun p (transverseProj p μ ((q ω / (n : ℝ)) • x ω)) ^ r
  have hfE_int := integrable_transverseProj_empMean_rpow hp hθm hθb μ hn
  have hfQ_int := integrable_transverseProj_qAction_rpow hd hp hθm hθb μ hn
  have hfA_int : Integrable fA P := integrable_transverseProj_effMean_rpow hd hp hθm hθb μ hn
  have hf_sum_int : Integrable (fun ω ↦ fE ω + fQ ω) P := hfE_int.add hfQ_int
  have hcomb : ∫ ω, fA ω ∂P ≤ 2 * (∫ ω, fE ω ∂P + ∫ ω, fQ ω ∂P) := by
    have h1 := integral_mono hfA_int (hf_sum_int.const_mul 2) fun ω ↦ by
      dsimp [fA, fE, fQ, a]; rw [transverseProj_add']
      exact supportFun_add_rpow_le hp1 hr1.le hr2 _ _
    rw [integral_const_mul, integral_add hfE_int hfQ_int] at h1; exact h1
  have hE_fE := empMean_transverseProj_moment P hd hp θ hθm hθind hθid hθb hμ n hn
  have hE_fE' : ∫ ω, fE ω ∂P ≤ 8 * (p - 1) * (d : ℝ) ^ (1 - r / 2) *
      ((n : ℝ) ^ (-r) + γ ^ (r / 2) * (n : ℝ) ^ (-(r / 2))) := by
    refine hE_fE.trans ?_
    have hle : γ ^ (r / 2) * (n : ℝ) ^ (-(r / 2)) ≤
        (n : ℝ) ^ (-r) + γ ^ (r / 2) * (n : ℝ) ^ (-(r / 2)) :=
      le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    calc 8 * (p - 1) * (d : ℝ) ^ (1 - r / 2) * γ ^ (r / 2) * (n : ℝ) ^ (-(r / 2))
        = 8 * (p - 1) * (d : ℝ) ^ (1 - r / 2) * (γ ^ (r / 2) * (n : ℝ) ^ (-(r / 2))) := by ring
      _ ≤ _ := by gcongr
  have hE_fQ := algOneClock_q_rpow_moment_le P hd hp θ hθm hθid hθb hn
  dsimp only at hE_fQ; rw [stochasticMomentCoeff_apply]; linarith

end EffectiveMeanAndMoment

end Papers.arxiv_2610_36097
