module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Mahran, Artavazd Maranjyan, Peter
   Richtárik, "Rescaled Asynchronous SGD: Optimal Distributed Optimization under Data and System
   Heterogeneity", arXiv:2605.13434 (v1), https://arxiv.org/abs/2605.13434. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13434.BiasBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Cycle Step Decomposition and Abstract Descent Lemma (Lemmas 7 and 8)

Exact cycle-step decomposition into ideal scaled gradient, bias, and martingale-difference noise
(`lemma:cycle-step-decomposition`) and the near-stationarity descent lemma with abstract cycle bias
(`thm:near-stationarity-abstract-bias`) for Mahran–Maranjyan–Richtárik (`arXiv:2605.13434v1`).

## Main declarations

* `cycleStep_decomposition`: Lemma 7 (`lemma:cycle-step-decomposition`).
* `near_stationarity_abstract_bias_of_memLp_mul`, `near_stationarity_abstract_bias_of_memLp`,
  `near_stationarity_abstract_bias`, `near_stationarity_abstract_bias_of_hasLipschitzGrad`:
  Lemma 8 (`thm:near-stationarity-abstract-bias`).

## Source correspondence

Compiled source `arxiv_asgd.tex` (`arXiv:2605.13434v1`):

* `\label{lemma:cycle-step-decomposition}` (L1213–1251): `cycleStep_decomposition`.
* `\label{thm:near-stationarity-abstract-bias}` (L1253–1332):
  `near_stationarity_abstract_bias_of_memLp_mul`, `near_stationarity_abstract_bias`,
  `near_stationarity_abstract_bias_of_hasLipschitzGrad`.

## Formalization Notes

None in the definitions and statements formalized in this module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_13434

/-! ### Cycle Step Decomposition (Lemma 7) -/

section Lemma7

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Lemma 7 (`lemma:cycle-step-decomposition`): when `γ_i = c * w_i * τ_i` with `∑ w_i = 1`,
`S_m = α ∇ F(x^m) + b_m + ν_m` where `α = cycleStepsize γ_w sched` and `F = weightedObj w F_loc`. -/
theorem cycleStep_decomposition [NeZero n] {τ w : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched)
    (hw_sum : ∑ i : Fin n, w i = 1) {γ_w : Fin n → ℝ} {c : ℝ}
    (hγ : ∀ i, γ_w i = c * w i * τ i) {F_loc : Fin n → E → ℝ}
    (hdiff : ∀ i, Differentiable ℝ (F_loc i)) (g_seq : ℕ → E → E) (x₀ : E) (m : ℕ) :
    cycleStep (cycleLen_pos hτ) sched γ_w g_seq x₀ m =
      cycleStepsize γ_w sched •
          gradient (weightedObj w F_loc) (cycleIterate (cycleLen_pos hτ) sched γ_w g_seq x₀ m) +
        cycleBias (cycleLen_pos hτ) sched γ_w F_loc g_seq x₀ m +
        cycleNoise (cycleLen_pos hτ) sched γ_w F_loc g_seq x₀ m := by
  let x := cycleIterate (cycleLen_pos hτ) sched γ_w g_seq x₀ m
  have hideal : ∑ k : Fin (cycleLen τ), γ_w (sched k) • gradient (F_loc (sched k)) x =
      cycleStepsize γ_w sched • gradient (weightedObj w F_loc) x := by
    rw [sum_comp_cyclicSchedule hsched (fun i ↦ γ_w i • gradient (F_loc i) x)]
    have hα : cycleStepsize γ_w sched = c * maxTime τ := by
      have hprop := cycleStepsize_prop_weights hτ hsched hw_sum c
      rwa [show (fun i ↦ c * w i * τ i) = γ_w from funext fun i ↦ (hγ i).symm] at hprop
    calc ∑ i : Fin n, workerCount τ i • (γ_w i • gradient (F_loc i) x)
        = ∑ i : Fin n, ((workerCount τ i : ℝ) * γ_w i) • gradient (F_loc i) x := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      _ = ∑ i : Fin n, (c * maxTime τ) • (w i • gradient (F_loc i) x) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, hγ i]
          congr 1
          calc (workerCount τ i : ℝ) * (c * w i * τ i)
              = c * w i * ((workerCount τ i : ℝ) * τ i) := by ring
            _ = c * w i * maxTime τ := by rw [(workerCount_mul_time_eq_maxTime hτ i).1]
            _ = c * maxTime τ * w i := by ring
      _ = (c * maxTime τ) • ∑ i : Fin n, w i • gradient (F_loc i) x := by
          rw [← Finset.smul_sum]
      _ = cycleStepsize γ_w sched • gradient (weightedObj w F_loc) x := by
          rw [hα, gradient_weightedObj w hdiff x]
  rw [cycleStep_def, cycleBias_def, cycleNoise_def, ← hideal, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_add, ← smul_add]
  congr 1
  abel

end Lemma7

/-! ### Near-Stationarity Descent Lemma with Abstract Bias (Lemma 8) -/

section Lemma8

variable {n : ℕ} {Ω E Ξ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma norm_add_add_sq_le (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 + 3 * ‖v‖ ^ 2 + 3 * ‖w‖ ^ 2 := by
  have h1 : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le u v) le_rfl)
  have h2 : ‖u + v + w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖w‖ - ‖u‖)]

omit [CompleteSpace E] in
private lemma neg_inner_le_quarter_add_inv {α : ℝ} (hα : 0 < α) (u v : E) :
    -⟪u, v⟫ ≤ (α / 4) * ‖u‖ ^ 2 + (1 / α) * ‖v‖ ^ 2 := by
  have hcs : -⟪u, v⟫ ≤ ‖u‖ * ‖v‖ := (neg_le_abs _).trans (abs_real_inner_le_norm u v)
  have hsq : 4 * α * (‖u‖ * ‖v‖) ≤ α ^ 2 * ‖u‖ ^ 2 + 4 * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (α * ‖u‖ - 2 * ‖v‖)]
  have hdiv : ‖u‖ * ‖v‖ ≤ (α / 4) * ‖u‖ ^ 2 + (1 / α) * ‖v‖ ^ 2 := by
    have h4α : 0 < 4 * α := by positivity
    calc ‖u‖ * ‖v‖ = (4 * α * (‖u‖ * ‖v‖)) / (4 * α) := by field_simp
      _ ≤ (α ^ 2 * ‖u‖ ^ 2 + 4 * ‖v‖ ^ 2) / (4 * α) :=
          div_le_div_of_nonneg_right hsq h4α.le
      _ = (α / 4) * ‖u‖ ^ 2 + (1 / α) * ‖v‖ ^ 2 := by field_simp
  exact hcs.trans hdiv

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ξ]

private lemma integral_inner_grad_cycleNoise_eq_zero {K : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hK : 0 < K) (sched : Fin K → Fin n) (γ_w : Fin n → ℝ)
    (F_loc : Fin n → E → ℝ) (F : E → ℝ) (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ)
    {σ L : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker hK sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : TauCeti.HasLipschitzGrad L F (gradient F)) (m : ℕ)
    (hx_L2 : MemLp (fun ω ↦ cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m) 2 μ) :
    Integrable (fun ω ↦
        ⟪gradient F (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m),
          cycleNoise hK sched γ_w F_loc (stochGradSeq hK sched g ξ ω) x₀ m⟫) μ ∧
      ∫ ω, ⟪gradient F (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m),
          cycleNoise hK sched γ_w F_loc (stochGradSeq hK sched g ξ ω) x₀ m⟫ ∂μ = 0 := by
  let gF : Ω → E := fun ω ↦
    gradient F (cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m)
  have hgF_L2 : MemLp gF 2 μ := memLp_gradient_of_hasLipschitzGrad_of_memLp_two hF hx_L2
  have hgF_meas : Measurable[cycleFiltration ξ hξ K m 0] gF := by
    rw [cycleFiltration_zero]
    exact (TauCeti.measurable_gradient F).comp
      (measurable_cycleIterate_stepFiltration hK sched γ_w g x₀ ξ hξ hg_meas m)
  have hmd := isMartingaleDifference_cycleStepNoise hK sched γ_w F_loc g D x₀ ξ hξ hξ_indep
    hξ_law hg_meas hUnb hVar m
  have hint_k : ∀ k : Fin K, Integrable (fun ω ↦ γ_w (sched k) *
      ⟪gF ω, cycleStepNoise hK sched γ_w F_loc g x₀ ξ m k.val ω⟫) μ ∧
      ∫ ω, γ_w (sched k) *
        ⟪gF ω, cycleStepNoise hK sched γ_w F_loc g x₀ ξ m k.val ω⟫ ∂μ = 0 := fun k ↦ by
    have hnoise_L2 : MemLp (cycleStepNoise hK sched γ_w F_loc g x₀ ξ m k.val) 2 μ := by
      rw [cycleStepNoise_def]
      exact (memLp_two_asgdStepNoise_of_indep hK sched γ_w F_loc g D x₀ ξ hξ hξ_indep hξ_law
        hg_meas hVar (m * K + k.val)).1
    have hgF_k := (hgF_meas.mono ((cycleFiltration ξ hξ K m).mono (Nat.zero_le k.val))
      le_rfl).stronglyMeasurable
    have hi := (hmd.integrable_inner_left hgF_L2 hnoise_L2).const_mul (γ_w (sched k))
    have h0 := hmd.integral_inner_left_eq_zero hgF_k hgF_L2 hnoise_L2
    refine ⟨hi, ?_⟩
    rw [integral_const_mul, h0, mul_zero]
  have hsplit : (fun ω ↦ ⟪gF ω,
        cycleNoise hK sched γ_w F_loc (stochGradSeq hK sched g ξ ω) x₀ m⟫) =
      fun ω ↦ ∑ k : Fin K, γ_w (sched k) *
        ⟪gF ω, cycleStepNoise hK sched γ_w F_loc g x₀ ξ m k.val ω⟫ := by
    ext ω
    rw [cycleNoise_eq_weightedNoiseSum hK sched γ_w F_loc g x₀ ξ m ω, weightedNoiseSum_def,
      ← Fin.sum_univ_eq_sum_range, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hwk : periodicWorker hK sched (m * K + k.val) = sched k := by simp
    rw [hwk, inner_smul_right]
  rw [hsplit]
  refine ⟨integrable_finsetSum Finset.univ fun k _ ↦ (hint_k k).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hint_k k).1]
  exact Finset.sum_eq_zero fun k _ ↦ (hint_k k).2

/-- Core `L^2`-hypothesis multiplicative form of Lemma 8 (`thm:near-stationarity-abstract-bias`).
Holds even for `L = 0`. -/
theorem near_stationarity_abstract_bias_of_memLp_mul [NeZero n] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ w : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched)
    (hw_sum : ∑ i : Fin n, w i = 1) {γ_w : Fin n → ℝ} {c : ℝ}
    (hγ : ∀ i, γ_w i = c * w i * τ i) (F_loc : Fin n → E → ℝ)
    (hdiff : ∀ i, Differentiable ℝ (F_loc i)) (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ)
    {σ L : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t))
    (hξ_indep : iIndepFun ξ μ) (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ)
      sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : TauCeti.HasLipschitzGrad L (weightedObj w F_loc) (gradient (weightedObj w F_loc)))
    (hbdd : BddBelow (Set.range (weightedObj w F_loc)))
    (hα_pos : 0 < cycleStepsize γ_w sched) (hα_mul : 6 * L * cycleStepsize γ_w sched ≤ 1)
    {M : ℕ} (hM : 1 ≤ M)
    (hx_L2 : ∀ m < M, MemLp (fun ω ↦
      cycleIterate (cycleLen_pos hτ) sched γ_w (stochGradSeq (cycleLen_pos hτ) sched g ξ ω)
        x₀ m) 2 μ)
    (hb_L2 : ∀ m < M, MemLp (fun ω ↦
      cycleBias (cycleLen_pos hτ) sched γ_w F_loc (stochGradSeq (cycleLen_pos hτ) sched g ξ ω)
        x₀ m) 2 μ) :
    (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ∫ ω, ‖gradient (weightedObj w F_loc) (cycleIterate (cycleLen_pos hτ) sched γ_w
          (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
      2 * optimalityGap (weightedObj w F_loc) x₀ / (cycleStepsize γ_w sched * (M : ℝ)) +
        3 * sumSqStepsize γ_w sched * L * σ ^ 2 / cycleStepsize γ_w sched +
        (2 / cycleStepsize γ_w sched ^ 2 + 3 * L / cycleStepsize γ_w sched) * (M : ℝ)⁻¹ *
          ∑ m ∈ Finset.range M, ∫ ω, ‖cycleBias (cycleLen_pos hτ) sched γ_w F_loc
            (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m‖ ^ 2 ∂μ := by
  let hK := cycleLen_pos hτ
  let F := weightedObj w F_loc
  let α := cycleStepsize γ_w sched
  let A := sumSqStepsize γ_w sched
  let x : ℕ → Ω → E := fun m ω ↦
    cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m
  let b : ℕ → Ω → E := fun m ω ↦
    cycleBias hK sched γ_w F_loc (stochGradSeq hK sched g ξ ω) x₀ m
  let ν : ℕ → Ω → E := fun m ω ↦
    cycleNoise hK sched γ_w F_loc (stochGradSeq hK sched g ξ ω) x₀ m
  let S : ℕ → Ω → E := fun m ω ↦
    cycleStep hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m
  have hx_next_L2 : ∀ m < M, MemLp (x (m + 1)) 2 μ := fun m hm ↦ by
    have hS_L2 : MemLp (S m) 2 μ := by
      have hdecomp : S m = fun ω ↦ α • gradient F (x m ω) + b m ω + ν m ω := funext fun ω ↦
        cycleStep_decomposition hτ hsched hw_sum hγ hdiff (stochGradSeq hK sched g ξ ω) x₀ m
      rw [hdecomp]
      exact (((memLp_gradient_of_hasLipschitzGrad_of_memLp_two hF (hx_L2 m hm)).const_smul α).add
        (hb_L2 m hm)).add (cycleNoise_memLp_two hK sched γ_w F_loc g D x₀ ξ hξ hξ_indep
        hξ_law hg_meas hVar m)
    have hsub : x (m + 1) = fun ω ↦ x m ω - S m ω := funext fun ω ↦ by
      have hs := cycleIterate_sub_succ_eq_cycleStep hK sched γ_w
        (stochGradSeq hK sched g ξ ω) x₀ m
      change x m ω - x (m + 1) ω = S m ω at hs
      rw [← hs]; abel
    rw [hsub]
    exact (hx_L2 m hm).sub hS_L2
  have hx_all_L2 : ∀ m ≤ M, MemLp (x m) 2 μ := fun m hm ↦ by
    cases m with
    | zero =>
      have hx0 : x 0 = fun _ ↦ x₀ := funext fun ω ↦ by
        simp [x, cycleIterate_eq_asgdIterate]
      rw [hx0]; exact memLp_const x₀
    | succ m' => exact hx_next_L2 m' (Nat.lt_of_succ_le hm)
  have hstep : ∀ m < M,
      (α / 2) * ∫ ω, ‖gradient F (x m ω)‖ ^ 2 ∂μ ≤
        (∫ ω, F (x m ω) ∂μ - ∫ ω, F (x (m + 1) ω) ∂μ) +
          (3 * L / 2) * A * σ ^ 2 +
          (1 / α + 3 * L / 2) * ∫ ω, ‖b m ω‖ ^ 2 ∂μ := fun m hm ↦ by
    have hgF_L2 := memLp_gradient_of_hasLipschitzGrad_of_memLp_two hF (hx_L2 m hm)
    have hν_L2 := cycleNoise_memLp_two hK sched γ_w F_loc g D x₀ ξ hξ hξ_indep hξ_law
      hg_meas hVar m
    have hF_m := integrable_apply_of_hasLipschitzGrad_of_memLp_two hF (hx_L2 m hm)
    have hF_next := integrable_apply_of_hasLipschitzGrad_of_memLp_two hF (hx_next_L2 m hm)
    have hgF_sq := hgF_L2.integrable_norm_pow (by norm_num)
    have hb_sq := (hb_L2 m hm).integrable_norm_pow (by norm_num)
    have hν_sq := hν_L2.integrable_norm_pow (by norm_num)
    have hcross := integral_inner_grad_cycleNoise_eq_zero hK sched γ_w F_loc F g D x₀ ξ hξ
      hξ_indep hξ_law hg_meas hUnb hVar hF m (hx_L2 m hm)
    have hpt : ∀ ω, F (x (m + 1) ω) ≤ F (x m ω) -
        (3 / 4 * α - 3 * L / 2 * α ^ 2) * ‖gradient F (x m ω)‖ ^ 2 -
        ⟪gradient F (x m ω), ν m ω⟫ +
        (1 / α + 3 * L / 2) * ‖b m ω‖ ^ 2 + (3 * L / 2) * ‖ν m ω‖ ^ 2 := fun ω ↦ by
      have hlip := hF.apply_le_add_inner_add_div_norm_sq (x m ω) (x (m + 1) ω)
      have hsub_eq : x (m + 1) ω - x m ω = -S m ω := by
        have hs := cycleIterate_sub_succ_eq_cycleStep hK sched γ_w
          (stochGradSeq hK sched g ξ ω) x₀ m
        change x m ω - x (m + 1) ω = S m ω at hs
        rw [← hs]; abel
      have hdecomp : S m ω = α • gradient F (x m ω) + b m ω + ν m ω :=
        cycleStep_decomposition hτ hsched hw_sum hγ hdiff (stochGradSeq hK sched g ξ ω) x₀ m
      have hinner : -⟪gradient F (x m ω), S m ω⟫ =
          -α * ‖gradient F (x m ω)‖ ^ 2 + (-⟪gradient F (x m ω), b m ω⟫) -
            ⟪gradient F (x m ω), ν m ω⟫ := by
        rw [hdecomp, inner_add_right, inner_add_right, inner_smul_right,
          real_inner_self_eq_norm_sq]
        ring
      have hb_cs := neg_inner_le_quarter_add_inv hα_pos (gradient F (x m ω)) (b m ω)
      have hnorm_S : ‖S m ω‖ ^ 2 ≤
          3 * α ^ 2 * ‖gradient F (x m ω)‖ ^ 2 + 3 * ‖b m ω‖ ^ 2 + 3 * ‖ν m ω‖ ^ 2 := by
        have h3 := norm_add_add_sq_le (α • gradient F (x m ω)) (b m ω) (ν m ω)
        rw [← hdecomp, norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow] at h3
        linarith
      rw [hsub_eq, inner_neg_right, norm_neg] at hlip
      have hL_nn : 0 ≤ L / 2 := by linarith [hF.nonneg]
      have hLnorm := mul_le_mul_of_nonneg_left hnorm_S hL_nn
      linarith
    have hint_rhs : Integrable (fun ω ↦ F (x m ω) -
        (3 / 4 * α - 3 * L / 2 * α ^ 2) * ‖gradient F (x m ω)‖ ^ 2 -
        ⟪gradient F (x m ω), ν m ω⟫ +
        (1 / α + 3 * L / 2) * ‖b m ω‖ ^ 2 + (3 * L / 2) * ‖ν m ω‖ ^ 2) μ :=
      (((hF_m.sub (hgF_sq.const_mul _)).sub hcross.1).add (hb_sq.const_mul _)).add
        (hν_sq.const_mul _)
    have hint_mono := integral_mono hF_next hint_rhs hpt
    let c₀ := 3 / 4 * α - 3 * L / 2 * α ^ 2
    have h1 := integral_add ((((hF_m.sub (hgF_sq.const_mul c₀)).sub hcross.1).add
      (hb_sq.const_mul (1 / α + 3 * L / 2)))) (hν_sq.const_mul (3 * L / 2))
    have h2 := integral_add ((hF_m.sub (hgF_sq.const_mul c₀)).sub hcross.1)
      (hb_sq.const_mul (1 / α + 3 * L / 2))
    have h3 := integral_sub (hF_m.sub (hgF_sq.const_mul c₀)) hcross.1
    have h4 := integral_sub hF_m (hgF_sq.const_mul c₀)
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, integral_const_mul, integral_const_mul, integral_const_mul,
      hcross.2, sub_zero] at hint_mono
    have hν_bd : ∫ ω, ‖ν m ω‖ ^ 2 ∂μ ≤ A * σ ^ 2 :=
      cycleNoise_integral_norm_sq_le hK sched γ_w F_loc g D x₀ ξ hξ hξ_indep hξ_law
        hg_meas hUnb hVar m
    have hL_nn : 0 ≤ 3 * L / 2 := by linarith [hF.nonneg]
    have hν_mul := mul_le_mul_of_nonneg_left hν_bd hL_nn
    have hcoeff : α / 2 ≤ 3 / 4 * α - 3 * L / 2 * α ^ 2 := by nlinarith
    have hg_nn : 0 ≤ ∫ ω, ‖gradient F (x m ω)‖ ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hcoeff_mul := mul_le_mul_of_nonneg_right hcoeff hg_nn
    dsimp only [c₀] at hint_mono
    linarith
  have hsum := Finset.sum_le_sum fun m (hm : m ∈ Finset.range M) ↦
    hstep m (Finset.mem_range.mp hm)
  have htele : ∑ m ∈ Finset.range M, (∫ ω, F (x m ω) ∂μ - ∫ ω, F (x (m + 1) ω) ∂μ) ≤
      optimalityGap F x₀ := by
    rw [Finset.sum_range_sub' (fun m ↦ ∫ ω, F (x m ω) ∂μ) M]
    have hx0 : (fun ω ↦ F (x 0 ω)) = fun _ ↦ F x₀ := funext fun ω ↦ by
      simp [x, cycleIterate_eq_asgdIterate]
    have hFM := integrable_apply_of_hasLipschitzGrad_of_memLp_two hF (hx_all_L2 M le_rfl)
    calc ∫ ω, F (x 0 ω) ∂μ - ∫ ω, F (x M ω) ∂μ
        = ∫ ω, (F x₀ - F (x M ω)) ∂μ := by
          rw [hx0, ← integral_sub (integrable_const _) hFM]
      _ ≤ ∫ _ω, optimalityGap F x₀ ∂μ :=
          integral_mono ((integrable_const _).sub hFM) (integrable_const _)
            fun ω ↦ sub_le_optimalityGap hbdd x₀ (x M ω)
      _ = optimalityGap F x₀ := by
          rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [← Finset.mul_sum] at hsum
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hmul : (α / 2) * ∑ m ∈ Finset.range M, ∫ ω, ‖gradient F (x m ω)‖ ^ 2 ∂μ ≤
      optimalityGap F x₀ + (M : ℝ) * ((3 * L / 2) * A * σ ^ 2) +
        (1 / α + 3 * L / 2) * ∑ m ∈ Finset.range M, ∫ ω, ‖b m ω‖ ^ 2 ∂μ := by
    linarith
  have hden : 0 < α / 2 * (M : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hmul hden.le
  calc (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M, ∫ ω, ‖gradient F (x m ω)‖ ^ 2 ∂μ
      = (α / 2 * ∑ m ∈ Finset.range M, ∫ ω, ‖gradient F (x m ω)‖ ^ 2 ∂μ) /
          (α / 2 * (M : ℝ)) := by field_simp [hα_ne, hM_ne]
    _ ≤ (optimalityGap F x₀ + (M : ℝ) * ((3 * L / 2) * A * σ ^ 2) +
          (1 / α + 3 * L / 2) * ∑ m ∈ Finset.range M, ∫ ω, ‖b m ω‖ ^ 2 ∂μ) /
          (α / 2 * (M : ℝ)) := hdiv
    _ = 2 * optimalityGap F x₀ / (α * (M : ℝ)) + 3 * A * L * σ ^ 2 / α +
          (2 / α ^ 2 + 3 * L / α) * (M : ℝ)⁻¹ *
            ∑ m ∈ Finset.range M, ∫ ω, ‖b m ω‖ ^ 2 ∂μ := by
        field_simp [hα_ne, hM_ne]

/-- Verbatim `L^2`-hypothesis division form of Lemma 8 (`thm:near-stationarity-abstract-bias`). -/
theorem near_stationarity_abstract_bias_of_memLp [NeZero n] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ w : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched)
    (hw_sum : ∑ i : Fin n, w i = 1) {γ_w : Fin n → ℝ} {c : ℝ}
    (hγ : ∀ i, γ_w i = c * w i * τ i) (F_loc : Fin n → E → ℝ)
    (hdiff : ∀ i, Differentiable ℝ (F_loc i)) (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ)
    {σ L : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, Measurable (ξ t))
    (hξ_indep : iIndepFun ξ μ) (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ)
      sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : TauCeti.HasLipschitzGrad L (weightedObj w F_loc) (gradient (weightedObj w F_loc)))
    (hbdd : BddBelow (Set.range (weightedObj w F_loc)))
    (hα_pos : 0 < cycleStepsize γ_w sched) (hα_le : cycleStepsize γ_w sched ≤ 1 / (6 * L))
    {M : ℕ} (hM : 1 ≤ M)
    (hx_L2 : ∀ m < M, MemLp (fun ω ↦
      cycleIterate (cycleLen_pos hτ) sched γ_w (stochGradSeq (cycleLen_pos hτ) sched g ξ ω)
        x₀ m) 2 μ)
    (hb_L2 : ∀ m < M, MemLp (fun ω ↦
      cycleBias (cycleLen_pos hτ) sched γ_w F_loc (stochGradSeq (cycleLen_pos hτ) sched g ξ ω)
        x₀ m) 2 μ) :
    (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ∫ ω, ‖gradient (weightedObj w F_loc) (cycleIterate (cycleLen_pos hτ) sched γ_w
          (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
      2 * optimalityGap (weightedObj w F_loc) x₀ / (cycleStepsize γ_w sched * (M : ℝ)) +
        3 * sumSqStepsize γ_w sched * L * σ ^ 2 / cycleStepsize γ_w sched +
        (2 / cycleStepsize γ_w sched ^ 2 + 3 * L / cycleStepsize γ_w sched) * (M : ℝ)⁻¹ *
          ∑ m ∈ Finset.range M, ∫ ω, ‖cycleBias (cycleLen_pos hτ) sched γ_w F_loc
            (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m‖ ^ 2 ∂μ := by
  have h6L : 0 < 6 * L := by
    by_contra hle
    have hdiv_nonpos : 1 / (6 * L) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.mp hle)
    linarith
  have hmul : 6 * L * cycleStepsize γ_w sched ≤ 1 := by
    calc 6 * L * cycleStepsize γ_w sched
        ≤ 6 * L * (1 / (6 * L)) := mul_le_mul_of_nonneg_left hα_le h6L.le
      _ = 1 := mul_one_div_cancel h6L.ne'
  exact near_stationarity_abstract_bias_of_memLp_mul hτ hsched hw_sum hγ F_loc hdiff g D x₀ ξ hξ
    hξ_indep hξ_law hg_meas hUnb hVar hF hbdd hα_pos hmul hM hx_L2 hb_L2

/-- Lemma 8 (`thm:near-stationarity-abstract-bias`) under a linear gradient growth bound on `F_loc`
(multiplicative stepsize condition, valid even for `L = 0`). -/
theorem near_stationarity_abstract_bias_mul [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ w : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (hw_sum : ∑ i : Fin n, w i = 1) {γ_w : Fin n → ℝ}
    {c : ℝ} (hγ : ∀ i, γ_w i = c * w i * τ i) (F_loc : Fin n → E → ℝ)
    (hdiff : ∀ i, Differentiable ℝ (F_loc i))
    (hlin : ∀ i : Fin n, ∃ C M' : ℝ, ∀ x : E, ‖gradient (F_loc i) x‖ ≤ C + M' * ‖x‖)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ)
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : TauCeti.HasLipschitzGrad L (weightedObj w F_loc) (gradient (weightedObj w F_loc)))
    (hbdd : BddBelow (Set.range (weightedObj w F_loc)))
    (hα_pos : 0 < cycleStepsize γ_w sched) (hα_mul : 6 * L * cycleStepsize γ_w sched ≤ 1)
    {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ∫ ω, ‖gradient (weightedObj w F_loc) (cycleIterate (cycleLen_pos hτ) sched γ_w
          (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
      2 * optimalityGap (weightedObj w F_loc) x₀ / (cycleStepsize γ_w sched * (M : ℝ)) +
        3 * sumSqStepsize γ_w sched * L * σ ^ 2 / cycleStepsize γ_w sched +
        (2 / cycleStepsize γ_w sched ^ 2 + 3 * L / cycleStepsize γ_w sched) * (M : ℝ)⁻¹ *
          ∑ m ∈ Finset.range M, ∫ ω, ‖cycleBias (cycleLen_pos hτ) sched γ_w F_loc
            (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m‖ ^ 2 ∂μ := by
  let hK := cycleLen_pos hτ
  have hx_L2 : ∀ m < M, MemLp (fun ω ↦
      cycleIterate hK sched γ_w (stochGradSeq hK sched g ξ ω) x₀ m) 2 μ := fun m _ ↦ by
    simp_rw [cycleIterate_eq_asgdIterate hK sched γ_w _ x₀ m]
    exact (asgdState_memLp_two_of_linear_grad_bound hK sched γ_w F_loc g D x₀ ξ hξ hξ_indep
      hξ_law hg_meas hVar hlin (m * cycleLen τ)).1
  have hgrad_lin : ∀ (i : Fin n) {y : Ω → E}, Measurable y → MemLp y 2 μ →
      MemLp (fun ω ↦ gradient (F_loc i) (y ω)) 2 μ := fun i y hy_meas hy_L2 ↦ by
    obtain ⟨C, M', hCM⟩ := hlin i
    have hgm : AEStronglyMeasurable (fun ω ↦ gradient (F_loc i) (y ω)) μ :=
      ((TauCeti.measurable_gradient (F_loc i)).comp hy_meas).stronglyMeasurable
        |>.aestronglyMeasurable
    exact ((memLp_const |C|).add (hy_L2.norm.const_mul |M'|)).of_le hgm
      (ae_of_all _ fun ω ↦ ((hCM (y ω)).trans (add_le_add (le_abs_self C)
        (mul_le_mul_of_nonneg_right (le_abs_self M') (norm_nonneg _)))).trans (le_abs_self _))
  have hb_L2 : ∀ m < M, MemLp (fun ω ↦
      cycleBias hK sched γ_w F_loc (stochGradSeq hK sched g ξ ω) x₀ m) 2 μ := fun m hm ↦ by
    refine cycleBias_memLp_two_of_grad_memLp hK sched γ_w F_loc _ x₀ m (fun k ↦ ?_) (fun _ ↦ ?_)
    · refine hgrad_lin (sched k)
        ((measurable_cyclicWorkerModel_stepFiltration hK sched γ_w g x₀ ξ hξ hg_meas
          (Nat.le_of_lt k.isLt) (sched k)).mono ((stepFiltration ξ hξ).le _) le_rfl) ?_
      simp_rw [cyclicWorkerModel_eq_asgdWorkerModel hK sched γ_w _ x₀ (Nat.le_of_lt k.isLt)]
      exact (asgdState_memLp_two_of_linear_grad_bound hK sched γ_w F_loc g D x₀ ξ hξ hξ_indep
        hξ_law hg_meas hVar hlin (m * cycleLen τ + k.val)).2 (sched k)
    · exact hgrad_lin _
        ((measurable_cycleIterate_stepFiltration hK sched γ_w g x₀ ξ hξ hg_meas m).mono
          ((stepFiltration ξ hξ).le _) le_rfl) (hx_L2 m hm)
  exact near_stationarity_abstract_bias_of_memLp_mul hτ hsched hw_sum hγ F_loc hdiff g D x₀ ξ hξ
    hξ_indep hξ_law hg_meas hUnb hVar hF hbdd hα_pos hα_mul hM hx_L2 hb_L2

/-- Verbatim Lemma 8 (`thm:near-stationarity-abstract-bias`) under a linear gradient growth bound on
`F_loc`. -/
theorem near_stationarity_abstract_bias [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {τ w : Fin n → ℝ} (hτ : IsHarmonicPeriods τ) {sched : Fin (cycleLen τ) → Fin n}
    (hsched : IsCyclicSchedule τ sched) (hw_sum : ∑ i : Fin n, w i = 1) {γ_w : Fin n → ℝ}
    {c : ℝ} (hγ : ∀ i, γ_w i = c * w i * τ i) (F_loc : Fin n → E → ℝ)
    (hdiff : ∀ i, Differentiable ℝ (F_loc i))
    (hlin : ∀ i : Fin n, ∃ C M' : ℝ, ∀ x : E, ‖gradient (F_loc i) x‖ ≤ C + M' * ‖x‖)
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ)
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : TauCeti.HasLipschitzGrad L (weightedObj w F_loc) (gradient (weightedObj w F_loc)))
    (hbdd : BddBelow (Set.range (weightedObj w F_loc)))
    (hα_pos : 0 < cycleStepsize γ_w sched) (hα_le : cycleStepsize γ_w sched ≤ 1 / (6 * L))
    {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ∫ ω, ‖gradient (weightedObj w F_loc) (cycleIterate (cycleLen_pos hτ) sched γ_w
          (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
      2 * optimalityGap (weightedObj w F_loc) x₀ / (cycleStepsize γ_w sched * (M : ℝ)) +
        3 * sumSqStepsize γ_w sched * L * σ ^ 2 / cycleStepsize γ_w sched +
        (2 / cycleStepsize γ_w sched ^ 2 + 3 * L / cycleStepsize γ_w sched) * (M : ℝ)⁻¹ *
          ∑ m ∈ Finset.range M, ∫ ω, ‖cycleBias (cycleLen_pos hτ) sched γ_w F_loc
            (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m‖ ^ 2 ∂μ := by
  have h6L : 0 < 6 * L := by
    by_contra hle
    have hdiv_nonpos : 1 / (6 * L) ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (not_lt.mp hle)
    linarith
  have hmul : 6 * L * cycleStepsize γ_w sched ≤ 1 := by
    calc 6 * L * cycleStepsize γ_w sched
        ≤ 6 * L * (1 / (6 * L)) := mul_le_mul_of_nonneg_left hα_le h6L.le
      _ = 1 := mul_one_div_cancel h6L.ne'
  exact near_stationarity_abstract_bias_mul hτ hsched hw_sum hγ F_loc hdiff hlin g D x₀ ξ hξ
    hξ_indep hξ_law hg_meas hUnb hVar hF hbdd hα_pos hmul hM

/-- Corollary of Lemma 8 (`thm:near-stationarity-abstract-bias`) when each `F_loc i` has
`L_loc i`-Lipschitz gradient. -/
theorem near_stationarity_abstract_bias_of_hasLipschitzGrad [NeZero n] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {τ w : Fin n → ℝ} (hτ : IsHarmonicPeriods τ)
    {sched : Fin (cycleLen τ) → Fin n} (hsched : IsCyclicSchedule τ sched)
    (hw_sum : ∑ i : Fin n, w i = 1) {γ_w : Fin n → ℝ} {c : ℝ}
    (hγ : ∀ i, γ_w i = c * w i * τ i) (F_loc : Fin n → E → ℝ) (L_loc : Fin n → ℝ)
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L_loc i) (F_loc i) (gradient (F_loc i)))
    (g : Fin n → E → Ξ → E) (D : Fin n → Measure Ξ) {σ L : ℝ} (x₀ : E) (ξ : ℕ → Ω → Ξ)
    (hξ : ∀ t, Measurable (ξ t)) (hξ_indep : iIndepFun ξ μ)
    (hξ_law : ∀ t, μ.map (ξ t) = D (periodicWorker (cycleLen_pos hτ) sched t))
    (hg_meas : ∀ i, Measurable (fun p : E × Ξ ↦ g i p.1 p.2))
    (hUnb : UnbiasedStochGrad F_loc g D) (hVar : BoundedGradVariance F_loc g D σ)
    (hF : TauCeti.HasLipschitzGrad L (weightedObj w F_loc) (gradient (weightedObj w F_loc)))
    (hbdd : BddBelow (Set.range (weightedObj w F_loc)))
    (hα_pos : 0 < cycleStepsize γ_w sched) (hα_le : cycleStepsize γ_w sched ≤ 1 / (6 * L))
    {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)⁻¹ * ∑ m ∈ Finset.range M,
        ∫ ω, ‖gradient (weightedObj w F_loc) (cycleIterate (cycleLen_pos hτ) sched γ_w
          (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m)‖ ^ 2 ∂μ ≤
      2 * optimalityGap (weightedObj w F_loc) x₀ / (cycleStepsize γ_w sched * (M : ℝ)) +
        3 * sumSqStepsize γ_w sched * L * σ ^ 2 / cycleStepsize γ_w sched +
        (2 / cycleStepsize γ_w sched ^ 2 + 3 * L / cycleStepsize γ_w sched) * (M : ℝ)⁻¹ *
          ∑ m ∈ Finset.range M, ∫ ω, ‖cycleBias (cycleLen_pos hτ) sched γ_w F_loc
            (stochGradSeq (cycleLen_pos hτ) sched g ξ ω) x₀ m‖ ^ 2 ∂μ := by
  have hdiff : ∀ i, Differentiable ℝ (F_loc i) := fun i x ↦
    ((hsmooth i).hasFDerivAt x).differentiableAt
  have hlin : ∀ i : Fin n, ∃ C M' : ℝ, ∀ x : E, ‖gradient (F_loc i) x‖ ≤ C + M' * ‖x‖ := fun i ↦
    ⟨‖gradient (F_loc i) 0‖, L_loc i, fun x ↦ by
      calc ‖gradient (F_loc i) x‖
          = ‖(gradient (F_loc i) x - gradient (F_loc i) 0) + gradient (F_loc i) 0‖ := by
            rw [sub_add_cancel]
        _ ≤ L_loc i * ‖x‖ + ‖gradient (F_loc i) 0‖ := by
            simpa only [sub_zero] using
              (norm_add_le _ _).trans (add_le_add ((hsmooth i).lipschitz x 0) le_rfl)
        _ = ‖gradient (F_loc i) 0‖ + L_loc i * ‖x‖ := add_comm _ _⟩
  exact near_stationarity_abstract_bias hτ hsched hw_sum hγ F_loc hdiff hlin g D x₀ ξ hξ
    hξ_indep hξ_law hg_meas hUnb hVar hF hbdd hα_pos hα_le hM

end Lemma8

end Papers.arxiv_2605_13434

end
