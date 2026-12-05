module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenqi Jiang, Miranda Holmes-Cerfon, "A
   modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion",
   arXiv:2606.27259v1, https://arxiv.org/abs/2606.27259. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2606_27259.SbmScheme
public import Papers.arxiv_2606_27259.StickyDiffusion
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.Filtered.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Global Weak Convergence of the Modified Euler-Maruyama Scheme for Sticky Brownian Motion

This module formalizes Section 3.3 and Appendix A.1 of Chenqi Jiang and Miranda Holmes-Cerfon,
*"A modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion"*
(`arXiv:2606.27259v1`), establishing `O(h)` global weak convergence for sticky Brownian motion
under standard Lean axioms.

## Main declarations

* `discreteTailSum`, `lem_V`, `discrete_supersolution_le`, `discrete_supersolution_le_on` —
  discrete backward equation for additive functionals of a homogeneous Markov chain and backward
  comparison against supersolutions.
* `sbmBarrierW`, `sbmBarrierExp`, `sbmFIn`, `sbmFMid`, `sbmF`, `sbmF_ge_indicator`,
  `sbmUnifRefl_barrierExp_le_of_le_half`, `sbmUnifRefl_barrierExp_le_of_ge_half`,
  `sbmUnifRefl_barrierExp_le`, `sbmBarrier_oneStep_le` — flat-linear barrier function, reflected
  uniform step estimates, and one-step Lyapunov drift bound.
* `lemma_key` — uniform `O(1)` bound on `∑_{k < N} E[X_k 1_{[0, √(3h)]}(X_k)]`.
* `sbmBackwardSol_of_isBackwardPDESolution`, `feynmanKac_eval_zero_eq`,
  `thm_global_err_cont_scheme`, `thm_global_err_cont_scheme_stickyDiffusion`,
  `sbmGlobal_benchmark_satisfiable` — global `O(h)` weak convergence relative to both backward
  PDE solutions and `IsStickyDiffusion`, plus instantiation on an explicit eigenfunction.

## Source correspondence

Formalizes Section 3.3 (Lemma `lem:V`, Lemma `lemma:key`, Theorem `thm:global_err_cont_scheme`)
and Appendix A.1 (one-step barrier estimate `eqn:wx_goal`) of
`main.tex` (`arXiv:2606.27259v1`).

## Formalization Notes

None (in the intermediate display of Appendix A.1 Case 2 for `Pe^{w(x)}`, an omitted factor `s`
on `3√(3h)` is already restored two displays later inside `(3√(3h)s - 2sx + 2)`, so the final
estimates are unaffected).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Filter NNReal Topology

namespace Papers.arxiv_2606_27259

/-! ### Section 1: Discrete Backward Equation and Supersolution Comparison -/

/-- Expected additive tail functional `U(i, x) = E_x[∑_{j=0}^{N-i-1} g(i + j, X_j)]` of a
homogeneous Markov chain with transition kernel `K`. -/
def discreteTailSum {α : Type*} [MeasurableSpace α] (K : ProbabilityTheory.Kernel α α)
    [ProbabilityTheory.IsMarkovKernel K] (g : ℕ → α → ℝ) (N i : ℕ) (x : α) : ℝ :=
  ∫ ω, (∑ j ∈ Finset.range (N - i), g (i + j) (ω j))
    ∂TauCeti.Probability.markovChainLaw (Measure.dirac x) K

/-- Definitional unfolding of `discreteTailSum`. -/
theorem discreteTailSum_def {α : Type*} [MeasurableSpace α] (K : ProbabilityTheory.Kernel α α)
    [ProbabilityTheory.IsMarkovKernel K] (g : ℕ → α → ℝ) (N i : ℕ) (x : α) :
    discreteTailSum K g N i x =
      ∫ ω, (∑ j ∈ Finset.range (N - i), g (i + j) (ω j))
        ∂TauCeti.Probability.markovChainLaw (Measure.dirac x) K := rfl

/-- At the terminal index `N`, the empty tail sum vanishes: `U(N, x) = 0`. -/
@[simp]
theorem discreteTailSum_self {α : Type*} [MeasurableSpace α] (K : ProbabilityTheory.Kernel α α)
    [ProbabilityTheory.IsMarkovKernel K] (g : ℕ → α → ℝ) (N : ℕ) (x : α) :
    discreteTailSum K g N N x = 0 := by
  simp [discreteTailSum_def]

/-- At index `0`, `discreteTailSum K g N 0 x₀` equals the total expected additive cost over
`k ∈ {0, …, N - 1}` started from `x₀`. -/
theorem discreteTailSum_zero_eq {α : Type*} [MeasurableSpace α]
    (K : ProbabilityTheory.Kernel α α) [ProbabilityTheory.IsMarkovKernel K]
    (g : ℕ → α → ℝ) (N : ℕ) (x₀ : α) :
    discreteTailSum K g N 0 x₀ =
      ∫ ω, (∑ k ∈ Finset.range N, g k (ω k))
        ∂TauCeti.Probability.markovChainLaw (Measure.dirac x₀) K := by
  simp [discreteTailSum_def]

private theorem integrable_shift_tail {α : Type*} [MeasurableSpace α]
    (K : ProbabilityTheory.Kernel α α) [ProbabilityTheory.IsMarkovKernel K]
    (g : ℕ → α → ℝ) (N : ℕ) (hg_meas : ∀ k < N, Measurable (g k))
    {i : ℕ} (hi : i < N) (x : α)
    (hg_int : ∀ j < N - i, Integrable (fun ω ↦ g (i + j) (ω j))
      (TauCeti.Probability.markovChainLaw (Measure.dirac x) K)) :
    Integrable (fun ω' : ℕ → α ↦ ∑ j ∈ Finset.range (N - (i + 1)), g ((i + 1) + j) (ω' j))
      (TauCeti.Probability.markovChainLaw (K x) K) := by
  let F : (ℕ → α) → ℝ := fun ω' ↦
    ∑ j ∈ Finset.range (N - (i + 1)), g ((i + 1) + j) (ω' j)
  have hF_meas : Measurable F := Finset.measurable_sum _ fun j hj ↦
    (hg_meas ((i + 1) + j) (by have := Finset.mem_range.mp hj; omega)).comp
      (measurable_pi_apply j)
  have hF_shift_int : Integrable (fun ω ↦ F ((TauCeti.Probability.shift α)^[1] ω))
      (TauCeti.Probability.markovChainLaw (Measure.dirac x) K) := by
    have heq : (fun ω ↦ F ((TauCeti.Probability.shift α)^[1] ω)) =
        fun ω ↦ ∑ j ∈ Finset.range (N - (i + 1)), g (i + (j + 1)) (ω (j + 1)) := by
      ext ω; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TauCeti.Probability.shift_iterate_apply]; congr 1; omega
    rw [heq]
    exact integrable_finsetSum _ fun j hj ↦
      hg_int (j + 1) (by have := Finset.mem_range.mp hj; omega)
  have hmap := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) K 1
  rw [pow_one, Measure.dirac_bind K.measurable] at hmap
  rw [← hmap]
  exact (integrable_map_measure hF_meas.aestronglyMeasurable
    (TauCeti.Probability.measurable_shift_iterate 1).aemeasurable).mpr hF_shift_int

/-- One-step tail expectation `y ↦ discreteTailSum K g N (i + 1) y` is integrable under `K x`. -/
theorem integrable_discreteTailSum_succ {α : Type*} [MeasurableSpace α]
    (K : ProbabilityTheory.Kernel α α) [ProbabilityTheory.IsMarkovKernel K]
    (g : ℕ → α → ℝ) (N : ℕ) (hg_meas : ∀ k < N, Measurable (g k))
    {i : ℕ} (hi : i < N) (x : α)
    (hg_int : ∀ j < N - i, Integrable (fun ω ↦ g (i + j) (ω j))
      (TauCeti.Probability.markovChainLaw (Measure.dirac x) K)) :
    Integrable (discreteTailSum K g N (i + 1)) (K x) := by
  have hF := integrable_shift_tail K g N hg_meas hi x hg_int
  rw [Measure.markovChainLaw_eq_comp (K x) K] at hF
  have hbind := Measure.integrable_integral_bind K.markovChainKernel.measurable hF
  have heq : (fun a ↦ ∫ ω, ∑ j ∈ Finset.range (N - (i + 1)), g (i + 1 + j) (ω j)
      ∂K.markovChainKernel a) = discreteTailSum K g N (i + 1) := by
    funext a; rw [discreteTailSum_def, K.markovChainKernel_apply]
  rwa [heq] at hbind

/-- Discrete backward equation for additive functionals of a homogeneous Markov chain: for `i < N`,
`U(i, x) = g(i, x) + ∫ y, U(i + 1, y) ∂K x`, equivalently `P U(i, x) - U(i, x) = -g(i, x)`. -/
theorem lem_V {α : Type*} [MeasurableSpace α] (K : ProbabilityTheory.Kernel α α)
    [ProbabilityTheory.IsMarkovKernel K] (g : ℕ → α → ℝ) (N : ℕ)
    (hg_meas : ∀ k < N, Measurable (g k)) {i : ℕ} (hi : i < N) (x : α)
    (hg_int : ∀ j < N - i, Integrable (fun ω ↦ g (i + j) (ω j))
      (TauCeti.Probability.markovChainLaw (Measure.dirac x) K)) :
    discreteTailSum K g N i x = g i x + ∫ y, discreteTailSum K g N (i + 1) y ∂K x := by
  let P := TauCeti.Probability.markovChainLaw (Measure.dirac x) K
  let F : (ℕ → α) → ℝ := fun ω' ↦
    ∑ j ∈ Finset.range (N - (i + 1)), g ((i + 1) + j) (ω' j)
  have hF_meas : Measurable F := Finset.measurable_sum _ fun j hj ↦
    (hg_meas ((i + 1) + j) (by have := Finset.mem_range.mp hj; omega)).comp
      (measurable_pi_apply j)
  have hsplit : (fun ω : ℕ → α ↦ ∑ j ∈ Finset.range (N - i), g (i + j) (ω j)) =
      fun ω ↦ g i (ω 0) + F ((TauCeti.Probability.shift α)^[1] ω) := by
    ext ω
    rw [show N - i = (N - (i + 1)) + 1 by omega, Finset.sum_range_succ']
    dsimp [F]; rw [add_comm, Nat.add_zero]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; omega
  have hi0 : Integrable (fun ω : ℕ → α ↦ g i (ω 0)) P :=
    hg_int 0 (by omega)
  have hF_int := integrable_shift_tail K g N hg_meas hi x hg_int
  have hmap := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) K 1
  rw [pow_one, Measure.dirac_bind K.measurable] at hmap
  have hi1 : Integrable (fun ω ↦ F ((TauCeti.Probability.shift α)^[1] ω)) P :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      (TauCeti.Probability.measurable_shift_iterate 1).aemeasurable).mp (hmap ▸ hF_int)
  have h0 : ∫ ω, g i (ω 0) ∂P = g i x := by
    have hm0 := TauCeti.Probability.markovChainLaw_map_eval_zero (Measure.dirac x) K
    have hsm := (hg_meas i hi).stronglyMeasurable
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hsm.aestronglyMeasurable, hm0,
      integral_dirac' _ _ hsm]
  have h1 : ∫ ω, F ((TauCeti.Probability.shift α)^[1] ω) ∂P =
      ∫ y, discreteTailSum K g N (i + 1) y ∂K x := by
    have hF_comp : Integrable F (K.markovChainKernel ∘ₘ K x) := by
      rwa [← Measure.markovChainLaw_eq_comp]
    rw [← integral_map (TauCeti.Probability.measurable_shift_iterate 1).aemeasurable
        hF_meas.aestronglyMeasurable, hmap, Measure.markovChainLaw_eq_comp (K x) K,
      Measure.integral_bind K.markovChainKernel.measurable.aemeasurable hF_comp]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [K.markovChainKernel_apply]; rfl
  rw [discreteTailSum_def, hsplit, integral_add hi0 hi1, h0, h1]

/-- Backward comparison principle on a `K`-invariant measurable subset `S`: any supersolution
`V` satisfying `0 ≤ V N` and `P V(i + 1) - V i ≤ -g i` on `S` dominates `discreteTailSum` on
`S` for all `i ≤ N`. -/
theorem discrete_supersolution_le_on {α : Type*} [MeasurableSpace α]
    (K : ProbabilityTheory.Kernel α α) [ProbabilityTheory.IsMarkovKernel K]
    (S : Set α) (hS : ∀ x ∈ S, ∀ᵐ y ∂K x, y ∈ S)
    (g : ℕ → α → ℝ) (N : ℕ) (hg_meas : ∀ k < N, Measurable (g k))
    (hg_int : ∀ i < N, ∀ x ∈ S, ∀ j < N - i,
      Integrable (fun ω ↦ g (i + j) (ω j))
        (TauCeti.Probability.markovChainLaw (Measure.dirac x) K))
    (V : ℕ → α → ℝ) (hVN : ∀ x ∈ S, 0 ≤ V N x)
    (hV_int : ∀ i < N, ∀ x ∈ S, Integrable (V (i + 1)) (K x))
    (hV_sub : ∀ i < N, ∀ x ∈ S, ∫ y, V (i + 1) y ∂K x - V i x ≤ -g i x) :
    ∀ i ≤ N, ∀ x ∈ S, discreteTailSum K g N i x ≤ V i x := by
  have hdiff : ∀ d ≤ N, ∀ x ∈ S, discreteTailSum K g N (N - d) x ≤ V (N - d) x := by
    intro d hd
    induction d with
    | zero =>
      intro x hx; simp only [Nat.sub_zero, discreteTailSum_self]; exact hVN x hx
    | succ d ih =>
      intro x hx
      have hd_lt : N - (d + 1) < N := Nat.sub_lt_of_pos_le (Nat.succ_pos d) hd
      have hsucc : N - (d + 1) + 1 = N - d := by omega
      have hU := lem_V K g N hg_meas hd_lt x (hg_int (N - (d + 1)) hd_lt x hx)
      have hU_int := integrable_discreteTailSum_succ K g N hg_meas hd_lt x
        (hg_int (N - (d + 1)) hd_lt x hx)
      have ih' : ∀ y ∈ S, discreteTailSum K g N (N - (d + 1) + 1) y ≤ V (N - (d + 1) + 1) y := by
        simpa only [hsucc] using ih (Nat.le_of_succ_le hd)
      have hmono : ∫ y, discreteTailSum K g N (N - (d + 1) + 1) y ∂K x ≤
          ∫ y, V (N - (d + 1) + 1) y ∂K x :=
        integral_mono_ae hU_int (hV_int (N - (d + 1)) hd_lt x hx)
          ((hS x hx).mono fun y hy ↦ ih' y hy)
      linarith [hU, hmono, hV_sub (N - (d + 1)) hd_lt x hx]
  intro i hi x hx
  have h1 := hdiff (N - i) (Nat.sub_le N i) x hx
  rwa [Nat.sub_sub_self hi] at h1

/-- Global backward comparison principle on `α`: any supersolution `V` satisfying `0 ≤ V N` and
`P V(i + 1) - V i ≤ -g i` dominates `discreteTailSum` for all `i ≤ N`. -/
theorem discrete_supersolution_le {α : Type*} [MeasurableSpace α]
    (K : ProbabilityTheory.Kernel α α) [ProbabilityTheory.IsMarkovKernel K]
    (g : ℕ → α → ℝ) (N : ℕ) (hg_meas : ∀ k < N, Measurable (g k))
    (hg_int : ∀ i < N, ∀ x : α, ∀ j < N - i,
      Integrable (fun ω ↦ g (i + j) (ω j))
        (TauCeti.Probability.markovChainLaw (Measure.dirac x) K))
    (V : ℕ → α → ℝ) (hVN : ∀ x : α, 0 ≤ V N x)
    (hV_int : ∀ i < N, ∀ x : α, Integrable (V (i + 1)) (K x))
    (hV_sub : ∀ i < N, ∀ x : α, ∫ y, V (i + 1) y ∂K x - V i x ≤ -g i x) :
    ∀ i ≤ N, ∀ x : α, discreteTailSum K g N i x ≤ V i x := fun i hi x ↦
  discrete_supersolution_le_on K Set.univ (fun _ _ ↦ ae_of_all _ fun _ ↦ trivial)
    g N hg_meas (fun i hi x _ ↦ hg_int i hi x) V (fun x _ ↦ hVN x)
    (fun i hi x _ ↦ hV_int i hi x) (fun i hi x _ ↦ hV_sub i hi x) i hi x trivial

/-! ### Section 2: Barrier Function and Appendix A.1 One-Step Estimate -/

/-- Flat-linear barrier exponent `w(x)` equal to `M` on `[0, √(3h)/2]` and decreasing linearly
with slope `-s` for `x > √(3h)/2`. -/
def sbmBarrierW (M s h x : ℝ) : ℝ :=
  if x ≤ Real.sqrt (3 * h) / 2 then M else M - s * (x - Real.sqrt (3 * h) / 2)

/-- Definitional unfolding of `sbmBarrierW`. -/
theorem sbmBarrierW_def (M s h x : ℝ) :
    sbmBarrierW M s h x =
      if x ≤ Real.sqrt (3 * h) / 2 then M else M - s * (x - Real.sqrt (3 * h) / 2) := rfl

/-- Hinge representation `w(x) = M - s * max (x - √(3h)/2) 0`. -/
theorem sbmBarrierW_eq_sub_max (M s h x : ℝ) :
    sbmBarrierW M s h x = M - s * max (x - Real.sqrt (3 * h) / 2) 0 := by
  rw [sbmBarrierW_def]
  split_ifs with hx
  · rw [max_eq_right (sub_nonpos.mpr hx)]; ring
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hx))]

/-- Continuity of `sbmBarrierW M s h` on `ℝ`. -/
theorem continuous_sbmBarrierW (M s h : ℝ) : Continuous (sbmBarrierW M s h) := by
  rw [show sbmBarrierW M s h = fun x ↦ M - s * max (x - Real.sqrt (3 * h) / 2) 0 from
    funext (sbmBarrierW_eq_sub_max M s h)]
  fun_prop

/-- Global upper bound `sbmBarrierW M s h x ≤ M` for `0 ≤ s`. -/
theorem sbmBarrierW_le (M : ℝ) {s : ℝ} (hs : 0 ≤ s) (h x : ℝ) :
    sbmBarrierW M s h x ≤ M := by
  rw [sbmBarrierW_eq_sub_max]
  linarith [mul_nonneg hs (le_max_right (x - Real.sqrt (3 * h) / 2) 0)]

/-- Linear majorant `sbmBarrierW M s h x ≤ M - s * (x - √(3h)/2)` for `0 ≤ s`. -/
theorem sbmBarrierW_le_linear (M : ℝ) {s : ℝ} (hs : 0 ≤ s) (h x : ℝ) :
    sbmBarrierW M s h x ≤ M - s * (x - Real.sqrt (3 * h) / 2) := by
  rw [sbmBarrierW_eq_sub_max]
  linarith [mul_le_mul_of_nonneg_left (le_max_left (x - Real.sqrt (3 * h) / 2) 0) hs]

/-- Exponential barrier `exp (w(x))`. -/
def sbmBarrierExp (M s h x : ℝ) : ℝ :=
  Real.exp (sbmBarrierW M s h x)

/-- Definitional unfolding of `sbmBarrierExp`. -/
theorem sbmBarrierExp_def (M s h x : ℝ) :
    sbmBarrierExp M s h x = Real.exp (sbmBarrierW M s h x) := rfl

/-- Continuity of `sbmBarrierExp M s h` on `ℝ`. -/
theorem continuous_sbmBarrierExp (M s h : ℝ) : Continuous (sbmBarrierExp M s h) :=
  Real.continuous_exp.comp (continuous_sbmBarrierW M s h)

/-- Positivity of `sbmBarrierExp`. -/
theorem sbmBarrierExp_pos (M s h x : ℝ) : 0 < sbmBarrierExp M s h x :=
  Real.exp_pos _

/-- Global upper bound `sbmBarrierExp M s h x ≤ Real.exp M` for `0 ≤ s`. -/
theorem sbmBarrierExp_le_exp (M : ℝ) {s : ℝ} (hs : 0 ≤ s) (h x : ℝ) :
    sbmBarrierExp M s h x ≤ Real.exp M :=
  Real.exp_le_exp.mpr (sbmBarrierW_le M hs h x)

/-- First-piece drift function `f_h` on `[0, √(3h)/2]` for jump probability `lam`. -/
def sbmFIn (lam s h x : ℝ) : ℝ :=
  (s / 4) * (lam / 2) * Real.sqrt (3 * h) + s * (lam * x ^ 2 / (2 * Real.sqrt (3 * h)))

/-- Definitional unfolding of `sbmFIn`. -/
theorem sbmFIn_def (lam s h x : ℝ) :
    sbmFIn lam s h x =
      (s / 4) * (lam / 2) * Real.sqrt (3 * h) + s * (lam * x ^ 2 / (2 * Real.sqrt (3 * h))) := rfl

/-- Second-piece drift function `f_h` on `[√(3h)/2, √(3h)]` (and thin strip) for jump
probability `lam`. -/
def sbmFMid (lam s h x : ℝ) : ℝ :=
  s * lam * Real.sqrt (3 * h) / 16 + s * lam * x ^ 2 / (4 * Real.sqrt (3 * h)) +
    s * lam * x / 4 + s * Real.sqrt (3 * h) / 2 - s * x

/-- Definitional unfolding of `sbmFMid`. -/
theorem sbmFMid_def (lam s h x : ℝ) :
    sbmFMid lam s h x =
      s * lam * Real.sqrt (3 * h) / 16 + s * lam * x ^ 2 / (4 * Real.sqrt (3 * h)) +
        s * lam * x / 4 + s * Real.sqrt (3 * h) / 2 - s * x := rfl

/-- Piecewise barrier drift lower bound `f_h(x)` for the SBM modified Euler-Maruyama scheme. -/
def sbmF (κ s h x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x ≤ Real.sqrt (3 * h) / 2 then sbmFIn (sbmLambda κ h x) s h x
  else if x ≤ Real.sqrt (3 * h) then sbmFMid (sbmLambda κ h x) s h x
  else 0

/-- Definitional unfolding of `sbmF`. -/
theorem sbmF_def (κ s h x : ℝ) :
    sbmF κ s h x =
      if x < 0 then 0
      else if x ≤ Real.sqrt (3 * h) / 2 then sbmFIn (sbmLambda κ h x) s h x
      else if x ≤ Real.sqrt (3 * h) then sbmFMid (sbmLambda κ h x) s h x
      else 0 := rfl

private theorem sbmKernel_first_moment_nonneg {κ h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) :
    0 ≤ -x + sbmLambda κ h x * Real.sqrt (3 * h) / 2 +
      sbmLambda κ h x * x ^ 2 / (2 * Real.sqrt (3 * h)) := by
  have hr : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < (κ / Real.sqrt (3 * h) + 1) * x ^ 2 + h + κ * Real.sqrt (3 * h) := by
    have := mul_nonneg (add_nonneg (div_nonneg hκ hr.le) zero_le_one) (sq_nonneg x)
    linarith [mul_nonneg hκ hr.le]
  rw [sbmLambda_def]
  have hid : -x + (x ^ 2 + 2 * κ * x + h) /
        ((κ / Real.sqrt (3 * h) + 1) * x ^ 2 + h + κ * Real.sqrt (3 * h)) *
        Real.sqrt (3 * h) / 2 +
      (x ^ 2 + 2 * κ * x + h) /
        ((κ / Real.sqrt (3 * h) + 1) * x ^ 2 + h + κ * Real.sqrt (3 * h)) *
        x ^ 2 / (2 * Real.sqrt (3 * h)) =
      ((x - Real.sqrt (3 * h)) ^ 2 * (x ^ 2 + h)) /
        (2 * Real.sqrt (3 * h) *
          ((κ / Real.sqrt (3 * h) + 1) * x ^ 2 + h + κ * Real.sqrt (3 * h))) := by
    field_simp [hr.ne', hden.ne']; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 3 * h)]
  rw [hid]; positivity

private theorem sbmFMid_ge_self {κ s h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hs : 16 < s)
    (hx_lo : Real.sqrt (3 * h) / 2 ≤ x) (hx_hi : x ≤ Real.sqrt (3 * h)) :
    x ≤ sbmFMid (sbmLambda κ h x) s h x := by
  let r : ℝ := Real.sqrt (3 * h)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 3 * h := Real.sq_sqrt (by positivity)
  let d : ℝ := s - 16
  let z : ℝ := x - r / 2
  let y : ℝ := r - x
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hz : 0 ≤ z := sub_nonneg.mpr hx_lo
  have hy : 0 ≤ y := sub_nonneg.mpr hx_hi
  let rD3 : ℝ := 3 * κ * x ^ 2 + 3 * r * x ^ 2 + r ^ 3 + 3 * κ * r ^ 2
  have hrD3 : 0 < rD3 := by positivity
  have hlam : sbmLambda κ h x = r * (3 * x ^ 2 + 6 * κ * x + r ^ 2) / rD3 := by
    rw [sbmLambda_def]
    have hh_eq : h = r ^ 2 / 3 := by linarith
    rw [show Real.sqrt (3 * h) = r from rfl, hh_eq]
    have hD_pos : 0 < (κ / r + 1) * x ^ 2 + r ^ 2 / 3 + κ * r := by positivity
    field_simp [hr.ne', hrD3.ne', hD_pos.ne']; ring
  have hmul : 16 * rD3 * (sbmFMid (sbmLambda κ h x) s h x - x) =
      1568 * y ^ 4 + 5600 * z * y ^ 3 + 6784 * z ^ 2 * y ^ 2 + 2560 * z ^ 3 * y +
      1296 * κ * y ^ 3 + 2784 * κ * z * y ^ 2 + 1920 * κ * z ^ 2 * y +
      112 * d * y ^ 4 + 432 * d * z * y ^ 3 + 604 * d * z ^ 2 * y ^ 2 +
      336 * d * z ^ 3 * y + 64 * d * z ^ 4 + 96 * d * κ * y ^ 3 +
      240 * d * κ * z * y ^ 2 + 216 * d * κ * z ^ 2 * y + 48 * d * κ * z ^ 3 := by
    rw [sbmFMid_def, hlam]
    change 16 * rD3 * (s * (r * (3 * x ^ 2 + 6 * κ * x + r ^ 2) / rD3) * r / 16 +
        s * (r * (3 * x ^ 2 + 6 * κ * x + r ^ 2) / rD3) * x ^ 2 / (4 * r) +
        s * (r * (3 * x ^ 2 + 6 * κ * x + r ^ 2) / rD3) * x / 4 +
        s * r / 2 - s * x - x) = _
    field_simp [hr.ne', hrD3.ne']
    have hs_eq : s = 16 + d := by dsimp [d]; ring
    have hr_eq : r = 2 * z + 2 * y := by dsimp [z, y]; ring
    have hx_eq : x = 2 * z + y := by dsimp [z, y]; ring
    rw [hs_eq, hr_eq, hx_eq]
    dsimp [rD3]; rw [hr_eq, hx_eq]; ring
  have hnonneg : 0 ≤ 16 * rD3 * (sbmFMid (sbmLambda κ h x) s h x - x) := by
    rw [hmul]; positivity
  linarith [nonneg_of_mul_nonneg_right hnonneg (by positivity : 0 < 16 * rD3)]

/-- On `[0, √(3h)]`, `sbmF κ s h x ≥ x`, and overall `x * 1_{[0, √(3h)]}(x) ≤ sbmF κ s h x` for
all `κ ≥ 0`, `h > 0`, `s > 16`, and `x ≥ 0`. -/
theorem sbmF_ge_indicator {κ s h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hs : 16 < s)
    (hx : 0 ≤ x) :
    x * (Set.Icc 0 (Real.sqrt (3 * h))).indicator 1 x ≤ sbmF κ s h x := by
  rw [sbmF_def, ite_eq_right (not_lt.mpr hx)]
  by_cases h1 : x ≤ Real.sqrt (3 * h) / 2
  · rw [ite_eq_left h1, Set.indicator_of_mem
        (⟨hx, h1.trans (half_le_self (Real.sqrt_nonneg _))⟩ :
          x ∈ Set.Icc 0 (Real.sqrt (3 * h))), Pi.one_apply, mul_one]
    have hlam := (sbmLambda_pos_of_nonneg hκ hh hx).le
    have hr := Real.sqrt_pos.mpr (by positivity : 0 < 3 * h)
    have hmom := sbmKernel_first_moment_nonneg (x := x) hκ hh
    rw [sbmFIn_def]
    have h1x : x ≤ sbmLambda κ h x * Real.sqrt (3 * h) / 2 +
        sbmLambda κ h x * x ^ 2 / (2 * Real.sqrt (3 * h)) := by linarith
    have hsq : 0 ≤ sbmLambda κ h x * x ^ 2 / (2 * Real.sqrt (3 * h)) := by positivity
    nlinarith
  · rw [ite_eq_right h1]
    by_cases h2 : x ≤ Real.sqrt (3 * h)
    · rw [ite_eq_left h2,
        Set.indicator_of_mem (⟨hx, h2⟩ : x ∈ Set.Icc 0 (Real.sqrt (3 * h))),
        Pi.one_apply, mul_one]
      exact sbmFMid_ge_self hκ hh hs (le_of_not_ge h1) h2
    · rw [ite_eq_right h2,
        Set.indicator_of_notMem (fun hm ↦ h2 hm.2 : x ∉ Set.Icc 0 (Real.sqrt (3 * h))),
        mul_zero]

/-- Uniform upper bound `0 ≤ sbmF κ s h x ≤ 2 * s * √(3h)` for `κ ≥ 0`, `h > 0`, `s > 16`, and
`x ≥ 0`. -/
theorem sbmF_bounds {κ s h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hs : 16 < s) (hx : 0 ≤ x) :
    0 ≤ sbmF κ s h x ∧ sbmF κ s h x ≤ 2 * s * Real.sqrt (3 * h) := by
  have hge := (mul_nonneg hx (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)).trans
    (sbmF_ge_indicator hκ hh hs hx)
  refine ⟨hge, ?_⟩
  have hr : 0 < Real.sqrt (3 * h) := Real.sqrt_pos.mpr (by positivity)
  have hlam0 := (sbmLambda_pos_of_nonneg hκ hh hx).le
  have hlam1 := sbmLambda_le_one_of_nonneg hκ hh hx
  have hlam_r : sbmLambda κ h x * Real.sqrt (3 * h) ≤ Real.sqrt (3 * h) :=
    mul_le_of_le_one_left hr.le hlam1
  have hsr_nn : 0 ≤ s * Real.sqrt (3 * h) := mul_nonneg (by linarith) hr.le
  rw [sbmF_def, ite_eq_right (not_lt.mpr hx)]
  by_cases h1 : x ≤ Real.sqrt (3 * h) / 2
  · rw [ite_eq_left h1, sbmFIn_def]
    have hx_le : x ≤ Real.sqrt (3 * h) := h1.trans (half_le_self hr.le)
    have hterm1 : (s / 4) * (sbmLambda κ h x / 2) * Real.sqrt (3 * h) ≤
        s * Real.sqrt (3 * h) / 8 := by nlinarith [hlam_r]
    have hterm2 : s * (sbmLambda κ h x * x ^ 2 / (2 * Real.sqrt (3 * h))) ≤
        s * Real.sqrt (3 * h) / 2 := by
      have hx2 : x ^ 2 ≤ Real.sqrt (3 * h) ^ 2 := pow_le_pow_left₀ hx hx_le 2
      have hlam_x2 : sbmLambda κ h x * x ^ 2 ≤ 1 * Real.sqrt (3 * h) ^ 2 :=
        mul_le_mul hlam1 hx2 (sq_nonneg x) zero_le_one
      have hdiv : sbmLambda κ h x * x ^ 2 / (2 * Real.sqrt (3 * h)) ≤
          Real.sqrt (3 * h) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg (Real.sqrt (3 * h))]
      nlinarith
    linarith [hterm1, hterm2, hsr_nn]
  · rw [ite_eq_right h1]
    by_cases h2 : x ≤ Real.sqrt (3 * h)
    · rw [ite_eq_left h2, sbmFMid_def]
      have hx2 : x ^ 2 ≤ Real.sqrt (3 * h) ^ 2 := pow_le_pow_left₀ hx h2 2
      have hlam_x2 : sbmLambda κ h x * x ^ 2 / (4 * Real.sqrt (3 * h)) ≤
          Real.sqrt (3 * h) / 4 := by
        have h1' : sbmLambda κ h x * x ^ 2 ≤ Real.sqrt (3 * h) ^ 2 := by
          nlinarith [sq_nonneg x]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hterm1 : s * sbmLambda κ h x * Real.sqrt (3 * h) / 16 ≤
          s * Real.sqrt (3 * h) / 16 := by
        nlinarith [hlam_r]
      have hterm2 : s * sbmLambda κ h x * x ^ 2 / (4 * Real.sqrt (3 * h)) ≤
          s * Real.sqrt (3 * h) / 4 := by
        calc s * sbmLambda κ h x * x ^ 2 / (4 * Real.sqrt (3 * h))
            = s * (sbmLambda κ h x * x ^ 2 / (4 * Real.sqrt (3 * h))) := by ring
          _ ≤ s * (Real.sqrt (3 * h) / 4) := mul_le_mul_of_nonneg_left hlam_x2 (by linarith)
          _ = s * Real.sqrt (3 * h) / 4 := by ring
      have hterm3 : s * sbmLambda κ h x * x / 4 ≤ s * Real.sqrt (3 * h) / 4 := by
        have hlam_x : sbmLambda κ h x * x ≤ Real.sqrt (3 * h) :=
          (mul_le_mul hlam1 h2 hx zero_le_one).trans_eq (one_mul _)
        nlinarith [hlam_x]
      linarith [hterm1, hterm2, hterm3, hsr_nn, show 0 ≤ s * x by positivity]
    · rw [ite_eq_right h2]; positivity

private theorem exp_neg_taylor_lower {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    1 - a + a ^ 2 / 2 - (2 / 9 : ℝ) * a ^ 3 ≤ Real.exp (-a) := by
  have hb := Real.exp_bound (x := -a) (by rwa [abs_neg, abs_of_nonneg ha0]) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hb
  have h1 := (abs_sub_le_iff.mp hb).2
  rw [abs_neg, abs_of_nonneg ha0] at h1
  norm_num at h1; linarith

private theorem exp_taylor_upper {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + (2 / 9 : ℝ) * u ^ 3 := by
  have hb := Real.exp_bound' hu0 hu1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hb
  norm_num at hb; linarith

private theorem integral_exp_affine {c d a b : ℝ} (hc : c ≠ 0) :
    ∫ z in a..b, Real.exp (c * z + d) =
      (Real.exp (c * b + d) - Real.exp (c * a + d)) / c := by
  have hder : ∀ z ∈ uIcc a b,
      HasDerivAt (fun w ↦ Real.exp (c * w + d) / c) (Real.exp (c * z + d)) z := fun z _ ↦ by
    have h1 := (((hasDerivAt_id z).const_mul c).add_const d).exp.div_const c
    refine h1.congr_deriv ?_
    simp only [id_eq, mul_one]; field_simp [hc]
  have hint : IntervalIntegrable (fun z ↦ Real.exp (c * z + d)) volume a b :=
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).add continuous_const)
      ).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]; ring

private theorem integrable_sbmBarrierExp_sbmKernel {κ M s h x : ℝ}
    (hκ : 0 ≤ κ) (hh : 0 < h) (hs : 0 ≤ s) :
    Integrable (sbmBarrierExp M s h) (sbmKernel κ h x) := by
  have _ := isMarkovKernel_sbmKernel hκ hh
  exact Integrable.mono' (integrable_const (Real.exp M))
    (continuous_sbmBarrierExp M s h).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (sbmBarrierExp_pos M s h y)]
      exact sbmBarrierExp_le_exp M hs h y)

private theorem integral_sbmBarrierExp_right {M s h x : ℝ} (hs : 0 < s)
    (hx_le : Real.sqrt (3 * h) / 2 - x ≤ Real.sqrt (3 * h)) :
    ∫ z in (Real.sqrt (3 * h) / 2 - x)..Real.sqrt (3 * h), sbmBarrierExp M s h |x + z| =
      Real.exp M * ((1 - Real.exp (-s * (Real.sqrt (3 * h) / 2 + x))) / s) := by
  let r : ℝ := Real.sqrt (3 * h)
  have heq : Set.EqOn (fun z ↦ sbmBarrierExp M s h |x + z|)
      (fun z ↦ Real.exp ((-s) * z + (M - s * x + s * r / 2))) (uIcc (r / 2 - x) r) := by
    intro z hz
    rw [uIcc_of_le hx_le] at hz
    have hpos : r / 2 ≤ x + z := by linarith [hz.1]
    have habs : |x + z| = x + z := abs_of_nonneg (by linarith [Real.sqrt_nonneg (3 * h)])
    dsimp only
    rw [sbmBarrierExp_def, sbmBarrierW_def, habs]
    rcases eq_or_lt_of_le hpos with h_eq | h_lt
    · rw [← h_eq, ite_eq_left le_rfl]; congr 1
      calc M = M + s * (r / 2 - (x + z)) := by rw [h_eq]; ring
        _ = -s * z + (M - s * x + s * r / 2) := by ring
    · rw [ite_eq_right (not_le.mpr h_lt)]; congr 1; ring
  rw [intervalIntegral.integral_congr heq, integral_exp_affine (neg_ne_zero.mpr hs.ne')]
  have htop : Real.exp ((-s) * r + (M - s * x + s * r / 2)) =
      Real.exp M * Real.exp (-s * (r / 2 + x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hbot : Real.exp ((-s) * (r / 2 - x) + (M - s * x + s * r / 2)) = Real.exp M := by
    congr 1; ring
  rw [htop, hbot]; ring

/-- Exact formula for `∫ z, exp(w(|x + z|)) ∂unifStep h` when `0 ≤ x ≤ √(3h) / 2`. -/
theorem integral_unifStep_sbmBarrierExp_of_le_half {M s h x : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hx0 : 0 ≤ x) (hx : x ≤ Real.sqrt (3 * h) / 2) :
    ∫ z, sbmBarrierExp M s h |x + z| ∂unifStep h =
      Real.exp M * (1 / 2 + (2 - Real.exp (-s * (Real.sqrt (3 * h) / 2 - x)) -
        Real.exp (-s * (Real.sqrt (3 * h) / 2 + x))) / (2 * Real.sqrt (3 * h) * s)) := by
  let r : ℝ := Real.sqrt (3 * h)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hcont : Continuous (fun z ↦ sbmBarrierExp M s h |x + z|) :=
    (continuous_sbmBarrierExp M s h).comp (continuous_abs.comp (continuous_const.add continuous_id))
  have h1 : ∫ z in (-r)..(-r / 2 - x), sbmBarrierExp M s h |x + z| =
      Real.exp M * ((1 - Real.exp (-s * (r / 2 - x))) / s) := by
    have heq : Set.EqOn (fun z ↦ sbmBarrierExp M s h |x + z|)
        (fun z ↦ Real.exp (s * z + (M + s * x + s * r / 2))) (uIcc (-r) (-r / 2 - x)) := by
      intro z hz
      rw [uIcc_of_le (by linarith : -r ≤ -r / 2 - x)] at hz
      have hneg : x + z ≤ -r / 2 := by linarith [hz.2]
      have habs : |x + z| = -(x + z) := abs_of_nonpos (by linarith)
      dsimp only
      rw [sbmBarrierExp_def, sbmBarrierW_def, habs]
      rcases eq_or_lt_of_le hneg with h_eq | h_lt
      · have heq2 : -(x + z) = r / 2 := by linarith
        rw [heq2, ite_eq_left le_rfl]
        congr 1
        calc M = M + s * (x + z + r / 2) := by rw [h_eq]; ring
          _ = s * z + (M + s * x + s * r / 2) := by ring
      · have hnot : ¬ -(x + z) ≤ r / 2 := by linarith
        rw [ite_eq_right hnot]; congr 1; ring
    rw [intervalIntegral.integral_congr heq, integral_exp_affine hs.ne']
    have htop : Real.exp (s * (-r / 2 - x) + (M + s * x + s * r / 2)) = Real.exp M := by
      congr 1; ring
    have hbot : Real.exp (s * (-r) + (M + s * x + s * r / 2)) =
        Real.exp M * Real.exp (-s * (r / 2 - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [htop, hbot]; ring
  have h2 : ∫ z in (-r / 2 - x)..(r / 2 - x), sbmBarrierExp M s h |x + z| = r * Real.exp M := by
    have heq : Set.EqOn (fun z ↦ sbmBarrierExp M s h |x + z|) (fun _ ↦ Real.exp M)
        (uIcc (-r / 2 - x) (r / 2 - x)) := by
      intro z hz
      rw [uIcc_of_le (by linarith : -r / 2 - x ≤ r / 2 - x)] at hz
      have habs : |x + z| ≤ r / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      dsimp only
      rw [sbmBarrierExp_def, sbmBarrierW_def, ite_eq_left habs]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h3 := integral_sbmBarrierExp_right (M := M) (h := h) (x := x) hs (by linarith)
  rw [integral_unifStep hh, smul_eq_mul]
  change (2 * r)⁻¹ * ∫ z in (-r)..r, sbmBarrierExp M s h |x + z| = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-r) (r / 2 - x)) (hcont.intervalIntegrable (r / 2 - x) r),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-r) (-r / 2 - x))
      (hcont.intervalIntegrable (-r / 2 - x) (r / 2 - x)),
    h1, h2, h3]
  field_simp [hr.ne', hs.ne']; ring

/-- Exact formula for `∫ z, exp(w(|x + z|)) ∂unifStep h` on `√(3h) / 2 ≤ x ≤ 3 * √(3h) / 2`. -/
theorem integral_unifStep_sbmBarrierExp_of_ge_half {M s h x : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hx_lo : Real.sqrt (3 * h) / 2 ≤ x) (hx_hi : x ≤ 3 * Real.sqrt (3 * h) / 2) :
    ∫ z, sbmBarrierExp M s h |x + z| ∂unifStep h =
      Real.exp M * ((3 * Real.sqrt (3 * h) * s - 2 * s * x + 2 -
        2 * Real.exp (-s * (Real.sqrt (3 * h) / 2 + x))) / (4 * Real.sqrt (3 * h) * s)) := by
  let r : ℝ := Real.sqrt (3 * h)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hcont : Continuous (fun z ↦ sbmBarrierExp M s h |x + z|) :=
    (continuous_sbmBarrierExp M s h).comp (continuous_abs.comp (continuous_const.add continuous_id))
  have h1 : ∫ z in (-r)..(r / 2 - x), sbmBarrierExp M s h |x + z| =
      (3 * r / 2 - x) * Real.exp M := by
    have heq : Set.EqOn (fun z ↦ sbmBarrierExp M s h |x + z|) (fun _ ↦ Real.exp M)
        (uIcc (-r) (r / 2 - x)) := by
      intro z hz
      rw [uIcc_of_le (by linarith : -r ≤ r / 2 - x)] at hz
      have habs : |x + z| ≤ r / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      dsimp only
      rw [sbmBarrierExp_def, sbmBarrierW_def, ite_eq_left habs]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h2 := integral_sbmBarrierExp_right (M := M) (h := h) (x := x) hs (by linarith)
  rw [integral_unifStep hh, smul_eq_mul]
  change (2 * r)⁻¹ * ∫ z in (-r)..r, sbmBarrierExp M s h |x + z| = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-r) (r / 2 - x)) (hcont.intervalIntegrable (r / 2 - x) r),
    h1, h2]
  field_simp [hr.ne', hs.ne']; ring

/-- Reflected convex-combination barrier bound on `[0, √(3h)/2]` for any weight `lam ∈ [0, 1]`. -/
theorem sbmUnifRefl_barrierExp_le_of_le_half {M s h lam x : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hsr : s * Real.sqrt (3 * h) ≤ 1) (hlam : lam ∈ Set.Icc 0 1)
    (hx : x ∈ Set.Icc 0 (Real.sqrt (3 * h) / 2)) :
    lam * ∫ z, sbmBarrierExp M s h |x + z| ∂unifStep h +
        (1 - lam) * sbmBarrierExp M s h 0 ≤
      sbmBarrierExp M s h x * (1 - sbmFIn lam s h x + 4 * s ^ 2 * h) := by
  let r : ℝ := Real.sqrt (3 * h)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 3 * h := Real.sq_sqrt (by positivity)
  have hw0 : sbmBarrierExp M s h 0 = Real.exp M := by
    rw [sbmBarrierExp_def, sbmBarrierW_def, ite_eq_left (by positivity)]
  have hwx : sbmBarrierExp M s h x = Real.exp M := by
    rw [sbmBarrierExp_def, sbmBarrierW_def, ite_eq_left hx.2]
  rw [integral_unifStep_sbmBarrierExp_of_le_half hh hs hx.1 hx.2, hw0, hwx]
  have ham0 : 0 ≤ s * (r / 2 - x) := by nlinarith [hx.2]
  have ham1 : s * (r / 2 - x) ≤ 1 := by nlinarith [hx.1]
  have hap0 : 0 ≤ s * (r / 2 + x) := by nlinarith [hx.1, hr]
  have hap1 : s * (r / 2 + x) ≤ 1 := by nlinarith [hx.2]
  have hem' :
      1 - s * (r / 2 - x) + (s * (r / 2 - x)) ^ 2 / 2 - (2 / 9 : ℝ) * (s * (r / 2 - x)) ^ 3 ≤
        Real.exp (-s * (r / 2 - x)) := by
    simpa only [neg_mul] using exp_neg_taylor_lower ham0 ham1
  have hep' :
      1 - s * (r / 2 + x) + (s * (r / 2 + x)) ^ 2 / 2 - (2 / 9 : ℝ) * (s * (r / 2 + x)) ^ 3 ≤
        Real.exp (-s * (r / 2 + x)) := by
    simpa only [neg_mul] using exp_neg_taylor_lower hap0 hap1
  have hcub1 : (s * (r / 2 - x)) ^ 3 ≤ (s * r) ^ 3 :=
    pow_le_pow_left₀ ham0 (by nlinarith [hx.1]) 3
  have hcub2 : (s * (r / 2 + x)) ^ 3 ≤ (s * r) ^ 3 :=
    pow_le_pow_left₀ hap0 (by nlinarith [hx.2]) 3
  have hsq : (s * (r / 2 - x)) ^ 2 / 2 + (s * (r / 2 + x)) ^ 2 / 2 =
      s ^ 2 * (r ^ 2 / 4 + x ^ 2) := by ring
  have hlin : s * (r / 2 - x) + s * (r / 2 + x) = r * s := by ring
  have hfrac : 1 / 2 + (2 - Real.exp (-s * (r / 2 - x)) - Real.exp (-s * (r / 2 + x))) /
      (2 * r * s) - 1 ≤ -(sbmFIn 1 s h x) + (2 / 3 : ℝ) * s ^ 2 * h := by
    have hnum : 2 - Real.exp (-s * (r / 2 - x)) - Real.exp (-s * (r / 2 + x)) - r * s ≤
        -s ^ 2 * (r ^ 2 / 4 + x ^ 2) + (4 / 9 : ℝ) * (s * r) ^ 3 := by
      linarith only [hem', hep', hcub1, hcub2, hsq, hlin]
    have hdiv : (2 - Real.exp (-s * (r / 2 - x)) - Real.exp (-s * (r / 2 + x)) - r * s) /
        (2 * r * s) ≤ (-s ^ 2 * (r ^ 2 / 4 + x ^ 2) + (4 / 9 : ℝ) * (s * r) ^ 3) / (2 * r * s) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have h1 : 1 / 2 + (2 - Real.exp (-s * (r / 2 - x)) - Real.exp (-s * (r / 2 + x))) /
        (2 * r * s) - 1 =
        (2 - Real.exp (-s * (r / 2 - x)) - Real.exp (-s * (r / 2 + x)) - r * s) / (2 * r * s) := by
      field_simp [hr.ne', hs.ne']; ring
    have h2 : (-s ^ 2 * (r ^ 2 / 4 + x ^ 2) + (4 / 9 : ℝ) * (s * r) ^ 3) / (2 * r * s) =
        -(sbmFIn 1 s h x) + (2 / 3 : ℝ) * s ^ 2 * h := by
      rw [sbmFIn_def]; change _ = -((s / 4) * (1 / 2) * r + s * (1 * x ^ 2 / (2 * r))) + _
      field_simp [hr.ne', hs.ne']
      rw [show r ^ 3 = r ^ 2 * r by ring, hr2]; ring
    linarith only [hdiv, h1, h2]
  have hF_eq : sbmFIn lam s h x = lam * sbmFIn 1 s h x := by
    rw [sbmFIn_def, sbmFIn_def]; ring
  have hcomb : lam * (1 / 2 + (2 - Real.exp (-s * (r / 2 - x)) -
      Real.exp (-s * (r / 2 + x))) / (2 * r * s)) + (1 - lam) ≤
      1 - sbmFIn lam s h x + 4 * s ^ 2 * h := by
    have hm := mul_le_mul_of_nonneg_left hfrac hlam.1
    have hlam_s2h : lam * ((2 / 3 : ℝ) * s ^ 2 * h) ≤ 4 * s ^ 2 * h := by
      have : lam * ((2 / 3 : ℝ) * s ^ 2 * h) ≤ 1 * ((2 / 3 : ℝ) * s ^ 2 * h) :=
        mul_le_mul_of_nonneg_right hlam.2 (by positivity)
      linarith only [this, show 0 ≤ s ^ 2 * h from by positivity]
    rw [hF_eq]
    linarith only [hm, hlam_s2h]
  have hexp_pos := (Real.exp_pos M).le
  calc lam * (Real.exp M * (1 / 2 + (2 - Real.exp (-s * (r / 2 - x)) -
          Real.exp (-s * (r / 2 + x))) / (2 * r * s))) + (1 - lam) * Real.exp M
      = Real.exp M * (lam * (1 / 2 + (2 - Real.exp (-s * (r / 2 - x)) -
          Real.exp (-s * (r / 2 + x))) / (2 * r * s)) + (1 - lam)) := by ring
    _ ≤ Real.exp M * (1 - sbmFIn lam s h x + 4 * s ^ 2 * h) :=
        mul_le_mul_of_nonneg_left hcomb hexp_pos

/-- Reflected convex-combination barrier bound on `[√(3h)/2, 3 * √(3h)/2]` for any weight
`lam ∈ [0, 1]`, covering both the boundary-layer half-interval `[√(3h)/2, √(3h)]` and the exterior
strip `[√(3h), 3√(3h)/2]` (`lam = 1`). -/
theorem sbmUnifRefl_barrierExp_le_of_ge_half {M s h lam x : ℝ} (hh : 0 < h) (hs : 0 < s)
    (hsr : s * Real.sqrt (3 * h) ≤ 1) (hlam : lam ∈ Set.Icc 0 1)
    (hx : x ∈ Set.Icc (Real.sqrt (3 * h) / 2) (3 * Real.sqrt (3 * h) / 2)) :
    lam * ∫ z, sbmBarrierExp M s h |x + z| ∂unifStep h +
        (1 - lam) * sbmBarrierExp M s h 0 ≤
      sbmBarrierExp M s h x * (1 - sbmFMid lam s h x + 4 * s ^ 2 * h) := by
  let r : ℝ := Real.sqrt (3 * h)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = 3 * h := Real.sq_sqrt (by positivity)
  have hw0 : sbmBarrierExp M s h 0 = Real.exp M := by
    rw [sbmBarrierExp_def, sbmBarrierW_def, ite_eq_left (by positivity)]
  let u : ℝ := s * (x - r / 2)
  have hwx : Real.exp M = sbmBarrierExp M s h x * Real.exp u := by
    rw [sbmBarrierExp_def, sbmBarrierW_def]
    rcases eq_or_lt_of_le hx.1 with h_eq | h_lt
    · have hle : x ≤ Real.sqrt (3 * h) / 2 := h_eq.ge
      rw [ite_eq_left hle]
      have hu0 : u = 0 := by dsimp [u]; rw [← h_eq]; change s * (r / 2 - r / 2) = 0; ring
      rw [hu0, Real.exp_zero, mul_one]
    · rw [ite_eq_right (not_le.mpr h_lt), ← Real.exp_add]
      congr 1; dsimp [u]; ring
  rw [integral_unifStep_sbmBarrierExp_of_ge_half hh hs hx.1 hx.2, hw0]
  have hu0 : 0 ≤ u := mul_nonneg hs.le (sub_nonneg.mpr hx.1)
  have hu1 : u ≤ s * r := by dsimp [u]; nlinarith [hx.2]
  have hu1' : u ≤ 1 := hu1.trans hsr
  have heu := exp_taylor_upper hu0 hu1'
  have hesr := exp_neg_taylor_lower (mul_nonneg hs.le hr.le) hsr
  have hcoeff_nn : 0 ≤ 3 * r * s - 2 * s * x + 2 := by nlinarith [hx.2]
  have hcoeff_ub : 3 * r * s - 2 * s * x ≤ 2 * s * r := by nlinarith [hx.1]
  have hcoeff_ub2 : 3 * r * s - 2 * s * x + 2 ≤ 4 := by nlinarith [hx.1, hsr]
  have hu2_le : u ^ 2 ≤ (s * r) ^ 2 := pow_le_pow_left₀ hu0 hu1 2
  have hu3_le : u ^ 3 ≤ (s * r) ^ 3 := pow_le_pow_left₀ hu0 hu1 3
  have hA_expr : (3 * r * s - 2 * s * x + 2) * Real.exp u - 2 * Real.exp (u - s * (r / 2 + x)) -
      4 * r * s = (3 * r * s - 2 * s * x + 2) * Real.exp u - 2 * Real.exp (-(s * r)) -
      4 * r * s := by
    rw [show u - s * (r / 2 + x) = -(s * r) by dsimp [u]; ring]
  have hA_poly : (3 * r * s - 2 * s * x + 2) * (1 + u + u ^ 2 / 2 + (2 / 9 : ℝ) * u ^ 3) -
      2 * (1 - s * r + (s * r) ^ 2 / 2 - (2 / 9 : ℝ) * (s * r) ^ 3) - 4 * r * s =
      s ^ 2 * (3 * r * x - 9 / 4 * r ^ 2 - x ^ 2) +
        (3 * r * s - 2 * s * x) * (u ^ 2 / 2) +
        (3 * r * s - 2 * s * x + 2) * ((2 / 9 : ℝ) * u ^ 3) + (4 / 9 : ℝ) * (s * r) ^ 3 := by
    dsimp [u]; ring
  have hA_rem1 : (3 * r * s - 2 * s * x) * (u ^ 2 / 2) ≤ s ^ 3 * r ^ 3 := by
    have h1 : (3 * r * s - 2 * s * x) * (u ^ 2 / 2) ≤ (2 * s * r) * ((s * r) ^ 2 / 2) := by
      gcongr
    linarith only [h1, show 2 * s * r * ((s * r) ^ 2 / 2) = s ^ 3 * r ^ 3 by ring]
  have hA_rem2 : (3 * r * s - 2 * s * x + 2) * ((2 / 9 : ℝ) * u ^ 3) ≤
      (8 / 9 : ℝ) * (s * r) ^ 3 := by
    have h1 : (3 * r * s - 2 * s * x + 2) * ((2 / 9 : ℝ) * u ^ 3) ≤
        4 * ((2 / 9 : ℝ) * (s * r) ^ 3) := by gcongr
    linarith only [h1, show 4 * ((2 / 9 : ℝ) * (s * r) ^ 3) = (8 / 9 : ℝ) * (s * r) ^ 3 by ring]
  have hA_bnd : ((3 * r * s - 2 * s * x + 2) * Real.exp u -
      2 * Real.exp (u - s * (r / 2 + x)) - 4 * r * s) / (4 * r * s) ≤
      (3 * s * x / 4 - 9 * s * r / 16 - s * x ^ 2 / (4 * r)) + (7 / 4 : ℝ) * s ^ 2 * h := by
    have hstep1 : (3 * r * s - 2 * s * x + 2) * Real.exp u - 2 * Real.exp (-(s * r)) - 4 * r * s ≤
        s ^ 2 * (3 * r * x - 9 / 4 * r ^ 2 - x ^ 2) + (7 / 3 : ℝ) * (s * r) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left heu hcoeff_nn
      linarith only [hm, hesr, hA_poly, hA_rem1, hA_rem2]
    rw [hA_expr]
    have hdiv := div_le_div_of_nonneg_right hstep1 (by positivity : 0 ≤ 4 * r * s)
    refine hdiv.trans_eq ?_
    field_simp [hr.ne', hs.ne']
    rw [show r ^ 3 = r ^ 2 * r by ring, hr2]; ring
  have hB_bnd : (1 - lam) * (Real.exp u - 1) ≤
      (1 - lam) * u + (13 / 6 : ℝ) * s ^ 2 * h := by
    have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
    have hu_rem : u ^ 2 / 2 + (2 / 9 : ℝ) * u ^ 3 ≤ (13 / 18 : ℝ) * (s * r) ^ 2 := by
      have h3 : u ^ 3 ≤ (s * r) ^ 2 := by
        calc u ^ 3 = u ^ 2 * u := by ring
          _ ≤ (s * r) ^ 2 * 1 := mul_le_mul hu2_le hu1' hu0 (by positivity)
          _ = (s * r) ^ 2 := mul_one _
      linarith only [hu2_le, h3]
    have hsub : Real.exp u - 1 ≤ u + (13 / 18 : ℝ) * (s * r) ^ 2 := by linarith only [heu, hu_rem]
    have hm := mul_le_mul_of_nonneg_left hsub h1lam
    have hrem : (1 - lam) * ((13 / 18 : ℝ) * (s * r) ^ 2) ≤ (13 / 6 : ℝ) * s ^ 2 * h := by
      have hh_sr : (13 / 18 : ℝ) * (s * r) ^ 2 = (13 / 6 : ℝ) * s ^ 2 * h := by
        rw [show (s * r) ^ 2 = s ^ 2 * r ^ 2 by ring, hr2]; ring
      rw [hh_sr]
      exact mul_le_of_le_one_left (by positivity) (by linarith [hlam.1])
    linarith only [hm, hrem]
  have htot : lam * (((3 * r * s - 2 * s * x + 2) * Real.exp u -
      2 * Real.exp (u - s * (r / 2 + x)) - 4 * r * s) / (4 * r * s)) +
      (1 - lam) * (Real.exp u - 1) ≤ -sbmFMid lam s h x + 4 * s ^ 2 * h := by
    have hmA := mul_le_mul_of_nonneg_left hA_bnd hlam.1
    have hmid_eq : lam * (3 * s * x / 4 - 9 * s * r / 16 - s * x ^ 2 / (4 * r)) +
        (1 - lam) * u = -sbmFMid lam s h x := by
      rw [sbmFMid_def]; dsimp [u]; change _ = -(s * lam * r / 16 + s * lam * x ^ 2 / (4 * r) +
        s * lam * x / 4 + s * r / 2 - s * x)
      ring
    have hlam_s2h : lam * ((7 / 4 : ℝ) * s ^ 2 * h) ≤ (7 / 4 : ℝ) * s ^ 2 * h :=
      mul_le_of_le_one_left (by positivity) hlam.2
    linarith only [hmA, hB_bnd, hmid_eq, hlam_s2h, show (0 : ℝ) ≤ s ^ 2 * h from by positivity]
  have hrewrite : lam * (Real.exp M * ((3 * r * s - 2 * s * x + 2 -
      2 * Real.exp (-s * (r / 2 + x))) / (4 * r * s))) + (1 - lam) * Real.exp M =
      sbmBarrierExp M s h x * (1 + lam * (((3 * r * s - 2 * s * x + 2) * Real.exp u -
        2 * Real.exp (u - s * (r / 2 + x)) - 4 * r * s) / (4 * r * s)) +
        (1 - lam) * (Real.exp u - 1)) := by
    rw [hwx]
    have hexp_mul : Real.exp u * Real.exp (-s * (r / 2 + x)) =
        Real.exp (u - s * (r / 2 + x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hexp_mul]; field_simp [hr.ne', hs.ne']; ring
  rw [hrewrite]
  exact mul_le_mul_of_nonneg_left (by linarith only [htot]) (sbmBarrierExp_pos M s h x).le

/-- Combined boundary-layer reflected-step barrier estimate on `[0, √(3h)]` using `sbmLambda`. -/
theorem sbmUnifRefl_barrierExp_le {κ M s h x : ℝ} (hκ : 0 ≤ κ) (hh : 0 < h) (hs : 0 < s)
    (hsr : s * Real.sqrt (3 * h) ≤ 1) (hx : x ∈ Set.Icc 0 (Real.sqrt (3 * h))) :
    sbmLambda κ h x * ∫ z, sbmBarrierExp M s h |x + z| ∂unifStep h +
        (1 - sbmLambda κ h x) * sbmBarrierExp M s h 0 ≤
      sbmBarrierExp M s h x * (1 - sbmF κ s h x + 4 * s ^ 2 * h) := by
  have hlam : sbmLambda κ h x ∈ Set.Icc 0 1 :=
    ⟨(sbmLambda_pos_of_nonneg hκ hh hx.1).le, sbmLambda_le_one_of_nonneg hκ hh hx.1⟩
  rw [sbmF_def, ite_eq_right (not_lt.mpr hx.1)]
  by_cases h1 : x ≤ Real.sqrt (3 * h) / 2
  · rw [ite_eq_left h1]
    exact sbmUnifRefl_barrierExp_le_of_le_half hh hs hsr hlam ⟨hx.1, h1⟩
  · rw [ite_eq_right h1, ite_eq_left hx.2]
    exact sbmUnifRefl_barrierExp_le_of_ge_half hh hs hsr hlam
      ⟨le_of_not_ge h1, hx.2.trans (by linarith [Real.sqrt_nonneg (3 * h)])⟩

/-- One-step exponential barrier estimate for the SBM kernel on `[0, ∞)`:
for any `M : ℝ` and `s > 16`, there exist `C₁ > 0` and `δ > 0` (depending only on `s`) such that
`P e^{w(x)} ≤ e^{w(x)} (1 - f_h(x) + C₁ h)` for all `κ ≥ 0`, `0 < h < δ`, and `x ≥ 0`. -/
theorem sbmBarrier_oneStep_le (M : ℝ) {s : ℝ} (hs : 16 < s) :
    ∃ C₁ > 0, ∃ δ > 0, ∀ {κ : ℝ}, 0 ≤ κ → ∀ {h : ℝ}, 0 < h → h < δ → ∀ {x : ℝ}, 0 ≤ x →
      ∫ y, sbmBarrierExp M s h y ∂sbmKernel κ h x ≤
        sbmBarrierExp M s h x * (1 - sbmF κ s h x + C₁ * h) := by
  have hs_pos : 0 < s := by linarith
  refine ⟨4 * s ^ 2, by positivity, 1 / (3 * s ^ 2), by positivity,
    fun {κ} hκ {h} hh hδ {x} hx ↦ ?_⟩
  have hsr2 : (s * Real.sqrt (3 * h)) ^ 2 ≤ 1 := by
    calc (s * Real.sqrt (3 * h)) ^ 2 = s ^ 2 * Real.sqrt (3 * h) ^ 2 := by ring
      _ = 3 * s ^ 2 * h := by rw [Real.sq_sqrt (by positivity)]; ring
      _ ≤ 3 * s ^ 2 * (1 / (3 * s ^ 2)) := by gcongr
      _ = 1 := by field_simp [hs_pos.ne']
  have hsr : s * Real.sqrt (3 * h) ≤ 1 := by
    nlinarith [mul_nonneg hs_pos.le (Real.sqrt_nonneg (3 * h))]
  by_cases hxb : x ≤ Real.sqrt (3 * h)
  · rw [integral_sbmKernel_of_le hκ hh hx hxb (continuous_sbmBarrierExp M s h).continuousOn,
      smul_eq_mul, ← integral_unifStep hh]
    exact sbmUnifRefl_barrierExp_le hκ hh hs_pos hsr ⟨hx, hxb⟩
  · have hxgt : Real.sqrt (3 * h) < x := lt_of_not_ge hxb
    have hF0 : sbmF κ s h x = 0 := by
      rw [sbmF_def, ite_eq_right (not_lt.mpr hx),
        ite_eq_right (not_le.mpr (by linarith [Real.sqrt_nonneg (3 * h)])),
        ite_eq_right hxb]
    rw [hF0, sub_zero, integral_sbmKernel_of_gt hh hxgt
        (continuous_sbmBarrierExp M s h).continuousOn,
      ← integral_unifStep hh]
    have h_pt : ∀ z ∈ Set.Icc (-Real.sqrt (3 * h)) (Real.sqrt (3 * h)),
        sbmBarrierExp M s h (x + z) ≤ sbmBarrierExp M s h x * (1 - s * z + s ^ 2 * z ^ 2) := by
      intro z hz
      have hwx : sbmBarrierW M s h x = M - s * (x - Real.sqrt (3 * h) / 2) := by
        rw [sbmBarrierW_def, ite_eq_right (not_le.mpr (by linarith [Real.sqrt_nonneg (3 * h)]))]
      have hw_le : sbmBarrierW M s h (x + z) ≤ sbmBarrierW M s h x - s * z := by
        calc sbmBarrierW M s h (x + z) ≤ M - s * ((x + z) - Real.sqrt (3 * h) / 2) :=
              sbmBarrierW_le_linear M hs_pos.le h (x + z)
          _ = (M - s * (x - Real.sqrt (3 * h) / 2)) - s * z := by ring
          _ = sbmBarrierW M s h x - s * z := by rw [hwx]
      have hexp1 : sbmBarrierExp M s h (x + z) ≤
          sbmBarrierExp M s h x * Real.exp (-s * z) := by
        rw [sbmBarrierExp_def, sbmBarrierExp_def, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hsz : |-s * z| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_pos hs_pos]
        exact (mul_le_mul_of_nonneg_left (abs_le.mpr hz) hs_pos.le).trans hsr
      have hexp2 : Real.exp (-s * z) ≤ 1 - s * z + s ^ 2 * z ^ 2 := by
        have hb := Real.abs_exp_sub_one_sub_id_le hsz
        linarith [(abs_sub_le_iff.mp hb).1, show (-s * z) ^ 2 = s ^ 2 * z ^ 2 by ring]
      exact hexp1.trans (mul_le_mul_of_nonneg_left hexp2 (sbmBarrierExp_pos M s h x).le)
    have hint_lhs : Integrable (fun z ↦ sbmBarrierExp M s h (x + z)) (unifStep h) :=
      integrable_unifStep_of_continuousOn _
        ((continuous_sbmBarrierExp M s h).comp (continuous_const.add continuous_id)).continuousOn
    have hint_rhs : Integrable (fun z ↦ sbmBarrierExp M s h x * (1 - s * z + s ^ 2 * z ^ 2))
        (unifStep h) := integrable_unifStep_of_continuousOn _ (by fun_prop)
    have hmono := integral_mono_ae hint_lhs hint_rhs ((ae_mem_Icc_unifStep hh).mono h_pt)
    have _ := isProbabilityMeasure_unifStep hh
    have hi1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (unifStep h) := integrable_const _
    have hiz : Integrable (fun z : ℝ ↦ s * z) (unifStep h) :=
      integrable_unifStep_of_continuousOn _ (by fun_prop)
    have hiz2 : Integrable (fun z : ℝ ↦ s ^ 2 * z ^ 2) (unifStep h) :=
      integrable_unifStep_of_continuousOn _ (by fun_prop)
    have hrhs_val : ∫ z, sbmBarrierExp M s h x * (1 - s * z + s ^ 2 * z ^ 2) ∂unifStep h =
        sbmBarrierExp M s h x * (1 + s ^ 2 * h) := by
      rw [integral_const_mul,
        integral_add (f := fun z ↦ 1 - s * z) (g := fun z ↦ s ^ 2 * z ^ 2)
          (hi1.sub hiz) hiz2,
        integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun z ↦ s * z) hi1 hiz,
        integral_const_mul, integral_const_mul, unifStep_moment_one hh, unifStep_moment_two hh]
      simp [Measure.real]
    rw [hrhs_val] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (by nlinarith [hh.le, sq_nonneg s])
      (sbmBarrierExp_pos M s h x).le)

/-! ### Section 3: Key Boundary-Layer Occupation Estimate (`lemma_key`) -/

/-- Boundary-layer occupation bound: for `κ > 0` and `T > 0`, there exist `δ > 0` and `C > 0`
independent of `x₀ ≥ 0`, `N`, and `h` such that for all `0 < h < δ` with `N * h = T`,
`∑_{k < N} E[X_k * 1_{[0, √(3h)]}(X_k)] < C`. -/
theorem lemma_key {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T) :
    ∃ δ > 0, ∃ C > 0, ∀ {x₀ : ℝ}, 0 ≤ x₀ → ∀ {N : ℕ} {h : ℝ} (hh : 0 < h), h < δ →
      (N : ℝ) * h = T →
      ∑ k ∈ Finset.range N,
        ∫ ω, ω k * (Set.Icc 0 (Real.sqrt (3 * h))).indicator 1 (ω k)
          ∂sbmChainLaw κ h x₀ hκ.le hh < C := by
  let M : ℝ := 17
  let s : ℝ := 17
  have hs : 16 < s := by norm_num
  obtain ⟨C₁, hC₁_pos, δ₁, hδ₁_pos, hbar⟩ := sbmBarrier_oneStep_le M hs
  let K : ℝ := C₁ + 1
  have hK_pos : 0 < K := by positivity
  let C₂ : ℝ := K ^ 2
  let C₃ : ℝ := 2 * s * Real.sqrt 3
  have hC₃_pos : 0 < C₃ := by positivity
  let A : ℝ := K * C₃ + C₂ * (1 + C₁)
  have hA_pos : 0 < A := by positivity
  let δ : ℝ := min (min δ₁ 1) (min (1 / K) (min (1 / A ^ 2) ((2 * M / s) ^ 2 / 3)))
  have hδ_pos : 0 < δ := by positivity
  let C : ℝ := Real.exp (K * T + M) + 1
  refine ⟨δ, hδ_pos, C, by positivity, fun {x₀} hx₀ {N h} hh hδ hNh ↦ ?_⟩
  have hδ₁ : h < δ₁ := lt_of_lt_of_le hδ ((min_le_left _ _).trans (min_le_left _ _))
  have hh_le_1 : h ≤ 1 := hδ.le.trans ((min_le_right _ _).trans' (min_le_left _ _))
  have hKh_le_1 : K * h ≤ 1 := by
    have h1 : h ≤ 1 / K := hδ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_le_mul_of_nonneg_left h1 hK_pos.le).trans_eq (mul_one_div_cancel hK_pos.ne')
  have hA_sq : h ≤ 1 / A ^ 2 :=
    hδ.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hM_bnd : h ≤ (2 * M / s) ^ 2 / 3 :=
    hδ.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsqrt_h : A * Real.sqrt h ≤ 1 := by
    have h1 : Real.sqrt h ≤ 1 / A :=
      (Real.sqrt_le_sqrt hA_sq).trans_eq
        (by rw [one_div, Real.sqrt_inv, Real.sqrt_sq hA_pos.le, one_div])
    exact (mul_le_mul_of_nonneg_left h1 hA_pos.le).trans_eq (mul_one_div_cancel hA_pos.ne')
  have hs_sqrt3h : s * Real.sqrt (3 * h) ≤ 2 * M := by
    have h1 : 3 * h ≤ (2 * M / s) ^ 2 := by linarith
    have h2 : Real.sqrt (3 * h) ≤ 2 * M / s :=
      (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by norm_num [M, s]))
    exact (mul_le_mul_of_nonneg_left h2 (by norm_num [s])).trans_eq
      (mul_div_cancel₀ _ (by norm_num [s]))
  have hexp_Kh : Real.exp (-K * h) ≤ 1 - K * h + C₂ * h ^ 2 := by
    have hb := Real.abs_exp_sub_one_sub_id_le (x := -K * h)
      (by rw [abs_mul, abs_neg, abs_of_pos hK_pos, abs_of_pos hh]; exact hKh_le_1)
    linarith [(abs_sub_le_iff.mp hb).1, show (-K * h) ^ 2 = C₂ * h ^ 2 by dsimp [C₂]; ring]
  have _ := isMarkovKernel_sbmKernel hκ.le hh
  let P := sbmChainLaw κ h x₀ hκ.le hh
  have _ : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (@TauCeti.Probability.markovChainLaw _ _ _ _ _); infer_instance
  let I : Set ℝ := Set.Icc 0 (Real.sqrt (3 * h))
  let g : ℕ → ℝ → ℝ := fun _ x ↦ x * I.indicator 1 x
  have hg_meas : ∀ k < N, Measurable (g k) := fun _ _ ↦
    measurable_id.mul (measurable_const.indicator measurableSet_Icc)
  have hg_bdd : ∀ x : ℝ, |g 0 x| ≤ Real.sqrt (3 * h) := fun x ↦ by
    dsimp [g]
    by_cases hx : x ∈ I
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, abs_of_nonneg hx.1]; exact hx.2
    · rw [Set.indicator_of_notMem hx, mul_zero, abs_zero]; exact Real.sqrt_nonneg _
  have hg_int_all : ∀ k : ℕ, ∀ x : ℝ, Integrable (fun ω : ℕ → ℝ ↦ g 0 (ω k))
      (TauCeti.Probability.markovChainLaw (Measure.dirac x) (sbmKernel κ h)) := fun k x ↦ by
    let Q := TauCeti.Probability.markovChainLaw (Measure.dirac x) (sbmKernel κ h)
    have _ : IsProbabilityMeasure Q := inferInstance
    exact Integrable.mono' (integrable_const (Real.sqrt (3 * h)))
      ((hg_meas 0 (Nat.pos_of_ne_zero (fun hN ↦ by simp [hN] at hNh; linarith))).comp
        (measurable_pi_apply k)).aestronglyMeasurable
      (ae_of_all Q fun ω ↦ hg_bdd (ω k))
  let V : ℕ → ℝ → ℝ := fun i x ↦ Real.exp (K * (T - (i : ℝ) * h)) * sbmBarrierExp M s h x
  have hV_nonneg : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ V N x := fun x _ ↦
    mul_nonneg (Real.exp_pos _).le (sbmBarrierExp_pos _ _ _ _).le
  have hV_int : ∀ i < N, ∀ x ∈ Set.Ici (0 : ℝ), Integrable (V (i + 1)) (sbmKernel κ h x) :=
    fun i _ x _ ↦
      (integrable_sbmBarrierExp_sbmKernel hκ.le hh (by positivity)).const_mul _
  have hV_sub : ∀ i < N, ∀ x ∈ Set.Ici (0 : ℝ),
      ∫ y, V (i + 1) y ∂sbmKernel κ h x - V i x ≤ -g i x := by
    intro i hi x hx
    have hV_int_eq : ∫ y, V (i + 1) y ∂sbmKernel κ h x =
        Real.exp (K * (T - ((i + 1 : ℕ) : ℝ) * h)) *
          ∫ y, sbmBarrierExp M s h y ∂sbmKernel κ h x :=
      integral_const_mul _ _
    have hexp_split : Real.exp (K * (T - ((i + 1 : ℕ) : ℝ) * h)) =
        Real.exp (K * (T - (i : ℝ) * h)) * Real.exp (-K * h) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hbar_x := hbar hκ.le hh hδ₁ hx
    have hf_bounds := sbmF_bounds hκ.le hh hs hx
    have hf_le_C3 : sbmF κ s h x ≤ C₃ * Real.sqrt h := by
      have hr : Real.sqrt (3 * h) = Real.sqrt 3 * Real.sqrt h := Real.sqrt_mul (by norm_num) h
      calc sbmF κ s h x ≤ 2 * s * Real.sqrt (3 * h) := hf_bounds.2
        _ = C₃ * Real.sqrt h := by dsimp [C₃]; rw [hr]; ring
    have hquad_pos : 0 ≤ 1 - K * h + C₂ * h ^ 2 := by
      nlinarith only [hKh_le_1, sq_nonneg h, show 0 ≤ C₂ from sq_nonneg K]
    have hker_nn : 0 ≤ ∫ y, sbmBarrierExp M s h y ∂sbmKernel κ h x :=
      integral_nonneg fun y ↦ (sbmBarrierExp_pos M s h y).le
    have hprod1 : Real.exp (-K * h) * ∫ y, sbmBarrierExp M s h y ∂sbmKernel κ h x ≤
        sbmBarrierExp M s h x * ((1 - K * h + C₂ * h ^ 2) * (1 - sbmF κ s h x + C₁ * h)) := by
      have hm1 := mul_le_mul hexp_Kh hbar_x hker_nn hquad_pos
      linarith only [hm1]
    have hexp_br : (1 - K * h + C₂ * h ^ 2) * (1 - sbmF κ s h x + C₁ * h) - 1 ≤
        -sbmF κ s h x := by
      have h1 : (1 - K * h + C₂ * h ^ 2) * (1 - sbmF κ s h x + C₁ * h) - 1 =
          -sbmF κ s h x + h * (-1 + K * sbmF κ s h x +
            C₂ * (1 - sbmF κ s h x + C₁ * h) * h - K * C₁ * h) := by
        dsimp [K]; ring
      have h_1f : 1 - sbmF κ s h x + C₁ * h ≤ 1 + C₁ :=
        by linarith only [hf_bounds.1, mul_le_of_le_one_right hC₁_pos.le hh_le_1]
      have h_KC2 : C₂ * (1 - sbmF κ s h x + C₁ * h) * h ≤ C₂ * (1 + C₁) * Real.sqrt h := by
        have h_h_le : h ≤ Real.sqrt h := by
          nlinarith only [Real.sq_sqrt hh.le, Real.sqrt_nonneg h, hh_le_1]
        calc C₂ * (1 - sbmF κ s h x + C₁ * h) * h
            ≤ C₂ * (1 + C₁) * h :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_1f (sq_nonneg K)) hh.le
          _ ≤ C₂ * (1 + C₁) * Real.sqrt h :=
              mul_le_mul_of_nonneg_left h_h_le (by positivity)
      have hK_f : K * sbmF κ s h x ≤ K * C₃ * Real.sqrt h :=
        (mul_le_mul_of_nonneg_left hf_le_C3 hK_pos.le).trans_eq (mul_assoc _ _ _).symm
      have h_A_eq : K * C₃ * Real.sqrt h + C₂ * (1 + C₁) * Real.sqrt h = A * Real.sqrt h := by
        dsimp [A]; ring
      have hneg_br : -1 + K * sbmF κ s h x + C₂ * (1 - sbmF κ s h x + C₁ * h) * h -
          K * C₁ * h ≤ 0 := by
        linarith only [h_KC2, hK_f, h_A_eq, hsqrt_h, show 0 ≤ K * C₁ * h from by positivity]
      have hmul_np : h * (-1 + K * sbmF κ s h x +
          C₂ * (1 - sbmF κ s h x + C₁ * h) * h - K * C₁ * h) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hh.le hneg_br
      linarith only [h1, hmul_np]
    have hstep_main : ∫ y, V (i + 1) y ∂sbmKernel κ h x - V i x ≤
        -V i x * sbmF κ s h x := by
      rw [hV_int_eq, hexp_split, mul_assoc]
      have h1 : Real.exp (K * (T - (i : ℝ) * h)) * Real.exp (-K * h) *
            ∫ y, sbmBarrierExp M s h y ∂sbmKernel κ h x - V i x ≤
          V i x * ((1 - K * h + C₂ * h ^ 2) * (1 - sbmF κ s h x + C₁ * h) - 1) := by
        dsimp [V]
        have hle := mul_le_mul_of_nonneg_left hprod1 (Real.exp_pos (K * (T - (i : ℝ) * h))).le
        linarith only [hle]
      have hV_pos : 0 ≤ V i x := by
        dsimp [V]
        exact mul_nonneg (Real.exp_pos (K * (T - (i : ℝ) * h))).le (sbmBarrierExp_pos M s h x).le
      have hmul_br := mul_le_mul_of_nonneg_left hexp_br hV_pos
      linarith only [h1, hmul_br]
    refine hstep_main.trans ?_
    by_cases hxb : x ≤ Real.sqrt (3 * h)
    · have ht_rem : 0 ≤ T - (i : ℝ) * h := by
        have hiN : (i : ℝ) ≤ N := by exact_mod_cast hi.le
        nlinarith only [hiN, hNh, hh.le]
      have hwx_nn : 0 ≤ sbmBarrierW M s h x := by
        rw [sbmBarrierW_eq_sub_max]
        have hmax : max (x - Real.sqrt (3 * h) / 2) 0 ≤ Real.sqrt (3 * h) / 2 :=
          max_le (by linarith) (by positivity)
        linarith only [hs_sqrt3h, mul_le_mul_of_nonneg_left hmax (by norm_num [s] : 0 ≤ s)]
      have hV_ge_1 : 1 ≤ V i x := by
        dsimp [V, sbmBarrierExp]
        exact one_le_mul_of_one_le_of_one_le
          (Real.one_le_exp (mul_nonneg hK_pos.le ht_rem)) (Real.one_le_exp hwx_nn)
      have hFg := sbmF_ge_indicator hκ.le hh hs hx
      have hg_nn : 0 ≤ g i x := mul_nonneg hx (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      have hV_nn : 0 ≤ V i x := by
        dsimp [V]
        exact mul_nonneg (Real.exp_pos (K * (T - (i : ℝ) * h))).le (sbmBarrierExp_pos M s h x).le
      have h1 : g i x ≤ V i x * sbmF κ s h x :=
        calc g i x = 1 * g i x := (one_mul _).symm
          _ ≤ V i x * g i x := mul_le_mul_of_nonneg_right hV_ge_1 hg_nn
          _ ≤ V i x * sbmF κ s h x := mul_le_mul_of_nonneg_left hFg hV_nn
      linarith only [h1]
    · have hg0 : g i x = 0 := by
        dsimp [g]
        rw [Set.indicator_of_notMem
          (fun (hm : x ∈ Set.Icc 0 (Real.sqrt (3 * h))) ↦ hxb hm.2), mul_zero]
      rw [hg0, neg_zero]
      have hV_nn : 0 ≤ V i x := by
        dsimp [V]
        exact mul_nonneg (Real.exp_pos (K * (T - (i : ℝ) * h))).le (sbmBarrierExp_pos M s h x).le
      linarith only [mul_nonneg hV_nn hf_bounds.1]
  have hsup := discrete_supersolution_le_on (sbmKernel κ h) (Set.Ici 0)
    (fun x hx ↦ sbmKernel_ae_nonneg hκ.le hh hx) g N hg_meas
    (fun i _ x _ j _ ↦ hg_int_all j x) V hV_nonneg hV_int hV_sub 0 (Nat.zero_le N) x₀ hx₀
  have hsum_eq : ∑ k ∈ Finset.range N, ∫ ω, g k (ω k) ∂P =
      discreteTailSum (sbmKernel κ h) g N 0 x₀ := by
    rw [discreteTailSum_zero_eq]
    exact (integral_finsetSum _ fun k _ ↦ hg_int_all k x₀).symm
  have hV0_le : V 0 x₀ ≤ Real.exp (K * T + M) := by
    dsimp [V, sbmBarrierExp]; rw [Nat.cast_zero, zero_mul, sub_zero, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [sbmBarrierW_le M (by norm_num [s] : 0 ≤ s) h x₀])
  calc ∑ k ∈ Finset.range N, ∫ ω, ω k * I.indicator 1 (ω k) ∂P
      = discreteTailSum (sbmKernel κ h) g N 0 x₀ := hsum_eq
    _ ≤ V 0 x₀ := hsup
    _ ≤ Real.exp (K * T + M) := hV0_le
    _ < C := by dsimp [C]; linarith only

/-! ### Section 4: Global Weak Convergence and Feynman-Kac Bridge -/

/-- Lift a classical solution `IsBackwardPDESolution` for sticky Brownian motion (`b = 0, σ = 1`)
with `C⁴` spatial and `C²` temporal regularity to `SbmBackwardSol`. -/
theorem sbmBackwardSol_of_isBackwardPDESolution {κ T : ℝ} {φ : ℝ → ℝ}
    {u u_t u_x u_xx : ℝ → ℝ → ℝ}
    (hsol : IsBackwardPDESolution (fun _ ↦ 0) (fun _ ↦ 1) κ T φ u u_t u_x u_xx)
    (hC4 : ∀ t ∈ Set.Icc 0 T, ContDiffOn ℝ 4 (u t) (Set.Ici 0))
    (hC2t : ∀ x ∈ Set.Ici 0, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 T)) :
    SbmBackwardSol κ T u := by
  have hu_t : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hsol.pos_T
  have hu_x : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hut_eq : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ),
      derivWithin (fun s ↦ u s x) (Set.Icc 0 T) t = u_t t x := fun t ht x hx ↦
    (hsol.hasDerivWithinAt_t t ht x hx).derivWithin (hu_t t ht)
  have hux_eq : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ),
      derivWithin (u t) (Set.Ici 0) x = u_x t x := fun t ht x hx ↦
    (hsol.hasDerivWithinAt_x t ht x hx).derivWithin (hu_x x hx)
  have huxx_eq : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Ici (0 : ℝ),
      iteratedDerivWithin 2 (u t) (Set.Ici 0) x = u_xx t x := fun t ht x hx ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr (hux_eq t ht) (hux_eq t ht x hx)]
    exact (hsol.hasDerivWithinAt_xx t ht x hx).derivWithin (hu_x x hx)
  refine ⟨hC4, hC2t, fun t ht x hx ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hut_eq t ht x hx, huxx_eq t ht x hx]
    have hpde := hsol.pde t ht x hx; norm_num at hpde; exact hpde
  · rw [hux_eq t ht 0 self_mem_Ici, huxx_eq t ht 0 self_mem_Ici]
    have hbc := hsol.sticky_bc t ht; norm_num at hbc; linarith

/-- For any sticky diffusion `(Y, L)` started deterministically a.s. at `x₀` and any classical
solution `u` of the backward Kolmogorov equation with terminal datum `φ`, Feynman-Kac identifies
`E[φ(Y_T)] = u(0, x₀)`. -/
theorem feynmanKac_eval_zero_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b σ : ℝ → ℝ} {κ : ℝ} {Y L : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {φ : ℝ → ℝ} {u u_t u_x u_xx : ℝ → ℝ → ℝ}
    (hY : IsStickyDiffusion ℱ W P b σ κ Y L)
    (hsol : IsBackwardPDESolution b σ κ (T : ℝ) φ u u_t u_x u_xx)
    {x₀ : ℝ} (hY0 : Y 0 =ᵐ[P] fun _ ↦ x₀) :
    ∫ ω, φ (Y T ω) ∂P = u 0 x₀ := by
  have _ : IsProbabilityMeasure P :=
    (hY.isItoProcess.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Cu, hCu⟩ := hsol.bdd_u
  let φ_clamp : Ω → ℝ := fun ω ↦ u (T : ℝ) (max (Y T ω) 0)
  have hcont_uT : Continuous (fun x : ℝ ↦ u (T : ℝ) (max x 0)) :=
    (hsol.continuousOn_u.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨⟨hsol.pos_T.le, le_rfl⟩, hx⟩).comp_continuous
      (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hYT_meas : Measurable (Y T) :=
    ((hY.isItoProcess.stronglyAdapted_X T).mono (ℱ.le T)).measurable
  have hint_clamp : Integrable φ_clamp P := by
    dsimp [φ_clamp]
    exact (MemLp.of_bound (μ := P) (hcont_uT.measurable.comp hYT_meas).aestronglyMeasurable
      (max Cu 0) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (hCu (T : ℝ) ⟨hsol.pos_T.le, le_rfl⟩ (max (Y T ω) 0)
          (le_max_right _ _)).trans (le_max_left _ _))).integrable one_le_two
  have hae_φ : (fun ω ↦ φ (Y T ω)) =ᵐ[P] φ_clamp :=
    hY.ae_nonneg_X.mono fun ω hω ↦ by
      dsimp [φ_clamp]; rw [max_eq_left (hω T), hsol.terminal _ (hω T)]
  have hint_φ : Integrable (fun ω ↦ φ (Y T ω)) P := hint_clamp.congr hae_φ.symm
  have hcond := (prop_backward_feynman_kac hY hsol (bot_le : (0 : ℝ≥0) ≤ T)).2.1
  calc ∫ ω, φ (Y T ω) ∂P
      = ∫ ω, P[fun ω' ↦ φ (Y T ω') | ℱ 0] ω ∂P := (integral_condExp (ℱ.le 0)).symm
    _ = ∫ ω, u (0 : ℝ) (Y 0 ω) ∂P := integral_congr_ae hcond
    _ = ∫ _, u 0 x₀ ∂P := integral_congr_ae (hY0.mono fun ω hω ↦ by simp [hω])
    _ = u 0 x₀ := by simp

/-- Global `O(h)` weak convergence of the modified Euler-Maruyama scheme for sticky Brownian
motion relative to the backward PDE solution `u`: there exist `δ > 0` and `C > 0`, independent
of `x₀ ≥ 0`, `N`, and `h`, such that `|E[φ(X_N)] - u(0, x₀)| ≤ C * h` whenever `0 < h < δ` and
`N * h = T`. -/
theorem thm_global_err_cont_scheme {κ T : ℝ} (hκ : 0 < κ) (hT : 0 < T)
    {u : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hsol : SbmBackwardSol κ T u) (hterm : ∀ x ∈ Set.Ici 0, u T x = φ x)
    (hsp : SbmSpatialBounds T u) (htm : SbmTimeBound T u) :
    ∃ δ > 0, ∃ C > 0, ∀ {x₀ : ℝ}, 0 ≤ x₀ → ∀ {N : ℕ} {h : ℝ} (hh : 0 < h), h < δ →
      (N : ℝ) * h = T →
      |∫ ω, φ (ω N) ∂sbmChainLaw κ h x₀ hκ.le hh - u 0 x₀| ≤ C * h := by
  obtain ⟨M, hM_pos, hM⟩ := thm_local_err_cont_scheme hκ hT hsol hsp htm
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := corollary_local_err hκ hT hsol hsp htm
  obtain ⟨δ, hδ_pos, C₀, hC₀_pos, hkey⟩ := lemma_key hκ hT
  let C : ℝ := M₁ * (1 + C₀) + M * T
  refine ⟨δ, hδ_pos, C, by positivity, fun {x₀} hx₀ {N h} hh hδ hNh ↦ ?_⟩
  have _ := isMarkovKernel_sbmKernel hκ.le hh
  have hP_prob : IsProbabilityMeasure (sbmChainLaw κ h x₀ hκ.le hh) := by
    change IsProbabilityMeasure (@TauCeti.Probability.markovChainLaw _ _ _ _ _); infer_instance
  let P := sbmChainLaw κ h x₀ hκ.le hh
  have _ : IsProbabilityMeasure P := hP_prob
  let I : Set ℝ := Set.Icc 0 (Real.sqrt (3 * h))
  have h_int_u : ∀ k ≤ N, Integrable (fun ω : ℕ → ℝ ↦ u (k * h) (ω k)) P := fun k hk ↦ by
    have ht_mem : (k : ℝ) * h ∈ Set.Icc 0 T :=
      ⟨mul_nonneg (Nat.cast_nonneg k) hh.le,
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le).trans_eq hNh⟩
    let B : ℝ := x₀ + (k : ℝ) * Real.sqrt (3 * h)
    let gk : ℝ → ℝ := (Set.Icc 0 B).indicator fun z ↦ u (k * h) (max z 0)
    have hcont : Continuous fun z : ℝ ↦ u (k * h) (max z 0) :=
      (hsol.1 _ ht_mem).continuousOn.comp_continuous (continuous_id.max continuous_const)
        fun _ ↦ le_max_right _ _
    obtain ⟨Cb, hCb⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hsol.1 _ ht_mem).continuousOn.mono fun z (hz : z ∈ Set.Icc 0 B) ↦ hz.1)
    have hg_int : Integrable (fun ω : ℕ → ℝ ↦ gk (ω k)) P :=
      Integrable.mono' (integrable_const (max Cb 0))
        ((hcont.measurable.indicator measurableSet_Icc).comp
          (measurable_pi_apply k)).aestronglyMeasurable
        (ae_of_all P fun ω ↦ by
          dsimp [gk]
          by_cases hz : ω k ∈ Set.Icc 0 B
          · simp only [Set.indicator_of_mem hz, max_eq_left hz.1]
            exact (hCb (ω k) hz).trans (le_max_left _ _)
          · simp [hz])
    refine hg_int.congr ((sbmChainLaw_ae_mem_Icc hκ.le hh hx₀ k).mono fun ω hω ↦ ?_)
    dsimp [gk]; rw [Set.indicator_of_mem hω, max_eq_left hω.1]
  have h_eq_term : ∫ ω, φ (ω N) ∂P = ∫ ω, u (N * h) (ω N) ∂P := by
    refine integral_congr_ae ((sbmChainLaw_ae_nonneg hκ.le hh hx₀).mono fun ω hω ↦ ?_)
    dsimp only; rw [hNh, hterm (ω N) (hω N)]
  have h_eq_init : ∫ ω, u ((0 : ℕ) * h) (ω 0) ∂P = u 0 x₀ := by
    have hae0 := TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (sbmKernel κ h) x₀
    calc ∫ ω, u ((0 : ℕ) * h) (ω 0) ∂P
        = ∫ _, u 0 x₀ ∂P := integral_congr_ae (hae0.mono fun ω hω ↦ by simp [hω])
      _ = u 0 x₀ := by simp
  let E : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦
    ∫ y, (u ((k + 1 : ℕ) * h) y - u (k * h) (ω k)) ∂sbmKernel κ h (ω k)
  have hstep_eq : ∀ k ∈ Finset.range N,
      ∫ ω, (u ((k + 1 : ℕ) * h) (ω (k + 1)) - u (k * h) (ω k)) ∂P = ∫ ω, E k ω ∂P ∧
      Integrable (E k) P := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.mp hk
    have hce : P[fun ω ↦ u ((k + 1 : ℕ) * h) (ω (k + 1)) - u (k * h) (ω k) |
        Filtration.piLE k] =ᵐ[P] E k :=
      sbmChainLaw_condExp_oneStep hκ.le hT hx₀ hsol hh hNh hkN
    have hE_int : Integrable (E k) P := integrable_condExp.congr hce
    refine ⟨?_, hE_int⟩
    rw [← integral_condExp ((Filtration.piLE (X := fun _ : ℕ ↦ ℝ)).le k)]
    exact integral_congr_ae hce
  have htele : ∫ ω, φ (ω N) ∂P - u 0 x₀ = ∑ k ∈ Finset.range N, ∫ ω, E k ω ∂P := by
    rw [h_eq_term, ← h_eq_init,
      ← integral_sub (h_int_u N le_rfl) (h_int_u 0 (Nat.zero_le N))]
    have hsum_fn : (fun ω : ℕ → ℝ ↦ u (N * h) (ω N) - u ((0 : ℕ) * h) (ω 0)) =
        fun ω ↦ ∑ k ∈ Finset.range N, (u ((k + 1 : ℕ) * h) (ω (k + 1)) - u (k * h) (ω k)) := by
      ext ω
      exact (Finset.sum_range_sub (fun k ↦ u ((k : ℕ) * h) (ω k)) N).symm
    rw [hsum_fn, integral_finsetSum
        (f := fun k (ω : ℕ → ℝ) ↦ u ((k + 1 : ℕ) * h) (ω (k + 1)) - u (k * h) (ω k)) _
        fun k hk ↦ (h_int_u (k + 1) (Finset.mem_range.mp hk)).sub
          (h_int_u k (Finset.mem_range.mp hk).le)]
    exact Finset.sum_congr rfl fun k hk ↦ (hstep_eq k hk).1
  have h_in : ∑ k ∈ Finset.range N, ∫ ω, |E k ω| * I.indicator 1 (ω k) ∂P ≤
      M₁ * (1 + C₀) * h := by
    have hcor := hM₁ hx₀ hh hNh
    have hocc := hkey hx₀ hh hδ hNh
    calc ∑ k ∈ Finset.range N, ∫ ω, |E k ω| * I.indicator 1 (ω k) ∂P
        ≤ M₁ * (h + h * ∑ k ∈ Finset.range N, ∫ ω, ω k * I.indicator 1 (ω k) ∂P) := hcor
      _ ≤ M₁ * (h + h * C₀) :=
          mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_mul_of_nonneg_left hocc.le hh.le) h) hM₁_pos.le
      _ = M₁ * (1 + C₀) * h := by ring
  have h_int_out : ∀ k ∈ Finset.range N,
      Integrable (fun ω ↦ |E k ω| * Iᶜ.indicator 1 (ω k)) P := fun k hk ↦ by
    have hind_eq : (fun ω : ℕ → ℝ ↦ |E k ω| * Iᶜ.indicator 1 (ω k)) =
        ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' Iᶜ).indicator (fun ω ↦ |E k ω|) := by
      ext ω; by_cases hx : ω k ∈ I <;> simp [Set.indicator, Set.mem_compl_iff, hx]
    rw [hind_eq]
    exact (hstep_eq k hk).2.abs.indicator
      (measurableSet_Icc.compl.preimage (measurable_pi_apply k))
  have h_ext : ∑ k ∈ Finset.range N, ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P ≤ (M * T) * h := by
    have hstep : ∀ k ∈ Finset.range N,
        ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P ≤ M * h ^ 2 := fun k hk ↦ by
      have hkN : k < N := Finset.mem_range.mp hk
      have ht0 : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh.le
      have hth : (k : ℝ) * h + h ≤ T :=
        (by push_cast; ring : (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h).symm ▸
          ((mul_le_mul_of_nonneg_right (by exact_mod_cast hkN) hh.le).trans_eq hNh)
      refine (integral_mono_ae (h_int_out k hk) (integrable_const _)
        ((sbmChainLaw_ae_nonneg hκ.le hh hx₀).mono fun ω hω ↦ ?_)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
      dsimp only
      by_cases hx : ω k ∈ I
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), mul_zero]; positivity
      · rw [Set.indicator_of_mem ((Set.mem_compl_iff _ _).mpr hx), Pi.one_apply, mul_one]
        have hnot : ¬ ω k ≤ Real.sqrt (3 * h) := fun hle ↦ hx ⟨hω k, hle⟩
        have hloc := hM ht0 hh hth (hω k)
        rw [ite_eq_right hnot, show (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h by push_cast; ring]
          at hloc
        exact hloc
    calc ∑ k ∈ Finset.range N, ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P
        ≤ ∑ _ ∈ Finset.range N, M * h ^ 2 := Finset.sum_le_sum hstep
      _ = (N : ℝ) * (M * h ^ 2) := by simp
      _ = (M * T) * h := by rw [← hNh]; ring
  have hsplit_sum : ∀ k ∈ Finset.range N,
      |∫ ω, E k ω ∂P| ≤ ∫ ω, |E k ω| * I.indicator 1 (ω k) ∂P +
        ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P := fun k hk ↦ by
    have h_int_in : Integrable (fun ω ↦ |E k ω| * I.indicator 1 (ω k)) P := by
      have hind_eq : (fun ω : ℕ → ℝ ↦ |E k ω| * I.indicator 1 (ω k)) =
          ((fun ω : ℕ → ℝ ↦ ω k) ⁻¹' I).indicator (fun ω ↦ |E k ω|) := by
        ext ω; by_cases hx : ω k ∈ I <;> simp [Set.indicator, hx]
      rw [hind_eq]
      exact (hstep_eq k hk).2.abs.indicator (measurableSet_Icc.preimage (measurable_pi_apply k))
    have heq : (fun ω ↦ |E k ω|) =
        fun ω ↦ |E k ω| * I.indicator 1 (ω k) + |E k ω| * Iᶜ.indicator 1 (ω k) := by
      ext ω; by_cases hx : ω k ∈ I <;> simp [Set.indicator, Set.mem_compl_iff, hx]
    calc |∫ ω, E k ω ∂P| ≤ ∫ ω, |E k ω| ∂P := abs_integral_le_integral_abs
      _ = ∫ ω, |E k ω| * I.indicator 1 (ω k) ∂P +
            ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P := by
          rw [heq, integral_add h_int_in (h_int_out k hk)]
  rw [htele]
  calc |∑ k ∈ Finset.range N, ∫ ω, E k ω ∂P|
      ≤ ∑ k ∈ Finset.range N, |∫ ω, E k ω ∂P| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (∫ ω, |E k ω| * I.indicator 1 (ω k) ∂P +
          ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P) := Finset.sum_le_sum hsplit_sum
    _ = (∑ k ∈ Finset.range N, ∫ ω, |E k ω| * I.indicator 1 (ω k) ∂P) +
          ∑ k ∈ Finset.range N, ∫ ω, |E k ω| * Iᶜ.indicator 1 (ω k) ∂P := Finset.sum_add_distrib
    _ ≤ C * h := by dsimp [C]; linarith

/-- Global `O(h)` weak convergence comparing the discrete scheme `sbmChainLaw` directly against
any sticky Brownian motion `Y` (`IsStickyDiffusion ℱ W P 0 1 κ Y L`) started at `x₀ ≥ 0`, via the
backward Feynman-Kac formula `prop_backward_feynman_kac`. The constants `δ > 0` and `C > 0` are
independent of `x₀`, `Ω`, `Y`, `N`, and `h`. -/
theorem thm_global_err_cont_scheme_stickyDiffusion.{u_1} {κ : ℝ} (hκ : 0 < κ)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) {u u_t u_x u_xx : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hsol : IsBackwardPDESolution (fun _ ↦ 0) (fun _ ↦ 1) κ (T : ℝ) φ u u_t u_x u_xx)
    (hC4 : ∀ t ∈ Set.Icc 0 (T : ℝ), ContDiffOn ℝ 4 (u t) (Set.Ici 0))
    (hC2t : ∀ x ∈ Set.Ici 0, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 (T : ℝ)))
    (hsp : SbmSpatialBounds (T : ℝ) u) (htm : SbmTimeBound (T : ℝ) u) :
    ∃ δ > 0, ∃ C > 0, ∀ {x₀ : ℝ}, 0 ≤ x₀ →
      ∀ {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y L : ℝ≥0 → Ω → ℝ},
        IsStickyDiffusion ℱ W P (fun _ ↦ 0) (fun _ ↦ 1) κ Y L →
        (Y 0 =ᵐ[P] fun _ ↦ x₀) →
        ∀ {N : ℕ} {h : ℝ} (hh : 0 < h), h < δ → (N : ℝ) * h = (T : ℝ) →
          |∫ ω, φ (ω N) ∂sbmChainLaw κ h x₀ hκ.le hh - ∫ ω, φ (Y T ω) ∂P| ≤ C * h := by
  have hsbm := sbmBackwardSol_of_isBackwardPDESolution hsol hC4 hC2t
  obtain ⟨δ, hδ, C, hC, hconv⟩ :=
    thm_global_err_cont_scheme hκ hT hsbm hsol.terminal hsp htm
  refine ⟨δ, hδ, C, hC, fun {x₀} hx₀ {Ω mΩ ℱ W P Y L} hY hY0 {N h} hh hlt hNh ↦ ?_⟩
  rw [feynmanKac_eval_zero_eq hY hsol hY0]
  exact hconv hx₀ hh hlt hNh

/-- Non-vacuity benchmark: the explicit backward eigenfunction
`u(t, x) = exp(t / 2) * (cos x - κ sin x)` with terminal datum
`φ(x) = exp(T / 2) * (cos x - κ sin x)` satisfies all regularity, PDE, boundary, and derivative
bound hypotheses, yielding concrete `O(h)` weak convergence to `u(0, x₀) = cos x₀ - κ sin x₀`
and to `E[φ(Y_T)]` for any sticky Brownian motion `Y` started at `x₀ ≥ 0`. -/
theorem sbmGlobal_benchmark_satisfiable.{u_1} {κ : ℝ} (hκ : 0 < κ) {T : ℝ≥0} (hT : 0 < (T : ℝ)) :
    let φ : ℝ → ℝ := fun x ↦ Real.exp ((T : ℝ) / 2) * (Real.cos x - κ * Real.sin x)
    ∃ δ > 0, ∃ C > 0, ∀ {x₀ : ℝ}, 0 ≤ x₀ →
      (∀ {N : ℕ} {h : ℝ} (hh : 0 < h), h < δ → (N : ℝ) * h = (T : ℝ) →
        |∫ ω, φ (ω N) ∂sbmChainLaw κ h x₀ hκ.le hh - (Real.cos x₀ - κ * Real.sin x₀)| ≤ C * h) ∧
      (∀ {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
        {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y L : ℝ≥0 → Ω → ℝ},
        IsStickyDiffusion ℱ W P (fun _ ↦ 0) (fun _ ↦ 1) κ Y L →
        (Y 0 =ᵐ[P] fun _ ↦ x₀) →
        ∀ {N : ℕ} {h : ℝ} (hh : 0 < h), h < δ → (N : ℝ) * h = (T : ℝ) →
          |∫ ω, φ (ω N) ∂sbmChainLaw κ h x₀ hκ.le hh - ∫ ω, φ (Y T ω) ∂P| ≤ C * h) := by
  intro φ
  let psi : ℝ → ℝ := fun x ↦ Real.cos x - κ * Real.sin x
  let psi' : ℝ → ℝ := fun x ↦ -Real.sin x - κ * Real.cos x
  let u : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (t / 2) * psi x
  let u_t : ℝ → ℝ → ℝ := fun t x ↦ (1 / 2 : ℝ) * Real.exp (t / 2) * psi x
  let u_x : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (t / 2) * psi' x
  let u_xx : ℝ → ℝ → ℝ := fun t x ↦ -Real.exp (t / 2) * psi x
  have hpsi_inf : ContDiff ℝ ⊤ psi := by fun_prop
  have hd1 : ∀ x, HasDerivAt psi (psi' x) x := fun x ↦
    ((Real.hasDerivAt_cos x).sub ((Real.hasDerivAt_sin x).const_mul κ)).congr_deriv (by
      dsimp [psi'])
  have hd2 : ∀ x, HasDerivAt psi' (-psi x) x := fun x ↦
    ((Real.hasDerivAt_sin x).neg.sub ((Real.hasDerivAt_cos x).const_mul κ)).congr_deriv (by
      dsimp [psi]; ring)
  have hpsi_bnd : ∀ x, |psi x| ≤ 1 + κ := fun x ↦
    (abs_sub (Real.cos x) (κ * Real.sin x)).trans <| by
      rw [abs_mul, abs_of_pos hκ]; nlinarith [Real.abs_cos_le_one x, Real.abs_sin_le_one x, hκ.le]
  have hd1_bnd : ∀ x, |psi' x| ≤ 1 + κ := fun x ↦
    (abs_sub (-Real.sin x) (κ * Real.cos x)).trans <| by
      rw [abs_neg, abs_mul, abs_of_pos hκ]
      nlinarith [Real.abs_sin_le_one x, Real.abs_cos_le_one x, hκ.le]
  have hcont_u : Continuous (Function.uncurry u) :=
    (Real.continuous_exp.comp (continuous_fst.div_const 2)).mul
      (hpsi_inf.continuous.comp continuous_snd)
  have hcont_ut : Continuous (Function.uncurry u_t) :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_fst.div_const 2))).mul
      (hpsi_inf.continuous.comp continuous_snd))
  have hcont_ux : Continuous (Function.uncurry u_x) :=
    (Real.continuous_exp.comp (continuous_fst.div_const 2)).mul
      ((by fun_prop : Continuous psi').comp continuous_snd)
  have hcont_uxx : Continuous (Function.uncurry u_xx) :=
    ((Real.continuous_exp.comp (continuous_fst.div_const 2)).neg).mul
      (hpsi_inf.continuous.comp continuous_snd)
  have hbnd : ∀ s ∈ Set.Icc 0 (T : ℝ), ∀ x ∈ Set.Ici (0 : ℝ),
      |u s x| ≤ Real.exp ((T : ℝ) / 2) * (1 + κ) := fun s hs x _ ↦ by
    dsimp [u]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hs.2])) (hpsi_bnd x) (abs_nonneg _)
      (Real.exp_pos _).le
  have hsol : IsBackwardPDESolution (fun _ ↦ 0) (fun _ ↦ 1) κ (T : ℝ) φ u u_t u_x u_xx :=
    ⟨hT, hcont_u.continuousOn, hcont_ut.continuousOn, hcont_ux.continuousOn, hcont_uxx.continuousOn,
      ⟨Real.exp ((T : ℝ) / 2) * (1 + κ), hbnd⟩,
      ⟨(1 / 2 : ℝ) * Real.exp ((T : ℝ) / 2) * (1 + κ), fun s hs x _ ↦ by
        dsimp [u_t]
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul ((by gcongr; linarith [hs.2] :
            (1 / 2 : ℝ) * Real.exp (s / 2) ≤ (1 / 2 : ℝ) * Real.exp ((T : ℝ) / 2)))
          (hpsi_bnd x) (abs_nonneg _) (by positivity)⟩,
      ⟨Real.exp ((T : ℝ) / 2) * (1 + κ), fun s hs x _ ↦ by
        dsimp [u_x]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hs.2])) (hd1_bnd x) (abs_nonneg _)
          (Real.exp_pos _).le⟩,
      ⟨Real.exp ((T : ℝ) / 2) * (1 + κ), fun s hs x _ ↦ by
        dsimp [u_xx]; rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hs.2])) (hpsi_bnd x) (abs_nonneg _)
          (Real.exp_pos _).le⟩,
      fun s _ x _ ↦ (((((hasDerivAt_id s).div_const 2).exp).mul_const (psi x)).congr_deriv
        (by dsimp [u_t]; ring)).hasDerivWithinAt,
      fun s _ x _ ↦ (((hd1 x).const_mul (Real.exp (s / 2))).congr_deriv
        (by dsimp [u_x])).hasDerivWithinAt,
      fun s _ x _ ↦ (((hd2 x).const_mul (Real.exp (s / 2))).congr_deriv
        (by dsimp [u_xx]; ring)).hasDerivWithinAt,
      fun s _ x _ ↦ by dsimp [u_t, u_x, u_xx]; ring,
      fun s _ ↦ by dsimp [u_x, u_xx, psi, psi']; simp only [Real.sin_zero, Real.cos_zero]; ring,
      fun _ _ ↦ rfl,
      ⟨Real.exp ((T : ℝ) / 2) * (1 + κ), fun s hs x _ ↦ by
        dsimp [u_x]; rw [one_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hs.2])) (hd1_bnd x) (abs_nonneg _)
          (Real.exp_pos _).le⟩⟩
  have hsp_eq : ∀ (k : ℕ) (t : ℝ) {x : ℝ}, x ∈ Set.Ici 0 →
      iteratedDerivWithin k (u t) (Set.Ici 0) x = Real.exp (t / 2) * iteratedDeriv k psi x :=
    fun k t x hx ↦ (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      ((contDiff_const.mul hpsi_inf).of_le le_top).contDiffAt hx).trans
      (iteratedDeriv_const_mul (Real.exp (t / 2)) ((hpsi_inf.of_le le_top).contDiffAt))
  have hd_psi1 : deriv psi = psi' := funext fun x ↦ (hd1 x).deriv
  have hd_psi2 : iteratedDeriv 2 psi = fun x ↦ -psi x := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_psi1]; exact (hd2 x).deriv
  have hd_psi3 : iteratedDeriv 3 psi = fun x ↦ -psi' x := funext fun x ↦ by
    rw [iteratedDeriv_succ, hd_psi2]; exact ((hd1 x).neg).deriv
  have hd_psi4 : iteratedDeriv 4 psi = psi := funext fun x ↦ by
    rw [iteratedDeriv_succ, hd_psi3]; exact (((hd2 x).neg).deriv).trans (neg_neg (psi x))
  have hsp : SbmSpatialBounds (T : ℝ) u := by
    intro j hj; refine ⟨Real.exp ((T : ℝ) / 2) * (1 + κ), fun t ht x hx ↦ ?_⟩
    rw [hsp_eq j t hx, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp := Real.exp_le_exp.mpr (by linarith [ht.2] : t / 2 ≤ (T : ℝ) / 2)
    rcases (by simpa using hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl
    · rw [iteratedDeriv_one, hd_psi1]
      exact mul_le_mul hexp (hd1_bnd x) (abs_nonneg _) (Real.exp_pos _).le
    · rw [hd_psi2, abs_neg]; exact mul_le_mul hexp (hpsi_bnd x) (abs_nonneg _) (Real.exp_pos _).le
    · rw [hd_psi3, abs_neg]; exact mul_le_mul hexp (hd1_bnd x) (abs_nonneg _) (Real.exp_pos _).le
    · rw [hd_psi4]; exact mul_le_mul hexp (hpsi_bnd x) (abs_nonneg _) (Real.exp_pos _).le
  have htm : SbmTimeBound (T : ℝ) u := by
    refine ⟨(1 / 4 : ℝ) * Real.exp ((T : ℝ) / 2) * (1 + κ), fun t ht x _ ↦ ?_⟩
    have htm_eq : iteratedDerivWithin 2 (fun s ↦ u s x) (Set.Icc 0 (T : ℝ)) t =
        (1 / 2 : ℝ) ^ 2 * Real.exp (t / 2) * psi x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) (by fun_prop) ht,
        show (fun s ↦ u s x) = fun s ↦ (fun r ↦ Real.exp ((1 / 2 : ℝ) * r)) s * psi x from
          funext fun s ↦ by simp only [u, show (1 / 2 : ℝ) * s = s / 2 by ring],
        iteratedDeriv_mul_const_field, iteratedDeriv_exp_const_mul]
      dsimp only; rw [show (1 / 2 : ℝ) * t = t / 2 by ring]
    rw [htm_eq, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ((by rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; gcongr; linarith [ht.2] :
      (1 / 2 : ℝ) ^ 2 * Real.exp (t / 2) ≤ (1 / 4 : ℝ) * Real.exp ((T : ℝ) / 2)))
      (hpsi_bnd x) (abs_nonneg _) (by positivity)
  have hC4 : ∀ t ∈ Set.Icc 0 (T : ℝ), ContDiffOn ℝ 4 (u t) (Set.Ici 0) := fun t _ ↦
    (contDiff_const.mul (hpsi_inf.of_le le_top)).contDiffOn
  have hC2t : ∀ x ∈ Set.Ici 0, ContDiffOn ℝ 2 (fun t ↦ u t x) (Set.Icc 0 (T : ℝ)) := fun x _ ↦
    (by fun_prop : ContDiff ℝ 2 (fun s ↦ u s x)).contDiffOn
  have hsbm := sbmBackwardSol_of_isBackwardPDESolution hsol hC4 hC2t
  obtain ⟨δ, hδ, C, hC, hconv⟩ :=
    thm_global_err_cont_scheme hκ hT hsbm hsol.terminal hsp htm
  refine ⟨δ, hδ, C, hC, fun {x₀} hx₀ ↦ ⟨fun {N h} hh hlt hNh ↦ ?_,
      fun {Ω mΩ ℱ W P Y L} hY hY0 {N h} hh hlt hNh ↦ ?_⟩⟩
  · have hu0 : u 0 x₀ = Real.cos x₀ - κ * Real.sin x₀ := by simp [u, psi]
    rw [← hu0]; exact hconv hx₀ hh hlt hNh
  · rw [feynmanKac_eval_zero_eq hY hsol hY0]; exact hconv hx₀ hh hlt hNh

end Papers.arxiv_2606_27259

end
end
