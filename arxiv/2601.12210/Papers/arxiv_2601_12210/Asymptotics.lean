module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
"Solvability of the Output Corridor Control Problem by Pulse-Modulated Feedback",
arXiv:2601.12210 (v2), https://arxiv.org/abs/2601.12210.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2601_12210/README.md.
-/

public import Papers.arxiv_2601_12210.Extrema

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.OrderClosed

/-!
# Asymptotic Limits of 1-Cycle Extrema as $T \to \infty$ and $T \to 0^+$

This module formalizes Corollary 6.2 (`\label{eq:limits}`) and Corollary 6.3 (`\label{eq:limits1}`)
from Section 6.1 of `arXiv:2601.12210v2` (`solvability-arxiv.tex`):

* **Uniform convergence of $z(\tau, T)$ to $g(\tau)$ as $T \to \infty$**:
  for all $T > 0$ and $\tau \ge 0$, $g(\tau) < z(\tau, T)$ and
  $|z(\tau, T) - g(\tau)| \le \sum_{i=1}^3 |w_i| \frac{\mathrm{e}^{-a_i T}}{1 - \mathrm{e}^{-a_i T}}
  \to 0$ as $T \to \infty$.
* **Corollary 6.2 (`\label{eq:limits}`)**: as $T \to \infty$,
  $$\tau_1(T) \to 0, \quad \tau_2(T) \to t_*, \quad z_{\min}(T) \to 0, \quad
  z_{\max}(T) \to g(t_*).$$
* **Corollary 6.3 (`\label{eq:limits1}`)**: as $T \to 0^+$,
  $$T z(\tau(T), T) \to -C A^{-1} B = \frac{g_1 g_2}{a_1 a_2 a_3} > 0$$
  for any $0 \le \tau(T) \le T$; hence
  $$z_{\min}(T) \to +\infty, \quad z_{\max}(T) \to +\infty,$$
  while by the Mean Value Theorem on $[\tau_1(T), \tau_2(T)] \subset [0, T]$,
  $z_{\max}(T) - z_{\min}(T) \to 0$ as $T \to 0^+$ (strengthening the v2 bound
  $\limsup_{T \to 0^+} (z_{\max}(T) - z_{\min}(T)) < \infty$).

## Main declarations

* `Papers.arxiv_2601_12210.CascadeSystem.zApproxError`: uniform error bound
  $\sum_{i=1}^3 |w_i| \frac{\mathrm{e}^{-a_i T}}{1 - \mathrm{e}^{-a_i T}}$ for
  $|z(\tau, T) - g(\tau)|$ on $[0, \infty)$.
* `Papers.arxiv_2601_12210.CascadeSystem.abs_zOutput_sub_impulseResponse_le`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_zApproxError_atTop`: uniform convergence of
  $z(\cdot, T)$ to $g$ on $[0, \infty)$ as $T \to \infty$.
* `Papers.arxiv_2601_12210.CascadeSystem.tendsto_zMin_atTop`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_zMax_atTop`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_tau1_atTop`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_tau2_atTop`: Corollary 6.2 limits as $T \to
  \infty$.
* `Papers.arxiv_2601_12210.CascadeSystem.sum_modalWeight_div_abs_poles`,
  `Papers.arxiv_2601_12210.CascadeSystem.neg_output_A_inv_mulVec_B`: steady-state gain identity
  $-C A^{-1} B = \sum_{i=1}^3 \frac{w_i}{a_i} = \frac{g_1 g_2}{a_1 a_2 a_3} > 0$.
* `Papers.arxiv_2601_12210.CascadeSystem.tendsto_mul_zMin_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_mul_zMax_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_zMin_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_zMax_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_zMax_sub_zMin_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.isBoundedUnder_zMax_sub_zMin_nhdsWithin_zero`:
  Corollary 6.3 limits and boundedness as $T \to 0^+$.

## Source correspondence

* Corollary 6.2 (`\label{eq:limits}`) ->
  `Papers.arxiv_2601_12210.CascadeSystem.zApproxError`,
  `Papers.arxiv_2601_12210.CascadeSystem.abs_zOutput_sub_impulseResponse_le`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_zApproxError_atTop`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_zMin_atTop`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_zMax_atTop`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_tau1_atTop`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_tau2_atTop`
* Corollary 6.3 (`\label{eq:limits1}`) ->
  `Papers.arxiv_2601_12210.CascadeSystem.sum_modalWeight_div_abs_poles`,
  `Papers.arxiv_2601_12210.CascadeSystem.neg_output_A_inv_mulVec_B`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_mul_zOutput_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_mul_zMin_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_mul_zMax_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_zMin_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_zMax_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.exists_zMax_sub_zMin_eq_mul_zDerivTau`,
  `Papers.arxiv_2601_12210.CascadeSystem.tendsto_zMax_sub_zMin_nhdsWithin_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.isBoundedUnder_zMax_sub_zMin_nhdsWithin_zero`
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12210

open Matrix NormedSpace

namespace CascadeSystem

variable (sys : CascadeSystem)

/-! ### Uniform Approximation of $z(\tau, T)$ by $g(\tau)$ and Corollary 5 (`\label{eq:limits}`) -/

/-- The uniform approximation error bound
$\sum_{i=1}^3 |w_i| \frac{\mathrm{e}^{-a_i T}}{1 - \mathrm{e}^{-a_i T}}$
bounding $|z(\tau, T) - g(\tau)|$ for all $\tau \ge 0$ and $T > 0$. -/
def zApproxError (T : ℝ) : ℝ :=
  ∑ i : Fin 3,
    |sys.modalWeight i| * (Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i)))

theorem zApproxError_def (T : ℝ) :
    sys.zApproxError T =
      ∑ i : Fin 3,
        |sys.modalWeight i| * (Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i))) := by
  rfl

@[simp, grind =]
theorem zApproxError_apply (T : ℝ) :
    sys.zApproxError T =
      ∑ i : Fin 3,
        |sys.modalWeight i| * (Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i))) := by
  rfl

/-- For $T > 0$, the uniform approximation error bound `sys.zApproxError T` is strictly positive. -/
theorem zApproxError_pos {T : ℝ} (hT : 0 < T) : 0 < sys.zApproxError T := by
  rw [zApproxError_def]
  refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
  have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
  have hsub : 0 < 1 - Real.exp (T * sys.poles i) := sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)
  exact mul_pos (abs_pos.mpr (sys.modalWeight_ne_zero i)) (div_pos (Real.exp_pos _) hsub)

/-- For $T > 0$, `sys.zApproxError T` is nonnegative. -/
theorem zApproxError_nonneg {T : ℝ} (hT : 0 < T) : 0 ≤ sys.zApproxError T :=
  (sys.zApproxError_pos hT).le

/-- For $T > 0$ and $\tau \ge 0$, the impulse response $g(\tau)$ is strictly bounded above by the
1-cycle output $z(\tau, T) = \sum_{k=0}^\infty g(\tau + k T)$. -/
theorem impulseResponse_lt_zOutput {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T) :
    sys.impulseResponse τ < sys.zOutput τ T := by
  have hsum := sys.hasSum_impulseResponse_zOutput τ hT
  have hnonneg : ∀ k : ℕ, 0 ≤ sys.impulseResponse (τ + (k : ℝ) * T) := fun k ↦
    sys.impulseResponse_nonneg (add_nonneg hτ (mul_nonneg k.cast_nonneg hT.le))
  have hle : ∑ k ∈ ({0, 1} : Finset ℕ), sys.impulseResponse (τ + (k : ℝ) * T) ≤ sys.zOutput τ T :=
    sum_le_hasSum ({0, 1} : Finset ℕ) (fun k _ ↦ hnonneg k) hsum
  rw [Finset.sum_pair zero_ne_one] at hle
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at hle
  have h1 : 0 < sys.impulseResponse (τ + T) := sys.impulseResponse_pos (by linarith)
  linarith

/-- For $T > 0$ and $\tau \ge 0$, $g(\tau) \le z(\tau, T)$. -/
theorem impulseResponse_le_zOutput {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T) :
    sys.impulseResponse τ ≤ sys.zOutput τ T :=
  (sys.impulseResponse_lt_zOutput hτ hT).le

/-- Exact modal expansion of the difference $z(\tau, T) - g(\tau)$ for $T > 0$:
$$z(\tau, T) - g(\tau) =
  \sum_{i=1}^3 w_i \mathrm{e}^{-a_i \tau} \frac{\mathrm{e}^{-a_i T}}{1 - \mathrm{e}^{-a_i T}}.$$ -/
theorem zOutput_sub_impulseResponse (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.zOutput τ T - sys.impulseResponse τ =
      ∑ i : Fin 3,
        sys.modalWeight i * Real.exp (τ * sys.poles i) *
          (Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i))) := by
  rw [sys.zOutput_eq_expPoly τ hT, sys.impulseResponse_eq_expPoly τ, expPoly_apply, expPoly_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
  have hne : 1 - Real.exp (T * sys.poles i) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)).ne'
  rw [zModalCoeff_apply]
  field_simp
  ring

/-- Uniform error estimate on $[0, \infty)$ for $T > 0$ (line 363):
$|z(\tau, T) - g(\tau)| \le \mathrm{zApproxError}(T)$. -/
theorem abs_zOutput_sub_impulseResponse_le {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T) :
    |sys.zOutput τ T - sys.impulseResponse τ| ≤ sys.zApproxError T := by
  rw [sys.zOutput_sub_impulseResponse τ hT, zApproxError_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
  have hsub : 0 < 1 - Real.exp (T * sys.poles i) := sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)
  have hdiv_pos : 0 < Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i)) :=
    div_pos (Real.exp_pos _) hsub
  have hexp_le : Real.exp (τ * sys.poles i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hτ (sys.poles_neg i).le)
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hdiv_pos]
  calc
    |sys.modalWeight i| * Real.exp (τ * sys.poles i) *
        (Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i)))
      ≤ |sys.modalWeight i| * 1 *
          (Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)) hdiv_pos.le
    _ = |sys.modalWeight i| *
          (Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i))) := by ring

/-- For $T > 0$ and $\tau \ge 0$, $z(\tau, T) \le g(\tau) + \mathrm{zApproxError}(T)$. -/
theorem zOutput_le_impulseResponse_add_zApproxError {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T) :
    sys.zOutput τ T ≤ sys.impulseResponse τ + sys.zApproxError T := by
  linarith [(abs_le.mp (sys.abs_zOutput_sub_impulseResponse_le hτ hT)).2]

/-- The uniform error bound `sys.zApproxError T` vanishes as $T \to \infty$ (line 363). -/
theorem tendsto_zApproxError_atTop :
    Filter.Tendsto sys.zApproxError Filter.atTop (nhds 0) := by
  have hterm (i : Fin 3) :
      Filter.Tendsto
        (fun T : ℝ ↦
          |sys.modalWeight i| * (Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i))))
        Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun T : ℝ ↦ T * sys.poles i) Filter.atTop Filter.atBot :=
      Filter.Tendsto.atTop_mul_const_of_neg (sys.poles_neg i) Filter.tendsto_id
    have hexp : Filter.Tendsto (fun T : ℝ ↦ Real.exp (T * sys.poles i)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin
    have hsub :
        Filter.Tendsto (fun T : ℝ ↦ 1 - Real.exp (T * sys.poles i)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hexp
    have hdiv :
        Filter.Tendsto
          (fun T : ℝ ↦ Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i)))
          Filter.atTop (nhds (0 / (1 - 0))) :=
      hexp.div hsub (by norm_num)
    simpa using hdiv.const_mul |sys.modalWeight i|
  have hfun : sys.zApproxError = fun T ↦
      |sys.modalWeight 0| * (Real.exp (T * sys.poles 0) / (1 - Real.exp (T * sys.poles 0))) +
        |sys.modalWeight 1| * (Real.exp (T * sys.poles 1) / (1 - Real.exp (T * sys.poles 1))) +
        |sys.modalWeight 2| * (Real.exp (T * sys.poles 2) / (1 - Real.exp (T * sys.poles 2))) := by
    ext T
    rw [zApproxError_def, Fin.sum_univ_three]
  rw [hfun]
  simpa using ((hterm 0).add (hterm 1)).add (hterm 2)

/-- Pointwise convergence $\lim_{T \to \infty} z(\tau, T) = g(\tau)$ for every $\tau \ge 0$. -/
theorem tendsto_zOutput_atTop {τ : ℝ} (hτ : 0 ≤ τ) :
    Filter.Tendsto (fun T ↦ sys.zOutput τ T) Filter.atTop (nhds (sys.impulseResponse τ)) := by
  have hupper :
      Filter.Tendsto (fun T ↦ sys.impulseResponse τ + sys.zApproxError T)
        Filter.atTop (nhds (sys.impulseResponse τ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := sys.impulseResponse τ)).add sys.tendsto_zApproxError_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    exact sys.impulseResponse_le_zOutput hτ hT
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    exact sys.zOutput_le_impulseResponse_add_zApproxError hτ hT

/-- **Corollary 5 (`\label{eq:limits}`)**: $\lim_{T \to \infty} z_{\min}(T) = 0$. -/
theorem tendsto_zMin_atTop : Filter.Tendsto sys.zMin Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    sys.tendsto_zApproxError_atTop ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    exact (sys.zMin_pos hT).le
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    have h1 : sys.zMin T ≤ sys.zOutput 0 T := (sys.zMin_lt_zOutput_zero hT).le
    have h2 : sys.zOutput 0 T ≤ sys.impulseResponse 0 + sys.zApproxError T :=
      sys.zOutput_le_impulseResponse_add_zApproxError le_rfl hT
    rw [sys.impulseResponse_zero, zero_add] at h2
    exact h1.trans h2

/-- **Corollary 5 (`\label{eq:limits}`)**: $\lim_{T \to \infty} z_{\max}(T) = g(t_*)$. -/
theorem tendsto_zMax_atTop :
    Filter.Tendsto sys.zMax Filter.atTop (nhds (sys.impulseResponse sys.tStar)) := by
  have hupper :
      Filter.Tendsto (fun T ↦ sys.impulseResponse sys.tStar + sys.zApproxError T)
        Filter.atTop (nhds (sys.impulseResponse sys.tStar)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := sys.impulseResponse sys.tStar)).add
        sys.tendsto_zApproxError_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop sys.tStar] with T hT
    have hT_pos : 0 < T := sys.tStar_pos.trans_le hT
    calc
      sys.impulseResponse sys.tStar ≤ sys.zOutput sys.tStar T :=
        sys.impulseResponse_le_zOutput sys.tStar_pos.le hT_pos
      _ ≤ sys.zMax T := sys.zOutput_le_zMax hT_pos ⟨sys.tStar_pos.le, hT⟩
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    have hτ₂ : 0 ≤ sys.tau2 T := (sys.tau2_pos hT).le
    calc
      sys.zMax T = sys.zOutput (sys.tau2 T) T := sys.zMax_def T
      _ ≤ sys.impulseResponse (sys.tau2 T) + sys.zApproxError T :=
        sys.zOutput_le_impulseResponse_add_zApproxError hτ₂ hT
      _ ≤ sys.impulseResponse sys.tStar + sys.zApproxError T :=
        add_le_add_left (sys.impulseResponse_le_tStar hτ₂) _

/-- As $T \to \infty$, $g(\tau_1(T)) \to 0$. -/
theorem tendsto_impulseResponse_tau1_atTop :
    Filter.Tendsto (fun T ↦ sys.impulseResponse (sys.tau1 T)) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds sys.tendsto_zMin_atTop ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    exact sys.impulseResponse_nonneg (sys.tau1_pos hT).le
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    rw [sys.zMin_def T]
    exact sys.impulseResponse_le_zOutput (sys.tau1_pos hT).le hT

/-- **Corollary 5 (`\label{eq:limits}`)**: $\lim_{T \to \infty} \tau_1(T) = 0$. -/
theorem tendsto_tau1_atTop : Filter.Tendsto sys.tau1 Filter.atTop (nhds 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    exact ha.trans (sys.tau1_pos hT)
  · let ε : ℝ := min b sys.tStar
    have hε_pos : 0 < ε := lt_min hb sys.tStar_pos
    have hε_le_b : ε ≤ b := min_le_left b sys.tStar
    have hε_le_tStar : ε ≤ sys.tStar := min_le_right b sys.tStar
    have hgε : 0 < sys.impulseResponse ε := sys.impulseResponse_pos hε_pos
    filter_upwards [Filter.eventually_gt_atTop 0,
      sys.tendsto_impulseResponse_tau1_atTop.eventually (gt_mem_nhds hgε)] with T hT hgT
    have hlt : sys.tau1 T < ε := by
      by_contra hge
      have hle : sys.impulseResponse ε ≤ sys.impulseResponse (sys.tau1 T) :=
        sys.strictMonoOn_impulseResponse_Icc.monotoneOn ⟨hε_pos.le, hε_le_tStar⟩
          ⟨(sys.tau1_pos hT).le, (sys.tau1_lt_tStar hT).le⟩ (not_lt.mp hge)
      linarith
    exact hlt.trans_le hε_le_b

/-- As $T \to \infty$, $g(\tau_2(T)) \to g(t_*)$. -/
theorem tendsto_impulseResponse_tau2_atTop :
    Filter.Tendsto (fun T ↦ sys.impulseResponse (sys.tau2 T))
      Filter.atTop (nhds (sys.impulseResponse sys.tStar)) := by
  have hlower :
      Filter.Tendsto (fun T ↦ sys.zMax T - sys.zApproxError T)
        Filter.atTop (nhds (sys.impulseResponse sys.tStar)) := by
    simpa only [sub_zero] using sys.tendsto_zMax_atTop.sub sys.tendsto_zApproxError_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    have hle := sys.zOutput_le_impulseResponse_add_zApproxError (sys.tau2_pos hT).le hT
    rw [← sys.zMax_def T] at hle
    linarith
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    exact sys.impulseResponse_le_tStar (sys.tau2_pos hT).le

/-- **Corollary 5 (`\label{eq:limits}`)**: $\lim_{T \to \infty} \tau_2(T) = t_*$. -/
theorem tendsto_tau2_atTop : Filter.Tendsto sys.tau2 Filter.atTop (nhds sys.tStar) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · let c : ℝ := max a 0
    have hc_nonneg : 0 ≤ c := le_max_right a 0
    have ha_le_c : a ≤ c := le_max_left a 0
    have hc_lt : c < sys.tStar := max_lt ha sys.tStar_pos
    have hgc : sys.impulseResponse c < sys.impulseResponse sys.tStar :=
      sys.strictMonoOn_impulseResponse_Icc ⟨hc_nonneg, hc_lt.le⟩
        ⟨sys.tStar_pos.le, le_rfl⟩ hc_lt
    filter_upwards [Filter.eventually_gt_atTop 0,
      sys.tendsto_impulseResponse_tau2_atTop.eventually (lt_mem_nhds hgc)] with T hT hgT
    have hlt : c < sys.tau2 T := by
      by_contra hle
      have hge : sys.impulseResponse (sys.tau2 T) ≤ sys.impulseResponse c :=
        sys.strictMonoOn_impulseResponse_Icc.monotoneOn
          ⟨(sys.tau2_pos hT).le, (sys.tau2_lt_tStar hT).le⟩
          ⟨hc_nonneg, hc_lt.le⟩ (not_lt.mp hle)
      linarith
    exact ha_le_c.trans_lt hlt
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    exact (sys.tau2_lt_tStar hT).trans hb

/-! ### Steady-State Gain $-C A^{-1} B$ and Corollary 6 (`\label{eq:limits1}`) as $T \to 0^+$ -/

/-- Partial-fraction identity for the steady-state gain:
$\sum_{i=1}^3 \frac{w_i}{a_i} = \frac{g_1 g_2}{a_1 a_2 a_3}$. -/
theorem sum_modalWeight_div_abs_poles :
    ∑ i : Fin 3, sys.modalWeight i / (-sys.poles i) =
      sys.g₁ * sys.g₂ / (sys.a₁ * sys.a₂ * sys.a₃) := by
  have ha₁ : sys.a₁ ≠ 0 := sys.a₁_pos.ne'
  have ha₂ : sys.a₂ ≠ 0 := sys.a₂_pos.ne'
  have ha₃ : sys.a₃ ≠ 0 := sys.a₃_pos.ne'
  have h₂₁ : sys.a₂ - sys.a₁ ≠ 0 := sub_ne_zero.mpr sys.a₁_ne_a₂.symm
  have h₃₁ : sys.a₃ - sys.a₁ ≠ 0 := sub_ne_zero.mpr sys.a₁_ne_a₃.symm
  have h₁₂ : sys.a₁ - sys.a₂ ≠ 0 := sub_ne_zero.mpr sys.a₁_ne_a₂
  have h₃₂ : sys.a₃ - sys.a₂ ≠ 0 := sub_ne_zero.mpr sys.a₂_ne_a₃.symm
  have h₁₃ : sys.a₁ - sys.a₃ ≠ 0 := sub_ne_zero.mpr sys.a₁_ne_a₃
  have h₂₃ : sys.a₂ - sys.a₃ ≠ 0 := sub_ne_zero.mpr sys.a₂_ne_a₃
  rw [Fin.sum_univ_three]
  simp only [modalWeight_zero, modalWeight_one, modalWeight_two,
    poles_zero, poles_one, poles_two, neg_neg]
  field_simp
  ring

/-- Positivity of the steady-state gain $\frac{g_1 g_2}{a_1 a_2 a_3} > 0$. -/
theorem steadyStateGain_pos : 0 < sys.g₁ * sys.g₂ / (sys.a₁ * sys.a₂ * sys.a₃) :=
  div_pos (mul_pos sys.g₁_pos sys.g₂_pos)
    (mul_pos (mul_pos sys.a₁_pos sys.a₂_pos) sys.a₃_pos)

/-- Explicit Opitz representation of $A^{-1}$: `sys.A⁻¹ = sys.opitzMatrix (fun s ↦ s⁻¹)`. -/
theorem A_inv_eq_opitzMatrix : sys.A⁻¹ = sys.opitzMatrix (fun s ↦ s⁻¹) := by
  rw [← sys.opitzMatrix_id, sys.opitzMatrix_inv fun i ↦ (sys.poles_neg i).ne]

/-- Steady-state gain formula (line 379):
$-C A^{-1} B = \frac{g_1 g_2}{a_1 a_2 a_3}$. -/
theorem neg_output_A_inv_mulVec_B :
    -sys.output (sys.A⁻¹.mulVec sys.B) =
      sys.g₁ * sys.g₂ / (sys.a₁ * sys.a₂ * sys.a₃) := by
  rw [sys.A_inv_eq_opitzMatrix, sys.output_opitzMatrix_mulVec_B, ← Finset.sum_neg_distrib,
    ← sys.sum_modalWeight_div_abs_poles]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv, inv_neg, mul_neg]

/-- As $T \to 0^+$, $\frac{T}{1 - \mathrm{e}^{-a_i T}} \to \frac{1}{a_i}$ for each
$i \in \{0, 1, 2\}$. -/
theorem tendsto_div_one_sub_exp_mul_nhdsWithin_zero (i : Fin 3) :
    Filter.Tendsto (fun T : ℝ ↦ T / (1 - Real.exp (T * sys.poles i)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (-sys.poles i))) := by
  have hd : HasDerivAt (fun T : ℝ ↦ 1 - Real.exp (T * sys.poles i)) (-sys.poles i) 0 := by
    have h1 : HasDerivAt (fun T : ℝ ↦ T * sys.poles i) (1 * sys.poles i) 0 :=
      (hasDerivAt_id 0).mul_const (sys.poles i)
    simpa using h1.exp.const_sub 1
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ hx ↦ ne_of_gt hx
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 hsub)
  have hslope' :
      Filter.Tendsto (fun T : ℝ ↦ (1 - Real.exp (T * sys.poles i)) / T)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-sys.poles i)) := by
    refine hslope.congr fun T ↦ ?_
    simp [slope_def_field]
  have hinv := hslope'.inv₀ (neg_ne_zero.mpr (sys.poles_neg i).ne)
  simpa [one_div] using hinv

/-- For any function $\tau : \mathbb{R} \to \mathbb{R}$ satisfying $0 \le \tau(T) \le T$ for all
$T > 0$, $\lim_{T \to 0^+} \tau(T) = 0$. -/
theorem tendsto_of_nonneg_of_le_self_nhdsWithin_zero {τ : ℝ → ℝ}
    (hτ : ∀ T > 0, τ T ∈ Set.Icc 0 T) :
    Filter.Tendsto τ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T hT
    exact (hτ T hT).1
  · filter_upwards [self_mem_nhdsWithin] with T hT
    exact (hτ T hT).2

/-- For any $\tau : \mathbb{R} \to \mathbb{R}$ with $0 \le \tau(T) \le T$ for $T > 0$,
$\lim_{T \to 0^+} \mathrm{e}^{-a_i \tau(T)} = 1$. -/
theorem tendsto_exp_mul_poles_nhdsWithin_zero {τ : ℝ → ℝ}
    (hτ : ∀ T > 0, τ T ∈ Set.Icc 0 T) (i : Fin 3) :
    Filter.Tendsto (fun T ↦ Real.exp (τ T * sys.poles i))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (t * sys.poles i)) :=
    Real.continuous_exp.comp (continuous_id.mul continuous_const)
  have hcomp := (hcont.tendsto 0).comp (tendsto_of_nonneg_of_le_self_nhdsWithin_zero hτ)
  simpa only [zero_mul, Real.exp_zero, Function.comp_def] using hcomp

/-- As $T \to 0^+$, for any $\tau(T) \in [0, T]$,
$T z(\tau(T), T) \to -C A^{-1} B = \frac{g_1 g_2}{a_1 a_2 a_3}$ (lines 379–381). -/
theorem tendsto_mul_zOutput_nhdsWithin_zero {τ : ℝ → ℝ}
    (hτ : ∀ T > 0, τ T ∈ Set.Icc 0 T) :
    Filter.Tendsto (fun T ↦ T * sys.zOutput (τ T) T)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sys.g₁ * sys.g₂ / (sys.a₁ * sys.a₂ * sys.a₃))) := by
  have hterm (i : Fin 3) :
      Filter.Tendsto
        (fun T : ℝ ↦
          sys.modalWeight i * (T / (1 - Real.exp (T * sys.poles i))) *
            Real.exp (τ T * sys.poles i))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (sys.modalWeight i / (-sys.poles i))) := by
    have h1 := (sys.tendsto_div_one_sub_exp_mul_nhdsWithin_zero i).const_mul (sys.modalWeight i)
    have h2 := h1.mul (sys.tendsto_exp_mul_poles_nhdsWithin_zero hτ i)
    simpa [div_eq_mul_inv] using h2
  have hsum :
      Filter.Tendsto
        (fun T : ℝ ↦ ∑ i : Fin 3,
          sys.modalWeight i * (T / (1 - Real.exp (T * sys.poles i))) *
            Real.exp (τ T * sys.poles i))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ i : Fin 3, sys.modalWeight i / (-sys.poles i))) := by
    simp only [Fin.sum_univ_three]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  rw [sys.sum_modalWeight_div_abs_poles] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [sys.zOutput_eq_expPoly (τ T) hT, expPoly_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zModalCoeff_apply]
  ring

/-- As $T \to 0^+$, $T z(0, T) \to \frac{g_1 g_2}{a_1 a_2 a_3}$ (line 381). -/
theorem tendsto_mul_zOutput_zero_nhdsWithin_zero :
    Filter.Tendsto (fun T ↦ T * sys.zOutput 0 T)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sys.g₁ * sys.g₂ / (sys.a₁ * sys.a₂ * sys.a₃))) :=
  sys.tendsto_mul_zOutput_nhdsWithin_zero fun _ hT ↦ ⟨le_rfl, hT.le⟩

/-- As $T \to 0^+$, $T z_{\min}(T) \to \frac{g_1 g_2}{a_1 a_2 a_3}$. -/
theorem tendsto_mul_zMin_nhdsWithin_zero :
    Filter.Tendsto (fun T ↦ T * sys.zMin T)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sys.g₁ * sys.g₂ / (sys.a₁ * sys.a₂ * sys.a₃))) := by
  have h := sys.tendsto_mul_zOutput_nhdsWithin_zero fun _ hT ↦ sys.tau1_mem_Icc hT
  exact h.congr fun T ↦ by rw [sys.zMin_def T]

/-- As $T \to 0^+$, $T z_{\max}(T) \to \frac{g_1 g_2}{a_1 a_2 a_3}$. -/
theorem tendsto_mul_zMax_nhdsWithin_zero :
    Filter.Tendsto (fun T ↦ T * sys.zMax T)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sys.g₁ * sys.g₂ / (sys.a₁ * sys.a₂ * sys.a₃))) := by
  have h := sys.tendsto_mul_zOutput_nhdsWithin_zero fun _ hT ↦ sys.tau2_mem_Icc hT
  exact h.congr fun T ↦ by rw [sys.zMax_def T]

/-- As $T \to 0^+$, $z(0, T) \to +\infty$ (line 381). -/
theorem tendsto_zOutput_zero_nhdsWithin_zero :
    Filter.Tendsto (fun T ↦ sys.zOutput 0 T) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hmul :
      Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * (T * sys.zOutput 0 T))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.Tendsto.atTop_mul_pos sys.steadyStateGain_pos
      tendsto_inv_nhdsGT_zero sys.tendsto_mul_zOutput_zero_nhdsWithin_zero
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  exact inv_mul_cancel_left₀ hT.ne' _

/-- **Corollary 6 (`\label{eq:limits1}`)**: $\lim_{T \to 0^+} z_{\min}(T) = +\infty$. -/
theorem tendsto_zMin_nhdsWithin_zero :
    Filter.Tendsto sys.zMin (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hmul :
      Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * (T * sys.zMin T))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.Tendsto.atTop_mul_pos sys.steadyStateGain_pos
      tendsto_inv_nhdsGT_zero sys.tendsto_mul_zMin_nhdsWithin_zero
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  exact inv_mul_cancel_left₀ hT.ne' _

/-- **Corollary 6 (`\label{eq:limits1}`)**: $\lim_{T \to 0^+} z_{\max}(T) = +\infty$. -/
theorem tendsto_zMax_nhdsWithin_zero :
    Filter.Tendsto sys.zMax (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hmul :
      Filter.Tendsto (fun T : ℝ ↦ T⁻¹ * (T * sys.zMax T))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.Tendsto.atTop_mul_pos sys.steadyStateGain_pos
      tendsto_inv_nhdsGT_zero sys.tendsto_mul_zMax_nhdsWithin_zero
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
  exact inv_mul_cancel_left₀ hT.ne' _

/-- As $T \to 0^+$, for any $\tau(T) \in [0, T]$,
$T \frac{\partial z}{\partial \tau}(\tau(T), T) \to -\sum_{i=1}^3 w_i = 0$ (line 387). -/
theorem tendsto_mul_zDerivTau_nhdsWithin_zero {τ : ℝ → ℝ}
    (hτ : ∀ T > 0, τ T ∈ Set.Icc 0 T) :
    Filter.Tendsto (fun T ↦ T * sys.zDerivTau (τ T) T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hterm (i : Fin 3) :
      Filter.Tendsto
        (fun T : ℝ ↦
          sys.modalWeight i * sys.poles i * (T / (1 - Real.exp (T * sys.poles i))) *
            Real.exp (τ T * sys.poles i))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-sys.modalWeight i)) := by
    have h1 := (sys.tendsto_div_one_sub_exp_mul_nhdsWithin_zero i).const_mul
      (sys.modalWeight i * sys.poles i)
    have h2 := h1.mul (sys.tendsto_exp_mul_poles_nhdsWithin_zero hτ i)
    have hval :
        sys.modalWeight i * sys.poles i * (1 / (-sys.poles i)) * 1 = -sys.modalWeight i := by
      have hp : sys.poles i ≠ 0 := (sys.poles_neg i).ne
      field_simp
    rwa [hval] at h2
  have hsum :
      Filter.Tendsto
        (fun T : ℝ ↦ ∑ i : Fin 3,
          sys.modalWeight i * sys.poles i * (T / (1 - Real.exp (T * sys.poles i))) *
            Real.exp (τ T * sys.poles i))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ i : Fin 3, -sys.modalWeight i)) := by
    simp only [Fin.sum_univ_three]
    exact ((hterm 0).add (hterm 1)).add (hterm 2)
  rw [Finset.sum_neg_distrib, sys.sum_modalWeight, neg_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [sys.zDerivTau_eq_expPoly (τ T) hT, expPoly_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zModalCoeff_apply]
  ring

/-- Mean Value Theorem representation of $z_{\max}(T) - z_{\min}(T)$ for $T > 0$ (lines 384–387):
there exists $\xi \in (\tau_1(T), \tau_2(T))$ such that
$z_{\max}(T) - z_{\min}(T) = (\tau_2(T) - \tau_1(T)) \frac{\partial z}{\partial \tau}(\xi, T)$. -/
theorem exists_zMax_sub_zMin_eq_mul_zDerivTau {T : ℝ} (hT : 0 < T) :
    ∃ ξ ∈ Set.Ioo (sys.tau1 T) (sys.tau2 T),
      sys.zMax T - sys.zMin T = (sys.tau2 T - sys.tau1 T) * sys.zDerivTau ξ T := by
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (fun s ↦ sys.zOutput s T)
    (fun s ↦ sys.zDerivTau s T) (sys.tau1_lt_tau2 hT) (sys.continuous_zOutput hT).continuousOn
    (fun x _ ↦ sys.hasDerivAt_zOutput x hT)
  refine ⟨ξ, hξ, ?_⟩
  have hne : sys.tau2 T - sys.tau1 T ≠ 0 := sub_ne_zero.mpr (sys.tau1_lt_tau2 hT).ne'
  rw [← sys.zMax_def T, ← sys.zMin_def T, eq_div_iff hne] at hξe
  linarith

/-- **Corollary 6 (`\label{eq:limits1}`, lines 368 and 383–388)**:
$\lim_{T \to 0^+} (z_{\max}(T) - z_{\min}(T)) = 0$. -/
theorem tendsto_zMax_sub_zMin_nhdsWithin_zero :
    Filter.Tendsto (fun T ↦ sys.zMax T - sys.zMin T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let ξ : ℝ → ℝ := fun T ↦
    if hT : 0 < T then (sys.exists_zMax_sub_zMin_eq_mul_zDerivTau hT).choose else 0
  have hξ_mem : ∀ T > 0, ξ T ∈ Set.Ioo (sys.tau1 T) (sys.tau2 T) := fun T hT ↦ by
    simp only [ξ, hT, ↓reduceDIte]
    exact (sys.exists_zMax_sub_zMin_eq_mul_zDerivTau hT).choose_spec.1
  have hξ_eq : ∀ T > 0,
      sys.zMax T - sys.zMin T = (sys.tau2 T - sys.tau1 T) * sys.zDerivTau (ξ T) T := fun T hT ↦ by
    simp only [ξ, hT, ↓reduceDIte]
    exact (sys.exists_zMax_sub_zMin_eq_mul_zDerivTau hT).choose_spec.2
  have hξ_Icc : ∀ T > 0, ξ T ∈ Set.Icc 0 T := fun T hT ↦
    ⟨((sys.tau1_pos hT).trans (hξ_mem T hT).1).le,
      ((hξ_mem T hT).2.trans (sys.tau2_lt_self hT)).le⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (sys.tendsto_mul_zDerivTau_nhdsWithin_zero hξ_Icc) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T hT
    exact sub_nonneg.mpr (sys.zMin_lt_zMax hT).le
  · filter_upwards [self_mem_nhdsWithin] with T hT
    rw [hξ_eq T hT]
    have hderiv_pos : 0 < sys.zDerivTau (ξ T) T :=
      sys.zDerivTau_pos_of_mem_Ioo hT (hξ_mem T hT)
    have hsub_le : sys.tau2 T - sys.tau1 T ≤ T := by
      linarith [sys.tau1_pos hT, sys.tau2_lt_self hT]
    exact mul_le_mul_of_nonneg_right hsub_le hderiv_pos.le

/-- **Corollary 6 (`\label{eq:limits1}`)**:
$\limsup_{T \to 0^+} (z_{\max}(T) - z_{\min}(T)) < \infty$, expressed as upper boundedness along
$\mathcal{N}_{>0}(0)$. -/
theorem isBoundedUnder_zMax_sub_zMin_nhdsWithin_zero :
    Filter.IsBoundedUnder (· ≤ ·) (nhdsWithin 0 (Set.Ioi 0))
      (fun T ↦ sys.zMax T - sys.zMin T) :=
  sys.tendsto_zMax_sub_zMin_nhdsWithin_zero.isBoundedUnder_le

/-- Explicit eventual upper bound for $z_{\max}(T) - z_{\min}(T)$ as $T \to 0^+$. -/
theorem exists_eventually_zMax_sub_zMin_le_nhdsWithin_zero :
    ∃ B : ℝ, ∀ᶠ T in nhdsWithin 0 (Set.Ioi 0), sys.zMax T - sys.zMin T ≤ B := by
  simpa [Filter.IsBoundedUnder, Filter.IsBounded] using
    sys.isBoundedUnder_zMax_sub_zMin_nhdsWithin_zero

end CascadeSystem

end Papers.arxiv_2601_12210

end
