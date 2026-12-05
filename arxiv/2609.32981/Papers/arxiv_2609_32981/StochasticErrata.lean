module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonghong Yao, Lateef O. Jolaoso, Yekini
   Shehu, Jen-Chih Yao, "Primal Methods for Constrained Variational Inequalities: Optimal Rates,
   Feasibility Trade-offs, and Lower Bounds", arXiv:2609.32981,
   https://arxiv.org/abs/2609.32981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32981.StochasticStrong

import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Optimization.GameTheory.CoerciveInequality

/-!
# Stochastic OPCGM: Section 8 Counterexamples

This module formalizes the four Section 8 (`\label{sec:stochastic}`) counterexamples for *Primal
Methods for Constrained Variational Inequalities: Optimal Rates, Feasibility Trade-offs, and Lower
Bounds* (`arXiv:2609.32981`, compiled source `main_5.tex`), verifying under standard Lean axioms
why each boundary hypothesis in `Papers.«arxiv-2609.32981».StochasticMonotone` and
`Papers.«arxiv-2609.32981».StochasticStrong` is needed.

## Main declarations

* `erratum_stochastic_const_epsQP`:
  constant positive QP tolerance (`main_5.tex` lines 828, 839, 851, 879) permits $v_t \equiv 0$ on
  a feasible non-optimal point, leaving a constant optimality gap of $2$ for all $T \ge 1$.
* `erratum_stochastic_slow_rate`:
  the contraction factor $1 - \mu\eta_t / 2 = 1 - 1/(2(t+1))$ (`main_5.tex` lines 885–887) satisfies
  $r_t \ge 1 / (2\sqrt{t})$ for all $t \ge 1$ and cannot decay at $\mathcal{O}(1/T)$.
* `erratum_stochastic_global_M`:
  no globally $\mu$-strongly monotone operator on $\mathbb{R}^d$ ($d \ge 1$) admits a globally
  bounded unbiased oracle $\|\tilde F(x, \omega)\| \le M$ (`main_5.tex` line 837), motivating
  restriction of the oracle norm bound to $\overline{B}(0, R)$.
* `erratum_stochastic_strong_15_112`:
  with $\alpha = M/D = 18 \ge 2\mu$ and $R = 2D + 4M/\alpha = 72$, when $0 \notin \mathcal{C}$ and
  the exterior VI condition fails on $\overline{B}(0, R)$, iterates lock onto the infeasible
  boundary point $\frac{72}{113}(15, 112)$ for all $t \ge 1$ (`main_5.tex` lines 841, 883–894).

## Source correspondence

Anchored to `main_5.tex`, Section `\label{sec:stochastic}`:
* `\label{alg:stochastic}`, `\label{thm:stochastic}`: `erratum_stochastic_const_epsQP`,
  `erratum_stochastic_slow_rate`, `erratum_stochastic_global_M`,
  `erratum_stochastic_strong_15_112`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset Set Topology
open scoped BigOperators NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2609_32981

section Section8Errata

/-- Constant-tolerance suboptimality counterexample for stochastic primal QP trajectories: on
`smoothedBallG (d := 1)` (`[-1, 1]`) with constant monotone operator $F \equiv 1$, feasible initial
point $x_0 = 1$, canonical parameters $M = 1$, $\alpha = M/D = 1$, $R = 6$, $b = 1$, $\sigma = 0$,
and constant positive QP tolerance $\varepsilon_{\mathrm{QP}} \equiv 32$, the zero velocity
$v_t \equiv 0$ defines a valid `IsAlgStochRun` trajectory for all $T$, keeping $x_t \equiv 1$ and
$\mathbb{E}[\langle F(-1), \bar{x}_T - (-1) \rangle] = 2$ for every $T \ge 1$. -/
theorem erratum_stochastic_const_epsQP :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let g := smoothedBallG (d := 1)
    let gradG := smoothedBallGradG (d := 1)
    let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let zOpt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    let μ : Measure PUnit := Measure.dirac PUnit.unit
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace PUnit) :=
      ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    let Ftilde : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1) → PUnit → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ z _ ↦ F z
    let Vbar : ℝ := Real.sqrt (48 * 1 ^ 2 + 12 * 1 ^ 2 * 6 ^ 2)
    let eta : ℕ → ℝ := fun t ↦ (1 / (5 * Vbar)) / Real.sqrt ((t : ℝ) + 1)
    let epsQP : ℕ → ℝ := fun _ ↦ 32
    let x : ℕ → PUnit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ x0
    let v : ℕ → PUnit → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    AssumpF F 6 1 ∧ AssumpG g gradG 1 1 1 ∧ AssumpLICQ g gradG 6 (1 / Real.sqrt 2) ∧
      zOpt ∈ feasibleSet g ∧ IsProbabilityMeasure μ ∧
      (∀ t (j : Fin 1) z ω, ‖Ftilde t j z ω‖ ≤ 1) ∧
      (∀ T ≥ 1, IsAlgStochRun Ftilde g gradG ℱ 1 eta epsQP 6 T x x v (fun _ _ ↦ F x0) ∧
        ∫ ω, ⟪F zOpt, algStochAvg T x ω - zOpt⟫_ℝ ∂μ = 2) := by
  intro F g gradG x0 zOpt μ ℱ Ftilde Vbar eta epsQP x v
  let : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hx0_norm : ‖x0‖ = 1 := by
    nlinarith [norm_nonneg x0, show ‖x0‖ ^ 2 = 1 by
      dsimp only [x0]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; norm_num]
  have hzOpt_norm : ‖zOpt‖ = 1 := by
    nlinarith [norm_nonneg zOpt, show ‖zOpt‖ ^ 2 = 1 by
      dsimp only [zOpt]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; norm_num]
  have hF_norm : ∀ z, ‖F z‖ = 1 := fun _ ↦ hx0_norm
  have hF : AssumpF F 6 1 := ⟨zero_le_one, fun a _ b _ ↦ by simp [F], continuous_const,
    fun z _ ↦ (hF_norm z).le⟩
  have hx0_feas : x0 ∈ feasibleSet g := by
    rw [feasibleSet_smoothedBallG, Metric.mem_closedBall, dist_zero_right, hx0_norm]
  have hzOpt_feas : zOpt ∈ feasibleSet g := by
    rw [feasibleSet_smoothedBallG, Metric.mem_closedBall, dist_zero_right, hzOpt_norm]
  refine ⟨hF, smoothedBall_assumpG, smoothedBall_assumpLICQ 6, hzOpt_feas,
    inferInstance, fun _ _ z _ ↦ (hF_norm z).le, fun T hT ↦ ⟨?_, ?_⟩⟩
  · refine ⟨stronglyMeasurable_const, fun _ ↦ hx0_feas, fun _ _ ↦ stronglyMeasurable_const,
      fun t _ ω ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · simp [miniBatchEst_apply, Ftilde, x]
    · refine ⟨by dsimp only [epsQP]; norm_num,
        ⟨fun i _ ↦ ?_, by dsimp only [v]; rw [norm_zero, hF_norm x0]; norm_num⟩, fun w hw ↦ ?_⟩
      · dsimp only [v]; rw [inner_zero_right]; linarith [hx0_feas i]
      · have hw_bd : ‖w‖ ≤ 16 := by
          have h := hw.2; dsimp only at h; rw [hF_norm x0] at h; linarith
        dsimp only [v, epsQP]
        calc ⟪0 + F x0, 0 - w⟫_ℝ = ⟪F x0, -w⟫_ℝ := by rw [zero_add, zero_sub]
          _ ≤ ‖F x0‖ * ‖-w‖ := real_inner_le_norm _ _
          _ = ‖w‖ := by rw [hF_norm x0, norm_neg, one_mul]
          _ ≤ 32 / 2 := by linarith
    · simp [x, v]
    · dsimp only [x]
      exact (TauCeti.projClosedBall_of_norm_sub_le (by rw [sub_zero, hx0_norm]; norm_num)).symm
  · have hT_pos : (0 : ℝ) < T := by positivity
    have havg : ∀ ω, algStochAvg T x ω = x0 := fun ω ↦ by
      rw [algStochAvg_def]
      simp only [x, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      rw [show (1 / (T : ℝ)) * (T : ℝ) = 1 from one_div_mul_cancel hT_pos.ne', one_smul]
    have hpt : ∀ ω, ⟪F zOpt, algStochAvg T x ω - zOpt⟫_ℝ = 2 := fun ω ↦ by
      rw [havg ω]
      simp only [F, x0, zOpt, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_one, PiLp.sub_apply, Matrix.cons_val_zero]
      norm_num
    simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]

/-- Lower bound for the harmonic contraction recursion $r_{t+1} = (1 - \frac{1}{2(t+1)}) r_t$:
starting from $r_0 = 1$, the sequence obeys $r_t \ge \frac{1}{2\sqrt{t}}$ for all $t \ge 1$, so it
cannot satisfy any $\mathcal{O}(1/t)$ bound $r_t \le C / t$. -/
theorem erratum_stochastic_slow_rate :
    let r : ℕ → ℝ := Nat.rec 1 fun t rt ↦ (1 - 1 / (2 * ((t : ℝ) + 1))) * rt
    (r 0 = 1 ∧ ∀ t, r (t + 1) = (1 - 1 / (2 * ((t : ℝ) + 1))) * r t) ∧
      (∀ t : ℕ, 1 ≤ t → 1 / (2 * Real.sqrt (t : ℝ)) ≤ r t) ∧
      ¬∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → r t ≤ C / (t : ℝ) := by
  intro r
  have hr_lb : ∀ t : ℕ, 1 ≤ t → 1 / (2 * Real.sqrt (t : ℝ)) ≤ r t := by
    intro t ht
    induction t with
    | zero => omega
    | succ k ih =>
        rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp ht) with rfl | hk_pos
        · simp only [r, Nat.zero_add, Nat.cast_one, Real.sqrt_one]
          norm_num
        · have ihk := ih hk_pos
          have hk_r : (0 : ℝ) < k := by exact_mod_cast hk_pos
          have hk1_r : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have hfac_nn : 0 ≤ 1 - 1 / (2 * ((k : ℝ) + 1)) := by
            have : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            linarith
          have hstep : 1 / (2 * Real.sqrt ((k : ℝ) + 1)) ≤
              (1 - 1 / (2 * ((k : ℝ) + 1))) * (1 / (2 * Real.sqrt (k : ℝ))) := by
            have h1 : 1 - 1 / (2 * ((k : ℝ) + 1)) = (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) := by
              field_simp [hk1_r.ne']; ring
            rw [h1, div_mul_div_comm, mul_one,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq_le : (2 * ((k : ℝ) + 1) * (2 * Real.sqrt (k : ℝ))) ^ 2 ≤
                (2 * Real.sqrt ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ 2 := by
              simp only [mul_pow, Real.sq_sqrt hk_r.le, Real.sq_sqrt hk1_r.le]
              nlinarith
            have hsqrt := Real.sqrt_le_sqrt hsq_le
            rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt
            rw [one_mul, mul_comm (2 * (k : ℝ) + 1)]
            exact hsqrt
          have hmul := mul_le_mul_of_nonneg_left ihk hfac_nn
          change 1 / (2 * Real.sqrt ↑(k + 1)) ≤ (1 - 1 / (2 * ((k : ℝ) + 1))) * r k
          rw [Nat.cast_succ]
          exact hstep.trans hmul
  refine ⟨⟨rfl, fun _ ↦ rfl⟩, hr_lb, ?_⟩
  rintro ⟨C, hC⟩
  let T : ℕ := max 1 (Nat.ceil (4 * max C 1 ^ 2) + 1)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT_pos : (0 : ℝ) < T := by positivity
  have h1 := (hr_lb T hT1).trans (hC T hT1)
  have h2 : (T : ℝ) ≤ 2 * C * Real.sqrt T := by
    have hm := mul_le_mul_of_nonneg_left h1
      (mul_nonneg hT_pos.le (by positivity : 0 ≤ 2 * Real.sqrt T))
    have hl : (T : ℝ) * (2 * Real.sqrt T) * (1 / (2 * Real.sqrt T)) = T := by
      field_simp [(Real.sqrt_pos.mpr hT_pos).ne']
    have hr : (T : ℝ) * (2 * Real.sqrt T) * (C / (T : ℝ)) = 2 * C * Real.sqrt T := by
      field_simp [hT_pos.ne']
    linarith
  have h3 : Real.sqrt T ≤ 2 * max C 1 := by
    have h2' : Real.sqrt T * Real.sqrt T ≤ (2 * max C 1) * Real.sqrt T := by
      rw [Real.mul_self_sqrt hT_pos.le]
      exact h2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left C 1) zero_le_two) (Real.sqrt_nonneg T))
    exact le_of_mul_le_mul_right h2' (Real.sqrt_pos.mpr hT_pos)
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg T) h3 2
  rw [Real.sq_sqrt hT_pos.le] at h4
  have hT_gt : 4 * max C 1 ^ 2 < (T : ℝ) := by
    have hceil : 4 * max C 1 ^ 2 ≤ (Nat.ceil (4 * max C 1 ^ 2) : ℝ) := Nat.le_ceil _
    have hle_T : (Nat.ceil (4 * max C 1 ^ 2) + 1 : ℕ) ≤ T := le_max_right _ _
    have hle_r : ((Nat.ceil (4 * max C 1 ^ 2) : ℝ) + 1) ≤ T := by exact_mod_cast hle_T
    linarith
  nlinarith

/-- Incompatibility of global oracle boundedness with global strong monotonicity: for $d \ge 1$, no
globally $\mu$-strongly monotone operator $F$ on $\mathbb{R}^d$ admits an unbiased stochastic oracle
$\tilde F(x, \omega)$ on a probability space with $\lVert \tilde F(x, \omega)\rVert \le M$ globally
for all $x \in \mathbb{R}^d$. -/
theorem erratum_stochastic_global_M {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d : ℕ} [NeZero d] :
    ¬∃ (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (Ftilde : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)) (mu M : ℝ),
        0 < mu ∧ 0 < M ∧ GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F ∧
        (∀ x, Integrable (Ftilde x) μ ∧ F x = ∫ ω, Ftilde x ω ∂μ) ∧
        (∀ x ω, ‖Ftilde x ω‖ ≤ M) := by
  rintro ⟨F, Ftilde, mu, M, hmu, hM, hstrong, hunb, hbd⟩
  have hF_bd : ∀ x, ‖F x‖ ≤ M := fun x ↦ by
    rw [(hunb x).2]
    calc ‖∫ ω, Ftilde x ω ∂μ‖
        ≤ ∫ ω, ‖Ftilde x ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, M ∂μ := integral_mono (hunb x).1.norm (integrable_const M) (hbd x)
      _ = M := by rw [integral_const, probReal_univ, one_smul]
  let i0 : Fin d := ⟨0, NeZero.pos d⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let c : ℝ := 2 * M / mu + 1
  have hc_pos : 0 < c := by positivity
  let x : EuclideanSpace ℝ (Fin d) := c • e0
  have hx_norm : ‖x‖ = c := by rw [norm_smul, Real.norm_of_nonneg hc_pos.le, he0_norm, mul_one]
  have hstr := hstrong x (mem_univ _) 0 (mem_univ _)
  rw [sub_zero, hx_norm] at hstr
  have hcs : ⟪F x - F 0, x⟫_ℝ ≤ 2 * M * c := by
    calc ⟪F x - F 0, x⟫_ℝ ≤ ‖F x - F 0‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (M + M) * c := by
          rw [hx_norm]
          exact mul_le_mul_of_nonneg_right
            ((norm_sub_le _ _).trans (add_le_add (hF_bd x) (hF_bd 0))) hc_pos.le
      _ = 2 * M * c := by ring
  have h1 : mu * c ≤ 2 * M := le_of_mul_le_mul_right (by linarith) hc_pos
  have h2 : mu * c = 2 * M + mu := by dsimp only [c]; field_simp [hmu.ne']
  linarith

private lemma eucl2_norm_sq_err (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma eucl2_inner_err (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; ring

/-- Strongly monotone safeguard boundary lock when $0 \notin \mathcal{C}$ with canonical radius
$R = 2D + 4M/\alpha = 6D$: on $\mathbb{R}^2$ with $D = 12$, $\mu = 1$, $M = 216$,
$\alpha = M/D = 18 \ge 2\mu$, $R = 2D + 4M/\alpha = 72$, exact QP solves (`epsQP ≡ 0`), and
unbiased zero-variance oracle (`sigma = 0`), `AssumpF`, `AssumpG`, and `AssumpLICQ` all hold, yet
from a feasible initial point $x_0 \in \mathcal{C}$ the iterates lock onto the infeasible boundary
point $p_* = \frac{72}{113}(15, 112)$ for all $t \ge 1$, giving
$\mathbb{E}[\lVert x_T - x^*\rVert^2] \ge 3600$ and
$g_0(x_T) = g_0(\bar{x}_T) = 50 / 113 > 0$. -/
theorem erratum_stochastic_strong_15_112 :
    let pLock : EuclideanSpace ℝ (Fin 2) := (72 / 113 : ℝ) • WithLp.toLp 2 ![15, 112]
    let c15 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-10000, 0]
    let r15 : ℝ := 10010002 / 1000
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ p - (2 : ℝ) • pLock
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i p ↦
      if i = 0 then 10 - p 0
      else Real.sqrt (1 + ‖p - c15‖ ^ 2) - Real.sqrt (1 + r15 ^ 2)
    let gradG : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i p ↦
      if i = 0 then WithLp.toLp 2 ![-1, 0]
      else (Real.sqrt (1 + ‖p - c15‖ ^ 2))⁻¹ • (p - c15)
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10001 / 1000, 0]
    let μ : Measure PUnit := Measure.dirac PUnit.unit
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace PUnit) :=
      ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    let Ftilde : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) → PUnit → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ z _ ↦ F z
    let D : ℝ := 12
    let mu : ℝ := 1
    let M : ℝ := 216
    let alpha : ℝ := M / D
    let R : ℝ := 2 * D + 4 * M / alpha
    let eta : ℕ → ℝ := fun t ↦ 1 / (mu * ((t : ℝ) + 1))
    let epsQP : ℕ → ℝ := fun _ ↦ 0
    let x : ℕ → PUnit → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ if t = 0 then x0 else pLock
    let y : ℕ → PUnit → EuclideanSpace ℝ (Fin 2) := fun t _ ↦
      if t = 0 then x0
      else if t = 1 then (2 : ℝ) • pLock else (1 + 1 / ((t - 1 : ℕ) + 1 : ℝ)) • pLock
    let v : ℕ → PUnit → EuclideanSpace ℝ (Fin 2) := fun t _ ↦
      if t = 0 then (2 : ℝ) • pLock - x0 else pLock
    let Fbar : ℕ → PUnit → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ F (if t = 0 then x0 else pLock)
    AssumpF F R M ∧ AssumpG g gradG D 1 1 ∧ AssumpLICQ g gradG R (1 / 3000) ∧
      GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F ∧
      IsProbabilityMeasure μ ∧
      (∀ t (j : Fin 1), ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        ∀ ω, ‖Ftilde t j z ω‖ ≤ M) ∧
      (∃ xStar, GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar ∧
        ∀ T ≥ 1,
          IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar ∧
          3600 ≤ ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ ∧
          ∫ ω, g 0 (x T ω) ∂μ = 50 / 113 ∧
          (2 ≤ T → ∫ ω, g 0 (algStochStrongAvg T x ω) ∂μ = 50 / 113) ∧
          (∀ ω, g 0 (algStochAvg T x ω) ≥ 50 / 113 - 2 / (T : ℝ))) := by
  intro pLock c15 r15 F g gradG x0 μ ℱ Ftilde D mu M alpha R eta epsQP x y v Fbar
  let : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hR_val : R = 72 := by dsimp only [R, alpha, M, D]; norm_num
  have halpha_val : alpha = 18 := by dsimp only [alpha, M, D]; norm_num
  have hpLock_norm : ‖pLock‖ = 72 := by
    have hsq : ‖pLock‖ ^ 2 = 72 ^ 2 := by
      dsimp only [pLock]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
        eucl2_norm_sq_err]; norm_num
    nlinarith [norm_nonneg pLock]
  have hc15_norm : ‖c15‖ = 10000 := by
    nlinarith [norm_nonneg c15,
      show ‖c15‖ ^ 2 = 10000 ^ 2 by rw [eucl2_norm_sq_err]; simp [c15]]
  have hstrong : GameTheory.IsStronglyMonotoneOperatorOn Set.univ mu F := fun a _ b _ ↦ by
    dsimp only [F, mu]; rw [show a - (2 : ℝ) • pLock - (b - (2 : ℝ) • pLock) = a - b by abel,
      real_inner_self_eq_norm_sq, one_mul]
  have hF_bd : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, ‖F z‖ ≤ M :=
    fun z hz ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right, hR_val] at hz
      have h1 := norm_sub_le z ((2 : ℝ) • pLock)
      rw [norm_smul, Real.norm_of_nonneg zero_le_two, hpLock_norm] at h1
      dsimp only [F, M]; linarith
  have hF : AssumpF F R M := ⟨by dsimp only [M]; norm_num,
    hstrong.isMonotoneOperatorOn (by dsimp only [mu]; norm_num),
    continuous_id.sub continuous_const, hF_bd⟩
  have hx0_feas : x0 ∈ feasibleSet g := fun i ↦ by
    fin_cases i
    · change 10 - x0 0 ≤ 0; simp only [x0]; norm_num
    · change Real.sqrt (1 + ‖x0 - c15‖ ^ 2) - Real.sqrt (1 + r15 ^ 2) ≤ 0
      rw [sub_nonpos]; refine Real.sqrt_le_sqrt ?_
      rw [eucl2_norm_sq_err]; simp [PiLp.sub_apply, x0, c15, r15]; norm_num
  have hcombo_c15 : ∀ {a b : ℝ}, a + b = 1 → ∀ p q : EuclideanSpace ℝ (Fin 2),
      (a • p + b • q) - c15 = a • (p - c15) + b • (q - c15) := fun {a b} hab p q ↦ by
    rw [show a • p + b • q - c15 = a • p + b • q - (a + b) • c15 by rw [hab, one_smul]]
    module
  have hg1_eq : g 1 = fun p ↦ smoothedBallG (d := 2) 0 (p - c15) +
      (Real.sqrt 2 - Real.sqrt (1 + r15 ^ 2)) := by
    ext p; simp [g, smoothedBallG_apply]
  have hsub_ball : feasibleSet g ⊆ Metric.closedBall 0 D := fun p hp ↦ by
    have hp0 : 10 ≤ p 0 := by have := hp 0; dsimp only [g] at this; norm_num at this; linarith
    have hp1 : Real.sqrt (1 + ‖p - c15‖ ^ 2) ≤ Real.sqrt (1 + r15 ^ 2) := by
      have h := hp 1
      change Real.sqrt (1 + ‖p - c15‖ ^ 2) - Real.sqrt (1 + r15 ^ 2) ≤ 0 at h
      linarith
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hp1 2
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), eucl2_norm_sq_err] at h2
    simp only [PiLp.sub_apply, c15, r15, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    simp only [Metric.mem_closedBall, dist_zero_right, D]
    nlinarith [norm_nonneg p, show ‖p‖ ^ 2 ≤ 12 ^ 2 by rw [eucl2_norm_sq_err]; nlinarith]
  have hconv : ∀ i, ConvexOn ℝ Set.univ (g i) := fun i ↦ by
    fin_cases i
    · refine ⟨convex_univ, fun p _ q _ a b _ _ hab ↦ ?_⟩
      change 10 - (a • p + b • q) 0 ≤ a * (10 - p 0) + b * (10 - q 0)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact le_of_eq (by linear_combination -10 * hab)
    · refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
      have hc := (smoothedBall_assumpG.convex 0).2 (mem_univ (p - c15))
        (mem_univ (q - c15)) ha hb hab
      change g 1 (a • p + b • q) ≤ a * g 1 p + b * g 1 q
      simp only [g, one_ne_zero, ↓reduceIte]
      rw [hcombo_c15 hab p q]
      simp only [smoothedBallG_apply, smul_eq_mul] at hc
      linarith [show a * Real.sqrt 2 + b * Real.sqrt 2 = Real.sqrt 2 by
          rw [← add_mul, hab, one_mul],
        show a * Real.sqrt (1 + r15 ^ 2) + b * Real.sqrt (1 + r15 ^ 2) = Real.sqrt (1 + r15 ^ 2) by
          rw [← add_mul, hab, one_mul]]
  have hsmooth : ∀ i, TauCeti.HasLipschitzGrad 1 (g i) (gradG i) := fun i ↦ by
    fin_cases i
    · refine ⟨zero_le_one, fun p ↦ ?_, fun p q ↦ ?_⟩
      · let e0neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
        change HasFDerivAt (g 0) (innerSL ℝ (gradG 0 p)) p
        rw [show g 0 = fun q ↦ 10 + innerSL ℝ e0neg q by
          ext q; dsimp only [g]; simp only [↓reduceIte, innerSL_apply_apply]
          rw [eucl2_inner_err]; simp [e0neg]; ring]
        simpa [gradG, e0neg] using (innerSL ℝ e0neg).hasFDerivAt.const_add 10
      · change ‖gradG 0 p - gradG 0 q‖ ≤ 1 * ‖p - q‖; simp [gradG, norm_nonneg]
    · refine ⟨zero_le_one, fun p ↦ ?_, fun p q ↦ ?_⟩
      · change HasFDerivAt (g 1) (innerSL ℝ (gradG 1 p)) p; rw [hg1_eq]
        refine (((smoothedBall_assumpG.smooth 0).hasFDerivAt (p - c15)).comp p
          ((hasFDerivAt_id p).sub_const c15) |>.add_const _).congr_fderiv ?_
        ext w; simp [gradG, smoothedBallGradG_apply]
      · change ‖gradG 1 p - gradG 1 q‖ ≤ 1 * ‖p - q‖
        simpa [gradG, smoothedBallGradG_apply, sub_sub_sub_cancel_right] using
          (smoothedBall_assumpG.smooth 0).lipschitz (p - c15) (q - c15)
  have hlip : ∀ i p q, |g i p - g i q| ≤ 1 * ‖p - q‖ := fun i p q ↦ by
    fin_cases i
    · change |g 0 p - g 0 q| ≤ 1 * ‖p - q‖
      simp only [g, ↓reduceIte, one_mul]
      rw [show (10 - p 0) - (10 - q 0) = q 0 - p 0 by ring,
        show |q 0 - p 0| = |(p - q) 0| by rw [PiLp.sub_apply, abs_sub_comm],
        ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (p - q))]
      exact Real.sqrt_le_sqrt (by rw [eucl2_norm_sq_err]; linarith [sq_nonneg ((p - q) 1)])
    · change |g 1 p - g 1 q| ≤ 1 * ‖p - q‖
      simpa [g, smoothedBallG_apply, sub_sub_sub_cancel_right] using
        smoothedBall_assumpG.lipschitz 0 (p - c15) (q - c15)
  have hg_assump : AssumpG g gradG D 1 1 := by
    have hU_sub : frontier (feasibleSet g) ⊆ Metric.ball 0 13 :=
      (isClosed_feasibleSet fun i ↦ (hsmooth i).continuous).frontier_subset.trans
        (hsub_ball.trans (Metric.closedBall_subset_ball (by dsimp only [D]; norm_num)))
    have hsc : StrongConvexOn (Metric.ball 0 13)
        (((1 + (10013 : ℝ) ^ 2) * Real.sqrt (1 + (10013 : ℝ) ^ 2))⁻¹) (g 1) := by
      refine ⟨convex_ball 0 13, fun p hp q hq a b ha hb hab ↦ ?_⟩
      have hp_b : p - c15 ∈ Metric.closedBall 0 10013 := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        simp only [Metric.mem_ball, dist_zero_right] at hp
        linarith [norm_sub_le p c15, hc15_norm]
      have hq_b : q - c15 ∈ Metric.closedBall 0 10013 := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        simp only [Metric.mem_ball, dist_zero_right] at hq
        linarith [norm_sub_le q c15, hc15_norm]
      have hsc_base := (strongConvexOn_sqrt_one_add_norm_sq (H := EuclideanSpace ℝ (Fin 2))
        (B := (10013 : ℝ)) (by norm_num)).2 hp_b hq_b ha hb hab
      simp only [smul_eq_mul, sub_sub_sub_cancel_right] at hsc_base
      change g 1 (a • p + b • q) ≤ a * g 1 p + b * g 1 q -
        a * b * ((((1 + (10013 : ℝ) ^ 2) * Real.sqrt (1 + (10013 : ℝ) ^ 2))⁻¹ / 2) * ‖p - q‖ ^ 2)
      simp only [g, one_ne_zero, ↓reduceIte]
      rw [hcombo_c15 hab p q, sub_le_iff_le_add]
      refine hsc_base.trans_eq ?_
      linear_combination Real.sqrt (1 + r15 ^ 2) * hab
    exact ⟨by dsimp only [D]; norm_num, zero_le_one, zero_le_one, hconv, hsmooth, hlip,
      ⟨x0, hx0_feas⟩, hsub_ball, 1, _, by positivity, Metric.ball 0 13, Metric.isOpen_ball,
      hU_sub, hsc⟩
  have hlicq : AssumpLICQ g gradG R (1 / 3000) := by
    refine ⟨by norm_num, fun p hp I hI u ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right, hR_val] at hp
    rw [show (1 / 3000 : ℝ) ^ 2 = 1 / 9000000 by norm_num]
    by_cases h0 : (0 : Fin 2) ∈ I
    · by_cases h1 : (1 : Fin 2) ∈ I
      · have hp0 : p 0 ≤ 10 := by
          have h := hI 0 h0; dsimp only [g] at h; norm_num at h; linarith
        have hp_norm_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 5184 := by
          rw [← eucl2_norm_sq_err]; nlinarith [norm_nonneg p]
        have hp0_lo : -72 ≤ p 0 := by nlinarith [sq_nonneg (p 1)]
        have hp_diff_sq : (p 0 + 10000) ^ 2 + (p 1) ^ 2 ≥ r15 ^ 2 := by
          have h1' : Real.sqrt (1 + r15 ^ 2) ≤ Real.sqrt (1 + ‖p - c15‖ ^ 2) := by
            have h := hI 1 h1
            change 0 ≤ Real.sqrt (1 + ‖p - c15‖ ^ 2) - Real.sqrt (1 + r15 ^ 2) at h
            linarith
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1' 2
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), eucl2_norm_sq_err] at hsq
          simp only [PiLp.sub_apply, c15, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
          linarith
        have hp1_sq_lb : (40 : ℝ) ≤ (p 1) ^ 2 := by dsimp only [r15] at hp_diff_sq; nlinarith
        have hp_diff_ub : ‖p - c15‖ ^ 2 ≤ 10072 ^ 2 := by
          nlinarith [norm_nonneg (p - c15), norm_sub_le p c15, hc15_norm]
        let s := Real.sqrt (1 + ‖p - c15‖ ^ 2)
        have hs_sq : s ^ 2 = 1 + ‖p - c15‖ ^ 2 := Real.sq_sqrt (by positivity)
        have hs_pos : 0 < s := by positivity
        have hs_ub : s ^ 2 ≤ 101445185 := by linarith
        let u0 := u ⟨0, h0⟩; let u1 := u ⟨1, h1⟩
        have hI_eq : (Finset.univ : Finset {i // i ∈ I}) = {⟨0, h0⟩, ⟨1, h1⟩} := by
          ext ⟨i, hi⟩; fin_cases i <;> simp
        have hne : (⟨0, h0⟩ : {i // i ∈ I}) ≠ ⟨1, h1⟩ := by simp
        rw [show (∑ i : {i // i ∈ I}, u i ^ 2) = u0 ^ 2 + u1 ^ 2 by rw [hI_eq, Finset.sum_pair hne],
          show (∑ i : {i // i ∈ I}, u i • gradG i.1 p) = u0 • gradG 0 p + u1 • gradG 1 p by
            rw [hI_eq, Finset.sum_pair hne], eucl2_norm_sq_err]
        let c0 : ℝ := (p 0 + 10000) / s; let c1 : ℝ := p 1 / s
        have hc0_sq : c0 ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (sq_pos_of_pos hs_pos), hs_sq, eucl2_norm_sq_err]
          simp only [PiLp.sub_apply, c15, Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [sq_nonneg (p 1)]
        have hc1_sq : (40 : ℝ) / 101445185 ≤ c1 ^ 2 := by
          rw [div_pow, le_div_iff₀ (sq_pos_of_pos hs_pos)]
          nlinarith [show (40 : ℝ) / 101445185 * s ^ 2 ≤ 40 by nlinarith]
        have hcoord0 : (u0 • gradG 0 p + u1 • gradG 1 p) 0 = -u0 + c0 * u1 := by
          dsimp only [gradG, c0, s]
          simp only [↓reduceIte, one_ne_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.sub_apply, c15, Matrix.cons_val_zero]
          ring
        have hcoord1 : (u0 • gradG 0 p + u1 • gradG 1 p) 1 = c1 * u1 := by
          dsimp only [gradG, c1, s]
          simp only [↓reduceIte, one_ne_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.sub_apply, c15, Matrix.cons_val_one, Matrix.cons_val_zero]
          ring
        rw [hcoord0, hcoord1]
        nlinarith [show 0 ≤ (8999999 / 9000000 : ℝ) * (u0 - (9000000 / 8999999 : ℝ) * c0 * u1) ^ 2
            by positivity,
          show (-u0 + c0 * u1) ^ 2 + (c1 * u1) ^ 2 - (1 / 9000000 : ℝ) * (u0 ^ 2 + u1 ^ 2) =
            (8999999 / 9000000 : ℝ) * (u0 - (9000000 / 8999999 : ℝ) * c0 * u1) ^ 2 +
              (c1 ^ 2 - 1 / 9000000 - (1 / 8999999 : ℝ) * c0 ^ 2) * u1 ^ 2 by ring, sq_nonneg u1]
      · rw [show (Finset.univ : Finset {i // i ∈ I}) = {⟨0, h0⟩} by
            ext ⟨i, hi⟩; fin_cases i
            · simp
            · exact absurd (by simpa using hi : (1 : Fin 2) ∈ I) h1,
          Finset.sum_singleton, Finset.sum_singleton, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        dsimp only [gradG]; norm_num; rw [eucl2_norm_sq_err]; norm_num
        nlinarith [sq_nonneg (u ⟨0, h0⟩)]
    · by_cases h1 : (1 : Fin 2) ∈ I
      · have hact1 : Real.sqrt (1 + r15 ^ 2) ≤ Real.sqrt (1 + ‖p - c15‖ ^ 2) := by
          have h := hI 1 h1
          change 0 ≤ Real.sqrt (1 + ‖p - c15‖ ^ 2) - Real.sqrt (1 + r15 ^ 2) at h
          linarith
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hact1 2
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
        have hgrad_sq : (1 / 2 : ℝ) ≤ ‖gradG 1 p‖ ^ 2 := by
          dsimp only [gradG]; norm_num
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div,
            le_div_iff₀ (by positivity)]
          dsimp only [r15] at hsq; linarith
        rw [show (Finset.univ : Finset {i // i ∈ I}) = {⟨1, h1⟩} by
            ext ⟨i, hi⟩; fin_cases i
            · exact absurd (by simpa using hi : (0 : Fin 2) ∈ I) h0
            · simp,
          Finset.sum_singleton, Finset.sum_singleton, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        nlinarith [sq_nonneg (u ⟨1, h1⟩)]
      · have : IsEmpty {i // i ∈ I} := ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> contradiction⟩
        simp
  have hex_sol : ∃! xStar, GameTheory.IsVariationalInequalitySol (feasibleSet g) F xStar :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_continuousOn_stronglyMonotone
      hg_assump.nonempty hg_assump.isClosed_feasibleSet hg_assump.convex_feasibleSet
      (by dsimp only [mu]; norm_num) hF.continuous.continuousOn
      (fun p _ q _ ↦ hstrong p (mem_univ _) q (mem_univ _))
  obtain ⟨xStar, hxStar, _⟩ := hex_sol
  have hg0_lock : g 0 pLock = 50 / 113 := by
    dsimp only [g, pLock]; norm_num
  have hg1_x0_neg : g 1 x0 < 0 := by
    dsimp only [g]; simp only [one_ne_zero, ↓reduceIte, sub_neg]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [eucl2_norm_sq_err]; simp [PiLp.sub_apply, x0, c15, r15]; norm_num
  have hg1_lock_neg : g 1 pLock < 0 := by
    dsimp only [g]; simp only [one_ne_zero, ↓reduceIte, sub_neg]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [eucl2_norm_sq_err]; simp [PiLp.sub_apply, pLock, c15, r15]; norm_num
  refine ⟨hF, hg_assump, hlicq, hstrong, inferInstance,
    fun _ _ z hz _ ↦ hF_bd z hz, xStar, hxStar, fun T hT ↦ ?_⟩
  have hrun : IsAlgStochRun Ftilde g gradG ℱ alpha eta epsQP R T x y v Fbar := by
    refine ⟨stronglyMeasurable_const, fun _ ↦ hx0_feas, fun _ _ ↦ stronglyMeasurable_const,
      fun t ht ω ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · simp [miniBatchEst_apply, Ftilde, Fbar, x]
    · refine ⟨le_rfl, ⟨fun i hi ↦ ?_, ?_⟩, fun w _ ↦ ?_⟩
      · cases t with
        | zero =>
            fin_cases i
            · change 0 ≤ g 0 x0 at hi
              dsimp only [g] at hi; simp only [↓reduceIte, x0, Matrix.cons_val_zero] at hi
              norm_num at hi
            · change 0 ≤ g 1 x0 at hi; linarith
        | succ k =>
            fin_cases i
            · change alpha * g 0 pLock + ⟪gradG 0 pLock, pLock⟫_ℝ ≤ 0
              rw [halpha_val, hg0_lock]
              dsimp only [gradG]; simp only [↓reduceIte]
              rw [eucl2_inner_err]; simp [pLock]; norm_num
            · change 0 ≤ g 1 pLock at hi; linarith
      · cases t with
        | zero =>
            dsimp only [v, Fbar]
            simp only [↓reduceIte]
            have h1 : (2 : ℝ) • pLock - x0 = -F x0 := by dsimp only [F]; abel
            rw [h1, norm_neg]
            linarith [norm_nonneg (F x0), (by positivity : 0 ≤ 2 * alpha * R)]
        | succ k =>
            dsimp only [v, Fbar]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            have h1 : F pLock = -pLock := by dsimp only [F]; module
            rw [h1, norm_neg]
            linarith [hpLock_norm, (by rw [halpha_val, hR_val]; norm_num : 0 ≤ 2 * alpha * R)]
      · have hzero : v t ω + Fbar t ω = 0 := by
          cases t with
          | zero => dsimp only [v, Fbar, F]; simp only [↓reduceIte]; abel
          | succ k => dsimp only [v, Fbar, F]; simp only [Nat.succ_ne_zero, ↓reduceIte]; module
        rw [hzero, inner_zero_left]; dsimp only [epsQP]; norm_num
    · cases t with
      | zero =>
          dsimp only [y, x, v, eta, mu]
          simp only [↓reduceIte, one_ne_zero, Nat.cast_zero, zero_add, mul_one,
            one_div, inv_one, one_smul]
          abel
      | succ k =>
          dsimp only [y, x, v, eta, mu]
          have hne0 : k + 1 + 1 ≠ 0 := by omega
          have hne1 : k + 1 + 1 ≠ 1 := by omega
          simp only [Nat.succ_ne_zero, hne0, hne1, ↓reduceIte, Nat.add_sub_cancel, one_mul,
            Nat.cast_add, Nat.cast_one]
          rw [add_smul, one_smul]
    · cases t with
      | zero =>
          dsimp only [x, y]
          simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte, hR_val]
          have hlt : (72 : ℝ) < ‖(2 : ℝ) • pLock - 0‖ := by
            rw [sub_zero, norm_smul, Real.norm_of_nonneg zero_le_two, hpLock_norm]; norm_num
          rw [TauCeti.projClosedBall_of_lt_norm_sub hlt, sub_zero, zero_add, norm_smul,
            Real.norm_of_nonneg zero_le_two, hpLock_norm, smul_smul]
          exact ((congr_arg (· • pLock) (by norm_num : (72 / (2 * 72) * 2 : ℝ) = 1)).trans
            (one_smul _ _)).symm
      | succ k =>
          dsimp only [x, y]
          have hne0 : k + 1 + 1 ≠ 0 := by omega
          have hne1 : k + 1 + 1 ≠ 1 := by omega
          simp only [hne0, hne1, ↓reduceIte, Nat.add_sub_cancel, hR_val]
          let c : ℝ := 1 + 1 / (((k + 1 : ℕ) : ℝ) + 1)
          have hc_gt1 : 1 < c := by
            dsimp only [c]; linarith [show (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1) by positivity]
          have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
          change pLock = TauCeti.projClosedBall 0 72 (c • pLock)
          have hlt : (72 : ℝ) < ‖c • pLock - 0‖ := by
            rw [sub_zero, norm_smul, Real.norm_of_nonneg hc_pos.le, hpLock_norm]; nlinarith
          rw [TauCeti.projClosedBall_of_lt_norm_sub hlt, sub_zero, zero_add, norm_smul,
            Real.norm_of_nonneg hc_pos.le, hpLock_norm, smul_smul]
          exact ((congr_arg (· • pLock)
            (by field_simp [hc_pos.ne'] : (72 / (c * 72) * c : ℝ) = 1)).trans (one_smul _ _)).symm
  have hxT_eq : ∀ ω, x T ω = pLock := fun _ ↦ by
    have hne : T ≠ 0 := by omega
    simp [x, hne]
  have hdist_lb : 3600 ≤ ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ := by
    have hxStar_norm : ‖xStar‖ ≤ 12 := hg_assump.norm_le_D hxStar.1
    have hpt : ∀ ω, (3600 : ℝ) ≤ ‖x T ω - xStar‖ ^ 2 := fun ω ↦ by
      rw [hxT_eq ω]
      have h60 : (60 : ℝ) ≤ ‖pLock - xStar‖ := by
        linarith [norm_sub_norm_le pLock xStar, hpLock_norm]
      nlinarith
    calc (3600 : ℝ) = ∫ _, (3600 : ℝ) ∂μ := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂μ :=
          integral_mono (integrable_const _) Integrable.of_finite hpt
  have hg_xT : ∫ ω, g 0 (x T ω) ∂μ = 50 / 113 := by
    have hpt : ∀ ω, g 0 (x T ω) = 50 / 113 := fun ω ↦ by rw [hxT_eq ω, hg0_lock]
    simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
  have hg_avg_strong : 2 ≤ T → ∫ ω, g 0 (algStochStrongAvg T x ω) ∂μ = 50 / 113 := fun hT2 ↦ by
    have hT_pos : (0 : ℝ) < T := by positivity
    have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
      have : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT2; linarith
    have hsum_ico : ∑ t ∈ Finset.Ico 1 T, (t : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
      have h0 : ∑ t ∈ Finset.Ico 1 T, (t : ℝ) = ∑ t ∈ Finset.range T, (t : ℝ) := by
        rw [show Finset.range T = insert 0 (Finset.Ico 1 T) by
          ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
          Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
      have hnat : 2 * ∑ t ∈ Finset.range T, t = T * (T - 1) := by
        rw [Finset.sum_range_id]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self T).two_dvd
      have heq : (2 : ℝ) * ∑ t ∈ Finset.range T, (t : ℝ) = (T : ℝ) * ((T : ℝ) - 1) := by
        have := congr_arg (Nat.cast (R := ℝ)) hnat
        have hT1 : 1 ≤ T := by omega
        push_cast [hT1] at this; exact this
      rw [h0]; linarith
    have havg : ∀ ω, algStochStrongAvg T x ω = pLock := fun ω ↦ by
      rw [algStochStrongAvg_def, show ∑ t ∈ Finset.Ico 1 T, (t : ℝ) • x t ω =
          ∑ t ∈ Finset.Ico 1 T, (t : ℝ) • pLock from
        Finset.sum_congr rfl fun t ht ↦ by
          have hne : t ≠ 0 := by have := Finset.mem_Ico.mp ht; omega
          simp [x, hne],
        ← Finset.sum_smul, hsum_ico, smul_smul]
      exact (congr_arg (· • pLock) (by field_simp [hT_pos.ne', hTm1_pos.ne'])).trans
        (one_smul _ _)
    simp_rw [havg, hg0_lock]; rw [integral_const, probReal_univ, one_smul]
  have hg_avg_unif : ∀ ω, g 0 (algStochAvg T x ω) ≥ 50 / 113 - 2 / (T : ℝ) := fun ω ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    have hsum : ∑ t ∈ Finset.range (n + 1), x t ω = x0 + (n : ℝ) • pLock := by
      rw [Finset.sum_range_succ']
      dsimp only [x]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.sum_const, Finset.card_range, add_comm]
      rw [Nat.cast_smul_eq_nsmul]
    have h0_coord : (algStochAvg (n + 1) x ω) 0 =
        (x0 0 + (n : ℝ) * pLock 0) / ((n + 1 : ℕ) : ℝ) := by
      rw [algStochAvg_def, hsum]
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    dsimp only [g]; simp only [↓reduceIte]
    rw [h0_coord]
    simp only [x0, pLock, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [Nat.cast_succ]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    suffices 0 ≤ (10 - (10001 / 1000 + (n : ℝ) * (72 / 113 * 15)) / ((n : ℝ) + 1)) -
        (50 / 113 - 2 / ((n : ℝ) + 1)) by linarith
    have heq : (10 - (10001 / 1000 + (n : ℝ) * (72 / 113 * 15)) / ((n : ℝ) + 1)) -
        (50 / 113 - 2 / ((n : ℝ) + 1)) = (175887 / 113000) / ((n : ℝ) + 1) := by
      field_simp [hn1_pos.ne']; ring
    rw [heq]; positivity
  exact ⟨hrun, hdist_lb, hg_xT, hg_avg_strong, hg_avg_unif⟩

end Section8Errata

end Papers.arxiv_2609_32981
end
