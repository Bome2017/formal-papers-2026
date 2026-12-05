module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Berret, Frédéric Jean,
   "Stochastic Optimal Feedforward-Feedback Control for Partially Observable Sensorimotor
   Systems", arXiv:2603.04994 (v1), https://arxiv.org/abs/2603.04994. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04994.ControlRiccatiAndTrace
public import Papers.arxiv_2603_04994.StatisticalLinearizationMain

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Extensions: Mean-Augmented Costs, Control Bounds, and Free Final Time

This module formalizes the three methodological extensions of the statistical-linearization
stochastic optimal feedforward-feedback control framework under standard Lean axioms:

1. **Extension (i) — Mean-Augmented Non-Quadratic Costs (`MeanAugmentedBolzaCost`)**:
   Bolza costs combining quadratic terms in $(x_t, u_t)$ with arbitrary non-quadratic running
   and terminal terms $\ell_m(t, \mathbb{E}[x_t], \mathbb{E}[u_t])$ and $\psi_m(\mathbb{E}[x_T])$
   depending solely on expectations. Under affine feedback $u_t = u^{\mathrm{ol}}(t) +
   L(t)(\hat{x}_t - m^{\mathrm{ol}}(t))$, the expected total cost depends solely on the first
   two moments of $(x_t, \hat{x}_t)$, agrees with `statLinAugmentedCost` on statistical
   linearization moments, and recovers the exact same optimal feedback gain
   $L^{\mathrm{ol}}(t) = R(t)^{-1} B(t)^\top S(t)$ along any fixed open-loop control
   $u^{\mathrm{ol}}$.
2. **Extension (ii) — Smooth Control Saturation, $\Sigma$-Confidence Bounds, and Clamping**:
   - Smooth box saturation
     $\lfloor u \rfloor = \frac{1}{2}(u_{\min} + u_{\max} + \sqrt{(u - u_{\min})^2 + \varepsilon^2}
     - \sqrt{(u - u_{\max})^2 + \varepsilon^2})$ lying strictly in $(u_{\min}, u_{\max})$ for
     $\varepsilon > 0$, strictly increasing on $\mathbb{R}$ when $u_{\min} < u_{\max}$, converging
     to $\max(u_{\min}, \min(u_{\max}, u))$ as $\varepsilon \to 0$, and lifting to
     `PartiallyObservedSDE.withInputSaturation`.
   - Chebyshev $\Sigma$-confidence deviation bound
     $P(\|L(t)(\hat{x}_t - m^{\mathrm{ol}}(t))\| \ge \delta) \le
     \mathrm{tr}(L(t)\Sigma(t)L(t)^\top) / \delta^2$.
   - *A posteriori* box clamping `boxClamp` mapping $\mathbb{R}^m \to [u_{\min}, u_{\max}]^m$
     without increasing componentwise or sup-norm deviation from any feasible $u^{\mathrm{ol}}$.
3. **Extension (iii) — Free-Final-Time Formulation (`FreeTimeBolzaCost`)**:
   Addition of a uniformly positive running cost $c(t) \ge \alpha > 0$ for $t \ge 0$, splitting
   $\mathcal{J}^*_{\mathrm{app,free}}(u^{\mathrm{ol}}, T) = \mathcal{J}^*_{\mathrm{app}}
   (u^{\mathrm{ol}}, T) + \int_0^T c(t)\,dt$ and establishing linear horizon coercivity
   $\alpha T \le J_{\mathrm{free}}(x, u, T)$ and
   $\alpha T \le \mathcal{J}^*_{\mathrm{app,free}}(u^{\mathrm{ol}}, T)$ for all $T \ge 0$.

## Main declarations

* `Papers.«arxiv-2603.04994».MeanAugmentedBolzaCost`,
  `Papers.«arxiv-2603.04994».MeanAugmentedBolzaCost.expectedTotalCost`,
  `Papers.«arxiv-2603.04994».MeanAugmentedBolzaCost.statLinAugmentedCost`,
  `Papers.«arxiv-2603.04994».MeanAugmentedBolzaCost.expectedTotalCost_affineControlLaw_eq_moment`,
  `Papers.«arxiv-2603.04994».MeanAugmentedBolzaCost.expectedTotalCost_eq_of_bddSecondMoment`,
  `Papers.«arxiv-2603.04994».MeanAugmentedBolzaCost.statLinAugmentedCost_optimalControlGain_le`.
* `Papers.«arxiv-2603.04994».smoothSaturation`,
  `Papers.«arxiv-2603.04994».smoothSaturation_mem_Ioo`,
  `Papers.«arxiv-2603.04994».smoothSaturation_strictMono`,
  `Papers.«arxiv-2603.04994».smoothSaturation_tendsto_clamp`,
  `Papers.«arxiv-2603.04994».PartiallyObservedSDE.withInputSaturation`,
  `Papers.«arxiv-2603.04994».prob_norm_feedbackDeviation_ge_le`,
  `Papers.«arxiv-2603.04994».boxClamp`,
  `Papers.«arxiv-2603.04994».boxClamp_mem_Icc`,
  `Papers.«arxiv-2603.04994».abs_boxClamp_sub_le`.
* `Papers.«arxiv-2603.04994».FreeTimeBolzaCost`,
  `Papers.«arxiv-2603.04994».FreeTimeBolzaCost.freeTimePathCost`,
  `Papers.«arxiv-2603.04994».FreeTimeBolzaCost.freeTimeApproxOptimalCost`,
  `Papers.«arxiv-2603.04994».FreeTimeBolzaCost.freeTimeApproxOptimalCost_eq_add_integral`,
  `Papers.«arxiv-2603.04994».FreeTimeBolzaCost.alpha_mul_le_freeTimePathCost`,
  `Papers.«arxiv-2603.04994».FreeTimeBolzaCost.alpha_mul_le_freeTimeApproxOptimalCost`.

## Source correspondence

* `draft_natcompsci.tex`, Remark 3 (lines 280–289) and smooth control saturation formula (line 556).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_04994

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix MatrixOrder NNReal ENNReal Topology

/-! ### 1. Extension (i): Mean-Augmented Non-Quadratic Bolza Costs -/

section MeanAugmentedCosts

variable {n m p k : ℕ}

/-- Bolza cost combining a quadratic state-control cost `quad` with arbitrary non-quadratic
running and terminal terms $\ell_m(t, \mathbb{E}[x_t], \mathbb{E}[u_t])$ and
$\psi_m(\mathbb{E}[x_T])$ depending only on the state and control expectations. -/
@[ext]
structure MeanAugmentedBolzaCost (n m : ℕ) where
  /-- Underlying quadratic Bolza cost $(R, Q, q, r, Q_\psi, q_\psi)$. -/
  quad : QuadraticBolzaCost n m
  /-- Non-quadratic running cost $\ell_m(t, \mathbb{E}[x_t], \mathbb{E}[u_t])$. -/
  meanRunningCost : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ
  /-- Non-quadratic terminal cost $\psi_m(\mathbb{E}[x_T])$. -/
  meanTerminalCost : (Fin n → ℝ) → ℝ

/-- Expected total cost
$$\mathbb{E}\!\left[J_{\mathrm{quad}}(x, u)\right] + \psi_m(\mathbb{E}[x_T]) +
  \int_0^T \ell_m(t, \mathbb{E}[x_t], \mathbb{E}[u_t])\,dt$$
of a stochastic state-control pair $(x, u)$ on horizon $[0, T]$. -/
def MeanAugmentedBolzaCost.expectedTotalCost {Ω : Type*} [MeasurableSpace Ω]
    (cost : MeanAugmentedBolzaCost n m) (P : Measure Ω) (T : ℝ)
    (x : ℝ → Ω → Fin n → ℝ) (u : ℝ → Ω → Fin m → ℝ) : ℝ :=
  (∫ ω, cost.quad.pathCost T (fun t ↦ x t ω) (fun t ↦ u t ω) ∂P) +
    cost.meanTerminalCost (ProbabilityTheory.vecMean P (x T)) +
    ∫ t in (0 : ℝ)..T, cost.meanRunningCost t
      (ProbabilityTheory.vecMean P (x t)) (ProbabilityTheory.vecMean P (u t))

theorem MeanAugmentedBolzaCost.expectedTotalCost_def {Ω : Type*} [MeasurableSpace Ω]
    (cost : MeanAugmentedBolzaCost n m) (P : Measure Ω) (T : ℝ)
    (x : ℝ → Ω → Fin n → ℝ) (u : ℝ → Ω → Fin m → ℝ) :
    cost.expectedTotalCost P T x u =
      (∫ ω, cost.quad.pathCost T (fun t ↦ x t ω) (fun t ↦ u t ω) ∂P) +
        cost.meanTerminalCost (ProbabilityTheory.vecMean P (x T)) +
        ∫ t in (0 : ℝ)..T, cost.meanRunningCost t
          (ProbabilityTheory.vecMean P (x t)) (ProbabilityTheory.vecMean P (u t)) := by rfl

@[simp, grind =]
theorem MeanAugmentedBolzaCost.expectedTotalCost_apply {Ω : Type*} [MeasurableSpace Ω]
    (cost : MeanAugmentedBolzaCost n m) (P : Measure Ω) (T : ℝ)
    (x : ℝ → Ω → Fin n → ℝ) (u : ℝ → Ω → Fin m → ℝ) :
    cost.expectedTotalCost P T x u =
      (∫ ω, cost.quad.pathCost T (fun t ↦ x t ω) (fun t ↦ u t ω) ∂P) +
        cost.meanTerminalCost (ProbabilityTheory.vecMean P (x T)) +
        ∫ t in (0 : ℝ)..T, cost.meanRunningCost t
          (ProbabilityTheory.vecMean P (x t)) (ProbabilityTheory.vecMean P (u t)) := by rfl

/-- Statistical-linearization approximated total cost
$$\mathcal{J}_{\mathrm{app,aug}}(u^{\mathrm{ol}}, L) =
  \mathcal{J}_{\mathrm{app}}(u^{\mathrm{ol}}, L) + \psi_m(m^{\mathrm{ol}}(T)) +
  \int_0^T \ell_m(t, m^{\mathrm{ol}}(t), u^{\mathrm{ol}}(t))\,dt$$
for a mean-augmented Bolza cost. -/
def MeanAugmentedBolzaCost.statLinAugmentedCost (cost : MeanAugmentedBolzaCost n m) (T : ℝ)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  statLinApproxCost cost.quad T m_ol u_ol L P Sgm +
    cost.meanTerminalCost (m_ol T) +
    ∫ t in (0 : ℝ)..T, cost.meanRunningCost t (m_ol t) (u_ol t)

theorem MeanAugmentedBolzaCost.statLinAugmentedCost_def (cost : MeanAugmentedBolzaCost n m)
    (T : ℝ) (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    cost.statLinAugmentedCost T m_ol u_ol L P Sgm =
      statLinApproxCost cost.quad T m_ol u_ol L P Sgm +
        cost.meanTerminalCost (m_ol T) +
        ∫ t in (0 : ℝ)..T, cost.meanRunningCost t (m_ol t) (u_ol t) := by rfl

@[simp, grind =]
theorem MeanAugmentedBolzaCost.statLinAugmentedCost_apply (cost : MeanAugmentedBolzaCost n m)
    (T : ℝ) (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (L : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    cost.statLinAugmentedCost T m_ol u_ol L P Sgm =
      statLinApproxCost cost.quad T m_ol u_ol L P Sgm +
        cost.meanTerminalCost (m_ol T) +
        ∫ t in (0 : ℝ)..T, cost.meanRunningCost t (m_ol t) (u_ol t) := by rfl

/-- Expectation of the affine feedback control law at time $t$:
$\mathbb{E}[\pi(u^{\mathrm{ol}}, L)_t] = u^{\mathrm{ol}}(t) +
L(t)(\mathbb{E}[\hat{x}_t] - m^{\mathrm{ol}}(t))$. -/
theorem vecMean_affineControlLaw_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (u_ol : ℝ → Fin m → ℝ) (L : ℝ → Matrix (Fin m) (Fin n) ℝ) (m_ol : ℝ → Fin n → ℝ)
    {xhat : ℝ → Ω → Fin n → ℝ} {t : ℝ}
    (hxhat : ∀ i : Fin n, Integrable (fun ω ↦ xhat t ω i) P) :
    ProbabilityTheory.vecMean P (fun ω ↦ affineControlLaw u_ol L m_ol xhat t ω) =
      u_ol t + L t *ᵥ (ProbabilityTheory.vecMean P (xhat t) - m_ol t) := by
  have hsub : ∀ i : Fin n, Integrable (fun ω ↦ (xhat t ω - m_ol t) i) P :=
    fun i ↦ (hxhat i).sub (integrable_const (m_ol t i))
  have hmul : ∀ j : Fin m, Integrable (fun ω ↦ (L t *ᵥ (xhat t ω - m_ol t)) j) P := by
    intro j
    have hpt : (fun ω ↦ (L t *ᵥ (xhat t ω - m_ol t)) j) =
        fun ω ↦ ∑ i : Fin n, L t j i * (xhat t ω - m_ol t) i := funext fun _ ↦ rfl
    rw [hpt]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hsub i).const_mul (L t j i)
  have hm1 : ProbabilityTheory.vecMean P (fun ω ↦ xhat t ω - m_ol t) =
      ProbabilityTheory.vecMean P (xhat t) - m_ol t := by
    rw [ProbabilityTheory.vecMean_sub hxhat (fun i ↦ integrable_const (m_ol t i)),
      ProbabilityTheory.vecMean_const]
  have hm2 : ProbabilityTheory.vecMean P (fun ω ↦ L t *ᵥ (xhat t ω - m_ol t)) =
      L t *ᵥ (ProbabilityTheory.vecMean P (xhat t) - m_ol t) := by
    rw [ProbabilityTheory.vecMean_mulVec (L t) hsub, hm1]
  have hpt_law : (fun ω ↦ affineControlLaw u_ol L m_ol xhat t ω) =
      fun ω ↦ u_ol t + L t *ᵥ (xhat t ω - m_ol t) := funext fun _ ↦ rfl
  rw [hpt_law, ProbabilityTheory.vecMean_add (fun j ↦ integrable_const (u_ol t j)) hmul,
    ProbabilityTheory.vecMean_const, hm2]

/-- **Pure first-two-moments dependence under affine feedback:**
under Hypothesis $(H)$ on `cost.quad` and uniform $L^2$ bounds on $\hat{x}$, the expected total
cost `cost.expectedTotalCost P T x (affineControlLaw u_ol L m_ol xhat)` depends solely on the
first two moments of $(x_t, \hat{x}_t)$. -/
theorem MeanAugmentedBolzaCost.expectedTotalCost_affineControlLaw_eq_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (cost : MeanAugmentedBolzaCost n m) {T : ℝ} (hT : 0 ≤ T) (hcost : cost.quad.IsRegularOn T)
    {u_ol : ℝ → Fin m → ℝ} (hu : MemOpenLoopL2 T u_ol)
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : MemGainL2 T L)
    {m_ol : ℝ → Fin n → ℝ} (hm_ol : ContinuousOn m_ol (Set.Icc 0 T))
    {x xhat : ℝ → Ω → Fin n → ℝ}
    (hxT : ∀ i : Fin n, MemLp (fun ω ↦ x T ω i) 2 P)
    (hx : ∀ i : Fin n, MemLp (fun p : ℝ × Ω ↦ x p.1 p.2 i) 2 ((horizonMeasure T).prod P))
    (hxhat : ∀ i : Fin n, MemLp (fun p : ℝ × Ω ↦ xhat p.1 p.2 i) 2 ((horizonMeasure T).prod P))
    (hxhat_meas : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n,
      AEStronglyMeasurable (fun ω ↦ xhat t ω i) P)
    (C : ℝ) (hxhat_bdd : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n,
      Integrable (fun ω ↦ (xhat t ω i) ^ 2) P ∧ ∫ ω, (xhat t ω i) ^ 2 ∂P ≤ C) :
    cost.expectedTotalCost P T x (affineControlLaw u_ol L m_ol xhat) =
      quadraticMomentCost cost.quad T u_ol L m_ol
          (fun t ↦ ProbabilityTheory.vecMean P (x t))
          (fun t ↦ ProbabilityTheory.vecMean P (xhat t))
          (fun t ↦ ProbabilityTheory.vecCov P (x t))
          (fun t ↦ ProbabilityTheory.vecCov P (xhat t)) +
        cost.meanTerminalCost (ProbabilityTheory.vecMean P (x T)) +
        ∫ t in (0 : ℝ)..T, cost.meanRunningCost t
          (ProbabilityTheory.vecMean P (x t))
          (u_ol t + L t *ᵥ (ProbabilityTheory.vecMean P (xhat t) - m_ol t)) := by
  have hquad := expected_pathCost_affineControlLaw_eq_of_bddSecondMoment hT hcost hu hL hm_ol
    hxT hx hxhat C hxhat_bdd
  have hrun_congr :
      (∫ t in (0 : ℝ)..T, cost.meanRunningCost t
        (ProbabilityTheory.vecMean P (x t))
        (ProbabilityTheory.vecMean P (fun ω ↦ affineControlLaw u_ol L m_ol xhat t ω))) =
      ∫ t in (0 : ℝ)..T, cost.meanRunningCost t
        (ProbabilityTheory.vecMean P (x t))
        (u_ol t + L t *ᵥ (ProbabilityTheory.vecMean P (xhat t) - m_ol t)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    have hxhat_t_int : ∀ i : Fin n, Integrable (fun ω ↦ xhat t ω i) P := fun i ↦
      ((memLp_two_iff_integrable_sq (hxhat_meas t ht i)).mpr (hxhat_bdd t ht i).1).integrable
        one_le_two
    rw [vecMean_affineControlLaw_apply u_ol L m_ol hxhat_t_int]
  rw [MeanAugmentedBolzaCost.expectedTotalCost_apply, hquad, hrun_congr]

/-- **Agreement with `statLinAugmentedCost` on statistical linearization moments:**
when $(\mathbb{E}[x_t], \mathbb{E}[\hat{x}_t]) = (m^{\mathrm{ol}}(t), m^{\mathrm{ol}}(t))$ and
$(\mathrm{Cov}(x_t), \mathrm{Cov}(\hat{x}_t)) = (\Sigma(t) + P(t), \Sigma(t))$ on $[0, T]$, the
expected total cost equals `cost.statLinAugmentedCost T m_ol u_ol L P Sgm`. -/
theorem MeanAugmentedBolzaCost.expectedTotalCost_eq_of_bddSecondMoment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (cost : MeanAugmentedBolzaCost n m) {T : ℝ} (hT : 0 ≤ T) (hcost : cost.quad.IsRegularOn T)
    {u_ol : ℝ → Fin m → ℝ} (hu : MemOpenLoopL2 T u_ol)
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ} (hL : MemGainL2 T L)
    {m_ol : ℝ → Fin n → ℝ} (hm_ol : ContinuousOn m_ol (Set.Icc 0 T))
    {x xhat : ℝ → Ω → Fin n → ℝ}
    (hxT : ∀ i : Fin n, MemLp (fun ω ↦ x T ω i) 2 P)
    (hx : ∀ i : Fin n, MemLp (fun p : ℝ × Ω ↦ x p.1 p.2 i) 2 ((horizonMeasure T).prod P))
    (hxhat : ∀ i : Fin n, MemLp (fun p : ℝ × Ω ↦ xhat p.1 p.2 i) 2 ((horizonMeasure T).prod P))
    (hxhat_meas : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n,
      AEStronglyMeasurable (fun ω ↦ xhat t ω i) P)
    (C : ℝ) (hxhat_bdd : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n,
      Integrable (fun ω ↦ (xhat t ω i) ^ 2) P ∧ ∫ ω, (xhat t ω i) ^ 2 ∂P ≤ C)
    {P_err Sgm : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hmean_x : ∀ t ∈ Set.Icc 0 T, ProbabilityTheory.vecMean P (x t) = m_ol t)
    (hmean_xhat : ∀ t ∈ Set.Icc 0 T, ProbabilityTheory.vecMean P (xhat t) = m_ol t)
    (hcov_x : ∀ t ∈ Set.Icc 0 T, ProbabilityTheory.vecCov P (x t) = Sgm t + P_err t)
    (hcov_xhat : ∀ t ∈ Set.Icc 0 T, ProbabilityTheory.vecCov P (xhat t) = Sgm t) :
    cost.expectedTotalCost P T x (affineControlLaw u_ol L m_ol xhat) =
      cost.statLinAugmentedCost T m_ol u_ol L P_err Sgm := by
  rw [cost.expectedTotalCost_affineControlLaw_eq_moment hT hcost hu hL hm_ol hxT hx hxhat
    hxhat_meas C hxhat_bdd]
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
  have hquad_stat : quadraticMomentCost cost.quad T u_ol L m_ol
      (fun t ↦ ProbabilityTheory.vecMean P (x t))
      (fun t ↦ ProbabilityTheory.vecMean P (xhat t))
      (fun t ↦ ProbabilityTheory.vecCov P (x t))
      (fun t ↦ ProbabilityTheory.vecCov P (xhat t)) =
      statLinApproxCost cost.quad T m_ol u_ol L P_err Sgm := by
    rw [statLinApproxCost_def, quadraticMomentCost_def, quadraticMomentCost_def,
      hmean_x T hT_mem, hcov_x T hT_mem]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    rw [hmean_x t ht, hmean_xhat t ht, hcov_x t ht, hcov_xhat t ht]
  have hrun_stat :
      (∫ t in (0 : ℝ)..T, cost.meanRunningCost t
        (ProbabilityTheory.vecMean P (x t))
        (u_ol t + L t *ᵥ (ProbabilityTheory.vecMean P (xhat t) - m_ol t))) =
      ∫ t in (0 : ℝ)..T, cost.meanRunningCost t (m_ol t) (u_ol t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht
    rw [hmean_x t ht, hmean_xhat t ht, sub_self, mulVec_zero, add_zero]
  rw [MeanAugmentedBolzaCost.statLinAugmentedCost_apply, hquad_stat, hrun_stat,
    hmean_x T hT_mem]

/-- **Unchanged optimal feedback gain for mean-augmented costs:**
along any fixed open-loop trajectory `(m_ol, u_ol)`, the non-quadratic mean terms depend only on
`(m_ol, u_ol)` and not on the feedback gain `L`, so `L^{ol}(t) = R(t)⁻¹ B(t)ᵀ S(t)` remains
globally optimal among all `L ∈ MemGainL2 T`. -/
theorem MeanAugmentedBolzaCost.statLinAugmentedCost_optimalControlGain_le
    (cost : MeanAugmentedBolzaCost n m) {T : ℝ}
    {m_ol : ℝ → Fin n → ℝ} {u_ol : ℝ → Fin m → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {L : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {P₀ : Matrix (Fin n) (Fin n) ℝ} {P S Sgm_opt Sgm_L : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_cov : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hT : 0 ≤ T) (hcost : cost.quad.IsRegularOn T)
    (hu : MemOpenLoopL2 T u_ol) (hm_ol : ContinuousOn m_ol (Set.Icc 0 T))
    (hA : IntegrableOn A (Set.Icc 0 T) volume)
    (hB : MemGainL2 T (fun t ↦ (B t)ᵀ))
    (hC : ContinuousOn C (Set.Icc 0 T)) (hH : ContinuousOn H (Set.Icc 0 T))
    (hH_unit : ∀ t ∈ Set.Icc 0 T, IsUnit (H t))
    (hG_int : IntegrableOn G_cov (Set.Icc 0 T) volume)
    (hG_psd : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), (G_cov t).PosSemidef)
    (hP₀ : P₀.PosSemidef) (hL : MemGainL2 T L)
    (hP : IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t) G_cov P₀ T P)
    (hS : IsControlRiccatiSolOn A (fun t ↦ B t * (cost.quad.R t)⁻¹ * (B t)ᵀ)
      cost.quad.Q cost.quad.Q_ψ T S)
    (hSgm_opt : IsForwardLyapunovSolOn
      (fun t ↦ A t + B t * optimalControlGain (cost.quad.R t) (B t) (S t))
      (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) 0 T Sgm_opt)
    (hSgm_L : IsForwardLyapunovSolOn (fun t ↦ A t + B t * L t)
      (fun t ↦ P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t) 0 T Sgm_L) :
    cost.statLinAugmentedCost T m_ol u_ol
        (fun t ↦ optimalControlGain (cost.quad.R t) (B t) (S t)) P Sgm_opt ≤
      cost.statLinAugmentedCost T m_ol u_ol L P Sgm_L := by
  have hG_symm : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), (G_cov t).IsSymm :=
    hG_psd.mono fun _ ht ↦ ht.isHermitian.isSymm
  have hopt := (statLinApproxCost_optimalControlGain_eq_approxOptimalCost hT hcost hu hm_ol
    hA hB hC hH hH_unit hG_int hG_symm hP₀.isHermitian.isSymm hP hS hSgm_opt).2
  have hle := approxOptimalCost_le_statLinApproxCost hT hcost hu hm_ol hA hB hC hH hH_unit
    hG_int hG_psd hP₀ hL hP hS hSgm_L
  simp only [MeanAugmentedBolzaCost.statLinAugmentedCost_apply]
  linarith

end MeanAugmentedCosts

/-! ### 2. Extension (ii): Smooth Control Saturation, $\Sigma$-Confidence Bounds, and Clamping -/

section ControlBounds

variable {n m p k : ℕ}

/-- Smooth box saturation function
$$\lfloor u \rfloor = \frac{1}{2} \Bigl( u_{\min} + u_{\max} +
  \sqrt{(u - u_{\min})^2 + \varepsilon^2} - \sqrt{(u - u_{\max})^2 + \varepsilon^2} \Bigr)$$
with smoothing parameter $\varepsilon$. -/
def smoothSaturation (u_min u_max ε u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u_min + u_max +
    Real.sqrt ((u - u_min) ^ 2 + ε ^ 2) - Real.sqrt ((u - u_max) ^ 2 + ε ^ 2))

theorem smoothSaturation_def (u_min u_max ε u : ℝ) :
    smoothSaturation u_min u_max ε u =
      (1 / 2 : ℝ) * (u_min + u_max +
        Real.sqrt ((u - u_min) ^ 2 + ε ^ 2) - Real.sqrt ((u - u_max) ^ 2 + ε ^ 2)) := by rfl

@[simp, grind =]
theorem smoothSaturation_apply (u_min u_max ε u : ℝ) :
    smoothSaturation u_min u_max ε u =
      (1 / 2 : ℝ) * (u_min + u_max +
        Real.sqrt ((u - u_min) ^ 2 + ε ^ 2) - Real.sqrt ((u - u_max) ^ 2 + ε ^ 2)) := by rfl

private lemma abs_sqrt_sq_add_sub_lt {a b ε : ℝ} (hab : a ≠ b) (hε : ε ≠ 0) :
    |Real.sqrt (a ^ 2 + ε ^ 2) - Real.sqrt (b ^ 2 + ε ^ 2)| < |a - b| := by
  have hε_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have ha_pos : 0 < a ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg a) hε_pos
  have hb_pos : 0 < b ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg b) hε_pos
  set sa : ℝ := Real.sqrt (a ^ 2 + ε ^ 2)
  set sb : ℝ := Real.sqrt (b ^ 2 + ε ^ 2)
  have hsa_pos : 0 < sa := Real.sqrt_pos.mpr ha_pos
  have hsb_pos : 0 < sb := Real.sqrt_pos.mpr hb_pos
  have hsum_pos : 0 < sa + sb := add_pos hsa_pos hsb_pos
  have ha_lt_sa : |a| < sa := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) (lt_add_of_pos_right _ hε_pos)
  have hb_lt_sb : |b| < sb := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) (lt_add_of_pos_right _ hε_pos)
  have hprod : (sa - sb) * (sa + sb) = (a - b) * (a + b) := by
    calc (sa - sb) * (sa + sb) = sa ^ 2 - sb ^ 2 := by ring
      _ = (a ^ 2 + ε ^ 2) - (b ^ 2 + ε ^ 2) := by
          rw [Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le]
      _ = (a - b) * (a + b) := by ring
  have hab_pos : 0 < |a - b| := abs_sub_pos.mpr hab
  have hmul_lt : |sa - sb| * (sa + sb) < |a - b| * (sa + sb) := by
    calc |sa - sb| * (sa + sb)
        = |(sa - sb) * (sa + sb)| := by rw [abs_mul, abs_of_pos hsum_pos]
      _ = |(a - b) * (a + b)| := by rw [hprod]
      _ = |a - b| * |a + b| := abs_mul _ _
      _ ≤ |a - b| * (|a| + |b|) :=
          mul_le_mul_of_nonneg_left (abs_add_le a b) hab_pos.le
      _ < |a - b| * (sa + sb) :=
          mul_lt_mul_of_pos_left (add_lt_add ha_lt_sa hb_lt_sb) hab_pos
  exact lt_of_mul_lt_mul_right hmul_lt hsum_pos.le

/-- **Strict interior range of smooth control saturation:**
for any $u_{\min} < u_{\max}$ and $\varepsilon > 0$, `smoothSaturation u_min u_max ε u` lies
strictly in $(u_{\min}, u_{\max})$ for every $u \in \mathbb{R}$. -/
theorem smoothSaturation_mem_Ioo {u_min u_max ε : ℝ}
    (hu : u_min < u_max) (hε : 0 < ε) (u : ℝ) :
    smoothSaturation u_min u_max ε u ∈ Set.Ioo u_min u_max := by
  have hdiff_ne : u - u_min ≠ u - u_max := by linarith
  have hlt := abs_sqrt_sq_add_sub_lt hdiff_ne hε.ne'
  have habs_diff : |(u - u_min) - (u - u_max)| = u_max - u_min := by
    have h1 : (u - u_min) - (u - u_max) = u_max - u_min := by ring
    rw [h1, abs_of_pos (sub_pos.mpr hu)]
  rw [habs_diff, abs_lt] at hlt
  rw [Set.mem_Ioo, smoothSaturation_apply]
  constructor <;> linarith [hlt.1, hlt.2]

private lemma hasDerivAt_sqrt_sub_sq_add (c ε u : ℝ) (hε : ε ≠ 0) :
    HasDerivAt (fun x ↦ Real.sqrt ((x - c) ^ 2 + ε ^ 2))
      ((u - c) / Real.sqrt ((u - c) ^ 2 + ε ^ 2)) u := by
  have hrad_pos : 0 < (u - c) ^ 2 + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hε)
  have hlin : HasDerivAt (fun x ↦ x - c) 1 u := by
    simpa using (hasDerivAt_id u).sub_const c
  have hsq : HasDerivAt (fun x ↦ (x - c) ^ 2 + ε ^ 2) (2 * (u - c)) u := by
    have h1 := hlin.pow 2
    have h2 : HasDerivAt (fun x ↦ (x - c) ^ 2 + ε ^ 2) (2 * (u - c) ^ 1 * 1) u :=
      h1.add_const (ε ^ 2)
    refine h2.congr_deriv ?_
    ring
  have hsqrt := (Real.hasDerivAt_sqrt hrad_pos.ne').comp u hsq
  refine hsqrt.congr_deriv ?_
  field_simp [Real.sqrt_ne_zero'.mpr hrad_pos]

private lemma strictMono_div_sqrt_sq_add {ε : ℝ} (hε : ε ≠ 0) :
    StrictMono (fun x : ℝ ↦ x / Real.sqrt (x ^ 2 + ε ^ 2)) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  have hε_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hrad_pos : 0 < x ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x) hε_pos
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hden : HasDerivAt (fun y ↦ Real.sqrt (y ^ 2 + ε ^ 2))
      (x / Real.sqrt (x ^ 2 + ε ^ 2)) x := by
    simpa only [sub_zero] using hasDerivAt_sqrt_sub_sq_add 0 ε x hε
  have hdiv : HasDerivAt (fun y ↦ y / Real.sqrt (y ^ 2 + ε ^ 2))
      ((1 * Real.sqrt (x ^ 2 + ε ^ 2) - x * (x / Real.sqrt (x ^ 2 + ε ^ 2))) /
        Real.sqrt (x ^ 2 + ε ^ 2) ^ 2) x :=
    (hasDerivAt_id x).div hden hsqrt_pos.ne'
  rw [hdiv.deriv]
  have hnum : 1 * Real.sqrt (x ^ 2 + ε ^ 2) - x * (x / Real.sqrt (x ^ 2 + ε ^ 2)) =
      ε ^ 2 / Real.sqrt (x ^ 2 + ε ^ 2) := by
    have hsq : Real.sqrt (x ^ 2 + ε ^ 2) * Real.sqrt (x ^ 2 + ε ^ 2) = x ^ 2 + ε ^ 2 :=
      Real.mul_self_sqrt hrad_pos.le
    field_simp [hsqrt_pos.ne']
    linarith
  rw [hnum]
  positivity

/-- **Strict monotonicity of smooth control saturation:**
when $u_{\min} < u_{\max}$ and $\varepsilon > 0$, `smoothSaturation u_min u_max ε` is strictly
increasing on $\mathbb{R}$. -/
theorem smoothSaturation_strictMono {u_min u_max ε : ℝ}
    (hu : u_min < u_max) (hε : 0 < ε) :
    StrictMono (smoothSaturation u_min u_max ε) := by
  refine strictMono_of_deriv_pos fun u ↦ ?_
  have hd1 := hasDerivAt_sqrt_sub_sq_add u_min ε u hε.ne'
  have hd2 := hasDerivAt_sqrt_sub_sq_add u_max ε u hε.ne'
  have hd : HasDerivAt (smoothSaturation u_min u_max ε)
      ((1 / 2 : ℝ) * ((u - u_min) / Real.sqrt ((u - u_min) ^ 2 + ε ^ 2) -
        (u - u_max) / Real.sqrt ((u - u_max) ^ 2 + ε ^ 2))) u := by
    have hraw := ((hd1.sub hd2).const_add (u_min + u_max)).const_mul (1 / 2 : ℝ)
    have hfun : (fun y ↦ (1 / 2 : ℝ) * (u_min + u_max +
        ((fun x ↦ Real.sqrt ((x - u_min) ^ 2 + ε ^ 2)) -
          fun x ↦ Real.sqrt ((x - u_max) ^ 2 + ε ^ 2)) y)) =
        smoothSaturation u_min u_max ε := by
      ext x; simp only [Pi.sub_apply, smoothSaturation_apply]; ring
    rwa [hfun] at hraw
  rw [hd.deriv]
  have hmono := strictMono_div_sqrt_sq_add hε.ne' (show u - u_max < u - u_min by linarith)
  linarith

/-- **Pointwise convergence of smooth saturation to hard box clamping as $\varepsilon \to 0$:**
for $u_{\min} \le u_{\max}$ and every $u \in \mathbb{R}$,
$$\lim_{\varepsilon \to 0} \lfloor u \rfloor_\varepsilon = \max(u_{\min}, \min(u_{\max}, u)).$$ -/
theorem smoothSaturation_tendsto_clamp {u_min u_max : ℝ} (hu : u_min ≤ u_max) (u : ℝ) :
    Tendsto (fun ε ↦ smoothSaturation u_min u_max ε u) (𝓝 0)
      (𝓝 (max u_min (min u_max u))) := by
  have ht1 : Tendsto (fun ε : ℝ ↦ Real.sqrt ((u - u_min) ^ 2 + ε ^ 2)) (𝓝 0)
      (𝓝 |u - u_min|) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt ((u - u_min) ^ 2 + ε ^ 2)) :=
      (continuous_const.add (continuous_pow 2)).sqrt
    simpa only [sq, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs] using hcont.tendsto 0
  have ht2 : Tendsto (fun ε : ℝ ↦ Real.sqrt ((u - u_max) ^ 2 + ε ^ 2)) (𝓝 0)
      (𝓝 |u - u_max|) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt ((u - u_max) ^ 2 + ε ^ 2)) :=
      (continuous_const.add (continuous_pow 2)).sqrt
    simpa only [sq, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs] using hcont.tendsto 0
  have hlim := ((ht1.sub ht2).const_add (u_min + u_max)).const_mul (1 / 2 : ℝ)
  have hfun : (fun ε : ℝ ↦ (1 / 2 : ℝ) * (u_min + u_max +
      (Real.sqrt ((u - u_min) ^ 2 + ε ^ 2) - Real.sqrt ((u - u_max) ^ 2 + ε ^ 2)))) =
      fun ε ↦ smoothSaturation u_min u_max ε u := by
    ext ε; simp only [smoothSaturation_apply]; ring
  rw [hfun] at hlim
  have hclamp_eq : (1 / 2 : ℝ) * (u_min + u_max + (|u - u_min| - |u - u_max|)) =
      max u_min (min u_max u) := by
    by_cases h1 : u ≤ u_min
    · have h2 : u ≤ u_max := h1.trans hu
      rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2),
        min_eq_right h2, max_eq_left h1]
      ring
    · push Not at h1
      by_cases h2 : u ≤ u_max
      · rw [abs_of_pos (sub_pos.mpr h1), abs_of_nonpos (sub_nonpos.mpr h2),
          min_eq_right h2, max_eq_right h1.le]
        ring
      · push Not at h2
        rw [abs_of_pos (sub_pos.mpr h1), abs_of_pos (sub_pos.mpr h2),
          min_eq_left h2.le, max_eq_right hu]
        ring
  rwa [hclamp_eq] at hlim

/-- Coordinatewise smooth box saturation on $\mathbb{R}^m$. -/
def smoothSaturationVec (u_min u_max : Fin m → ℝ) (ε : ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ smoothSaturation (u_min j) (u_max j) ε (u j)

theorem smoothSaturationVec_def (u_min u_max : Fin m → ℝ) (ε : ℝ) (u : Fin m → ℝ) :
    smoothSaturationVec u_min u_max ε u =
      fun j ↦ smoothSaturation (u_min j) (u_max j) ε (u j) := by rfl

@[simp, grind =]
theorem smoothSaturationVec_apply (u_min u_max : Fin m → ℝ) (ε : ℝ) (u : Fin m → ℝ) (j : Fin m) :
    smoothSaturationVec u_min u_max ε u j = smoothSaturation (u_min j) (u_max j) ε (u j) := by rfl

/-- Coordinatewise strict interior actuator bounds for `smoothSaturationVec`. -/
theorem smoothSaturationVec_mem_Ioo {u_min u_max : Fin m → ℝ} {ε : ℝ}
    (hu : ∀ j : Fin m, u_min j < u_max j) (hε : 0 < ε) (u : Fin m → ℝ) (j : Fin m) :
    smoothSaturationVec u_min u_max ε u j ∈ Set.Ioo (u_min j) (u_max j) :=
  smoothSaturation_mem_Ioo (hu j) hε (u j)

/-- Dynamics-level control saturation (Remark 2(ii), first approach): inserting coordinatewise
smooth box saturation into `sde.drift` and `sde.diff` yields an unconstrained-input
`PartiallyObservedSDE` whose effective actuator input lies strictly in
$\prod_{j=1}^m (u_{\min, j}, u_{\max, j})$. -/
def PartiallyObservedSDE.withInputSaturation (sde : PartiallyObservedSDE n m p k)
    (u_min u_max : Fin m → ℝ) (ε : ℝ) : PartiallyObservedSDE n m p k where
  drift t x u := sde.drift t x (smoothSaturationVec u_min u_max ε u)
  diff t x u := sde.diff t x (smoothSaturationVec u_min u_max ε u)
  obsDrift := sde.obsDrift
  obsDiff := sde.obsDiff

theorem PartiallyObservedSDE.withInputSaturation_def (sde : PartiallyObservedSDE n m p k)
    (u_min u_max : Fin m → ℝ) (ε : ℝ) :
    sde.withInputSaturation u_min u_max ε =
      { drift := fun t x u ↦ sde.drift t x (smoothSaturationVec u_min u_max ε u)
        diff := fun t x u ↦ sde.diff t x (smoothSaturationVec u_min u_max ε u)
        obsDrift := sde.obsDrift
        obsDiff := sde.obsDiff } := by rfl

@[simp, grind =]
theorem PartiallyObservedSDE.withInputSaturation_drift (sde : PartiallyObservedSDE n m p k)
    (u_min u_max : Fin m → ℝ) (ε t : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (sde.withInputSaturation u_min u_max ε).drift t x u =
      sde.drift t x (smoothSaturationVec u_min u_max ε u) := by rfl

@[simp, grind =]
theorem PartiallyObservedSDE.withInputSaturation_diff (sde : PartiallyObservedSDE n m p k)
    (u_min u_max : Fin m → ℝ) (ε t : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (sde.withInputSaturation u_min u_max ε).diff t x u =
      sde.diff t x (smoothSaturationVec u_min u_max ε u) := by rfl

@[simp, grind =]
theorem PartiallyObservedSDE.withInputSaturation_obsDrift (sde : PartiallyObservedSDE n m p k)
    (u_min u_max : Fin m → ℝ) (ε t : ℝ) (x : Fin n → ℝ) :
    (sde.withInputSaturation u_min u_max ε).obsDrift t x = sde.obsDrift t x := by rfl

@[simp, grind =]
theorem PartiallyObservedSDE.withInputSaturation_obsDiff (sde : PartiallyObservedSDE n m p k)
    (u_min u_max : Fin m → ℝ) (ε t : ℝ) (x : Fin n → ℝ) :
    (sde.withInputSaturation u_min u_max ε).obsDiff t x = sde.obsDiff t x := by rfl

/-- **Second-moment identity for feedback control deviation (Remark 2(ii), second approach):**
when $\hat{x}$ has mean $m^{\mathrm{ol}}$ and covariance $\Sigma$, the feedback deviation
$L(\hat{x} - m^{\mathrm{ol}})$ has expected squared Euclidean norm
$\mathbb{E}[\|L(\hat{x} - m^{\mathrm{ol}})\|_2^2] = \mathrm{tr}(L \Sigma L^\top)$. -/
theorem expected_sq_feedbackDeviation_eq_trace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (L : Matrix (Fin m) (Fin n) ℝ) (m_ol : Fin n → ℝ)
    {Sgm : Matrix (Fin n) (Fin n) ℝ}
    {xhat : Ω → Fin n → ℝ} (hxhat : ∀ i : Fin n, MemLp (fun ω ↦ xhat ω i) 2 P)
    (hmean : ProbabilityTheory.vecMean P xhat = m_ol)
    (hcov : ProbabilityTheory.vecCov P xhat = Sgm) :
    ∫ ω, (∑ j : Fin m, (L *ᵥ (xhat ω - m_ol)) j ^ 2) ∂P = (L * Sgm * Lᵀ).trace := by
  have hxhat_int : ∀ i : Fin n, Integrable (fun ω ↦ xhat ω i) P :=
    fun i ↦ (hxhat i).integrable one_le_two
  have hsub_lp : ∀ i : Fin n, MemLp (fun ω ↦ (xhat ω - m_ol) i) 2 P :=
    fun i ↦ (hxhat i).sub (memLp_const (m_ol i))
  let Z : Ω → Fin m → ℝ := fun ω ↦ L *ᵥ (xhat ω - m_ol)
  have hZ_lp : ∀ j : Fin m, MemLp (fun ω ↦ Z ω j) 2 P :=
    ProbabilityTheory.memLp_mulVec L hsub_lp
  have hZ_mean : ProbabilityTheory.vecMean P Z = 0 := by
    have hm1 : ProbabilityTheory.vecMean P (fun ω ↦ xhat ω - m_ol) = 0 := by
      rw [ProbabilityTheory.vecMean_sub hxhat_int (fun i ↦ integrable_const (m_ol i)),
        ProbabilityTheory.vecMean_const, hmean, sub_self]
    rw [ProbabilityTheory.vecMean_mulVec L fun i ↦ (hsub_lp i).integrable one_le_two, hm1,
      mulVec_zero]
  have hZ_cov : ProbabilityTheory.vecCov P Z = L * Sgm * Lᵀ := by
    rw [ProbabilityTheory.vecCov_mulVec L hsub_lp,
      ProbabilityTheory.vecCov_sub_const hxhat_int, hcov]
  have hpt : (fun ω ↦ ∑ j : Fin m, (L *ᵥ (xhat ω - m_ol)) j ^ 2) =
      fun ω ↦ Z ω ⬝ᵥ ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ Z ω) := by
    ext ω
    simp only [Z, one_mulVec, dotProduct, sq]
  rw [hpt, ProbabilityTheory.integral_dotProduct_mulVec_eq_trace_add
    (1 : Matrix (Fin m) (Fin m) ℝ) hZ_lp, hZ_mean, hZ_cov, Matrix.one_mul, mulVec_zero,
    dotProduct_zero, add_zero]

private lemma pi_norm_sq_le_sum_sq {m : ℕ} (v : Fin m → ℝ) :
    ‖v‖ ^ 2 ≤ ∑ j : Fin m, v j ^ 2 := by
  have hsum_nn : 0 ≤ ∑ j : Fin m, v j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnorm_le : ‖v‖ ≤ Real.sqrt (∑ j : Fin m, v j ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ j))
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (∑ j : Fin m, v j ^ 2)) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg v), abs_of_nonneg (Real.sqrt_nonneg _)])
    _ = ∑ j : Fin m, v j ^ 2 := Real.sq_sqrt hsum_nn

/-- **Chebyshev $\Sigma$-confidence deviation bound (Remark 2(ii), second approach):**
when $\hat{x}$ has mean $m^{\mathrm{ol}}$ and covariance $\Sigma$, for every $\delta > 0$,
$$P\bigl(\|L(\hat{x} - m^{\mathrm{ol}})\| \ge \delta\bigr) \le
  \frac{\mathrm{tr}(L \Sigma L^\top)}{\delta^2}.$$ -/
theorem prob_norm_feedbackDeviation_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (L : Matrix (Fin m) (Fin n) ℝ) (m_ol : Fin n → ℝ)
    {Sgm : Matrix (Fin n) (Fin n) ℝ}
    {xhat : Ω → Fin n → ℝ} (hxhat : ∀ i : Fin n, MemLp (fun ω ↦ xhat ω i) 2 P)
    (hmean : ProbabilityTheory.vecMean P xhat = m_ol)
    (hcov : ProbabilityTheory.vecCov P xhat = Sgm)
    {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | δ ≤ ‖L *ᵥ (xhat ω - m_ol)‖} ≤ (L * Sgm * Lᵀ).trace / δ ^ 2 := by
  have hxhat_int : ∀ i : Fin n, Integrable (fun ω ↦ xhat ω i) P :=
    fun i ↦ (hxhat i).integrable one_le_two
  have hsub_lp : ∀ i : Fin n, MemLp (fun ω ↦ (xhat ω - m_ol) i) 2 P :=
    fun i ↦ (hxhat i).sub (memLp_const (m_ol i))
  have hZ_lp : ∀ j : Fin m, MemLp (fun ω ↦ (L *ᵥ (xhat ω - m_ol)) j) 2 P :=
    ProbabilityTheory.memLp_mulVec L hsub_lp
  let f : Ω → ℝ := fun ω ↦ ∑ j : Fin m, (L *ᵥ (xhat ω - m_ol)) j ^ 2
  have hf_int : Integrable f P :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hZ_lp j).integrable_sq
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsub_set : {ω | δ ≤ ‖L *ᵥ (xhat ω - m_ol)‖} ⊆ {ω | δ ^ 2 ≤ f ω} := by
    intro ω hω
    have hsq : δ ^ 2 ≤ ‖L *ᵥ (xhat ω - m_ol)‖ ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos hδ, abs_of_nonneg (norm_nonneg _)])
    exact hsq.trans (pi_norm_sq_le_sum_sq _)
  have hmarkov : ENNReal.ofReal (δ ^ 2) * P {ω | δ ^ 2 ≤ f ω} ≤
      ENNReal.ofReal (∫ ω, f ω ∂P) := by
    have hmeas_enn : AEMeasurable (fun ω ↦ ENNReal.ofReal (f ω)) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aemeasurable
    have hsub_enn : {ω | δ ^ 2 ≤ f ω} ⊆
        {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (f ω)} :=
      fun _ hω ↦ ENNReal.ofReal_le_ofReal hω
    calc ENNReal.ofReal (δ ^ 2) * P {ω | δ ^ 2 ≤ f ω}
        ≤ ENNReal.ofReal (δ ^ 2) * P {ω | ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (f ω)} := by
          gcongr
      _ ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂P :=
          mul_meas_ge_le_lintegral₀ hmeas_enn (ENNReal.ofReal (δ ^ 2))
      _ = ENNReal.ofReal (∫ ω, f ω ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nn)).symm
  have hmono_enn : ENNReal.ofReal (δ ^ 2) * P {ω | δ ≤ ‖L *ᵥ (xhat ω - m_ol)‖} ≤
      ENNReal.ofReal (∫ ω, f ω ∂P) := by
    calc ENNReal.ofReal (δ ^ 2) * P {ω | δ ≤ ‖L *ᵥ (xhat ω - m_ol)‖}
        ≤ ENNReal.ofReal (δ ^ 2) * P {ω | δ ^ 2 ≤ f ω} := by gcongr
      _ ≤ ENNReal.ofReal (∫ ω, f ω ∂P) := hmarkov
  have hreal_ineq : δ ^ 2 * P.real {ω | δ ≤ ‖L *ᵥ (xhat ω - m_ol)‖} ≤ ∫ ω, f ω ∂P := by
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg δ),
      ENNReal.toReal_ofReal (integral_nonneg hf_nn)] at htoReal
    exact htoReal
  rw [expected_sq_feedbackDeviation_eq_trace L m_ol hxhat hmean hcov] at hreal_ineq
  exact (le_div_iff₀ (sq_pos_of_pos hδ)).mpr (by linarith)

/-- *A posteriori* coordinatewise box clamping
$\mathrm{boxClamp}(u_{\min}, u_{\max}, u)_j = \max(u_{\min, j}, \min(u_{\max, j}, u_j))$. -/
def boxClamp (u_min u_max : Fin m → ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ max (u_min j) (min (u_max j) (u j))

theorem boxClamp_def (u_min u_max : Fin m → ℝ) (u : Fin m → ℝ) :
    boxClamp u_min u_max u = fun j ↦ max (u_min j) (min (u_max j) (u j)) := by rfl

@[simp, grind =]
theorem boxClamp_apply (u_min u_max : Fin m → ℝ) (u : Fin m → ℝ) (j : Fin m) :
    boxClamp u_min u_max u j = max (u_min j) (min (u_max j) (u j)) := by rfl

/-- When $u_{\min} \le u_{\max}$ coordinatewise, `boxClamp u_min u_max u` lies in the box
$[u_{\min}, u_{\max}]^m$. -/
theorem boxClamp_mem_Icc {u_min u_max : Fin m → ℝ}
    (hu : ∀ j : Fin m, u_min j ≤ u_max j) (u : Fin m → ℝ) (j : Fin m) :
    boxClamp u_min u_max u j ∈ Set.Icc (u_min j) (u_max j) := by
  rw [Set.mem_Icc, boxClamp_apply]
  exact ⟨le_max_left _ _, max_le (hu j) (min_le_left _ _)⟩

/-- **Non-expansiveness of *a posteriori* box clamping around a feasible open-loop control:**
whenever $u^{\mathrm{ol}}_j \in [u_{\min, j}, u_{\max, j}]$, clamping $u_j$ never increases the
deviation $|u_j - u^{\mathrm{ol}}_j|$. -/
theorem abs_boxClamp_sub_le {u_min u_max u_ol : Fin m → ℝ} {j : Fin m}
    (hu_ol : u_ol j ∈ Set.Icc (u_min j) (u_max j)) (u : Fin m → ℝ) :
    |boxClamp u_min u_max u j - u_ol j| ≤ |u j - u_ol j| := by
  rw [Set.mem_Icc] at hu_ol
  rw [boxClamp_apply]
  by_cases h1 : u j < u_min j
  · have h2 : u j ≤ u_max j := h1.le.trans (hu_ol.1.trans hu_ol.2)
    rw [min_eq_right h2, max_eq_left h1.le,
      abs_of_nonpos (sub_nonpos.mpr hu_ol.1), abs_of_neg (sub_neg.mpr (h1.trans_le hu_ol.1))]
    linarith
  · push Not at h1
    by_cases h2 : u j ≤ u_max j
    · rw [min_eq_right h2, max_eq_right h1]
    · push Not at h2
      rw [min_eq_left h2.le, max_eq_right (hu_ol.1.trans hu_ol.2),
        abs_of_nonneg (sub_nonneg.mpr hu_ol.2), abs_of_pos (sub_pos.mpr (hu_ol.2.trans_lt h2))]
      linarith

/-- Sup-norm non-expansiveness of *a posteriori* box clamping around a feasible open-loop
control $u^{\mathrm{ol}} \in [u_{\min}, u_{\max}]^m$. -/
theorem norm_boxClamp_sub_le {u_min u_max u_ol : Fin m → ℝ}
    (hu_ol : ∀ j : Fin m, u_ol j ∈ Set.Icc (u_min j) (u_max j)) (u : Fin m → ℝ) :
    ‖boxClamp u_min u_max u - u_ol‖ ≤ ‖u - u_ol‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact (abs_boxClamp_sub_le (hu_ol j) u).trans
    (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (u - u_ol) j)

end ControlBounds

/-! ### 3. Extension (iii): Free-Final-Time Formulation with Positive Running-Cost Floor -/

section FreeFinalTime

variable {n m p : ℕ}

/-- Free-final-time Bolza cost (Remark 2(iii)): a quadratic Bolza cost `base` augmented with an
additive time-dependent running cost $c(t)$ bounded below by a strictly positive constant
$\alpha > 0$ for all $t \ge 0$. -/
@[ext]
structure FreeTimeBolzaCost (n m : ℕ) where
  /-- Underlying quadratic Bolza cost $(R, Q, q, r, Q_\psi, q_\psi)$. -/
  base : QuadraticBolzaCost n m
  /-- Time-dependent additive running cost $c(t)$. -/
  timeRunningCost : ℝ → ℝ
  /-- Strictly positive uniform running-cost floor $\alpha > 0$. -/
  alpha : ℝ
  /-- Strict positivity $\alpha > 0$. -/
  alpha_pos : 0 < alpha
  /-- Uniform floor bound $\alpha \le c(t)$ for all $t \ge 0$. -/
  alpha_le : ∀ t : ℝ, 0 ≤ t → alpha ≤ timeRunningCost t

/-- Free-time sample-path Bolza cost
$$J_{\mathrm{free}}(x, u, T) = J_{\mathrm{base}}(x, u, T) + \int_0^T c(t)\,dt$$
on horizon $[0, T]$. -/
def FreeTimeBolzaCost.freeTimePathCost (cost : FreeTimeBolzaCost n m) (T : ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : ℝ :=
  cost.base.pathCost T x u + ∫ t in (0 : ℝ)..T, cost.timeRunningCost t

theorem FreeTimeBolzaCost.freeTimePathCost_def (cost : FreeTimeBolzaCost n m) (T : ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    cost.freeTimePathCost T x u =
      cost.base.pathCost T x u + ∫ t in (0 : ℝ)..T, cost.timeRunningCost t := by rfl

@[simp, grind =]
theorem FreeTimeBolzaCost.freeTimePathCost_apply (cost : FreeTimeBolzaCost n m) (T : ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    cost.freeTimePathCost T x u =
      cost.base.pathCost T x u + ∫ t in (0 : ℝ)..T, cost.timeRunningCost t := by rfl

/-- Free-time deterministic equivalent optimal cost functional
$$\mathcal{J}^*_{\mathrm{app,free}}(u^{\mathrm{ol}}, T) = \psi(m^{\mathrm{ol}}(T)) +
  \mathrm{tr}(Q_\psi P(T)) + \int_0^T \Bigl(\ell(t, m^{\mathrm{ol}}(t), u^{\mathrm{ol}}(t)) +
    c(t) + \mathrm{tr}\bigl(Q(t) P(t) - P(t) C(t)^\top (H(t) H(t)^\top)^{-1} C(t) P(t) S(t)\bigr)
  \Bigr)\,dt$$
on horizon $[0, T]$. -/
def FreeTimeBolzaCost.freeTimeApproxOptimalCost (cost : FreeTimeBolzaCost n m) (T : ℝ)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (P S : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  cost.base.terminalCost (m_ol T) + (cost.base.Q_ψ * P T).trace +
    ∫ t in (0 : ℝ)..T, (cost.base.runningCost t (m_ol t) (u_ol t) + cost.timeRunningCost t +
      (cost.base.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace)

theorem FreeTimeBolzaCost.freeTimeApproxOptimalCost_def (cost : FreeTimeBolzaCost n m) (T : ℝ)
    (m_ol : ℝ → Fin n → ℝ) (u_ol : ℝ → Fin m → ℝ)
    (C : ℝ → Matrix (Fin p) (Fin n) ℝ) (H : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (P S : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    cost.freeTimeApproxOptimalCost T m_ol u_ol C H P S =
      cost.base.terminalCost (m_ol T) + (cost.base.Q_ψ * P T).trace +
        ∫ t in (0 : ℝ)..T, (cost.base.runningCost t (m_ol t) (u_ol t) + cost.timeRunningCost t +
          (cost.base.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) := by
  rfl

/-- **Additive horizon-cost decomposition of `freeTimeApproxOptimalCost`:**
$$\mathcal{J}^*_{\mathrm{app,free}}(u^{\mathrm{ol}}, T) =
  \mathcal{J}^*_{\mathrm{app}}(u^{\mathrm{ol}}, T) + \int_0^T c(t)\,dt.$$ -/
theorem FreeTimeBolzaCost.freeTimeApproxOptimalCost_eq_add_integral
    (cost : FreeTimeBolzaCost n m) {T : ℝ} {m_ol : ℝ → Fin n → ℝ} {u_ol : ℝ → Fin m → ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {P S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hBase : IntervalIntegrable (fun t ↦ cost.base.runningCost t (m_ol t) (u_ol t) +
      (cost.base.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace)
      volume 0 T)
    (hc : IntervalIntegrable cost.timeRunningCost volume 0 T) :
    cost.freeTimeApproxOptimalCost T m_ol u_ol C H P S =
      approxOptimalCost cost.base T m_ol u_ol C H P S +
        ∫ t in (0 : ℝ)..T, cost.timeRunningCost t := by
  have hrearr : (fun t ↦ cost.base.runningCost t (m_ol t) (u_ol t) + cost.timeRunningCost t +
      (cost.base.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) =
      fun t ↦ (cost.base.runningCost t (m_ol t) (u_ol t) +
        (cost.base.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace) +
        cost.timeRunningCost t := by
    ext t; ring
  rw [FreeTimeBolzaCost.freeTimeApproxOptimalCost_def, approxOptimalCost_def, hrearr,
    intervalIntegral.integral_add hBase hc]
  ring

/-- **Linear horizon coercivity of `freeTimePathCost`:**
when $Q(t) \succeq 0$, $R(t) \succeq 0$, $Q_\psi \succeq 0$, and $q = 0, r = 0, q_\psi = 0$,
$\alpha T \le J_{\mathrm{free}}(x, u, T)$ for every $T \ge 0$, preventing $T \to \infty$
blow-up. -/
theorem FreeTimeBolzaCost.alpha_mul_le_freeTimePathCost
    (cost : FreeTimeBolzaCost n m) {T : ℝ} (hT : 0 ≤ T)
    (hQ : ∀ t ∈ Set.Icc 0 T, (cost.base.Q t).PosSemidef)
    (hR : ∀ t ∈ Set.Icc 0 T, (cost.base.R t).PosSemidef)
    (hQ_ψ : cost.base.Q_ψ.PosSemidef)
    (hq : ∀ t ∈ Set.Icc 0 T, cost.base.q t = 0)
    (hr : ∀ t ∈ Set.Icc 0 T, cost.base.r t = 0)
    (hq_ψ : cost.base.q_ψ = 0)
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (hc : IntervalIntegrable cost.timeRunningCost volume 0 T) :
    cost.alpha * T ≤ cost.freeTimePathCost T x u := by
  have hterm : 0 ≤ cost.base.terminalCost (x T) := by
    rw [QuadraticBolzaCost.terminalCost_apply, hq_ψ, zero_dotProduct, add_zero]
    simpa only [star_trivial] using hQ_ψ.dotProduct_mulVec_nonneg (x T)
  have hrun : 0 ≤ ∫ t in (0 : ℝ)..T, cost.base.runningCost t (x t) (u t) := by
    refine intervalIntegral.integral_nonneg hT fun t ht ↦ ?_
    rw [QuadraticBolzaCost.runningCost_apply, hq t ht, hr t ht, zero_dotProduct, zero_dotProduct,
      add_zero, add_zero]
    have huR : 0 ≤ u t ⬝ᵥ (cost.base.R t *ᵥ u t) := by
      simpa only [star_trivial] using (hR t ht).dotProduct_mulVec_nonneg (u t)
    have hxQ : 0 ≤ x t ⬝ᵥ (cost.base.Q t *ᵥ x t) := by
      simpa only [star_trivial] using (hQ t ht).dotProduct_mulVec_nonneg (x t)
    linarith
  have htime : cost.alpha * T ≤ ∫ t in (0 : ℝ)..T, cost.timeRunningCost t := by
    have hconst : (∫ _ in (0 : ℝ)..T, cost.alpha) = cost.alpha * T := by
      simp [smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hT intervalIntegrable_const hc
      fun t ht ↦ cost.alpha_le t ht.1
  rw [FreeTimeBolzaCost.freeTimePathCost_apply, QuadraticBolzaCost.pathCost_apply]
  linarith

/-- **Linear horizon coercivity of `freeTimeApproxOptimalCost`:**
under Hypothesis $(H)$ with $q = 0, r = 0, q_\psi = 0$ and positive semidefinite covariances,
$\alpha T \le \mathcal{J}^*_{\mathrm{app,free}}(u^{\mathrm{ol}}, T)$ on any admissible
trajectory for all $T \ge 0$. -/
theorem FreeTimeBolzaCost.alpha_mul_le_freeTimeApproxOptimalCost
    (cost : FreeTimeBolzaCost n m) {T : ℝ} (hT : 0 ≤ T)
    (hcost : cost.base.IsRegularOn T)
    (hq : cost.base.q = 0) (hr : cost.base.r = 0) (hq_ψ : cost.base.q_ψ = 0)
    {m_ol : ℝ → Fin n → ℝ} {u_ol : ℝ → Fin m → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {C : ℝ → Matrix (Fin p) (Fin n) ℝ} {H : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {P₀ : Matrix (Fin n) (Fin n) ℝ} {P S : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {G_cov : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : IntegrableOn A (Set.Icc 0 T) volume)
    (hB : MemGainL2 T (fun t ↦ (B t)ᵀ))
    (hC : ContinuousOn C (Set.Icc 0 T)) (hH : ContinuousOn H (Set.Icc 0 T))
    (hH_unit : ∀ t ∈ Set.Icc 0 T, IsUnit (H t))
    (hG_int : IntegrableOn G_cov (Set.Icc 0 T) volume)
    (hG_psd : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), (G_cov t).PosSemidef)
    (hP₀ : P₀.PosSemidef)
    (hP : IsForwardRiccatiSolOn A (fun t ↦ (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t) G_cov P₀ T P)
    (hS : IsControlRiccatiSolOn A (fun t ↦ B t * (cost.base.R t)⁻¹ * (B t)ᵀ)
      cost.base.Q cost.base.Q_ψ T S)
    (hBase : IntervalIntegrable (fun t ↦ cost.base.runningCost t (m_ol t) (u_ol t) +
      (cost.base.Q t * P t - P t * (C t)ᵀ * (H t * (H t)ᵀ)⁻¹ * C t * P t * S t).trace)
      volume 0 T)
    (hc : IntervalIntegrable cost.timeRunningCost volume 0 T) :
    cost.alpha * T ≤ cost.freeTimeApproxOptimalCost T m_ol u_ol C H P S := by
  have hnonneg := approxOptimalCost_nonneg_of_homogeneous (m_ol := m_ol) (u_ol := u_ol)
    hT hcost hq hr hq_ψ hA hB hC hH hH_unit hG_int hG_psd hP₀ hP hS
  have htime : cost.alpha * T ≤ ∫ t in (0 : ℝ)..T, cost.timeRunningCost t := by
    have hconst : (∫ _ in (0 : ℝ)..T, cost.alpha) = cost.alpha * T := by
      simp [smul_eq_mul, mul_comm]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hT intervalIntegrable_const hc
      fun t ht ↦ cost.alpha_le t ht.1
  rw [cost.freeTimeApproxOptimalCost_eq_add_integral hBase hc]
  linarith

end FreeFinalTime

end Papers.arxiv_2603_04994
