module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Ismail Belgacem, "State-Feedback Control of Logistic-Based
Gene Regulatory Networks: Closed-Form Lyapunov Certificates, Monostabilization,
and Delay-Uniform Stability", arXiv:2606.08798 (2026-06-07),
https://arxiv.org/abs/2606.08798. Original paper copyright (c) 2026 Ismail
Belgacem, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Halanay
public import PaperLib.Analysis.ODE.RetardedEquation
public import Papers.arxiv_2606_08798.Model

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Halanay-Type Delay Stability and Rate Bounds for Scalar Logistic Feedback Loops

Formalization of Section 6 of Ismail Belgacem,
*"State-Feedback Control of Logistic-Based Gene Regulatory Networks: Closed-Form
Lyapunov Certificates, Monostabilization, and Delay-Uniform Stability"* (`arXiv:2606.08798`),
covering:

1. **Controlled scalar delayed feedback loop**: the signed logistic nonlinearity
   `LogisticGRN.logisticSign`, the retarded vector field `LogisticGRN.scalarDelayedField`,
   its history-Lipschitz continuity, global existence and uniqueness of solutions, and forward
   invariance of `[0, ∞)` and of the compact interval `[0, (κ + K * xd) / (γ + K)]`.
2. **Unique equilibrium and Halanay global exponential convergence**: the closed-loop steady-state
   map `LogisticGRN.scalarClosedLoopSteady`, existence and uniqueness of the positive equilibrium
   under `κ * lam / 4 < γ + K`, and global exponential convergence at the delay-dependent Halanay
   rate `ODE.halanayRate (γ + K) (κ * lam / 4) τ 0 > 0` for every fixed finite delay `τ ≥ 0`.
3. **Non-uniformity of the decay rate as `τ → ∞`**: explicit counterexamples establishing that
   neither the transcendental root `ODE.halanayRate (γ + K) (κ * lam / 4) τ 0` nor trajectories
   of `LogisticGRN.scalarDelayedField` admit a single delay-independent exponential rate `β > 0`
   across all `τ ≥ 0`.
4. **Closed-form bounds and asymptotics of the Halanay rate**: continuity and strict decrease of
   `τ ↦ ODE.halanayRate a b τ 0` on `[0, ∞)`, the two-sided closed-form bracket on `(0, ∞)`,
   small-delay (`τ → 0⁺`) and large-delay (`τ → +∞`) limits, parameter decoupling of the
   stability threshold from `(isAct, θ, xd, τ)`, and recovery of the delay-free rate at `τ = 0`.

## Main declarations

* **Delayed scalar loop**: `LogisticGRN.logisticSign`, `LogisticGRN.logisticSign_def`,
  `LogisticGRN.logisticSign_true`, `LogisticGRN.logisticSign_false`,
  `LogisticGRN.logisticSign_pos`, `LogisticGRN.logisticSign_lt_one`,
  `LogisticGRN.contDiff_logisticSign`, `LogisticGRN.abs_logisticSign_sub_le`,
  `LogisticGRN.scalarDelayedField`, `LogisticGRN.scalarDelayedField_def`,
  `LogisticGRN.scalarDelayedField_historySegment`,
  `LogisticGRN.isRetardedLipschitz_scalarDelayedField`,
  `LogisticGRN.exists_isGlobalRetardedSol_scalarDelayedField`,
  `LogisticGRN.eqOn_of_isGlobalRetardedSol_scalarDelayedField`,
  `LogisticGRN.nonneg_of_isGlobalRetardedSol_scalarDelayedField`,
  `LogisticGRN.mem_Icc_of_isGlobalRetardedSol_scalarDelayedField`.
* **Equilibrium & Halanay convergence**: `LogisticGRN.scalarClosedLoopSteady`,
  `LogisticGRN.scalarClosedLoopSteady_def`, `LogisticGRN.scalarDelayedField_const`,
  `LogisticGRN.isGlobalRetardedSol_const_of_steady_eq_zero`,
  `LogisticGRN.existsUnique_scalarDelayedEquilibrium`,
  `LogisticGRN.halanay_delay_convergence_of_cond`,
  `LogisticGRN.halanay_delay_convergence_of_cond_nonneg`.
* **Delay-independent rate counterexamples**:
  `LogisticGRN.counterexample_params_satisfy_hypotheses`,
  `LogisticGRN.exists_tau_halanayRate_lt`,
  `LogisticGRN.exists_tau_halanayRate_counterexample_lt`,
  `LogisticGRN.thm_halanay_uniform_rate_counterexample`.
* **Halanay rate properties & delay-free limit**:
  `LogisticGRN.halanayRate_zero_eq`, `LogisticGRN.continuousOn_halanayRate_Ici`,
  `LogisticGRN.strictAntiOn_halanayRate_Ici`, `LogisticGRN.halanayRate_bounds`,
  `LogisticGRN.tendsto_halanayRate_nhdsGT_zero`, `LogisticGRN.tendsto_halanayRate_atTop`,
  `LogisticGRN.halanay_cond_iff_halanayRate_pos`,
  `LogisticGRN.scalarDelayedField_zero_delay_convergence`.

## Source correspondence

- Source: `Paper_StateFeedback_arxiv.tex`,
  Section 6:
- `\label{eq:scalar_dde_pfb}`: `LogisticGRN.logisticSign`, `LogisticGRN.scalarDelayedField`,
  `LogisticGRN.isRetardedLipschitz_scalarDelayedField`,
  `LogisticGRN.exists_isGlobalRetardedSol_scalarDelayedField`,
  `LogisticGRN.eqOn_of_isGlobalRetardedSol_scalarDelayedField`,
  `LogisticGRN.nonneg_of_isGlobalRetardedSol_scalarDelayedField`,
  `LogisticGRN.mem_Icc_of_isGlobalRetardedSol_scalarDelayedField`.
- `\label{thm:halanay}`, `\label{eq:halanay_cond}`: `LogisticGRN.scalarClosedLoopSteady`,
  `LogisticGRN.existsUnique_scalarDelayedEquilibrium`,
  `LogisticGRN.halanay_delay_convergence_of_cond`,
  `LogisticGRN.halanay_delay_convergence_of_cond_nonneg`,
  `LogisticGRN.exists_tau_halanayRate_lt`,
  `LogisticGRN.exists_tau_halanayRate_counterexample_lt`,
  `LogisticGRN.thm_halanay_uniform_rate_counterexample`.
- `\label{cor:halanay_rate}`, `\label{eq:halanay_rate_bounds}`:
  `LogisticGRN.halanayRate_zero_eq`, `LogisticGRN.continuousOn_halanayRate_Ici`,
  `LogisticGRN.strictAntiOn_halanayRate_Ici`, `LogisticGRN.halanayRate_bounds`,
  `LogisticGRN.tendsto_halanayRate_nhdsGT_zero`, `LogisticGRN.tendsto_halanayRate_atTop`.
- `\label{rem:halanay}`: `LogisticGRN.halanay_cond_iff_halanayRate_pos`,
  `LogisticGRN.scalarDelayedField_zero_delay_convergence`.

## Formalization Notes

- **Quantifier order for the decay rate in the Halanay delay-convergence theorem**
  (`arXiv:2606.08798`): the explicit quantifier sentence states that there exist $C, \beta > 0$
  depending only on $(\kappa, \gamma, K, \lambda)$ such that for every initial history
  $\varphi \in C([-\tau, 0]; [0, \infty))$ and every $\tau \ge 0$,
  $|x(t) - x_K^*| \le C e^{-\beta t} \sup_{-\tau \le s \le 0} |\varphi(s) - x_K^*|$, whereas the
  immediately following clause, the Halanay proof, and the rate-bound corollary define
  $\beta = \beta(\tau) > 0$ as the unique positive root of
  $\beta = (\gamma + K) - (\kappa \lambda / 4) e^{\beta \tau}$, which decays as
  $O(\tau^{-1}) \to 0$ as $\tau \to \infty$. Thus it is the stability threshold
  $\gamma + K > \kappa \lambda / 4$ (and prefactor $C = 1$) that holds uniformly across all finite
  delays $\tau \ge 0$, while the exponential rate $\beta(\tau) > 0$ depends on $\tau$.
  `LogisticGRN.thm_halanay_uniform_rate_counterexample` (along with
  `LogisticGRN.exists_tau_halanayRate_counterexample_lt`) verifies on concrete parameters
  satisfying all standing assumptions (`isAct = true`, `κ = 2`, `γ = 2`, `θ = 1`, `lam = 1`,
  `K = 1`, `xd = 2`, equilibrium `xK = 1`) that no delay-independent pair `C, β > 0` can bound
  all trajectories uniformly in `τ ≥ 0`, and `LogisticGRN.halanay_delay_convergence_of_cond`
  (with `[0, ∞)` specialization `LogisticGRN.halanay_delay_convergence_of_cond_nonneg`) proves
  the intended global exponential bound for every `τ ≥ 0` with `C = 1` and
  `β(τ) = ODE.halanayRate (γ + K) (κ * lam / 4) τ 0 > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2606_08798

namespace LogisticGRN

open Filter Real Set
open scoped Topology ContDiff

/-! ### 1. Controlled Scalar Delayed Feedback Loop -/

section DelayedScalarLoop

/-- Signed scalar logistic regulatory function $f^{\pm}(x; \theta, \lambda)$:
activating `LogisticGRN.logisticAct θ lam x` when `isAct = true` and repressing
`LogisticGRN.logisticRep θ lam x` when `isAct = false`. -/
noncomputable def logisticSign (isAct : Bool) (θ lam x : ℝ) : ℝ :=
  if isAct then logisticAct θ lam x else logisticRep θ lam x

/-- Definitional unfolding of `LogisticGRN.logisticSign`. -/
theorem logisticSign_def (isAct : Bool) (θ lam x : ℝ) :
    logisticSign isAct θ lam x = if isAct then logisticAct θ lam x else logisticRep θ lam x :=
  rfl

/-- Activating branch `isAct = true` of `LogisticGRN.logisticSign`. -/
@[simp, grind =]
theorem logisticSign_true (θ lam x : ℝ) : logisticSign true θ lam x = logisticAct θ lam x := rfl

/-- Repressing branch `isAct = false` of `LogisticGRN.logisticSign`. -/
@[simp, grind =]
theorem logisticSign_false (θ lam x : ℝ) : logisticSign false θ lam x = logisticRep θ lam x := rfl

/-- Strict positivity `0 < logisticSign isAct θ lam x` for both regulatory signs. -/
@[bound]
theorem logisticSign_pos (isAct : Bool) (θ lam x : ℝ) : 0 < logisticSign isAct θ lam x :=
  Bool.casesOn isAct (logisticRep_pos θ lam x) (logisticAct_pos θ lam x)

/-- Strict upper bound `logisticSign isAct θ lam x < 1` for both regulatory signs. -/
@[bound]
theorem logisticSign_lt_one (isAct : Bool) (θ lam x : ℝ) : logisticSign isAct θ lam x < 1 :=
  Bool.casesOn isAct (logisticRep_lt_one θ lam x) (logisticAct_lt_one θ lam x)

/-- Smoothness of `LogisticGRN.logisticSign isAct θ lam` for any smoothness order `n`. -/
@[fun_prop]
theorem contDiff_logisticSign (isAct : Bool) (θ lam : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (logisticSign isAct θ lam) :=
  Bool.casesOn isAct (contDiff_logisticRep θ lam) (contDiff_logisticAct θ lam)

/-- Global Lipschitz bound with slope `lam / 4` for `LogisticGRN.logisticSign` when `0 ≤ lam`. -/
theorem abs_logisticSign_sub_le (isAct : Bool) (θ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x y : ℝ) :
    |logisticSign isAct θ lam x - logisticSign isAct θ lam y| ≤ (lam / 4) * |x - y| :=
  Bool.casesOn isAct (abs_logisticRep_sub_le θ hlam x y) (abs_logisticAct_sub_le θ hlam x y)

/-- History functional for the controlled scalar delayed feedback loop
$\dot{x}(t) = \kappa f^{\pm}(x(t - \tau); \theta, \lambda) - \gamma x(t) - K(x(t) - x^d)$. -/
noncomputable def scalarDelayedField (isAct : Bool) (κ γ θ lam K xd τ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  κ * logisticSign isAct θ lam (φ (-τ)) - γ * φ 0 - K * (φ 0 - xd)

/-- Definitional unfolding of `LogisticGRN.scalarDelayedField`. -/
theorem scalarDelayedField_def (isAct : Bool) (κ γ θ lam K xd τ : ℝ) (φ : ℝ → ℝ) :
    scalarDelayedField isAct κ γ θ lam K xd τ φ =
      κ * logisticSign isAct θ lam (φ (-τ)) - γ * φ 0 - K * (φ 0 - xd) :=
  rfl

/-- Evaluation of `LogisticGRN.scalarDelayedField` along a trajectory history segment `x_t`. -/
@[simp, grind =]
theorem scalarDelayedField_historySegment (isAct : Bool) (κ γ θ lam K xd τ : ℝ)
    (x : ℝ → ℝ) (t : ℝ) :
    scalarDelayedField isAct κ γ θ lam K xd τ (ODE.historySegment x t) =
      κ * logisticSign isAct θ lam (x (t - τ)) - γ * x t - K * (x t - xd) := by
  rw [scalarDelayedField_def, ODE.historySegment_apply, ODE.historySegment_apply,
    add_zero, ← sub_eq_add_neg]

/-- History-Lipschitz continuity of `LogisticGRN.scalarDelayedField` on `[-τ, 0]` with constant
`|γ + K| + κ * lam / 4` when `0 ≤ κ`, `0 ≤ lam`, and `0 ≤ τ`. -/
theorem isRetardedLipschitz_scalarDelayedField (isAct : Bool) {κ : ℝ} (γ θ : ℝ) {lam : ℝ}
    (K xd : ℝ) {τ : ℝ} (hκ : 0 ≤ κ) (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) :
    ODE.IsRetardedLipschitz (scalarDelayedField isAct κ γ θ lam K xd τ) τ
      (|γ + K| + κ * lam / 4) := by
  rw [ODE.isRetardedLipschitz_iff]
  refine ⟨by positivity, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
  have hdiff_cont : ContinuousOn (φ₁ - φ₂) (Icc (-τ) 0) := hφ₁.sub hφ₂
  have hmem_delay : -τ ∈ Icc (-τ) 0 := ⟨le_rfl, neg_nonpos.mpr hτ⟩
  have hmem_zero : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨neg_nonpos.mpr hτ, le_rfl⟩
  have hsup_delay : |φ₁ (-τ) - φ₂ (-τ)| ≤ ODE.historySupNorm τ (φ₁ - φ₂) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      ODE.norm_apply_le_historySupNorm hdiff_cont hmem_delay
  have hsup_zero : |φ₁ 0 - φ₂ 0| ≤ ODE.historySupNorm τ (φ₁ - φ₂) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      ODE.norm_apply_le_historySupNorm hdiff_cont hmem_zero
  have hlog : |κ * (logisticSign isAct θ lam (φ₁ (-τ)) - logisticSign isAct θ lam (φ₂ (-τ)))| ≤
      (κ * lam / 4) * ODE.historySupNorm τ (φ₁ - φ₂) := by
    rw [abs_mul, abs_of_nonneg hκ]
    calc
      κ * |logisticSign isAct θ lam (φ₁ (-τ)) - logisticSign isAct θ lam (φ₂ (-τ))|
        ≤ κ * ((lam / 4) * |φ₁ (-τ) - φ₂ (-τ)|) :=
          mul_le_mul_of_nonneg_left (abs_logisticSign_sub_le isAct θ hlam _ _) hκ
      _ = (κ * lam / 4) * |φ₁ (-τ) - φ₂ (-τ)| := by ring
      _ ≤ (κ * lam / 4) * ODE.historySupNorm τ (φ₁ - φ₂) :=
          mul_le_mul_of_nonneg_left hsup_delay (by positivity)
  have hlin : |(γ + K) * (φ₁ 0 - φ₂ 0)| ≤ |γ + K| * ODE.historySupNorm τ (φ₁ - φ₂) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hsup_zero (abs_nonneg _)
  rw [Real.norm_eq_abs, scalarDelayedField_def, scalarDelayedField_def]
  have hid : (κ * logisticSign isAct θ lam (φ₁ (-τ)) - γ * φ₁ 0 - K * (φ₁ 0 - xd)) -
      (κ * logisticSign isAct θ lam (φ₂ (-τ)) - γ * φ₂ 0 - K * (φ₂ 0 - xd)) =
      κ * (logisticSign isAct θ lam (φ₁ (-τ)) - logisticSign isAct θ lam (φ₂ (-τ))) -
        (γ + K) * (φ₁ 0 - φ₂ 0) := by ring
  rw [hid]
  exact (abs_sub _ _).trans (by linarith)

/-- Global existence of a solution `ODE.IsGlobalRetardedSol` for `LogisticGRN.scalarDelayedField`
from any continuous initial history `φ` on `[-τ, 0]`. -/
theorem exists_isGlobalRetardedSol_scalarDelayedField (isAct : Bool) {κ : ℝ} (γ θ : ℝ)
    {lam : ℝ} (K xd : ℝ) {τ : ℝ} {φ : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∃ x : ℝ → ℝ, ODE.IsGlobalRetardedSol τ (scalarDelayedField isAct κ γ θ lam K xd τ) φ x :=
  ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz hτ
    (isRetardedLipschitz_scalarDelayedField isAct γ θ K xd hκ hlam hτ) hφ

/-- Global uniqueness on `[-τ, ∞)` for solutions of `LogisticGRN.scalarDelayedField` whose initial
histories agree on `[-τ, 0]`. -/
theorem eqOn_of_isGlobalRetardedSol_scalarDelayedField {isAct : Bool} {κ γ θ lam K xd τ : ℝ}
    {φ₁ φ₂ x₁ x₂ : ℝ → ℝ} (hκ : 0 ≤ κ) (hlam : 0 ≤ lam) (hτ : 0 ≤ τ)
    (hx₁ : ODE.IsGlobalRetardedSol τ (scalarDelayedField isAct κ γ θ lam K xd τ) φ₁ x₁)
    (hx₂ : ODE.IsGlobalRetardedSol τ (scalarDelayedField isAct κ γ θ lam K xd τ) φ₂ x₂)
    (hφ : EqOn φ₁ φ₂ (Icc (-τ) 0)) :
    EqOn x₁ x₂ (Ici (-τ)) :=
  ODE.eqOn_of_isGlobalRetardedSol hτ
    (isRetardedLipschitz_scalarDelayedField isAct γ θ K xd hκ hlam hτ) hx₁ hx₂ hφ

/-- Forward invariance of `[0, ∞)` for `LogisticGRN.scalarDelayedField`: any global solution
starting from a nonnegative initial history on `[-τ, 0]` remains nonnegative for all `t ≥ 0`. -/
theorem nonneg_of_isGlobalRetardedSol_scalarDelayedField {isAct : Bool}
    {κ γ θ lam K xd τ : ℝ} {φ x : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hxd : 0 ≤ xd) (hτ : 0 ≤ τ)
    (hφ : ∀ s ∈ Icc (-τ) 0, 0 ≤ φ s)
    (hx : ODE.IsGlobalRetardedSol τ (scalarDelayedField isAct κ γ θ lam K xd τ) φ x) :
    ∀ t ≥ 0, 0 ≤ x t := by
  intro t ht
  have hx_cont : ContinuousOn (fun s ↦ -x s) (Ici 0) :=
    (hx.continuousOn.mono (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))).neg
  have hx_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ -x u)
        (-scalarDelayedField isAct κ γ θ lam K xd τ (ODE.historySegment x s)) (Ici s) s :=
    fun s hs ↦ ((hx.hasDerivWithinAt s hs).mono (Ici_subset_Ici.mpr hs)).neg
  have hx_le : ∀ s ∈ Ici (0 : ℝ),
      -scalarDelayedField isAct κ γ θ lam K xd τ (ODE.historySegment x s) ≤
        -(γ + K) * (-x s) := fun s _ ↦ by
    rw [scalarDelayedField_historySegment]
    have hprod : 0 ≤ κ * logisticSign isAct θ lam (x (s - τ)) :=
      mul_nonneg hκ (logisticSign_pos isAct θ lam _).le
    have hset : 0 ≤ K * xd := mul_nonneg hK hxd
    linarith
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hx_cont hx_deriv hx_le ht
  have hx0 : 0 ≤ x 0 := by
    rw [hx.apply_zero hτ]
    exact hφ 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩
  have hrhs : -x 0 * Real.exp (-(γ + K) * (t - 0)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0) (Real.exp_nonneg _)
  linarith

/-- Forward invariance of the compact interval `[0, (κ + K * xd) / (γ + K)]` for
`LogisticGRN.scalarDelayedField` when `0 < κ`, `0 < γ`, `0 ≤ K`, `0 ≤ xd`, and `0 ≤ τ`. -/
theorem mem_Icc_of_isGlobalRetardedSol_scalarDelayedField {isAct : Bool}
    {κ γ θ lam K xd τ : ℝ} {φ x : ℝ → ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hK : 0 ≤ K) (hxd : 0 ≤ xd) (hτ : 0 ≤ τ)
    (hφ : ∀ s ∈ Icc (-τ) 0, φ s ∈ Icc 0 ((κ + K * xd) / (γ + K)))
    (hx : ODE.IsGlobalRetardedSol τ (scalarDelayedField isAct κ γ θ lam K xd τ) φ x) :
    ∀ t ≥ 0, x t ∈ Icc 0 ((κ + K * xd) / (γ + K)) := by
  intro t ht
  refine ⟨nonneg_of_isGlobalRetardedSol_scalarDelayedField hκ.le hK hxd hτ
    (fun s hs ↦ (hφ s hs).1) hx t ht, ?_⟩
  have hγK : 0 < γ + K := add_pos_of_pos_of_nonneg hγ hK
  have hx_cont : ContinuousOn x (Ici 0) :=
    hx.continuousOn.mono (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))
  have hx_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt x
        (scalarDelayedField isAct κ γ θ lam K xd τ (ODE.historySegment x s)) (Ici s) s :=
    fun s hs ↦ (hx.hasDerivWithinAt s hs).mono (Ici_subset_Ici.mpr hs)
  have hx_le : ∀ s ∈ Ici (0 : ℝ),
      scalarDelayedField isAct κ γ θ lam K xd τ (ODE.historySegment x s) ≤
        -(γ + K) * x s + (κ + K * xd) := fun s _ ↦ by
    rw [scalarDelayedField_historySegment]
    have hlt : κ * logisticSign isAct θ lam (x (s - τ)) ≤ κ := by
      simpa using (mul_lt_mul_of_pos_left (logisticSign_lt_one isAct θ lam (x (s - τ))) hκ).le
    linarith
  have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hγK hx_cont hx_deriv hx_le ht
  have hx0 : x 0 ≤ (κ + K * xd) / (γ + K) := by
    rw [hx.apply_zero hτ]
    exact (hφ 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩).2
  have hexp_pos : 0 ≤ Real.exp (-(γ + K) * t) := Real.exp_nonneg _
  have hmul0 := mul_le_mul_of_nonneg_right hx0 hexp_pos
  linarith

end DelayedScalarLoop

/-! ### 2. Unique Equilibrium and Halanay Global Exponential Convergence -/

section EquilibriumAndHalanay

/-- Closed-loop scalar steady-state map
$g_K(x) = \kappa f^{\pm}(x; \theta, \lambda) - (\gamma + K) x + K x^d$, whose zeros are the
constant equilibria of `LogisticGRN.scalarDelayedField`. -/
noncomputable def scalarClosedLoopSteady (isAct : Bool) (κ γ θ lam K xd x : ℝ) : ℝ :=
  κ * logisticSign isAct θ lam x - (γ + K) * x + K * xd

/-- Definitional unfolding of `LogisticGRN.scalarClosedLoopSteady`. -/
theorem scalarClosedLoopSteady_def (isAct : Bool) (κ γ θ lam K xd x : ℝ) :
    scalarClosedLoopSteady isAct κ γ θ lam K xd x =
      κ * logisticSign isAct θ lam x - (γ + K) * x + K * xd :=
  rfl

/-- On a constant history `fun _ ↦ x`, `LogisticGRN.scalarDelayedField` coincides with
`LogisticGRN.scalarClosedLoopSteady`. -/
@[simp]
theorem scalarDelayedField_const (isAct : Bool) (κ γ θ lam K xd τ x : ℝ) :
    scalarDelayedField isAct κ γ θ lam K xd τ (fun _ ↦ x) =
      scalarClosedLoopSteady isAct κ γ θ lam K xd x := by
  rw [scalarDelayedField_def, scalarClosedLoopSteady_def]; ring

/-- Any zero `xK` of `LogisticGRN.scalarClosedLoopSteady` defines a constant global solution of
`LogisticGRN.scalarDelayedField`. -/
theorem isGlobalRetardedSol_const_of_steady_eq_zero {isAct : Bool} {κ γ θ lam K xd τ xK : ℝ}
    (hxK : scalarClosedLoopSteady isAct κ γ θ lam K xd xK = 0) :
    ODE.IsGlobalRetardedSol τ (scalarDelayedField isAct κ γ θ lam K xd τ)
      (fun _ ↦ xK) (fun _ ↦ xK) := by
  rw [ODE.isGlobalRetardedSol_iff]
  refine ⟨eqOn_refl _ _, continuousOn_const, fun t _ ↦ ?_⟩
  have heval : scalarDelayedField isAct κ γ θ lam K xd τ
      (ODE.historySegment (fun _ ↦ xK) t) = 0 := by
    rw [scalarDelayedField_historySegment]
    have hst := hxK; rw [scalarClosedLoopSteady_def] at hst; linarith
  rw [heval]
  exact hasDerivWithinAt_const t (Ici 0) xK

/-- Under `κ * lam / 4 < γ + K` (with `0 < κ`, `0 < γ`, `0 ≤ K`, `0 ≤ xd`, `0 ≤ lam`), the
closed-loop steady-state equation `scalarClosedLoopSteady isAct κ γ θ lam K xd xK = 0` admits a
unique real root `xK`, and it satisfies `0 ≤ K * xd / (γ + K) < xK < (K * xd + κ) / (γ + K)`
(hence `0 < xK`). -/
theorem existsUnique_scalarDelayedEquilibrium (isAct : Bool) {κ γ : ℝ} (θ : ℝ)
    {lam K xd : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hK : 0 ≤ K) (hxd : 0 ≤ xd)
    (hlam : 0 ≤ lam) (hcond : κ * lam / 4 < γ + K) :
    ∃ xK : ℝ, scalarClosedLoopSteady isAct κ γ θ lam K xd xK = 0 ∧
      K * xd / (γ + K) < xK ∧ xK < (K * xd + κ) / (γ + K) ∧ 0 < xK ∧
      ∀ y : ℝ, scalarClosedLoopSteady isAct κ γ θ lam K xd y = 0 → y = xK := by
  let g : ℝ → ℝ := scalarClosedLoopSteady isAct κ γ θ lam K xd
  have hγK : 0 < γ + K := add_pos_of_pos_of_nonneg hγ hK
  have hg_anti : StrictAnti g := by
    intro x y hxy
    have hyx : 0 < y - x := sub_pos.mpr hxy
    have hlip : κ * (logisticSign isAct θ lam y - logisticSign isAct θ lam x) ≤
        (κ * lam / 4) * (y - x) := by
      calc
        κ * (logisticSign isAct θ lam y - logisticSign isAct θ lam x)
          ≤ κ * |logisticSign isAct θ lam y - logisticSign isAct θ lam x| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hκ.le
        _ ≤ κ * ((lam / 4) * |y - x|) :=
            mul_le_mul_of_nonneg_left (abs_logisticSign_sub_le isAct θ hlam y x) hκ.le
        _ = (κ * lam / 4) * (y - x) := by rw [abs_of_pos hyx]; ring
    have hstrict : (κ * lam / 4) * (y - x) < (γ + K) * (y - x) :=
      mul_lt_mul_of_pos_right hcond hyx
    change g y < g x
    dsimp only [g]
    rw [scalarClosedLoopSteady_def, scalarClosedLoopSteady_def]
    linarith
  have hg_cont : Continuous g := by
    have hfun : g = fun x ↦ κ * logisticSign isAct θ lam x - (γ + K) * x + K * xd :=
      funext (scalarClosedLoopSteady_def isAct κ γ θ lam K xd)
    rw [hfun]
    exact ((continuous_const.mul (contDiff_logisticSign isAct θ lam (n := 0)).continuous).sub
      (continuous_const.mul continuous_id)).add continuous_const
  let L : ℝ := K * xd / (γ + K)
  let U : ℝ := (K * xd + κ) / (γ + K)
  have hLU : L ≤ U := div_le_div_of_nonneg_right (by linarith) hγK.le
  have hgL : 0 < g L := by
    dsimp only [g, L]
    rw [scalarClosedLoopSteady_def, mul_div_cancel₀ _ hγK.ne']
    linarith [mul_pos hκ (logisticSign_pos isAct θ lam (K * xd / (γ + K)))]
  have hgU : g U < 0 := by
    dsimp only [g, U]
    rw [scalarClosedLoopSteady_def, mul_div_cancel₀ _ hγK.ne']
    have hlt : κ * logisticSign isAct θ lam ((K * xd + κ) / (γ + K)) < κ := by
      simpa using mul_lt_mul_of_pos_left (logisticSign_lt_one isAct θ lam _) hκ
    linarith
  obtain ⟨xK, hxK_mem, hxK_eq⟩ :=
    intermediate_value_Icc' hLU hg_cont.continuousOn ⟨hgU.le, hgL.le⟩
  have hL_lt : L < xK := lt_of_le_of_ne hxK_mem.1 fun heq ↦ by linarith [heq ▸ hgL]
  have hU_gt : xK < U := lt_of_le_of_ne hxK_mem.2 fun heq ↦ by linarith [heq ▸ hgU]
  have hL_nonneg : 0 ≤ L := div_nonneg (mul_nonneg hK hxd) hγK.le
  exact ⟨xK, hxK_eq, hL_lt, hU_gt, hL_nonneg.trans_lt hL_lt,
    fun y hy ↦ hg_anti.injective (hy.trans hxK_eq.symm)⟩

/-- **Halanay global exponential convergence for the delayed scalar logistic loop**: when
`0 < κ`, `0 < lam`, `0 ≤ τ`, and `κ * lam / 4 < γ + K`, the Halanay rate
`β = ODE.halanayRate (γ + K) (κ * lam / 4) τ 0` is strictly positive, uniquely solves the
transcendental characteristic equation `β = (γ + K) - (κ * lam / 4) * exp (β * τ)`, and every
global solution `x` of `LogisticGRN.scalarDelayedField` from `φ` satisfies
`|x t - xK| ≤ ODE.delayWindowSup (fun s ↦ |φ s - xK|) τ 0 * exp (-β * t)` for all `t ≥ 0`. -/
theorem halanay_delay_convergence_of_cond {isAct : Bool} {κ γ θ lam K xd τ xK : ℝ}
    {φ x : ℝ → ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (hτ : 0 ≤ τ)
    (hcond : κ * lam / 4 < γ + K)
    (hxK : scalarClosedLoopSteady isAct κ γ θ lam K xd xK = 0)
    (hx : ODE.IsGlobalRetardedSol τ (scalarDelayedField isAct κ γ θ lam K xd τ) φ x) :
    let β := ODE.halanayRate (γ + K) (κ * lam / 4) τ 0
    0 < β ∧
      ODE.halanayCharFun (κ * lam / 4) τ 0 β = γ + K ∧
      (∀ μ : ℝ, μ = (γ + K) - (κ * lam / 4) * Real.exp (μ * τ) ↔ μ = β) ∧
      ∀ t ≥ 0,
        |x t - xK| ≤ ODE.delayWindowSup (fun s ↦ |φ s - xK|) τ 0 * Real.exp (-β * t) := by
  let a : ℝ := γ + K
  let b : ℝ := κ * lam / 4
  have hb_pos : 0 < b := div_pos (mul_pos hκ hlam) (by norm_num)
  have hba0 : b + 0 < a := by dsimp only [a, b]; linarith
  have hβ_pos : 0 < ODE.halanayRate a b τ 0 := ODE.halanayRate_pos hb_pos.le hτ hba0
  have hchar : ODE.halanayCharFun b τ 0 (ODE.halanayRate a b τ 0) = a :=
    ODE.halanayCharFun_halanayRate hb_pos.le hτ
  have huniq : ∀ μ : ℝ, μ = a - b * Real.exp (μ * τ) ↔ μ = ODE.halanayRate a b τ 0 := fun μ ↦ by
    rw [← ODE.halanayRate_unique hb_pos.le hτ, ODE.halanayCharFun_def]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let y : ℝ → ℝ := fun s ↦ x s - xK
  let V : ℝ → ℝ := fun s ↦ ‖y s‖
  have hV_cont : ContinuousOn V (Ici (-τ)) := (hx.continuousOn.sub continuousOn_const).norm
  have hsup_eq : ODE.delayWindowSup V τ 0 = ODE.delayWindowSup (fun s ↦ |φ s - xK|) τ 0 := by
    refine ODE.delayWindowSup_congr fun s hs ↦ ?_
    have hs' : s ∈ Icc (-τ) 0 := ⟨by linarith [hs.1], hs.2⟩
    dsimp only [V, y]
    rw [Real.norm_eq_abs, hx.eqOn hs']
  have hM : 0 ≤ ODE.delayWindowSup V τ 0 :=
    ODE.delayWindowSup_nonneg fun s _ ↦ norm_nonneg _
  have hdini : ∀ t ∈ Ici (0 : ℝ), Real.upperRightDini V t ≤
      ((-a * V t + b * ODE.delayWindowSup V τ t : ℝ) : EReal) := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    let f_t : ℝ := scalarDelayedField isAct κ γ θ lam K xd τ (ODE.historySegment x t)
    let r_t : ℝ := κ * (logisticSign isAct θ lam (x (t - τ)) - logisticSign isAct θ lam xK)
    have hy_deriv : HasDerivWithinAt y f_t (Ici t) t :=
      ((hx.hasDerivWithinAt t ht).sub_const xK).mono (Ici_subset_Ici.mpr ht0)
    have hV_deriv : HasDerivWithinAt V (NormedSpace.normTangentPos (y t) f_t) (Ici t) t :=
      ODE.hasDerivWithinAt_norm hy_deriv
    have hf_decomp : f_t = (-a) • y t + r_t := by
      dsimp only [f_t, r_t, a, y]
      rw [scalarDelayedField_historySegment, smul_eq_mul]
      have hst := hxK
      rw [scalarClosedLoopSteady_def] at hst
      linarith
    have htan : NormedSpace.normTangentPos (y t) f_t ≤ -a * V t + ‖r_t‖ := by
      dsimp only [V]
      rw [hf_decomp, NormedSpace.normTangentPos_add_smul_self]
      linarith [NormedSpace.normTangentPos_le_norm (y t) r_t]
    have hr_le : ‖r_t‖ ≤ b * V (t - τ) := by
      dsimp only [r_t, b, V, y]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hκ]
      calc
        κ * |logisticSign isAct θ lam (x (t - τ)) - logisticSign isAct θ lam xK|
          ≤ κ * ((lam / 4) * |x (t - τ) - xK|) :=
            mul_le_mul_of_nonneg_left (abs_logisticSign_sub_le isAct θ hlam.le _ _) hκ.le
        _ = (κ * lam / 4) * |x (t - τ) - xK| := by ring
    have hV_delay : V (t - τ) ≤ ODE.delayWindowSup V τ t := by
      have hV_seg : ContinuousOn V (Icc (t - τ) t) :=
        hV_cont.mono fun u hu ↦ by simp only [mem_Ici]; linarith [hu.1, ht0]
      simpa only [← sub_eq_add_neg] using
        ODE.le_delayWindowSup hV_seg ⟨le_rfl, neg_nonpos.mpr hτ⟩
    rw [Real.upperRightDini_eq_of_hasDerivWithinAt hV_deriv, EReal.coe_le_coe_iff]
    linarith [htan, hr_le, mul_le_mul_of_nonneg_left hV_delay hb_pos.le]
  have hdecay := ODE.halanay_classical hb_pos.le hτ (by dsimp only [a, b]; linarith)
    hV_cont hM hdini
  refine ⟨hβ_pos, hchar, huniq, fun t ht ↦ ?_⟩
  have ht_bound := hdecay t ht
  dsimp only [V, y] at ht_bound
  rwa [Real.norm_eq_abs, hsup_eq] at ht_bound

/-- Full `[0, ∞)`-history specialization of Halanay convergence: under `0 < κ`, `0 < γ`, `0 < lam`,
`0 ≤ K`, `0 ≤ xd`, `0 ≤ τ`, and `κ * lam / 4 < γ + K`, there is a unique equilibrium `xK > 0`, and
for every continuous nonnegative history `φ` on `[-τ, 0]`, global solutions exist, stay in
`[0, ∞)` for all `t ≥ 0`, and converge exponentially to `xK` at rate
`ODE.halanayRate (γ + K) (κ * lam / 4) τ 0 > 0`. -/
theorem halanay_delay_convergence_of_cond_nonneg (isAct : Bool) {κ γ : ℝ} (θ : ℝ)
    {lam K xd τ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam)
    (hK : 0 ≤ K) (hxd : 0 ≤ xd) (hτ : 0 ≤ τ) (hcond : κ * lam / 4 < γ + K) :
    let β := ODE.halanayRate (γ + K) (κ * lam / 4) τ 0
    0 < β ∧
      (∃ xK : ℝ, 0 < xK ∧ scalarClosedLoopSteady isAct κ γ θ lam K xd xK = 0 ∧
        (∀ y : ℝ, scalarClosedLoopSteady isAct κ γ θ lam K xd y = 0 → y = xK) ∧
        ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-τ) 0) → (∀ s ∈ Icc (-τ) 0, 0 ≤ φ s) →
          (∃ x : ℝ → ℝ,
            ODE.IsGlobalRetardedSol τ (scalarDelayedField isAct κ γ θ lam K xd τ) φ x) ∧
          ∀ x : ℝ → ℝ,
            ODE.IsGlobalRetardedSol τ (scalarDelayedField isAct κ γ θ lam K xd τ) φ x →
            (∀ t ≥ 0, 0 ≤ x t) ∧
              ∀ t ≥ 0,
                |x t - xK| ≤
                  sSup ((fun s ↦ |φ s - xK|) '' Icc (-τ) 0) * Real.exp (-β * t)) := by
  intro β
  have hβ_pos : 0 < β :=
    ODE.halanayRate_pos (div_pos (mul_pos hκ hlam) (by norm_num)).le hτ (by linarith)
  obtain ⟨xK, hxK_eq, -, -, hxK_pos, hxK_uniq⟩ :=
    existsUnique_scalarDelayedEquilibrium isAct θ hκ hγ hK hxd hlam.le hcond
  refine ⟨hβ_pos, xK, hxK_pos, hxK_eq, hxK_uniq, fun φ hφ_cont hφ_nn ↦ ?_⟩
  refine ⟨exists_isGlobalRetardedSol_scalarDelayedField isAct γ θ K xd hκ.le hlam.le hτ hφ_cont,
    fun x hx ↦ ⟨nonneg_of_isGlobalRetardedSol_scalarDelayedField hκ.le hK hxd hτ hφ_nn hx, ?_⟩⟩
  have hconv := (halanay_delay_convergence_of_cond hκ hlam hτ hcond hxK_eq hx).2.2.2
  rwa [ODE.delayWindowSup_zero_time] at hconv

end EquilibriumAndHalanay

/-! ### 3. Counterexamples to a Delay-Independent Exponential Rate -/

section UniformRateCounterexample

/-- Concrete parameter check for `(isAct, κ, γ, θ, lam, K, xd, xK) = (true, 2, 2, 1, 1, 1, 2, 1)`:
all standing positivity and Halanay gain hypotheses hold and `xK = 1` is the unique equilibrium. -/
theorem counterexample_params_satisfy_hypotheses :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (2 : ℝ) * 1 / 4 < 2 + 1 ∧
      scalarClosedLoopSteady true 2 2 1 1 1 2 1 = 0 ∧
      ∀ y : ℝ, scalarClosedLoopSteady true 2 2 1 1 1 2 y = 0 → y = 1 := by
  have hsteady : scalarClosedLoopSteady true 2 2 1 1 1 2 1 = 0 := by
    rw [scalarClosedLoopSteady_def, logisticSign_true, logisticAct_self]
    norm_num
  obtain ⟨xK, hxK_eq, -, -, -, hxK_uniq⟩ :=
    existsUnique_scalarDelayedEquilibrium true (1 : ℝ) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (2 : ℝ) * 1 / 4 < 2 + 1)
  have hxK_one : 1 = xK := hxK_uniq 1 hsteady
  exact ⟨by norm_num, by norm_num, by norm_num, hsteady,
    fun y hy ↦ (hxK_uniq y hy).trans hxK_one.symm⟩

/-- For any `0 < a` and `0 < b`, `ODE.halanayRate a b τ 0` becomes arbitrarily small for large
delay `τ ≥ 0`: no single `β > 0` bounds `ODE.halanayRate a b τ 0` from below across all `τ ≥ 0`. -/
theorem exists_tau_halanayRate_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ β > 0, ∃ τ ≥ 0, ODE.halanayRate a b τ 0 < β := by
  intro β hβ
  let τ : ℝ := a / (b * β)
  have hτ_pos : 0 < τ := div_pos ha (mul_pos hb hβ)
  refine ⟨τ, hτ_pos.le, ?_⟩
  rw [← (ODE.strictMono_halanayCharFun hb.le hτ_pos.le 0).lt_iff_lt,
    ODE.halanayCharFun_halanayRate hb.le hτ_pos.le, ODE.halanayCharFun_def]
  have hprod : β * τ = a / b := by
    dsimp only [τ]
    field_simp [hb.ne', hβ.ne']
  have hexp : 1 + a / b ≤ Real.exp (β * τ) := by
    rw [hprod, add_comm]
    exact Real.add_one_le_exp (a / b)
  have hmul : b + a ≤ b * Real.exp (β * τ) := by
    have hm := mul_le_mul_of_nonneg_left hexp hb.le
    rw [mul_add, mul_one, mul_div_cancel₀ a hb.ne'] at hm
    exact hm
  linarith

/-- Specialization of `LogisticGRN.exists_tau_halanayRate_lt` to the benchmark parameters
`a = 2 + 1 = 3` and `b = 2 * 1 / 4 = 1 / 2`: the transcendental root cannot be bounded below by any
delay-independent `β > 0`. -/
theorem exists_tau_halanayRate_counterexample_lt :
    ∀ β > 0, ∃ τ ≥ 0, ODE.halanayRate (2 + 1) (2 * 1 / 4) τ 0 < β :=
  exists_tau_halanayRate_lt (by norm_num) (by norm_num)

private lemma secant_lower_logisticAct_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (1 / 3) * u ≤ 2 * (logisticAct 1 1 (1 + u) - 1 / 2) := by
  have hrewrite : 2 * (logisticAct 1 1 (1 + u) - 1 / 2) =
      (Real.exp u - 1) / (Real.exp u + 1) := by
    rw [logisticAct_eq_inv]
    have hexp_neg : Real.exp (-1 * (1 + u - 1)) = (Real.exp u)⁻¹ := by
      rw [show -1 * (1 + u - 1) = -u by ring, Real.exp_neg]
    rw [hexp_neg]
    have hpos : 0 < Real.exp u := Real.exp_pos u
    have hden1 : 1 + (Real.exp u)⁻¹ ≠ 0 := by positivity
    have hden2 : Real.exp u + 1 ≠ 0 := by positivity
    field_simp [hpos.ne', hden1, hden2]
    ring
  rw [hrewrite, le_div_iff₀ (by positivity : 0 < Real.exp u + 1)]
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have hneg := Real.add_one_le_exp (-1 / 2 : ℝ)
    have hmul := mul_le_mul_of_nonneg_left hneg
      (by positivity : 0 ≤ 2 * Real.exp (1 / 2))
    have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero]
    linarith
  have hexp_u_le : Real.exp u ≤ 2 := (Real.exp_le_exp.mpr hu1).trans hexp_half
  have hexp_u_ge : 1 + u ≤ Real.exp u := by
    simpa only [add_comm] using Real.add_one_le_exp u
  nlinarith

private lemma exists_first_zero_deriv_nonneg {w w' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hw_cont : ContinuousOn w (Icc 0 T)) (hw0 : w 0 < 0) (hwT : 0 ≤ w T)
    (hw_deriv : ∀ t > 0, HasDerivAt w (w' t) t) :
    ∃ tStar ∈ Ioc 0 T, w tStar = 0 ∧ (∀ s ∈ Ico 0 tStar, w s < 0) ∧ 0 ≤ w' tStar := by
  let S : Set ℝ := {s ∈ Icc 0 T | 0 ≤ w s}
  have hS_closed : IsClosed S := hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tStar : ℝ := sInf S
  have hmem : tStar ∈ S := hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hwT⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hpos : 0 < tStar := lt_of_le_of_ne hmem.1.1 fun heq ↦ by
    have hmem2 : 0 ≤ w tStar := hmem.2
    rw [← heq] at hmem2
    linarith
  have hneg : ∀ s ∈ Ico 0 tStar, w s < 0 := fun s hs ↦ by
    by_contra! hge
    exact not_le_of_gt hs.2
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
  have hle : w tStar ≤ 0 := by
    have hcont : Tendsto w (𝓝[<] tStar) (𝓝 (w tStar)) :=
      (hw_cont tStar hmem.1).mono_left <| nhdsWithin_le_iff.mpr <|
        mem_of_superset (Ioo_mem_nhdsLT hpos) fun s hs ↦ ⟨hs.1.le, hs.2.le.trans hmem.1.2⟩
    refine le_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
    exact (hneg s ⟨hs.1.le, hs.2⟩).le
  have hzero : w tStar = 0 := le_antisymm hle hmem.2
  have hslope_lim : Tendsto (slope w tStar) (𝓝[<] tStar) (𝓝 (w' tStar)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hw_deriv tStar hpos)).mono_left
      (nhdsWithin_mono tStar fun _ hs ↦ ne_of_lt hs)
  have hw'_nonneg : 0 ≤ w' tStar := by
    refine ge_of_tendsto hslope_lim ?_
    filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
    rw [slope_def_field, hzero, sub_zero]
    exact div_nonneg_of_nonpos (hneg s ⟨hs.1.le, hs.2⟩).le (sub_nonpos.mpr hs.2.le)
  exact ⟨tStar, ⟨hpos, hmem.1.2⟩, hzero, hneg, hw'_nonneg⟩

/-- **Refutation of a delay-independent exponential decay rate**: for the valid closed-loop
parameters `(isAct, κ, γ, θ, lam, K, xd) = (true, 2, 2, 1, 1, 1, 2)` (satisfying `γ + K = 3 > 1 / 2
= κ * lam / 4` with unique equilibrium `xK = 1`), there do NOT exist constants `C > 0` and `β > 0`
independent of `τ ≥ 0` bounding all nonnegative-history trajectories as
`|x t - 1| ≤ C * exp (-β * t) * ODE.delayWindowSup (fun s ↦ |φ s - 1|) τ 0` for `t ≥ 0`. -/
theorem thm_halanay_uniform_rate_counterexample :
    ¬ ∃ C > 0, ∃ β > 0, ∀ τ ≥ 0, ∀ φ : ℝ → ℝ,
      ContinuousOn φ (Icc (-τ) 0) →
      (∀ s ∈ Icc (-τ) 0, 0 ≤ φ s) →
      ∀ x : ℝ → ℝ,
        ODE.IsGlobalRetardedSol τ (scalarDelayedField true 2 2 1 1 1 2 τ) φ x →
        ∀ t ≥ 0,
          |x t - 1| ≤ C * Real.exp (-β * t) * ODE.delayWindowSup (fun s ↦ |φ s - 1|) τ 0 := by
  rintro ⟨C, hC_pos, β, hβ_pos, hunif⟩
  let μ : ℝ := β / 2
  have hμ_pos : 0 < μ := half_pos hβ_pos
  have hlog12_pos : 0 < Real.log 12 := Real.log_pos (by norm_num)
  let τ : ℝ := Real.log 12 / μ
  have hτ_pos : 0 < τ := div_pos hlog12_pos hμ_pos
  have hμτ : μ * τ = Real.log 12 := mul_div_cancel₀ _ hμ_pos.ne'
  have hexp_μτ : Real.exp (μ * τ) = 12 := by
    rw [hμτ, Real.exp_log (by norm_num : (0 : ℝ) < 12)]
  let φ : ℝ → ℝ := fun s ↦ 1 + (1 / 2) * Real.exp (-μ * (s + τ))
  have hφ_cont : ContinuousOn φ (Icc (-τ) 0) :=
    (continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.add continuous_const))))).continuousOn
  have hφ_nn : ∀ s ∈ Icc (-τ) 0, 0 ≤ φ s := fun s _ ↦ by
    dsimp only [φ]
    positivity
  have hφ_diff_le : ∀ s ∈ Icc (-τ) 0, |φ s - 1| ≤ 1 / 2 := fun s hs ↦ by
    have hexp_le : Real.exp (-μ * (s + τ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hs.1]))
    have hnn : 0 ≤ (1 / 2 : ℝ) * Real.exp (-μ * (s + τ)) := by positivity
    dsimp only [φ]
    rw [add_sub_cancel_left, abs_of_nonneg hnn]
    linarith
  have hsup_le : ODE.delayWindowSup (fun s ↦ |φ s - 1|) τ 0 ≤ 1 / 2 :=
    ODE.delayWindowSup_le hτ_pos.le fun s hs ↦ by simpa only [zero_add] using hφ_diff_le s hs
  obtain ⟨x, hx⟩ := exists_isGlobalRetardedSol_scalarDelayedField true 2 1 1 2
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1) hτ_pos.le hφ_cont
  have hxK_eq : scalarClosedLoopSteady true 2 2 1 1 1 2 1 = 0 :=
    counterexample_params_satisfy_hypotheses.2.2.2.1
  have hhal := (halanay_delay_convergence_of_cond (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) hτ_pos.le (by norm_num : (2 : ℝ) * 1 / 4 < 2 + 1) hxK_eq hx)
  let y : ℝ → ℝ := fun s ↦ x s - 1
  have hy_le_half : ∀ s ≥ -τ, y s ≤ 1 / 2 := fun s hs ↦ by
    by_cases hs0 : s ≤ 0
    · have hy_eq : y s = φ s - 1 := by
        dsimp only [y]
        rw [hx.eqOn ⟨hs, hs0⟩]
      exact hy_eq ▸ (le_abs_self _).trans (hφ_diff_le s ⟨hs, hs0⟩)
    · have hs_nn : 0 ≤ s := (not_le.mp hs0).le
      have hexp_le1 : Real.exp (-ODE.halanayRate (2 + 1) (2 * 1 / 4) τ 0 * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hhal.1])
      have hbd := hhal.2.2.2 s hs_nn
      have hbd' : |y s| ≤ 1 / 2 := by
        calc
          |y s| ≤ ODE.delayWindowSup (fun u ↦ |φ u - 1|) τ 0 *
              Real.exp (-ODE.halanayRate (2 + 1) (2 * 1 / 4) τ 0 * s) := hbd
          _ ≤ (1 / 2) * 1 := mul_le_mul hsup_le hexp_le1 (Real.exp_nonneg _) (by norm_num)
          _ = 1 / 2 := mul_one _
      exact (le_abs_self _).trans hbd'
  let z : ℝ → ℝ := fun s ↦ (1 / 4) * Real.exp (-μ * (s + τ))
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (-μ * z s) s := fun s ↦ by
    have hlin : HasDerivAt (fun u ↦ -μ * (u + τ)) (-μ) s := by
      simpa using ((hasDerivAt_id s).add_const τ).const_mul (-μ)
    convert hlin.exp.const_mul (1 / 4 : ℝ) using 1
    dsimp only [z]
    ring
  have hz_le_y : ∀ t ≥ 0, z t ≤ y t := by
    intro t ht
    by_contra! hgt
    let w : ℝ → ℝ := fun s ↦ z s - y s
    have hz_cont : ContinuousOn z (Icc 0 t) :=
      fun s _ ↦ (hz_deriv s).continuousAt.continuousWithinAt
    have hw_cont : ContinuousOn w (Icc 0 t) :=
      hz_cont.sub ((hx.continuousOn.mono fun s hs ↦ by simp only [mem_Ici]; linarith [hs.1]).sub
        continuousOn_const)
    have hw0 : w 0 < 0 := by
      have hy0 : y 0 = (1 / 2) * Real.exp (-μ * τ) := by
        dsimp only [y]; rw [hx.apply_zero hτ_pos.le]; dsimp only [φ]; simp only [zero_add]; ring
      have hz0 : z 0 = (1 / 4) * Real.exp (-μ * τ) := by dsimp only [z]; simp only [zero_add]
      dsimp only [w]; rw [hz0, hy0]; linarith [Real.exp_pos (-μ * τ)]
    let w' : ℝ → ℝ := fun s ↦ -μ * z s -
      scalarDelayedField true 2 2 1 1 1 2 τ (ODE.historySegment x s)
    have hw_deriv : ∀ s > 0, HasDerivAt w (w' s) s := fun s hs ↦
      (hz_deriv s).sub ((hx.hasDerivAt hs).sub_const 1)
    obtain ⟨tStar, htStar, hw_eq, hw_neg, hw'_nn⟩ :=
      exists_first_zero_deriv_nonneg ht hw_cont hw0 (sub_pos.mpr hgt).le hw_deriv
    have hy_tStar : y tStar = z tStar := by dsimp only [w] at hw_eq; linarith
    have hz_shift : z (tStar - τ) = 12 * z tStar := by
      dsimp only [z]
      have harg : -μ * (tStar + τ) + μ * τ = -μ * (tStar - τ + τ) := by ring
      rw [← harg, Real.exp_add, hexp_μτ]; ring
    have hy_delay_ge : z (tStar - τ) ≤ y (tStar - τ) := by
      by_cases hsub : tStar - τ ≤ 0
      · have hmem : tStar - τ ∈ Icc (-τ) 0 := ⟨by linarith [htStar.1], hsub⟩
        have hy_val : y (tStar - τ) = (1 / 2) * Real.exp (-μ * (tStar - τ + τ)) := by
          dsimp only [y, φ]; rw [hx.eqOn hmem]; ring
        rw [hy_val]; dsimp only [z]; linarith [Real.exp_pos (-μ * (tStar - τ + τ))]
      · have hw_s := hw_neg (tStar - τ) ⟨(not_le.mp hsub).le, by linarith⟩
        dsimp only [w] at hw_s; linarith
    have hy_delay_nn : 0 ≤ y (tStar - τ) :=
      (by dsimp only [z]; positivity : 0 ≤ z (tStar - τ)).trans hy_delay_ge
    have hy_delay_half : y (tStar - τ) ≤ 1 / 2 := hy_le_half (tStar - τ) (by linarith [htStar.1])
    have hsec : (1 / 3) * y (tStar - τ) ≤ 2 * (logisticAct 1 1 (x (tStar - τ)) - 1 / 2) := by
      rw [show x (tStar - τ) = 1 + y (tStar - τ) by dsimp only [y]; ring]
      exact secant_lower_logisticAct_one hy_delay_nn hy_delay_half
    have hfield : z tStar ≤ scalarDelayedField true 2 2 1 1 1 2 τ (ODE.historySegment x tStar) := by
      rw [scalarDelayedField_historySegment, logisticSign_true]
      have hx_tStar : x tStar = 1 + z tStar := by dsimp only [y] at hy_tStar; linarith
      rw [hx_tStar]; linarith [hz_shift]
    have hz_pos : 0 < z tStar := by dsimp only [z]; positivity
    dsimp only [w'] at hw'_nn; nlinarith
  let t : ℝ := 48 * C / β
  have ht_pos : 0 < t := div_pos (by positivity) hβ_pos
  have hlow : (1 / 48) * Real.exp (-μ * t) ≤ |x t - 1| := by
    have hz_eq : z t = (1 / 48) * Real.exp (-μ * t) := by
      dsimp only [z]
      rw [show -μ * (t + τ) = -μ * t - μ * τ by ring, Real.exp_sub, hexp_μτ]
      ring
    exact (hz_eq ▸ hz_le_y t ht_pos.le).trans (le_abs_self _)
  have hup : |x t - 1| ≤ (C / 2) * Real.exp (-β * t) :=
    (hunif τ hτ_pos.le φ hφ_cont hφ_nn x hx t ht_pos.le).trans
      ((mul_le_mul_of_nonneg_left hsup_le (by positivity)).trans_eq (by ring))
  have hcomb := mul_le_mul_of_nonneg_left (hlow.trans hup)
    (by positivity : 0 ≤ 48 * Real.exp (β * t))
  have hlhs : 48 * Real.exp (β * t) * ((1 / 48) * Real.exp (-μ * t)) = Real.exp (24 * C) := by
    have hexp_prod : Real.exp (β * t) * Real.exp (-μ * t) = Real.exp (24 * C) := by
      rw [← Real.exp_add]; congr 1; dsimp only [μ, t]; field_simp [hβ_pos.ne']; ring
    linear_combination hexp_prod
  have hrhs : 48 * Real.exp (β * t) * ((C / 2) * Real.exp (-β * t)) = 24 * C := by
    have hexp_prod : Real.exp (β * t) * Real.exp (-β * t) = 1 := by
      rw [← Real.exp_add, show β * t + -β * t = 0 by ring, Real.exp_zero]
    linear_combination 24 * C * hexp_prod
  rw [hlhs, hrhs] at hcomb
  linarith [Real.add_one_le_exp (24 * C)]

end UniformRateCounterexample

/-! ### 4. Closed-Form Bounds and Asymptotics of the Halanay Rate -/

section HalanayRateBounds

/-- At zero delay `τ = 0`, the unperturbed Halanay rate equals `a - b`. -/
theorem halanayRate_zero_eq (a b : ℝ) : ODE.halanayRate a b 0 0 = a - b := by
  rw [ODE.halanayRate_zero_delay, sub_zero]

/-- Continuity of the unperturbed Halanay rate `τ ↦ ODE.halanayRate a b τ 0` on `[0, ∞)` when
`0 ≤ b`. -/
theorem continuousOn_halanayRate_Ici (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (fun τ ↦ ODE.halanayRate a b τ 0) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ ε hε
  let β₀ : ℝ := ODE.halanayRate a b τ₀ 0
  have hlow₀ : ODE.halanayCharFun b τ₀ 0 (β₀ - ε) < a := by
    rw [← ODE.halanayCharFun_halanayRate (a := a) (α := 0) hb hτ₀]
    exact ODE.strictMono_halanayCharFun hb hτ₀ 0 (by dsimp only [β₀]; linarith)
  have hup₀ : a < ODE.halanayCharFun b τ₀ 0 (β₀ + ε) := by
    rw [← ODE.halanayCharFun_halanayRate (a := a) (α := 0) hb hτ₀]
    exact ODE.strictMono_halanayCharFun hb hτ₀ 0 (by dsimp only [β₀]; linarith)
  have hcont_param : ∀ μ : ℝ, Continuous fun τ ↦ ODE.halanayCharFun b τ 0 μ := fun μ ↦ by
    have hfun : (fun τ ↦ ODE.halanayCharFun b τ 0 μ) =
        fun τ ↦ b * Real.exp (μ * τ) + μ + 0 :=
      funext fun τ ↦ ODE.halanayCharFun_def b τ 0 μ
    rw [hfun]
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).add continuous_const).add continuous_const
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_param (β₀ - ε)).continuousAt.eventually (gt_mem_nhds hlow₀))
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.eventually_nhds_iff.mp
    ((hcont_param (β₀ + ε)).continuousAt.eventually (lt_mem_nhds hup₀))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist ↦ ?_⟩
  have hlt₁ : ODE.halanayCharFun b τ 0 (β₀ - ε) < ODE.halanayCharFun b τ 0
      (ODE.halanayRate a b τ 0) := by
    rw [ODE.halanayCharFun_halanayRate hb hτ]
    exact hB₁ (hdist.trans_le (min_le_left _ _))
  have hlt₂ : ODE.halanayCharFun b τ 0 (ODE.halanayRate a b τ 0) <
      ODE.halanayCharFun b τ 0 (β₀ + ε) := by
    rw [ODE.halanayCharFun_halanayRate hb hτ]
    exact hB₂ (hdist.trans_le (min_le_right _ _))
  have hgt_low : β₀ - ε < ODE.halanayRate a b τ 0 :=
    (ODE.strictMono_halanayCharFun hb hτ 0).lt_iff_lt.mp hlt₁
  have hlt_up : ODE.halanayRate a b τ 0 < β₀ + ε :=
    (ODE.strictMono_halanayCharFun hb hτ 0).lt_iff_lt.mp hlt₂
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Strict decrease of the Halanay rate `τ ↦ ODE.halanayRate a b τ 0` on `[0, ∞)` when `0 < b`
and `b < a`. -/
theorem strictAntiOn_halanayRate_Ici {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    StrictAntiOn (fun τ ↦ ODE.halanayRate a b τ 0) (Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hβ₂_pos : 0 < ODE.halanayRate a b τ₂ 0 :=
    ODE.halanayRate_pos hb.le hτ₂ (by linarith)
  have hexp : Real.exp (ODE.halanayRate a b τ₂ 0 * τ₁) <
      Real.exp (ODE.halanayRate a b τ₂ 0 * τ₂) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hβ₂_pos)
  have hchar_lt : ODE.halanayCharFun b τ₁ 0 (ODE.halanayRate a b τ₂ 0) <
      ODE.halanayCharFun b τ₂ 0 (ODE.halanayRate a b τ₂ 0) := by
    rw [ODE.halanayCharFun_def, ODE.halanayCharFun_def]
    linarith [mul_lt_mul_of_pos_left hexp hb]
  have heq₁ := ODE.halanayCharFun_halanayRate (a := a) (α := 0) hb.le hτ₁
  have heq₂ := ODE.halanayCharFun_halanayRate (a := a) (α := 0) hb.le hτ₂
  have hcmp : ODE.halanayCharFun b τ₁ 0 (ODE.halanayRate a b τ₂ 0) <
      ODE.halanayCharFun b τ₁ 0 (ODE.halanayRate a b τ₁ 0) := by
    linarith
  exact (ODE.strictMono_halanayCharFun hb.le hτ₁ 0).lt_iff_lt.mp hcmp

/-- **Explicit closed-form two-sided bounds on the Halanay rate**: for `0 < b`, `b < a`, and
`0 < τ`,
$(a - b) / (1 + b \tau e^{(a - b) \tau}) \le \beta(\tau) \le \min(a - b, \tau^{-1} \log(a / b))$. -/
theorem halanayRate_bounds {a b τ : ℝ} (hb : 0 < b) (hba : b < a) (hτ : 0 < τ) :
    (a - b) / (1 + b * τ * Real.exp ((a - b) * τ)) ≤ ODE.halanayRate a b τ 0 ∧
      ODE.halanayRate a b τ 0 ≤ min (a - b) ((1 / τ) * Real.log (a / b)) := by
  let β : ℝ := ODE.halanayRate a b τ 0
  have hab_pos : 0 < a - b := sub_pos.mpr hba
  have hβ_pos : 0 < β := ODE.halanayRate_pos hb.le hτ.le (by linarith)
  have hchar : b * Real.exp (β * τ) + β = a := by
    have hc := ODE.halanayCharFun_halanayRate (a := a) (α := 0) hb.le hτ.le
    rw [ODE.halanayCharFun_def, add_zero] at hc
    exact hc
  refine ⟨?_, le_min ?_ ?_⟩
  · let D : ℝ := 1 + b * τ * Real.exp ((a - b) * τ)
    have hD_gt_one : 1 < D := by
      dsimp only [D]
      linarith [mul_pos (mul_pos hb hτ) (Real.exp_pos ((a - b) * τ))]
    have hD_pos : 0 < D := zero_lt_one.trans hD_gt_one
    let β₀ : ℝ := (a - b) / D
    have hβ₀_pos : 0 < β₀ := div_pos hab_pos hD_pos
    have hβ₀_le : β₀ ≤ a - b := div_le_self hab_pos.le hD_gt_one.le
    have hexp_elem : Real.exp (β₀ * τ) ≤ 1 + (β₀ * τ) * Real.exp (β₀ * τ) := by
      have hneg := Real.add_one_le_exp (-(β₀ * τ))
      have hm := mul_le_mul_of_nonneg_right hneg (Real.exp_nonneg (β₀ * τ))
      rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      linarith
    have hexp_mono : Real.exp (β₀ * τ) ≤ Real.exp ((a - b) * τ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ₀_le hτ.le)
    have hexp_bd : Real.exp (β₀ * τ) ≤ 1 + β₀ * τ * Real.exp ((a - b) * τ) := by
      linarith [hexp_elem, mul_le_mul_of_nonneg_left hexp_mono (mul_pos hβ₀_pos hτ).le]
    have hchar_β₀ : ODE.halanayCharFun b τ 0 β₀ ≤ ODE.halanayCharFun b τ 0 β := by
      dsimp only [β]
      rw [ODE.halanayCharFun_halanayRate hb.le hτ.le, ODE.halanayCharFun_def, add_zero]
      have hmul := mul_le_mul_of_nonneg_left hexp_bd hb.le
      have hcancel : β₀ * D = a - b := div_mul_cancel₀ (a - b) hD_pos.ne'
      dsimp only [D] at hcancel
      linarith
    exact (ODE.strictMono_halanayCharFun hb.le hτ.le 0).le_iff_le.mp hchar_β₀
  · have hsub := ODE.halanayRate_le_sub (a := a) (r := τ) (α := 0) hb.le hτ.le (by linarith)
    linarith
  · have hexp_lt : Real.exp (β * τ) < a / b := (lt_div_iff₀ hb).mpr (by linarith)
    have hlog_lt : β * τ < Real.log (a / b) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_lt
    exact ((lt_div_iff₀ hτ).mpr hlog_lt).le.trans_eq (by ring)

/-- Small-delay limit as `τ → 0⁺`: both closed-form bounds and `ODE.halanayRate a b τ 0` converge
to `a - b`. -/
theorem tendsto_halanayRate_nhdsGT_zero {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    Tendsto (fun τ ↦ (a - b) / (1 + b * τ * Real.exp ((a - b) * τ))) (𝓝[>] 0) (𝓝 (a - b)) ∧
      Tendsto (fun τ ↦ min (a - b) ((1 / τ) * Real.log (a / b))) (𝓝[>] 0) (𝓝 (a - b)) ∧
      Tendsto (fun τ ↦ ODE.halanayRate a b τ 0) (𝓝[>] 0) (𝓝 (a - b)) := by
  have hab_pos : 0 < a - b := sub_pos.mpr hba
  have hlow : Tendsto (fun τ ↦ (a - b) / (1 + b * τ * Real.exp ((a - b) * τ)))
      (𝓝[>] 0) (𝓝 (a - b)) := by
    have hcont : ContinuousAt (fun τ : ℝ ↦ (a - b) / (1 + b * τ * Real.exp ((a - b) * τ))) 0 := by
      refine continuousAt_const.div ?_ (by simp)
      exact continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul
        (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id)))
    have h0 : (a - b) / (1 + b * (0 : ℝ) * Real.exp ((a - b) * 0)) = a - b := by simp
    have ht := hcont.tendsto
    rw [h0] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hup : Tendsto (fun τ ↦ min (a - b) ((1 / τ) * Real.log (a / b)))
      (𝓝[>] 0) (𝓝 (a - b)) := by
    let L : ℝ := Real.log (a / b)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hb).mpr hba)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos hL_pos hab_pos)] with τ hτ
    have hle : a - b ≤ (1 / τ) * L := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hτ.1]
      exact ((lt_div_iff₀' hab_pos).mp hτ.2).le
    exact (min_eq_left hle).symm
  refine ⟨hlow, hup, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (halanayRate_bounds hb hba hτ).1
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (halanayRate_bounds hb hba hτ).2

/-- Large-delay limit as `τ → +∞`: both closed-form bounds and `ODE.halanayRate a b τ 0` decay to
`0`. -/
theorem tendsto_halanayRate_atTop {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    Tendsto (fun τ ↦ (a - b) / (1 + b * τ * Real.exp ((a - b) * τ))) atTop (𝓝 0) ∧
      Tendsto (fun τ ↦ min (a - b) ((1 / τ) * Real.log (a / b))) atTop (𝓝 0) ∧
      Tendsto (fun τ ↦ ODE.halanayRate a b τ 0) atTop (𝓝 0) := by
  have hab_pos : 0 < a - b := sub_pos.mpr hba
  have hlow : Tendsto (fun τ ↦ (a - b) / (1 + b * τ * Real.exp ((a - b) * τ)))
      atTop (𝓝 0) := by
    have hmaj : Tendsto (fun τ : ℝ ↦ ((a - b) / b) * τ⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (a - b) / b)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
        hmaj ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      exact div_nonneg hab_pos.le (by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
      have hexp1 : 1 ≤ Real.exp ((a - b) * τ) := Real.one_le_exp (mul_pos hab_pos hτ).le
      have hden_ge : b * τ ≤ 1 + b * τ * Real.exp ((a - b) * τ) := by
        linarith [mul_le_mul_of_nonneg_left hexp1 (mul_pos hb hτ).le]
      exact (div_le_div_of_nonneg_left hab_pos.le (mul_pos hb hτ) hden_ge).trans_eq (by ring)
  have hup : Tendsto (fun τ ↦ min (a - b) ((1 / τ) * Real.log (a / b))) atTop (𝓝 0) := by
    let L : ℝ := Real.log (a / b)
    have hlog_tend : Tendsto (fun τ : ℝ ↦ (1 / τ) * L) atTop (𝓝 0) := by
      have heq : (fun τ : ℝ ↦ (1 / τ) * L) = fun τ : ℝ ↦ τ⁻¹ * L := funext fun _ ↦ by ring
      rw [heq]
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (tendsto_const_nhds (x := L))
    refine hlog_tend.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 (L / (a - b)))] with τ hτ
    have hτ_pos : 0 < τ := zero_lt_one.trans_le ((le_max_left _ _).trans hτ)
    have hτ_ge : L / (a - b) ≤ τ := (le_max_right _ _).trans hτ
    have hle : (1 / τ) * L ≤ a - b := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hτ_pos]
      exact (div_le_iff₀' hab_pos).mp hτ_ge
    exact (min_eq_right hle).symm
  refine ⟨hlow, hup, tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact (halanayRate_bounds hb hba hτ).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact (halanayRate_bounds hb hba hτ).2

/-- Exact characterization of positivity of the closed-loop Halanay rate: for `0 ≤ κ`, `0 ≤ lam`,
and `0 ≤ τ`, `0 < ODE.halanayRate (γ + K) (κ * lam / 4) τ 0` holds iff `κ * lam / 4 < γ + K`,
independently of `isAct`, `θ`, `xd`, and `τ`. -/
theorem halanay_cond_iff_halanayRate_pos {κ γ lam K τ : ℝ}
    (hκ : 0 ≤ κ) (hlam : 0 ≤ lam) (hτ : 0 ≤ τ) :
    0 < ODE.halanayRate (γ + K) (κ * lam / 4) τ 0 ↔ κ * lam / 4 < γ + K := by
  rw [ODE.halanayRate_pos_iff (by positivity) hτ, add_zero]

/-- Delay-free (`τ = 0`) limit of `LogisticGRN.halanay_delay_convergence_of_cond`, recovering the
scalar state-feedback exponential convergence bound with rate `(γ + K) - κ * lam / 4`. -/
theorem scalarDelayedField_zero_delay_convergence {isAct : Bool} {κ γ θ lam K xd xK : ℝ}
    {φ x : ℝ → ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hcond : κ * lam / 4 < γ + K)
    (hxK : scalarClosedLoopSteady isAct κ γ θ lam K xd xK = 0)
    (hx : ODE.IsGlobalRetardedSol 0 (scalarDelayedField isAct κ γ θ lam K xd 0) φ x) :
    ∀ t ≥ 0, |x t - xK| ≤ |φ 0 - xK| * Real.exp (-((γ + K) - κ * lam / 4) * t) := by
  intro t ht
  have hconv := (halanay_delay_convergence_of_cond hκ hlam le_rfl hcond hxK hx).2.2.2 t ht
  rwa [ODE.delayWindowSup_zero_eq, halanayRate_zero_eq] at hconv

end HalanayRateBounds

end LogisticGRN

end Papers.arxiv_2606_08798

end
