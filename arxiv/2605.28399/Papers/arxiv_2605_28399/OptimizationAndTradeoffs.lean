module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songita Das, Gourab Ghatak, Chen Quan,
   Geethu Joseph, "Information Age-Controllability Trade-offs in Communication-Constrained
   Networks", arXiv:2605.28399 (v1), https://arxiv.org/abs/2605.28399. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Notation
public import Papers.arxiv_2605_28399.ControlSystem
public import Papers.arxiv_2605_28399.RunLengthProbability
public import Papers.arxiv_2605_28399.StochasticGeometry
public import Papers.arxiv_2605_28399.LatencyAndAge
public import Papers.arxiv_2605_28399.PeakControlLatency

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Access Probability Optimization, Trade-offs, and Joint System Realization

This module formalizes Section III.C, Proposition 1 and Appendix F, Algorithm 1, the
regime-fraction normalization correction for `\eqref{rff}` and
`\eqref{rp}`, and a joint intended-domain non-vacuity realization across all components of Songita
Das, Gourab Ghatak, Chen Quan, and Geethu Joseph, *Information Age-Controllability Trade-offs in
Communication-Constrained Networks* (`arXiv:2605.28399v1`).

## Main declarations

- `Papers.arxiv_2605_28399.AccessMode`,
  `Papers.arxiv_2605_28399.regimeSlotSuccessProb`,
  `Papers.arxiv_2605_28399.trueRegimeProb`,
  `Papers.arxiv_2605_28399.paperRegimeFraction`,
  `Papers.arxiv_2605_28399.exactCondRegimeProb`,
  `Papers.arxiv_2605_28399.paperCondRegimeProb`: access modes `{\Phi_B, \Phi_S, \Phi_C}`,
  regime-specific slot success probabilities (`\eqref{eq:p_kphi}`), regime membership
  probabilities vs active-transmitter fractions (`\eqref{rff}`), and conditional regime
  probabilities (`\eqref{rp}`).
- `Papers.arxiv_2605_28399.exactThetaCurr`,
  `Papers.arxiv_2605_28399.paperThetaCurr`,
  `Papers.arxiv_2605_28399.blockRegimeOutcomeMeasure`,
  `Papers.arxiv_2605_28399.condExp_initialFailureRun_eq_exactThetaCurr`,
  `Papers.arxiv_2605_28399.expectedPeakLatency_and_expectedPAoI_history_decomposition`:
  current-block latency contribution `\Theta^{curr}_k` (`\eqref{eq:Thetacurr}`), exact
  conditional-expectation identity `𝔼[X_k | Z(k) = 1] = \Theta^{curr}_k`, and historical
  decomposition of `\Theta^{pl}_k` and `\Theta^{pa}_k`.
- `Papers.arxiv_2605_28399.erratum_regimeFraction_counterexample`: explicit counterexample
  showing why substituting active-transmitter fractions `\eqref{rff}` into `\eqref{rp}`
  double-counts `\delta_{S_k}` and `\delta_{C_k}` and distorts `\Theta^{curr}_k`.
- `Papers.arxiv_2605_28399.repairedPeakControlJointCDF`,
  `Papers.arxiv_2605_28399.repairedPeakControlCondCDF`,
  `Papers.arxiv_2605_28399.prob_peakControlLatency_le_joint_and_cond`,
  `Papers.arxiv_2605_28399.blockTradeoffCost`,
  `Papers.arxiv_2605_28399.IsOptimalPolicy`,
  `Papers.arxiv_2605_28399.exists_grid_optimal_policy`: CDF-based joint latency-controllability
  cost (`\eqref{eq:jointtheta_curr}`, `\eqref{control_age}`, `\eqref{cost_new}`), optimization
  problem (`\eqref{eq:opt}`), and Algorithm 1 grid-search optimality.
- `Papers.arxiv_2605_28399.proposition1_appendixE_separation`,
  `proposition1_no_common_global_maximizer`: Proposition 1 and Appendix F proving that
  maximizing per-slot
  transmission success probability is not equivalent to maximizing block controllability.
- `Papers.arxiv_2605_28399.exists_joint_paper_system_witness`: simultaneous intended-domain
  witness inhabiting the 2D double-integrator plant, 2D homogeneous PPP with Rayleigh fading,
  run-length controllability, multi-block latency/PAoI, two-regime peak control latency chain,
  and grid optimization.

## Source correspondence

- `main.tex` (`arXiv:2605.28399v1`):
  - Section III.C (`\label{sec:optimization}`, `\eqref{eq:Thetacurr}`–`\eqref{eq:opt}`) —
    `AccessMode`, `regimeSlotSuccessProb`, `exactThetaCurr`, `repairedPeakControlJointCDF`,
    `blockTradeoffCost`, `IsOptimalPolicy`.
  - Section III.C, Algorithm 1 — `evalCandidateCost`,
    `evalCandidateGridCost`, `exists_grid_optimal_policy`.
  - Section III.C, Proposition 1 & Appendix F —
    `proposition1_appendixE_separation`, `proposition1_no_common_global_maximizer`.

## Formalization Notes

In `\eqref{rff}` (`main.tex` lines 585–590), `P_{k,\Phi_S} = (1 - P_{O_{k-1}})(1 - \delta_{B_k})
\delta_{S_k}` and `P_{k,\Phi_C} = P_{O_{k-1}} \delta_{C_k}` represent the per-slot active
transmitting controller fractions (summing to `\lambda_{\rm eff}/\lambda \le 1`), whereas
Section III.A (`main.tex` line 372) states that a controller belongs to `\Phi_B`, `\Phi_S`, or
`\Phi_C` with probabilities `(1 - P_{O_{k-1}})\delta_{B_k}`, `(1 - P_{O_{k-1}})(1 - \delta_{B_k})`,
and `P_{O_{k-1}}` (summing to `1`). Because `p_{k,\Phi_S} = \delta_{S_k}\varrho_k` and
`p_{k,\Phi_C} = \delta_{C_k}\varrho_k` in `\eqref{eq:p_kphi}` already incorporate slot-access
thinning inside `1 - q_{k,\phi}^T`, using `\eqref{rff}` in `\eqref{rp}` multiplies by
`\delta_{S_k}` and `\delta_{C_k}` twice; see `erratum_regimeFraction_counterexample` and
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_28399

/-! ### Access Modes, Regime Probabilities, and Current-Block Latency -/

section RegimeAndCurrentLatency

/-- The three channel-access modes `{\Phi_B, \Phi_S, \Phi_C}` of a controller in block `k`
(Section III, `main.tex` lines 360–376). -/
inductive AccessMode where
  /-- Block-access pre-controllability mode `\Phi_B` (transmits in all `T` slots). -/
  | blockPre
  /-- Slotted-access pre-controllability mode `\Phi_S` (transmits with probability `\delta_S`). -/
  | slottedPre
  /-- Slotted-access post-controllability mode `\Phi_C` (transmits with probability `\delta_C`). -/
  | slottedPost

instance : DecidableEq AccessMode
  | .blockPre, .blockPre => isTrue rfl
  | .slottedPre, .slottedPre => isTrue rfl
  | .slottedPost, .slottedPost => isTrue rfl
  | .blockPre, .slottedPre => isFalse (by intro h; cases h)
  | .blockPre, .slottedPost => isFalse (by intro h; cases h)
  | .slottedPre, .blockPre => isFalse (by intro h; cases h)
  | .slottedPre, .slottedPost => isFalse (by intro h; cases h)
  | .slottedPost, .blockPre => isFalse (by intro h; cases h)
  | .slottedPost, .slottedPre => isFalse (by intro h; cases h)

instance : MeasurableSpace AccessMode := ⊤

/-- Equivalence between `AccessMode` and `Fin 3`. -/
def accessModeEquivFin3 : AccessMode ≃ Fin 3 where
  toFun
    | .blockPre => 0
    | .slottedPre => 1
    | .slottedPost => 2
  invFun
    | ⟨0, _⟩ => .blockPre
    | ⟨1, _⟩ => .slottedPre
    | ⟨2, _⟩ => .slottedPost
  left_inv
    | .blockPre => rfl
    | .slottedPre => rfl
    | .slottedPost => rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

instance : Fintype AccessMode :=
  Fintype.ofEquiv (Fin 3) accessModeEquivFin3.symm

private lemma sum_accessMode (f : AccessMode → ℝ) :
    (∑ φ : AccessMode, f φ) = f .blockPre + f .slottedPre + f .slottedPost := by
  rw [← Equiv.sum_comp accessModeEquivFin3.symm f, Fin.sum_univ_three]
  rfl

/-- Regime-specific per-slot transmission success probability `p_{k,\phi}` (`\eqref{eq:p_kphi}`). -/
def regimeSlotSuccessProb (ϱ δS δC : ℝ) : AccessMode → ℝ
  | .blockPre => ϱ
  | .slottedPre => δS * ϱ
  | .slottedPost => δC * ϱ

@[simp]
theorem regimeSlotSuccessProb_blockPre (ϱ δS δC : ℝ) :
    regimeSlotSuccessProb ϱ δS δC .blockPre = ϱ := rfl

@[simp]
theorem regimeSlotSuccessProb_slottedPre (ϱ δS δC : ℝ) :
    regimeSlotSuccessProb ϱ δS δC .slottedPre = δS * ϱ := rfl

@[simp]
theorem regimeSlotSuccessProb_slottedPost (ϱ δS δC : ℝ) :
    regimeSlotSuccessProb ϱ δS δC .slottedPost = δC * ϱ := rfl

theorem regimeSlotSuccessProb_mem_Icc {ϱ δS δC : ℝ} (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1)
    (hS0 : 0 ≤ δS) (hS1 : δS ≤ 1) (hC0 : 0 ≤ δC) (hC1 : δC ≤ 1) (φ : AccessMode) :
    0 ≤ regimeSlotSuccessProb ϱ δS δC φ ∧ regimeSlotSuccessProb ϱ δS δC φ ≤ 1 := by
  cases φ with
  | blockPre => exact ⟨hϱ0, hϱ1⟩
  | slottedPre => exact ⟨mul_nonneg hS0 hϱ0,
      (mul_le_mul_of_nonneg_right hS1 hϱ0).trans (by simpa using hϱ1)⟩
  | slottedPost => exact ⟨mul_nonneg hC0 hϱ0,
      (mul_le_mul_of_nonneg_right hC1 hϱ0).trans (by simpa using hϱ1)⟩

/-- Prior regime membership probability `\mathbb{P}(\phi)` of the typical controller across
`{\Phi_B, \Phi_S, \Phi_C}` (Section III.A, `main.tex` line 372). -/
def trueRegimeProb (pO_prev δB : ℝ) : AccessMode → ℝ
  | .blockPre => (1 - pO_prev) * δB
  | .slottedPre => (1 - pO_prev) * (1 - δB)
  | .slottedPost => pO_prev

@[simp]
theorem trueRegimeProb_blockPre (pO_prev δB : ℝ) :
    trueRegimeProb pO_prev δB .blockPre = (1 - pO_prev) * δB := rfl

@[simp]
theorem trueRegimeProb_slottedPre (pO_prev δB : ℝ) :
    trueRegimeProb pO_prev δB .slottedPre = (1 - pO_prev) * (1 - δB) := rfl

@[simp]
theorem trueRegimeProb_slottedPost (pO_prev δB : ℝ) :
    trueRegimeProb pO_prev δB .slottedPost = pO_prev := rfl

/-- Prior regime membership probabilities across `{\Phi_B, \Phi_S, \Phi_C}` always sum to `1`. -/
theorem sum_trueRegimeProb (pO_prev δB : ℝ) :
    (∑ φ : AccessMode, trueRegimeProb pO_prev δB φ) = 1 := by
  rw [sum_accessMode]
  simp only [trueRegimeProb_blockPre, trueRegimeProb_slottedPre, trueRegimeProb_slottedPost]
  ring

theorem trueRegimeProb_nonneg {pO_prev δB : ℝ} (hp0 : 0 ≤ pO_prev) (hp1 : pO_prev ≤ 1)
    (hB0 : 0 ≤ δB) (hB1 : δB ≤ 1) (φ : AccessMode) :
    0 ≤ trueRegimeProb pO_prev δB φ := by
  cases φ with
  | blockPre => exact mul_nonneg (sub_nonneg.mpr hp1) hB0
  | slottedPre => exact mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hB1)
  | slottedPost => exact hp0

/-- Per-slot active-transmitter regime fractions `P_{k,\phi}` written in `\eqref{rff}` (`main.tex`
lines 585–590). -/
def paperRegimeFraction (pO_prev δB δS δC : ℝ) : AccessMode → ℝ
  | .blockPre => (1 - pO_prev) * δB
  | .slottedPre => (1 - pO_prev) * (1 - δB) * δS
  | .slottedPost => pO_prev * δC

@[simp]
theorem paperRegimeFraction_blockPre (pO_prev δB δS δC : ℝ) :
    paperRegimeFraction pO_prev δB δS δC .blockPre = (1 - pO_prev) * δB := rfl

@[simp]
theorem paperRegimeFraction_slottedPre (pO_prev δB δS δC : ℝ) :
    paperRegimeFraction pO_prev δB δS δC .slottedPre = (1 - pO_prev) * (1 - δB) * δS := rfl

@[simp]
theorem paperRegimeFraction_slottedPost (pO_prev δB δS δC : ℝ) :
    paperRegimeFraction pO_prev δB δS δC .slottedPost = pO_prev * δC := rfl

/-- The fractions in `\eqref{rff}` sum to the effective per-slot access probability
`\lambda_{\rm eff} / \lambda` rather than `1`. -/
theorem sum_paperRegimeFraction_eq_effectiveAccessProb (pO_prev δB δS δC : ℝ) :
    (∑ φ : AccessMode, paperRegimeFraction pO_prev δB δS δC φ) =
      effectiveAccessProb pO_prev δB δS δC := by
  rw [sum_accessMode, effectiveAccessProb_def]
  simp only [paperRegimeFraction_blockPre, paperRegimeFraction_slottedPre,
    paperRegimeFraction_slottedPost]
  ring

/-- Exact unconditional block-success probability `\mathbb{P}(Z(k) = 1)` obtained by averaging
`1 - (1 - p_{k,\phi})^T` against the prior regime probabilities `trueRegimeProb`. -/
def exactBlockSuccessProb (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) : ℝ :=
  ∑ φ : AccessMode,
    trueRegimeProb pO_prev δB φ * (1 - (1 - regimeSlotSuccessProb ϱ δS δC φ) ^ T)

/-- Defining equation for `exactBlockSuccessProb`. -/
theorem exactBlockSuccessProb_def (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) :
    exactBlockSuccessProb T pO_prev ϱ δB δS δC =
      ∑ φ : AccessMode,
        trueRegimeProb pO_prev δB φ * (1 - (1 - regimeSlotSuccessProb ϱ δS δC φ) ^ T) := rfl

/-- For `T = 1` and `v = 1`, `exactBlockSuccessProb` coincides identically with the instantaneous
controllability probability `P_{\tilde{O}_k}` (`\eqref{eq:inst}`). -/
theorem exactBlockSuccessProb_one_eq_instControlProb (pO_prev ϱ δB δS δC : ℝ) :
    exactBlockSuccessProb 1 pO_prev ϱ δB δS δC =
      instControlProb pO_prev (firstTimeControlProb 1 1 ϱ δB δS) (chi 1 1 (δC * ϱ)) := by
  have hchi : ∀ x : ℝ, chi 1 1 x = x := fun x ↦ by simp
  rw [exactBlockSuccessProb_def, sum_accessMode, instControlProb_def, firstTimeControlProb_def,
    hchi, hchi, hchi]
  simp only [trueRegimeProb_blockPre, trueRegimeProb_slottedPre, trueRegimeProb_slottedPost,
    regimeSlotSuccessProb_blockPre, regimeSlotSuccessProb_slottedPre,
    regimeSlotSuccessProb_slottedPost, pow_one]
  ring

/-- Denominator `\sum_{\phi'} P_{k,\phi'} [1 - q_{k,\phi'}^T]` appearing in `\eqref{rp}`. -/
def paperBlockSuccessProb (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) : ℝ :=
  ∑ φ : AccessMode,
    paperRegimeFraction pO_prev δB δS δC φ * (1 - (1 - regimeSlotSuccessProb ϱ δS δC φ) ^ T)

/-- Defining equation for `paperBlockSuccessProb`. -/
theorem paperBlockSuccessProb_def (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) :
    paperBlockSuccessProb T pO_prev ϱ δB δS δC =
      ∑ φ : AccessMode,
        paperRegimeFraction pO_prev δB δS δC φ *
          (1 - (1 - regimeSlotSuccessProb ϱ δS δC φ) ^ T) := rfl

/-- Exact posterior regime probability `\mathbb{P}(\phi \mid Z(k) = 1)` via Bayes' rule with
prior `trueRegimeProb`. -/
def exactCondRegimeProb (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) (φ : AccessMode) : ℝ :=
  (trueRegimeProb pO_prev δB φ * (1 - (1 - regimeSlotSuccessProb ϱ δS δC φ) ^ T)) /
    exactBlockSuccessProb T pO_prev ϱ δB δS δC

/-- Defining equation for `exactCondRegimeProb`. -/
theorem exactCondRegimeProb_def (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) (φ : AccessMode) :
    exactCondRegimeProb T pO_prev ϱ δB δS δC φ =
      (trueRegimeProb pO_prev δB φ * (1 - (1 - regimeSlotSuccessProb ϱ δS δC φ) ^ T)) /
        exactBlockSuccessProb T pO_prev ϱ δB δS δC := rfl

/-- Literal conditional regime probability formula `\mathbb{P}(\phi \mid Z(k) = 1)` from
`\eqref{rp}` using `paperRegimeFraction` (`\eqref{rff}`). -/
def paperCondRegimeProb (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) (φ : AccessMode) : ℝ :=
  (paperRegimeFraction pO_prev δB δS δC φ * (1 - (1 - regimeSlotSuccessProb ϱ δS δC φ) ^ T)) /
    paperBlockSuccessProb T pO_prev ϱ δB δS δC

/-- Defining equation for `paperCondRegimeProb`. -/
theorem paperCondRegimeProb_def (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) (φ : AccessMode) :
    paperCondRegimeProb T pO_prev ϱ δB δS δC φ =
      (paperRegimeFraction pO_prev δB δS δC φ *
        (1 - (1 - regimeSlotSuccessProb ϱ δS δC φ) ^ T)) /
        paperBlockSuccessProb T pO_prev ϱ δB δS δC := rfl

/-- When `\delta_{S_k} = 1` and `\delta_{C_k} = 1`, `paperRegimeFraction` equals
`trueRegimeProb` and `\eqref{rp}` coincides with `exactCondRegimeProb`. -/
theorem exactCondRegimeProb_eq_paperCondRegimeProb_of_ones (T : ℕ) (pO_prev ϱ δB : ℝ)
    (φ : AccessMode) :
    exactCondRegimeProb T pO_prev ϱ δB 1 1 φ = paperCondRegimeProb T pO_prev ϱ δB 1 1 φ := by
  have hfrac : ∀ ψ : AccessMode,
      paperRegimeFraction pO_prev δB 1 1 ψ = trueRegimeProb pO_prev δB ψ := by
    intro ψ; cases ψ <;> simp
  simp only [exactCondRegimeProb_def, paperCondRegimeProb_def, exactBlockSuccessProb_def,
    paperBlockSuccessProb_def, hfrac]

/-- Regime-weighted current-block latency contribution
`\sum_{\phi} w(\phi) (q_{k,\phi} / p_{k,\phi} - T q_{k,\phi}^T / (1 - q_{k,\phi}^T))`
(`\eqref{eq:Thetacurr}`). -/
def thetaCurrWithWeights (T : ℕ) (w : AccessMode → ℝ) (ϱ δS δC : ℝ) : ℝ :=
  ∑ φ : AccessMode, w φ * singleBlockCondExp T (regimeSlotSuccessProb ϱ δS δC φ)

/-- Defining equation for `thetaCurrWithWeights`. -/
theorem thetaCurrWithWeights_def (T : ℕ) (w : AccessMode → ℝ) (ϱ δS δC : ℝ) :
    thetaCurrWithWeights T w ϱ δS δC =
      ∑ φ : AccessMode, w φ * singleBlockCondExp T (regimeSlotSuccessProb ϱ δS δC φ) := rfl

/-- Repaired current-block latency objective `\Theta^{curr}_k` using `exactCondRegimeProb`. -/
def exactThetaCurr (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) : ℝ :=
  thetaCurrWithWeights T (exactCondRegimeProb T pO_prev ϱ δB δS δC) ϱ δS δC

/-- Defining equation for `exactThetaCurr`. -/
theorem exactThetaCurr_def (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) :
    exactThetaCurr T pO_prev ϱ δB δS δC =
      thetaCurrWithWeights T (exactCondRegimeProb T pO_prev ϱ δB δS δC) ϱ δS δC := rfl

/-- Literal current-block latency objective `\Theta^{curr}_k`
(`\eqref{eq:Thetacurr}`–`\eqref{rff}`). -/
def paperThetaCurr (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) : ℝ :=
  thetaCurrWithWeights T (paperCondRegimeProb T pO_prev ϱ δB δS δC) ϱ δS δC

/-- Defining equation for `paperThetaCurr`. -/
theorem paperThetaCurr_def (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) :
    paperThetaCurr T pO_prev ϱ δB δS δC =
      thetaCurrWithWeights T (paperCondRegimeProb T pO_prev ϱ δB δS δC) ϱ δS δC := rfl

/-- **Historical independence decomposition (`main.tex` lines 553–556)**: For any two slot-success
probability sequences `p₁, p₂` that agree on blocks `0, …, k - 1`, the historical components of
both expected peak latency `\Theta^{pl}_k` (`\eqref{Theorem1}`) and expected PAoI `\Theta^{pa}_k`
(`\eqref{th2}`) are identical; only `singleBlockCondExp T (p k)` depends on block `k`. -/
theorem expectedPeakLatency_and_expectedPAoI_history_decomposition {T k : ℕ}
    {p₁ p₂ : ℕ → ℝ} (hhist : ∀ i < k, p₁ i = p₂ i) :
    expectedPeakLatency T k p₁ - singleBlockCondExp T (p₁ k) =
      expectedPeakLatency T k p₂ - singleBlockCondExp T (p₂ k) ∧
    expectedPAoI T k p₁ - singleBlockCondExp T (p₁ k) =
      expectedPAoI T k p₂ - singleBlockCondExp T (p₂ k) := by
  have hsum1 :
      (∑ κ ∈ Finset.Icc 1 k,
        (1 - (1 - p₁ (k - κ)) ^ T) *
          (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p₁ i) ^ T) *
          ((1 - p₁ (k - κ)) / p₁ (k - κ) + (T : ℝ) * (κ : ℝ))) =
      ∑ κ ∈ Finset.Icc 1 k,
        (1 - (1 - p₂ (k - κ)) ^ T) *
          (∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p₂ i) ^ T) *
          ((1 - p₂ (k - κ)) / p₂ (k - κ) + (T : ℝ) * (κ : ℝ)) := by
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    have hκ1 : 1 ≤ κ := (Finset.mem_Icc.mp hκ).1
    have hκk : κ ≤ k := (Finset.mem_Icc.mp hκ).2
    have hlt : k - κ < k := Nat.sub_lt (by omega) hκ1
    rw [hhist (k - κ) hlt]
    congr 2
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k - 1 := (Finset.mem_Icc.mp hi).2
    rw [hhist i (by omega)]
  have hsum2 :
      (∑ κ ∈ Finset.Icc 1 k, ∏ i ∈ Finset.Icc (k - κ) (k - 1), (1 - p₁ i) ^ T) =
      ∑ κ ∈ Finset.Icc 1 k, ∏ i ∈ Finset.Icc (k - κ) (k - 1), (1 - p₂ i) ^ T := by
    refine Finset.sum_congr rfl fun κ hκ ↦ Finset.prod_congr rfl fun i hi ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hκ).1.trans (Finset.mem_Icc.mp hκ).2
    have hik : i ≤ k - 1 := (Finset.mem_Icc.mp hi).2
    have hlt : i < k := by omega
    rw [hhist i hlt]
  have hsum3 :
      (∑ κ ∈ Finset.Icc 1 k,
        (κ : ℝ) * (1 - (1 - p₁ (k - κ)) ^ T) *
          ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p₁ i) ^ T) =
      ∑ κ ∈ Finset.Icc 1 k,
        (κ : ℝ) * (1 - (1 - p₂ (k - κ)) ^ T) *
          ∏ i ∈ Finset.Icc (k - κ + 1) (k - 1), (1 - p₂ i) ^ T := by
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    have hκ1 : 1 ≤ κ := (Finset.mem_Icc.mp hκ).1
    have hκk : κ ≤ k := (Finset.mem_Icc.mp hκ).2
    have hlt : k - κ < k := Nat.sub_lt (by omega) hκ1
    rw [hhist (k - κ) hlt]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k - 1 := (Finset.mem_Icc.mp hi).2
    rw [hhist i (by omega)]
  refine ⟨?_, ?_⟩
  · simp only [expectedPeakLatency_def, hsum1, hsum2]; ring
  · simp only [expectedPAoI_def, hsum3]; ring

/-! ### Canonical Joint Regime-Outcome Probability Space and Erratum 2 Counterexample -/

/-- Canonical joint probability measure on `AccessMode × (Fin T → Bool)` for the typical
controller in block `k`: mode `\phi` is chosen with prior `trueRegimeProb pO_prev δB φ`, and
conditioned on `\phi`, the `T` slot outcomes follow `bernoulliBlockMeasure T p_{k,\phi}`. -/
def blockRegimeOutcomeMeasure (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) :
    Measure (AccessMode × (Fin T → Bool)) :=
  ∑ φ : AccessMode,
    ENNReal.ofReal (trueRegimeProb pO_prev δB φ) •
      (Measure.dirac φ).prod (bernoulliBlockMeasure T (regimeSlotSuccessProb ϱ δS δC φ))

/-- Defining equation for `blockRegimeOutcomeMeasure`. -/
theorem blockRegimeOutcomeMeasure_def (T : ℕ) (pO_prev ϱ δB δS δC : ℝ) :
    blockRegimeOutcomeMeasure T pO_prev ϱ δB δS δC =
      ∑ φ : AccessMode,
        ENNReal.ofReal (trueRegimeProb pO_prev δB φ) •
          (Measure.dirac φ).prod
            (bernoulliBlockMeasure T (regimeSlotSuccessProb ϱ δS δC φ)) := rfl

private lemma measure_finset_sum_apply_opt {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem blockRegimeOutcomeMeasure_real {T : ℕ} {pO_prev ϱ δB δS δC : ℝ}
    (hp0 : 0 ≤ pO_prev) (hp1 : pO_prev ≤ 1) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1)
    (hB0 : 0 ≤ δB) (hB1 : δB ≤ 1) (hS0 : 0 ≤ δS) (hS1 : δS ≤ 1)
    (hC0 : 0 ≤ δC) (hC1 : δC ≤ 1) (s : Set (AccessMode × (Fin T → Bool))) :
    (blockRegimeOutcomeMeasure T pO_prev ϱ δB δS δC).real s =
      ∑ φ : AccessMode,
        trueRegimeProb pO_prev δB φ *
          (bernoulliBlockMeasure T (regimeSlotSuccessProb ϱ δS δC φ)).real
            {w : Fin T → Bool | (φ, w) ∈ s} := by
  have hprob : ∀ φ : AccessMode,
      IsProbabilityMeasure (bernoulliBlockMeasure T (regimeSlotSuccessProb ϱ δS δC φ)) :=
    fun φ ↦
      have h := regimeSlotSuccessProb_mem_Icc hϱ0 hϱ1 hS0 hS1 hC0 hC1 φ
      isProbabilityMeasure_bernoulliBlockMeasure h.1 h.2
  rw [measureReal_def, blockRegimeOutcomeMeasure_def, measure_finset_sum_apply_opt]
  simp only [smul_apply, smul_eq_mul]
  have hprod : ∀ φ : AccessMode,
      ((Measure.dirac φ).prod
        (bernoulliBlockMeasure T (regimeSlotSuccessProb ϱ δS δC φ))) s =
        bernoulliBlockMeasure T (regimeSlotSuccessProb ϱ δS δC φ) {w | (φ, w) ∈ s} := by
    intro φ
    rw [Measure.prod_apply .of_discrete, lintegral_dirac]
    rfl
  simp_rw [hprod]
  rw [ENNReal.toReal_sum (fun φ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (trueRegimeProb_nonneg hp0 hp1 hB0 hB1 φ),
    ← measureReal_def]

theorem isProbabilityMeasure_blockRegimeOutcomeMeasure {T : ℕ} {pO_prev ϱ δB δS δC : ℝ}
    (hp0 : 0 ≤ pO_prev) (hp1 : pO_prev ≤ 1) (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1)
    (hB0 : 0 ≤ δB) (hB1 : δB ≤ 1) (hS0 : 0 ≤ δS) (hS1 : δS ≤ 1)
    (hC0 : 0 ≤ δC) (hC1 : δC ≤ 1) :
    IsProbabilityMeasure (blockRegimeOutcomeMeasure T pO_prev ϱ δB δS δC) := by
  have hprob : ∀ φ : AccessMode,
      IsProbabilityMeasure (bernoulliBlockMeasure T (regimeSlotSuccessProb ϱ δS δC φ)) :=
    fun φ ↦
      have h := regimeSlotSuccessProb_mem_Icc hϱ0 hϱ1 hS0 hS1 hC0 hC1 φ
      isProbabilityMeasure_bernoulliBlockMeasure h.1 h.2
  refine ⟨?_⟩
  rw [blockRegimeOutcomeMeasure_def, measure_finset_sum_apply_opt]
  have hterm : ∀ φ : AccessMode,
      (ENNReal.ofReal (trueRegimeProb pO_prev δB φ) •
        (Measure.dirac φ).prod
          (bernoulliBlockMeasure T (regimeSlotSuccessProb ϱ δS δC φ))) Set.univ =
        ENNReal.ofReal (trueRegimeProb pO_prev δB φ) := by
    intro φ
    simp only [smul_apply, smul_eq_mul, Measure.prod_apply .of_discrete, lintegral_dirac]
    have huniv :
        (Prod.mk φ ⁻¹' (Set.univ : Set (AccessMode × (Fin T → Bool)))) = Set.univ := rfl
    rw [huniv, measure_univ, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun φ _ ↦ trueRegimeProb_nonneg hp0 hp1 hB0 hB1 φ),
    sum_trueRegimeProb, ENNReal.ofReal_one]

/-- Under `blockRegimeOutcomeMeasure`, the marginal probability of regime `\phi` equals
`trueRegimeProb pO_prev δB φ`, the block-success probability `\mathbb{P}(Z(k) = 1)` equals
`exactBlockSuccessProb`, the posterior probability `\mathbb{P}(\phi \mid Z(k) = 1)` equals
`exactCondRegimeProb`, and the conditional expectation `\mathbb{E}[X_k \mid Z(k) = 1]` equals
`exactThetaCurr` (`\eqref{eq:Thetacurr}` repaired). -/
theorem condExp_initialFailureRun_eq_exactThetaCurr {T : ℕ} (hT : 1 ≤ T)
    {pO_prev ϱ δB δS δC : ℝ} (hp0 : 0 ≤ pO_prev) (hp1 : pO_prev ≤ 1)
    (hϱ0 : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) (hB0 : 0 ≤ δB) (hB1 : δB ≤ 1)
    (hS0 : 0 ≤ δS) (hS1 : δS ≤ 1) (hC0 : 0 ≤ δC) (hC1 : δC ≤ 1) :
    let μ := blockRegimeOutcomeMeasure T pO_prev ϱ δB δS δC
    (∀ φ : AccessMode, μ.real {x | x.1 = φ} = trueRegimeProb pO_prev δB φ) ∧
    μ.real {x | blockSuccess x.2 = true} = exactBlockSuccessProb T pO_prev ϱ δB δS δC ∧
    (∀ φ : AccessMode,
      (μ[|{x | blockSuccess x.2 = true}]).real {x | x.1 = φ} =
        exactCondRegimeProb T pO_prev ϱ δB δS δC φ) ∧
    (∫ x, (initialFailureRun x.2 : ℝ) ∂(μ[|{x | blockSuccess x.2 = true}])) =
      exactThetaCurr T pO_prev ϱ δB δS δC := by
  intro μ
  have hprob_μ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_blockRegimeOutcomeMeasure hp0 hp1 hϱ0 hϱ1 hB0 hB1 hS0 hS1 hC0 hC1
  have hprob_b : ∀ φ : AccessMode,
      IsProbabilityMeasure (bernoulliBlockMeasure T (regimeSlotSuccessProb ϱ δS δC φ)) :=
    fun φ ↦
      have h := regimeSlotSuccessProb_mem_Icc hϱ0 hϱ1 hS0 hS1 hC0 hC1 φ
      isProbabilityMeasure_bernoulliBlockMeasure h.1 h.2
  have hmode : ∀ φ : AccessMode, μ.real {x | x.1 = φ} = trueRegimeProb pO_prev δB φ := by
    intro φ
    rw [blockRegimeOutcomeMeasure_real hp0 hp1 hϱ0 hϱ1 hB0 hB1 hS0 hS1 hC0 hC1,
      Finset.sum_eq_single φ]
    · have huniv : ({w : Fin T → Bool | (φ, w) ∈ {x | x.1 = φ}} : Set (Fin T → Bool)) = Set.univ :=
        by ext w; simp
      rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
    · intro ψ _ hne
      have hemp : ({w : Fin T → Bool | (ψ, w) ∈ {x | x.1 = φ}} : Set (Fin T → Bool)) = ∅ := by
        ext w; simp [hne]
      rw [hemp]
      simp
    · intro habs; exact absurd (Finset.mem_univ φ) habs
  have hsucc :
      μ.real {x | blockSuccess x.2 = true} = exactBlockSuccessProb T pO_prev ϱ δB δS δC := by
    rw [blockRegimeOutcomeMeasure_real hp0 hp1 hϱ0 hϱ1 hB0 hB1 hS0 hS1 hC0 hC1,
      exactBlockSuccessProb_def]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    have hb := regimeSlotSuccessProb_mem_Icc hϱ0 hϱ1 hS0 hS1 hC0 hC1 φ
    have hset : ({w : Fin T → Bool | (φ, w) ∈ {x | blockSuccess x.2 = true}} :
        Set (Fin T → Bool)) = {w : Fin T → Bool | blockSuccess w = true} := rfl
    rw [hset, prob_blockSuccess_true hb.1 hb.2]
  have hcond_mode : ∀ φ : AccessMode,
      (μ[|{x | blockSuccess x.2 = true}]).real {x | x.1 = φ} =
        exactCondRegimeProb T pO_prev ϱ δB δS δC φ := by
    intro φ
    rw [measureReal_def, ProbabilityTheory.cond_apply .of_discrete, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div, hsucc,
      exactCondRegimeProb_def]
    congr 1
    rw [blockRegimeOutcomeMeasure_real hp0 hp1 hϱ0 hϱ1 hB0 hB1 hS0 hS1 hC0 hC1,
      Finset.sum_eq_single φ]
    · have hb := regimeSlotSuccessProb_mem_Icc hϱ0 hϱ1 hS0 hS1 hC0 hC1 φ
      have hset :
          ({w : Fin T → Bool |
            (φ, w) ∈ {x | blockSuccess x.2 = true} ∩ {x | x.1 = φ}} : Set (Fin T → Bool)) =
            {w : Fin T → Bool | blockSuccess w = true} := by ext w; simp
      rw [hset, prob_blockSuccess_true hb.1 hb.2]
    · intro ψ _ hne
      have hemp :
          ({w : Fin T → Bool |
            (ψ, w) ∈ {x | blockSuccess x.2 = true} ∩ {x | x.1 = φ}} : Set (Fin T → Bool)) = ∅ := by
        ext w; simp [hne]
      rw [hemp]
      simp
    · intro habs; exact absurd (Finset.mem_univ φ) habs
  refine ⟨hmode, hsucc, hcond_mode, ?_⟩
  dsimp only [ProbabilityTheory.cond]
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, inv_mul_eq_div, ← measureReal_def,
    hsucc, exactThetaCurr_def, thetaCurrWithWeights_def]
  have hint_eq :
      (∫ x in {x : AccessMode × (Fin T → Bool) | blockSuccess x.2 = true},
        (initialFailureRun x.2 : ℝ) ∂μ) =
      ∑ φ : AccessMode,
        trueRegimeProb pO_prev δB φ * (1 - (1 - regimeSlotSuccessProb ϱ δS δC φ) ^ T) *
          singleBlockCondExp T (regimeSlotSuccessProb ϱ δS δC φ) := by
    let S : Finset (AccessMode × (Fin T → Bool)) :=
      Finset.univ.filter (fun x ↦ blockSuccess x.2 = true)
    have hS_coe : (S : Set (AccessMode × (Fin T → Bool))) =
        {x | blockSuccess x.2 = true} := by ext x; simp [S]
    rw [← hS_coe, setIntegral_finset S (IntegrableOn.of_finite S.finite_toSet)]
    have hsum_filter :
        (∑ x ∈ S, μ.real {x} • (initialFailureRun x.2 : ℝ)) =
        ∑ φ : AccessMode, ∑ w : Fin T → Bool,
          if blockSuccess w = true then
            trueRegimeProb pO_prev δB φ *
              (bernoulliBlockMeasure T (regimeSlotSuccessProb ϱ δS δC φ)).real {w} *
              (initialFailureRun w : ℝ)
          else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs with hw
      · have hsing : μ.real {(φ, w)} =
            trueRegimeProb pO_prev δB φ *
              (bernoulliBlockMeasure T (regimeSlotSuccessProb ϱ δS δC φ)).real {w} := by
          rw [blockRegimeOutcomeMeasure_real hp0 hp1 hϱ0 hϱ1 hB0 hB1 hS0 hS1 hC0 hC1,
            Finset.sum_eq_single φ]
          · have hset : ({w' : Fin T → Bool | (φ, w') ∈ ({(φ, w)} :
                Set (AccessMode × (Fin T → Bool)))} : Set (Fin T → Bool)) = {w} := by
              ext w'; simp
            rw [hset]
          · intro ψ _ hne
            have hemp : ({w' : Fin T → Bool | (ψ, w') ∈ ({(φ, w)} :
                Set (AccessMode × (Fin T → Bool)))} : Set (Fin T → Bool)) = ∅ := by
              ext w'; simp [hne]
            rw [hemp]
            simp
          · intro habs; exact absurd (Finset.mem_univ φ) habs
        rw [hsing, smul_eq_mul]
      · rfl
    rw [hsum_filter]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    have hb := regimeSlotSuccessProb_mem_Icc hϱ0 hϱ1 hS0 hS1 hC0 hC1 φ
    let p_φ := regimeSlotSuccessProb ϱ δS δC φ
    let SW : Finset (Fin T → Bool) := Finset.univ.filter (fun w ↦ blockSuccess w = true)
    have hSW_coe : (SW : Set (Fin T → Bool)) = {w | blockSuccess w = true} := by ext w; simp [SW]
    have hinner :
        (∑ w : Fin T → Bool,
          if blockSuccess w = true then
            trueRegimeProb pO_prev δB φ *
              (bernoulliBlockMeasure T p_φ).real {w} * (initialFailureRun w : ℝ)
          else 0) =
        trueRegimeProb pO_prev δB φ *
          ∫ w in {w : Fin T → Bool | blockSuccess w = true},
            (initialFailureRun w : ℝ) ∂(bernoulliBlockMeasure T p_φ) := by
      rw [← hSW_coe, setIntegral_finset SW (IntegrableOn.of_finite SW.finite_toSet),
        Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs
      · rw [smul_eq_mul]; ring
      · rfl
    rw [hinner]
    rcases eq_or_lt_of_le hb.1 with hp_zero | hp_pos
    · have hm0 : bernoulliBlockMeasure T p_φ {w : Fin T → Bool | blockSuccess w = true} = 0 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
          prob_blockSuccess_true hb.1 hb.2, ← hp_zero]
        simp
      rw [setIntegral_measure_zero _ hm0, mul_zero, ← hp_zero]
      simp
    · rw [integral_initialFailureRun_on_blockSuccess hT hp_pos hb.2, mul_assoc]
  rw [hint_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [exactCondRegimeProb_def]
  ring

/-- **Erratum 2 counterexample (`README.md#formalization-notes` Item 2)**: At block `k = 1`
(`P_{O_0} = 0`) with
access probabilities `(δ_B, δ_S, δ_C) = (1/2, 1/2, 0)`:
1. For `T = 1` and every `ϱ ∈ (0, 1]`, the `\eqref{rff}` regime fractions sum to `3/4 ≠ 1`, the
   `\eqref{rp}` denominator is `5 ϱ / 8` instead of the true block-success probability `3 ϱ / 4`,
   and `\eqref{rp}` yields conditional mode probability `4/5` for `\Phi_B` instead of `2/3`.
2. For `T = 2` and `ϱ = 1/2`, the true conditional expectation `\mathbb{E}[X_1 \mid Z(1) = 1]`
   equals `exactThetaCurr 2 0 (1/2) (1/2) (1/2) 0 = 7/19`, whereas `\eqref{eq:Thetacurr}`–
   `\eqref{rff}` evaluates to `paperThetaCurr 2 0 (1/2) (1/2) (1/2) 0 = 11/31 ≠ 7/19`. -/
theorem erratum_regimeFraction_counterexample {ϱ : ℝ} (hϱ0 : 0 < ϱ) (hϱ1 : ϱ ≤ 1) :
    (∑ φ : AccessMode, paperRegimeFraction 0 (1 / 2) (1 / 2) 0 φ) = 3 / 4 ∧
    (blockRegimeOutcomeMeasure 1 0 ϱ (1 / 2) (1 / 2) 0).real
        {x | blockSuccess x.2 = true} = 3 * ϱ / 4 ∧
    paperBlockSuccessProb 1 0 ϱ (1 / 2) (1 / 2) 0 = 5 * ϱ / 8 ∧
    ((blockRegimeOutcomeMeasure 1 0 ϱ (1 / 2) (1 / 2) 0)[|{x | blockSuccess x.2 = true}]).real
        {x | x.1 = .blockPre} = 2 / 3 ∧
    paperCondRegimeProb 1 0 ϱ (1 / 2) (1 / 2) 0 .blockPre = 4 / 5 ∧
    (∫ x, (initialFailureRun x.2 : ℝ)
        ∂((blockRegimeOutcomeMeasure 2 0 (1 / 2) (1 / 2) (1 / 2) 0)[|
          {x | blockSuccess x.2 = true}])) = 7 / 19 ∧
    paperThetaCurr 2 0 (1 / 2) (1 / 2) (1 / 2) 0 = 11 / 31 := by
  have hsum_rff : (∑ φ : AccessMode, paperRegimeFraction 0 (1 / 2) (1 / 2) 0 φ) = 3 / 4 := by
    rw [sum_accessMode]
    simp only [paperRegimeFraction_blockPre, paperRegimeFraction_slottedPre,
      paperRegimeFraction_slottedPost]
    ring
  have hexact_1 : exactBlockSuccessProb 1 0 ϱ (1 / 2) (1 / 2) 0 = 3 * ϱ / 4 := by
    rw [exactBlockSuccessProb_def, sum_accessMode]
    simp only [trueRegimeProb_blockPre, trueRegimeProb_slottedPre, trueRegimeProb_slottedPost,
      regimeSlotSuccessProb_blockPre, regimeSlotSuccessProb_slottedPre,
      regimeSlotSuccessProb_slottedPost, pow_one]
    ring
  have hpaper_1 : paperBlockSuccessProb 1 0 ϱ (1 / 2) (1 / 2) 0 = 5 * ϱ / 8 := by
    rw [paperBlockSuccessProb_def, sum_accessMode]
    simp only [paperRegimeFraction_blockPre, paperRegimeFraction_slottedPre,
      paperRegimeFraction_slottedPost, regimeSlotSuccessProb_blockPre,
      regimeSlotSuccessProb_slottedPre, regimeSlotSuccessProb_slottedPost, pow_one]
    ring
  have hce_1 := condExp_initialFailureRun_eq_exactThetaCurr (T := 1) (pO_prev := 0) (δB := 1 / 2)
    (δS := 1 / 2) (δC := 0) le_rfl le_rfl zero_le_one hϱ0.le hϱ1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl zero_le_one
  have hϱ_ne : ϱ ≠ 0 := hϱ0.ne'
  have hcond_true_1 :
      ((blockRegimeOutcomeMeasure 1 0 ϱ (1 / 2) (1 / 2) 0)[|{x | blockSuccess x.2 = true}]).real
        {x | x.1 = .blockPre} = 2 / 3 := by
    rw [hce_1.2.2.1 .blockPre, exactCondRegimeProb_def, hexact_1]
    simp only [trueRegimeProb_blockPre, regimeSlotSuccessProb_blockPre, pow_one]
    field_simp [hϱ_ne]
    ring
  have hcond_pap_1 : paperCondRegimeProb 1 0 ϱ (1 / 2) (1 / 2) 0 .blockPre = 4 / 5 := by
    rw [paperCondRegimeProb_def, hpaper_1]
    simp only [paperRegimeFraction_blockPre, regimeSlotSuccessProb_blockPre, pow_one]
    field_simp [hϱ_ne]
    ring
  have hexact_2 : exactBlockSuccessProb 2 0 (1 / 2) (1 / 2) (1 / 2) 0 = 19 / 32 := by
    rw [exactBlockSuccessProb_def, sum_accessMode]
    simp only [trueRegimeProb_blockPre, trueRegimeProb_slottedPre, trueRegimeProb_slottedPost,
      regimeSlotSuccessProb_blockPre, regimeSlotSuccessProb_slottedPre,
      regimeSlotSuccessProb_slottedPost]
    norm_num
  have hce_2 := condExp_initialFailureRun_eq_exactThetaCurr (T := 2) (pO_prev := 0) (ϱ := 1 / 2)
    (δB := 1 / 2) (δS := 1 / 2) (δC := 0) (by omega) le_rfl zero_le_one (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl zero_le_one
  have htheta_true_2 :
      (∫ x, (initialFailureRun x.2 : ℝ)
        ∂((blockRegimeOutcomeMeasure 2 0 (1 / 2) (1 / 2) (1 / 2) 0)[|
          {x | blockSuccess x.2 = true}])) = 7 / 19 := by
    rw [hce_2.2.2.2, exactThetaCurr_def, thetaCurrWithWeights_def, sum_accessMode]
    simp only [exactCondRegimeProb_def, hexact_2, trueRegimeProb_blockPre,
      trueRegimeProb_slottedPre, trueRegimeProb_slottedPost, regimeSlotSuccessProb_blockPre,
      regimeSlotSuccessProb_slottedPre, regimeSlotSuccessProb_slottedPost, singleBlockCondExp_def]
    norm_num
  have htheta_pap_2 : paperThetaCurr 2 0 (1 / 2) (1 / 2) (1 / 2) 0 = 11 / 31 := by
    rw [paperThetaCurr_def, thetaCurrWithWeights_def, sum_accessMode]
    simp only [paperCondRegimeProb_def, paperBlockSuccessProb_def, sum_accessMode,
      paperRegimeFraction_blockPre, paperRegimeFraction_slottedPre,
      paperRegimeFraction_slottedPost, regimeSlotSuccessProb_blockPre,
      regimeSlotSuccessProb_slottedPre, regimeSlotSuccessProb_slottedPost, singleBlockCondExp_def]
    norm_num
  exact ⟨hsum_rff, hce_1.2.1.trans hexact_1, hpaper_1, hcond_true_1, hcond_pap_1,
    htheta_true_2, htheta_pap_2⟩

end RegimeAndCurrentLatency

/-! ### CDF-Based Joint Cost (`\eqref{eq:jointtheta_curr}`–`\eqref{eq:opt}`) and Algorithm 1 -/

section CostAndAlgorithm

/-- Joint cumulative probability `P_{\Theta^{curr}_k}(\eta) = \mathbb{I}(\Theta^{curr}_k \le \eta)
\mathbb{P}(Z(k) = 1)` for a single evaluated policy (`\eqref{eq:jointtheta_curr}`). -/
def singlePolicyJointThetaCurr (thetaVal pZ η : ℝ) : ℝ :=
  (if thetaVal ≤ η then 1 else 0) * pZ

/-- Defining equation for `singlePolicyJointThetaCurr`. -/
theorem singlePolicyJointThetaCurr_def (thetaVal pZ η : ℝ) :
    singlePolicyJointThetaCurr thetaVal pZ η = (if thetaVal ≤ η then 1 else 0) * pZ := rfl

/-- Empirical CDF of a performance metric across a finite candidate grid `G`
(`main.tex` line 632). -/
def empiricalGridCDF {α : Type*} (G : Finset α) (metric : α → ℝ) (η : ℝ) : ℝ :=
  ((G.filter (fun g ↦ metric g ≤ η)).card : ℝ) / (G.card : ℝ)

/-- Defining equation for `empiricalGridCDF`. -/
theorem empiricalGridCDF_def {α : Type*} (G : Finset α) (metric : α → ℝ) (η : ℝ) :
    empiricalGridCDF G metric η =
      ((G.filter (fun g ↦ metric g ≤ η)).card : ℝ) / (G.card : ℝ) := rfl

theorem empiricalGridCDF_mem_Icc {α : Type*} {G : Finset α} (hG : G.Nonempty)
    (metric : α → ℝ) (η : ℝ) :
    0 ≤ empiricalGridCDF G metric η ∧ empiricalGridCDF G metric η ≤ 1 := by
  rw [empiricalGridCDF_def]
  have hcard_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG.card_pos
  have hle : ((G.filter (fun g ↦ metric g ≤ η)).card : ℝ) ≤ (G.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_filter_le _ _)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hcard_pos.le, (div_le_one hcard_pos).mpr hle⟩

/-- Repaired joint CDF
`P_{\Theta^{pcl}_k}(\eta) = \mathbb{P}(\Theta^{pcl}_k \le \eta, \tilde{O}_k = 1)`
(`\eqref{control_age}`). -/
def repairedPeakControlJointCDF (π post : ℕ → ℝ) (k : ℕ) (η : ℝ) : ℝ :=
  ∑ τ ∈ Finset.filter (fun τ : ℕ ↦ (τ : ℝ) ≤ η) (Finset.Icc 1 k),
    repairedPeakControlJointProb π post k τ

/-- Defining equation for `repairedPeakControlJointCDF`. -/
theorem repairedPeakControlJointCDF_def (π post : ℕ → ℝ) (k : ℕ) (η : ℝ) :
    repairedPeakControlJointCDF π post k η =
      ∑ τ ∈ Finset.filter (fun τ : ℕ ↦ (τ : ℝ) ≤ η) (Finset.Icc 1 k),
        repairedPeakControlJointProb π post k τ := rfl

/-- Repaired conditional CDF `\mathbb{P}(\Theta^{pcl}_k \le \eta \mid \tilde{O}_k = 1)`
(`\eqref{control_age}`). -/
def repairedPeakControlCondCDF (π post : ℕ → ℝ) (k : ℕ) (η : ℝ) : ℝ :=
  ∑ τ ∈ Finset.filter (fun τ : ℕ ↦ (τ : ℝ) ≤ η) (Finset.Icc 1 k),
    repairedPeakControlPMF π post k τ

/-- Defining equation for `repairedPeakControlCondCDF`. -/
theorem repairedPeakControlCondCDF_def (π post : ℕ → ℝ) (k : ℕ) (η : ℝ) :
    repairedPeakControlCondCDF π post k η =
      ∑ τ ∈ Finset.filter (fun τ : ℕ ↦ (τ : ℝ) ≤ η) (Finset.Icc 1 k),
        repairedPeakControlPMF π post k τ := rfl

/-- Factorization
`P_{\Theta^{pcl}_k}(\eta) = \mathbb{P}(\Theta^{pcl}_k \le \eta \mid \tilde{O}_k = 1)
P_{\tilde{O}_k}` (`\eqref{control_age}`). -/
theorem repairedPeakControlJointCDF_eq_condCDF_mul (π post : ℕ → ℝ) (k : ℕ) (η : ℝ)
    (hI : instControlProbSeq π post k ≠ 0) :
    repairedPeakControlJointCDF π post k η =
      repairedPeakControlCondCDF π post k η * instControlProbSeq π post k := by
  rw [repairedPeakControlJointCDF_def, repairedPeakControlCondCDF_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [repairedPeakControlPMF_def, div_mul_cancel₀ _ hI]

private lemma isFiniteMeasure_controlChainMeasure_opt (k : ℕ) (π post : ℕ → ℝ) :
    IsFiniteMeasure (controlChainMeasure k π post) := by
  refine ⟨?_⟩
  rw [controlChainMeasure_def, measure_finset_sum_apply_opt]
  refine ENNReal.sum_lt_top.mpr fun _ _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.ofReal_lt_top

/-- **Peak control latency CDF theorem (`\eqref{control_age}`)**: Under `controlChainMeasure`, the
joint probability `\mathbb{P}(\Theta^{pcl}_k \le \eta, \tilde{O}_k = 1)` equals
`repairedPeakControlJointCDF`, and when `P_{\tilde{O}_k} > 0`, the conditional CDF
`\mathbb{P}(\Theta^{pcl}_k \le \eta \mid \tilde{O}_k = 1)` equals `repairedPeakControlCondCDF`. -/
theorem prob_peakControlLatency_le_joint_and_cond {k : ℕ} (hk : 1 ≤ k) {π post : ℕ → ℝ}
    (hπ : ∀ i ∈ Finset.Icc 1 k, 0 ≤ π i ∧ π i ≤ 1)
    (hpost : ∀ i ∈ Finset.Icc 1 k, 0 ≤ post i ∧ post i ≤ 1) (η : ℝ) :
    (controlChainMeasure k π post).real
        {bs : Fin k → Bool | (peakControlLatency hk bs : ℝ) ≤ η ∧ bs ⟨k - 1, by omega⟩ = true} =
      repairedPeakControlJointCDF π post k η ∧
    (0 < instControlProbSeq π post k →
      ((controlChainMeasure k π post)[|{bs : Fin k → Bool | bs ⟨k - 1, by omega⟩ = true}]).real
        {bs : Fin k → Bool | (peakControlLatency hk bs : ℝ) ≤ η} =
        repairedPeakControlCondCDF π post k η) := by
  have := isFiniteMeasure_controlChainMeasure_opt k π post
  let S_idx : Finset ℕ := Finset.filter (fun τ : ℕ ↦ (τ : ℝ) ≤ η) (Finset.Icc 1 k)
  let E : ℕ → Set (Fin k → Bool) := fun τ ↦
    {bs | peakControlLatency hk bs = τ ∧ bs ⟨k - 1, by omega⟩ = true}
  let J_set : Set (Fin k → Bool) :=
    {bs | (peakControlLatency hk bs : ℝ) ≤ η ∧ bs ⟨k - 1, by omega⟩ = true}
  have hunion : J_set = ⋃ τ ∈ S_idx, E τ := by
    ext bs
    simp only [J_set, S_idx, E, mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hle, htrue⟩
      exact ⟨peakControlLatency hk bs,
        ⟨⟨one_le_peakControlLatency hk bs, peakControlLatency_le hk bs⟩, hle⟩, rfl, htrue⟩
    · rintro ⟨τ, ⟨_, hle⟩, rfl, htrue⟩
      exact ⟨hle, htrue⟩
  have hdisj : (S_idx : Set ℕ).PairwiseDisjoint E := by
    intro τ₁ _ τ₂ _ hne
    simp only [Function.onFun, Set.disjoint_left]
    intro bs h1 h2
    exact hne (h1.1.symm.trans h2.1)
  have hjoint : (controlChainMeasure k π post).real J_set =
      repairedPeakControlJointCDF π post k η := by
    rw [measureReal_def, hunion, measure_biUnion_finset hdisj (fun _ _ ↦ .of_discrete),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), repairedPeakControlJointCDF_def]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [← measureReal_def, prob_peakControlLatency_joint hk (Finset.mem_filter.mp hτ).1 hπ hpost]
  refine ⟨hjoint, fun hI_pos ↦ ?_⟩
  let C_set : Set (Fin k → Bool) := {bs | bs ⟨k - 1, by omega⟩ = true}
  let L_set : Set (Fin k → Bool) := {bs | (peakControlLatency hk bs : ℝ) ≤ η}
  rw [measureReal_def, ProbabilityTheory.cond_apply .of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]
  have hinter : C_set ∩ L_set = J_set := by
    ext bs; simp [C_set, L_set, J_set, and_comm]
  rw [hinter, hjoint, prob_instControl_eq hk hπ hpost,
    repairedPeakControlJointCDF_eq_condCDF_mul π post k η hI_pos.ne',
    mul_div_cancel_right₀ (repairedPeakControlCondCDF π post k η) hI_pos.ne']

/-- Joint controllability-latency cost function `J(\delta_B, \delta_S, \delta_C) =
P_{O_k} + \rho_1 P_{\Theta^{curr}_k}(\eta) + \rho_2 P_{\Theta^{pcl}_k}(\eta)`
(`\eqref{cost_new}`). -/
def blockTradeoffCost (pO_k pThetaCurr_eta pThetaPCL_eta ρ₁ ρ₂ : ℝ) : ℝ :=
  pO_k + ρ₁ * pThetaCurr_eta + ρ₂ * pThetaPCL_eta

/-- Defining equation for `blockTradeoffCost`. -/
theorem blockTradeoffCost_def (pO_k pThetaCurr_eta pThetaPCL_eta ρ₁ ρ₂ : ℝ) :
    blockTradeoffCost pO_k pThetaCurr_eta pThetaPCL_eta ρ₁ ρ₂ =
      pO_k + ρ₁ * pThetaCurr_eta + ρ₂ * pThetaPCL_eta := rfl

/-- Feasibility predicate `(\delta_B, \delta_S, \delta_C) \in [0, 1]^3` (`\eqref{eq:opt}`). -/
def IsFeasiblePolicy (g : ℝ × ℝ × ℝ) : Prop :=
  g.1 ∈ Set.Icc (0 : ℝ) 1 ∧ g.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ g.2.2 ∈ Set.Icc (0 : ℝ) 1

/-- Defining equation for `IsFeasiblePolicy`. -/
theorem isFeasiblePolicy_def (g : ℝ × ℝ × ℝ) :
    IsFeasiblePolicy g =
      (g.1 ∈ Set.Icc (0 : ℝ) 1 ∧ g.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ g.2.2 ∈ Set.Icc (0 : ℝ) 1) := rfl

/-- Optimality predicate `\arg\max_{(\delta_{B_k}, \delta_{S_k}, \delta_{C_k}) \in [0, 1]^3} J`
(`\eqref{eq:opt}`). -/
def IsOptimalPolicy (J : ℝ × ℝ × ℝ → ℝ) (g_star : ℝ × ℝ × ℝ) : Prop :=
  IsFeasiblePolicy g_star ∧ ∀ g : ℝ × ℝ × ℝ, IsFeasiblePolicy g → J g ≤ J g_star

/-- Defining equation for `IsOptimalPolicy`. -/
theorem isOptimalPolicy_def (J : ℝ × ℝ × ℝ → ℝ) (g_star : ℝ × ℝ × ℝ) :
    IsOptimalPolicy J g_star =
      (IsFeasiblePolicy g_star ∧ ∀ g : ℝ × ℝ × ℝ, IsFeasiblePolicy g → J g ≤ J g_star) := rfl

/-- Algorithm 1 candidate policy cost evaluator for block `k ≥ 1`
using the repaired conditional regime probabilities and repaired peak control latency CDF. -/
def evalCandidateCost (T v k : ℕ) (ξ N₀ r₀ α γ lam η ρ₁ ρ₂ : ℝ)
    (π_hist post_hist : ℕ → ℝ) (g : ℝ × ℝ × ℝ) : ℝ :=
  let pO_prev := cumControlProbSeq π_hist (k - 1)
  let lamEff := lambdaEff pO_prev g.1 g.2.1 g.2.2 lam
  let ϱ_k := condSlotSuccessProb ξ N₀ r₀ α γ lamEff
  let π_k := firstTimeControlProb T v ϱ_k g.1 g.2.1
  let post_k := chi T v (g.2.2 * ϱ_k)
  let π_seq := Function.update π_hist k π_k
  let post_seq := Function.update post_hist k post_k
  let pO_k := cumControlProbSeq π_seq k
  let pZ := exactBlockSuccessProb T pO_prev ϱ_k g.1 g.2.1 g.2.2
  let theta_k := exactThetaCurr T pO_prev ϱ_k g.1 g.2.1 g.2.2
  let pThetaCurr := singlePolicyJointThetaCurr theta_k pZ η
  let pThetaPCL := repairedPeakControlJointCDF π_seq post_seq k η
  blockTradeoffCost pO_k pThetaCurr pThetaPCL ρ₁ ρ₂

/-- Defining equation for `evalCandidateCost`. -/
theorem evalCandidateCost_def (T v k : ℕ) (ξ N₀ r₀ α γ lam η ρ₁ ρ₂ : ℝ)
    (π_hist post_hist : ℕ → ℝ) (g : ℝ × ℝ × ℝ) :
    evalCandidateCost T v k ξ N₀ r₀ α γ lam η ρ₁ ρ₂ π_hist post_hist g =
      let pO_prev := cumControlProbSeq π_hist (k - 1)
      let lamEff := lambdaEff pO_prev g.1 g.2.1 g.2.2 lam
      let ϱ_k := condSlotSuccessProb ξ N₀ r₀ α γ lamEff
      let π_k := firstTimeControlProb T v ϱ_k g.1 g.2.1
      let post_k := chi T v (g.2.2 * ϱ_k)
      let π_seq := Function.update π_hist k π_k
      let post_seq := Function.update post_hist k post_k
      let pO_k := cumControlProbSeq π_seq k
      let pZ := exactBlockSuccessProb T pO_prev ϱ_k g.1 g.2.1 g.2.2
      let theta_k := exactThetaCurr T pO_prev ϱ_k g.1 g.2.1 g.2.2
      let pThetaCurr := singlePolicyJointThetaCurr theta_k pZ η
      let pThetaPCL := repairedPeakControlJointCDF π_seq post_seq k η
      blockTradeoffCost pO_k pThetaCurr pThetaPCL ρ₁ ρ₂ := rfl

/-- Algorithm 1 (`\label{alg:candidate_eval}`, `main.tex` line 632) candidate evaluator using the
empirical CDF of `\Theta^{curr}_k` across the finite candidate grid `G`. -/
def evalCandidateGridCost (T v k : ℕ) (ξ N₀ r₀ α γ lam η ρ₁ ρ₂ : ℝ)
    (π_hist post_hist : ℕ → ℝ) (G : Finset (ℝ × ℝ × ℝ)) (g : ℝ × ℝ × ℝ) : ℝ :=
  let pO_prev := cumControlProbSeq π_hist (k - 1)
  let lamEff := lambdaEff pO_prev g.1 g.2.1 g.2.2 lam
  let ϱ_k := condSlotSuccessProb ξ N₀ r₀ α γ lamEff
  let π_k := firstTimeControlProb T v ϱ_k g.1 g.2.1
  let post_k := chi T v (g.2.2 * ϱ_k)
  let π_seq := Function.update π_hist k π_k
  let post_seq := Function.update post_hist k post_k
  let pO_k := cumControlProbSeq π_seq k
  let pZ := exactBlockSuccessProb T pO_prev ϱ_k g.1 g.2.1 g.2.2
  let thetaMetric : ℝ × ℝ × ℝ → ℝ := fun g' ↦
    let lamEff' := lambdaEff pO_prev g'.1 g'.2.1 g'.2.2 lam
    let ϱ' := condSlotSuccessProb ξ N₀ r₀ α γ lamEff'
    exactThetaCurr T pO_prev ϱ' g'.1 g'.2.1 g'.2.2
  let pThetaCurr := empiricalGridCDF G thetaMetric η * pZ
  let pThetaPCL := repairedPeakControlJointCDF π_seq post_seq k η
  blockTradeoffCost pO_k pThetaCurr pThetaPCL ρ₁ ρ₂

/-- Defining equation for `evalCandidateGridCost`. -/
theorem evalCandidateGridCost_def (T v k : ℕ) (ξ N₀ r₀ α γ lam η ρ₁ ρ₂ : ℝ)
    (π_hist post_hist : ℕ → ℝ) (G : Finset (ℝ × ℝ × ℝ)) (g : ℝ × ℝ × ℝ) :
    evalCandidateGridCost T v k ξ N₀ r₀ α γ lam η ρ₁ ρ₂ π_hist post_hist G g =
      let pO_prev := cumControlProbSeq π_hist (k - 1)
      let lamEff := lambdaEff pO_prev g.1 g.2.1 g.2.2 lam
      let ϱ_k := condSlotSuccessProb ξ N₀ r₀ α γ lamEff
      let π_k := firstTimeControlProb T v ϱ_k g.1 g.2.1
      let post_k := chi T v (g.2.2 * ϱ_k)
      let π_seq := Function.update π_hist k π_k
      let post_seq := Function.update post_hist k post_k
      let pO_k := cumControlProbSeq π_seq k
      let pZ := exactBlockSuccessProb T pO_prev ϱ_k g.1 g.2.1 g.2.2
      let thetaMetric : ℝ × ℝ × ℝ → ℝ := fun g' ↦
        let lamEff' := lambdaEff pO_prev g'.1 g'.2.1 g'.2.2 lam
        let ϱ' := condSlotSuccessProb ξ N₀ r₀ α γ lamEff'
        exactThetaCurr T pO_prev ϱ' g'.1 g'.2.1 g'.2.2
      let pThetaCurr := empiricalGridCDF G thetaMetric η * pZ
      let pThetaPCL := repairedPeakControlJointCDF π_seq post_seq k η
      blockTradeoffCost pO_k pThetaCurr pThetaPCL ρ₁ ρ₂ := rfl

/-- **Algorithm 1 grid-search optimality**: For any nonempty finite
grid `G` of feasible access triplets and any block objective `J`, exhaustive grid evaluation
returns a feasible policy `g_star ∈ G` maximizing `J` over `G`. -/
theorem exists_grid_optimal_policy {G : Finset (ℝ × ℝ × ℝ)} (hG : G.Nonempty)
    (hfeas : ∀ g ∈ G, IsFeasiblePolicy g) (J : ℝ × ℝ × ℝ → ℝ) :
    ∃ g_star ∈ G, IsFeasiblePolicy g_star ∧ ∀ g ∈ G, J g ≤ J g_star := by
  obtain ⟨g_star, hg_mem, hg_max⟩ := Finset.exists_max_image G J hG
  exact ⟨g_star, hg_mem, hfeas g_star hg_mem, hg_max⟩

end CostAndAlgorithm

/-! ### Proposition 1 and Appendix F -/

section Proposition1

/-- **Appendix F separation (`\label{AppendixE}`, `main.tex` lines 1119–1144)**: For `T = v = 2`
in block `k = 1` (`P_{O_0} = 0`) and any `d ∈ (0, 1)`, Policy A `(\delta_B, \delta_S) = (d, 0)`
and Policy B `(\delta_B, \delta_S) = (0, d)` have identical effective access probability `d`,
identical conditional slot success probability `\varrho_1`, and identical unconditional per-slot
transmission success probability `d \varrho_1`, yet Policy A achieves strictly higher block
controllability probability `d \varrho_1^2 > d^2 \varrho_1^2`. -/
theorem proposition1_appendixE_separation {ξ N₀ r₀ α γ lam d : ℝ}
    (hξ : 0 < ξ) (hN₀ : 0 < N₀) (hr₀ : 0 < r₀) (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hd0 : 0 < d) (hd1 : d < 1) :
    let ϱ_A := condSlotSuccessProb ξ N₀ r₀ α γ (lambdaEff 0 d 0 0 lam)
    let ϱ_B := condSlotSuccessProb ξ N₀ r₀ α γ (lambdaEff 0 0 d 0 lam)
    effectiveAccessProb 0 d 0 0 = d ∧
    effectiveAccessProb 0 0 d 0 = d ∧
    ϱ_A = ϱ_B ∧
    0 < ϱ_A ∧ ϱ_A < 1 ∧
    effectiveAccessProb 0 d 0 0 * ϱ_A = effectiveAccessProb 0 0 d 0 * ϱ_B ∧
    firstTimeControlProb 2 2 ϱ_B 0 d = d ^ 2 * ϱ_A ^ 2 ∧
    firstTimeControlProb 2 2 ϱ_A d 0 = d * ϱ_A ^ 2 ∧
    firstTimeControlProb 2 2 ϱ_B 0 d < firstTimeControlProb 2 2 ϱ_A d 0 := by
  intro ϱ_A ϱ_B
  have heffA : effectiveAccessProb 0 d 0 0 = d := by simp [effectiveAccessProb_def]
  have heffB : effectiveAccessProb 0 0 d 0 = d := by simp [effectiveAccessProb_def]
  have hϱ_eq : ϱ_A = ϱ_B :=
    condSlotSuccessProb_eq_of_same_effectiveAccessProb ξ N₀ r₀ α γ lam (heffA.trans heffB.symm)
  have hlamA : 0 ≤ lambdaEff 0 d 0 0 lam :=
    lambdaEff_nonneg le_rfl zero_le_one hd0.le hd1.le le_rfl le_rfl hlam
  have hϱ_pos : 0 < ϱ_A := condSlotSuccessProb_pos ξ N₀ r₀ α γ _
  have hϱ_lt_one : ϱ_A < 1 := condSlotSuccessProb_lt_one hξ hN₀ hr₀ hγ hlamA
  have hpiB : firstTimeControlProb 2 2 ϱ_B 0 d = d ^ 2 * ϱ_A ^ 2 := by
    rw [← hϱ_eq, firstTimeControlProb_def, chi_two_two, chi_two_two]
    ring
  have hpiA : firstTimeControlProb 2 2 ϱ_A d 0 = d * ϱ_A ^ 2 := by
    rw [firstTimeControlProb_def, chi_two_two, chi_two_two]
    ring
  have hd_sq : d ^ 2 < d := by nlinarith
  have hϱ_sq : 0 < ϱ_A ^ 2 := sq_pos_of_pos hϱ_pos
  refine ⟨heffA, heffB, hϱ_eq, hϱ_pos, hϱ_lt_one, by rw [heffA, heffB, hϱ_eq], hpiB, hpiA, ?_⟩
  rw [hpiB, hpiA]
  exact mul_lt_mul_of_pos_right hd_sq hϱ_sq

/-- **Proposition 1**: For any valid channel parameters
`(\xi > 0, N_0 \ge 0, r_0 > 0, \alpha > 2, \gamma > 0)` at `T = v = 2`, there exists a
controller density `\lambda > 0` such that **no** global maximizer of the unconditional per-slot
transmission success probability over `[0, 1]^2` maximizes the block controllability probability
over `[0, 1]^2` (specifically, `(1/2, 0)` strictly outperforms every slot-success maximizer). -/
theorem proposition1_no_common_global_maximizer {ξ N₀ r₀ α γ : ℝ}
    (hξ : 0 < ξ) (hN₀ : 0 ≤ N₀) (hr₀ : 0 < r₀) (hα : 2 < α) (hγ : 0 < γ) :
    ∃ lam : ℝ, 0 < lam ∧
      let slotSucc : ℝ × ℝ → ℝ := fun p ↦
        effectiveAccessProb 0 p.1 p.2 0 *
          condSlotSuccessProb ξ N₀ r₀ α γ (lambdaEff 0 p.1 p.2 0 lam)
      let blockCtrl : ℝ × ℝ → ℝ := fun p ↦
        firstTimeControlProb 2 2
          (condSlotSuccessProb ξ N₀ r₀ α γ (lambdaEff 0 p.1 p.2 0 lam)) p.1 p.2
      (0 < slotSucc (1, 0) ∧ slotSucc (1, 0) ≤ 1) ∧
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ 1 → 0 ≤ p.2 → p.2 ≤ 1 →
        slotSucc p ≤ slotSucc (1, 0)) ∧
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ 1 → 0 ≤ p.2 → p.2 ≤ 1 →
        (∀ q : ℝ × ℝ, 0 ≤ q.1 → q.1 ≤ 1 → 0 ≤ q.2 → q.2 ≤ 1 → slotSucc q ≤ slotSucc p) →
        blockCtrl p < blockCtrl (1 / 2, 0)) := by
  let I : ℝ := ∫ r in Set.Ioi (0 : ℝ), ((γ * r ^ (-α)) / (r₀ ^ (-α) + γ * r ^ (-α))) * r
  let c₀ : ℝ := Real.exp (-(γ * N₀ / (ξ * r₀ ^ (-α))))
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hI_pos : 0 < I := by
    have hanti := condSlotSuccessProb_strictAnti_lamEff (ξ := ξ) (N₀ := N₀) hr₀ hα hγ
      (zero_lt_one : (0 : ℝ) < 1)
    rw [condSlotSuccessProb_def, condSlotSuccessProb_def] at hanti
    have hexp_lt : Real.exp (-(2 * Real.pi * 1 * I)) < Real.exp (-(2 * Real.pi * 0 * I)) :=
      lt_of_mul_lt_mul_left hanti hc₀_pos.le
    have hlin : -(2 * Real.pi * 1 * I) < -(2 * Real.pi * 0 * I) := Real.exp_lt_exp.mp hexp_lt
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith
  let lam : ℝ := 1 / (2 * Real.pi * I)
  have h2piI_ne : 2 * Real.pi * I ≠ 0 := mul_ne_zero (by positivity) hI_pos.ne'
  have hlam_pos : 0 < lam := div_pos zero_lt_one (mul_pos (by positivity) hI_pos)
  refine ⟨lam, hlam_pos, ?_⟩
  intro slotSucc blockCtrl
  have hslot_10_bnd : 0 < slotSucc (1, 0) ∧ slotSucc (1, 0) ≤ 1 := by
    dsimp only [slotSucc]
    have heff : effectiveAccessProb 0 (1 : ℝ) 0 0 = 1 := by simp [effectiveAccessProb_def]
    rw [heff, one_mul]
    have hlam10 : 0 ≤ lambdaEff 0 1 0 0 lam :=
      lambdaEff_nonneg le_rfl zero_le_one zero_le_one le_rfl le_rfl le_rfl hlam_pos.le
    exact ⟨condSlotSuccessProb_pos ξ N₀ r₀ α γ _,
      condSlotSuccessProb_le_one hξ hN₀ hr₀ hγ.le hlam10⟩
  have hϱ_eval : ∀ d : ℝ, condSlotSuccessProb ξ N₀ r₀ α γ (d * lam) = c₀ * Real.exp (-d) := by
    intro d
    rw [condSlotSuccessProb_def]
    have harg : 2 * Real.pi * (d * lam) * I = d := by
      dsimp only [lam]
      field_simp [h2piI_ne]
    rw [harg]
  have hslot_eval : ∀ p : ℝ × ℝ,
      slotSucc p =
        c₀ * (effectiveAccessProb 0 p.1 p.2 0 * Real.exp (-effectiveAccessProb 0 p.1 p.2 0)) := by
    intro p
    dsimp only [slotSucc]
    rw [lambdaEff_eq_effectiveAccessProb_mul, hϱ_eval]
    ring
  have hslot_10 : slotSucc (1, 0) = c₀ * Real.exp (-1) := by
    rw [hslot_eval]
    have heff : effectiveAccessProb 0 (1 : ℝ) 0 0 = 1 := by simp [effectiveAccessProb_def]
    rw [heff]
    ring
  have hexp_bound : ∀ d : ℝ, d * Real.exp (-d) ≤ Real.exp (-1) := by
    intro d
    rcases eq_or_ne d 1 with rfl | hd_ne
    · simp
    · have hx_ne : d - 1 ≠ 0 := sub_ne_zero.mpr hd_ne
      have hlt : d < Real.exp (d - 1) := by linarith [Real.add_one_lt_exp hx_ne]
      have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-d))
      have hexp_eq : Real.exp (d - 1) * Real.exp (-d) = Real.exp (-1) := by
        rw [← Real.exp_add]
        ring_nf
      exact (hmul.trans_eq hexp_eq).le
  have hexp_strict : ∀ d : ℝ, d ≠ 1 → d * Real.exp (-d) < Real.exp (-1) := by
    intro d hd_ne
    have hx_ne : d - 1 ≠ 0 := sub_ne_zero.mpr hd_ne
    have hlt : d < Real.exp (d - 1) := by linarith [Real.add_one_lt_exp hx_ne]
    have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-d))
    have hexp_eq : Real.exp (d - 1) * Real.exp (-d) = Real.exp (-1) := by
      rw [← Real.exp_add]
      ring_nf
    exact hmul.trans_eq hexp_eq
  have hmax_slot : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ 1 → 0 ≤ p.2 → p.2 ≤ 1 →
      slotSucc p ≤ slotSucc (1, 0) := by
    intro p _ _ _ _
    rw [hslot_eval, hslot_10]
    exact mul_le_mul_of_nonneg_left (hexp_bound _) hc₀_pos.le
  refine ⟨hslot_10_bnd, hmax_slot, fun p hp10 hp11 hp20 hp21 hp_max ↦ ?_⟩
  have hge : slotSucc (1, 0) ≤ slotSucc p := hp_max (1, 0) zero_le_one le_rfl le_rfl zero_le_one
  have heq_slot : slotSucc p = slotSucc (1, 0) :=
    le_antisymm (hmax_slot p hp10 hp11 hp20 hp21) hge
  rw [hslot_eval, hslot_10] at heq_slot
  have hd_exp : effectiveAccessProb 0 p.1 p.2 0 * Real.exp (-effectiveAccessProb 0 p.1 p.2 0) =
      Real.exp (-1) := mul_left_cancel₀ hc₀_pos.ne' heq_slot
  have hd_one : effectiveAccessProb 0 p.1 p.2 0 = 1 := by
    by_contra hd_ne
    exact (hexp_strict _ hd_ne).ne hd_exp
  have hcases : p.1 = 1 ∨ p.2 = 1 := by
    rw [effectiveAccessProb_def] at hd_one
    have hprod : (1 - p.1) * (1 - p.2) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hϱ_p : condSlotSuccessProb ξ N₀ r₀ α γ (lambdaEff 0 p.1 p.2 0 lam) = c₀ * Real.exp (-1) := by
    rw [lambdaEff_eq_effectiveAccessProb_mul, hd_one, hϱ_eval]
  have hctrl_p : blockCtrl p = c₀ ^ 2 * Real.exp (-2) := by
    dsimp only [blockCtrl]
    rw [hϱ_p, firstTimeControlProb_def, chi_two_two, chi_two_two]
    have hexp2 : Real.exp (-1) ^ 2 = Real.exp (-2) := by
      rw [sq, ← Real.exp_add]
      norm_num
    rcases hcases with h1 | h2
    · rw [h1]; ring_nf; rw [hexp2]
    · rw [h2]; ring_nf; rw [hexp2]
  have hctrl_half : blockCtrl (1 / 2, 0) = (1 / 2) * c₀ ^ 2 * Real.exp (-1) := by
    dsimp only [blockCtrl]
    have heff_half : effectiveAccessProb 0 (1 / 2 : ℝ) 0 0 = 1 / 2 := by
      simp [effectiveAccessProb_def]
    rw [lambdaEff_eq_effectiveAccessProb_mul, heff_half, hϱ_eval, firstTimeControlProb_def,
      chi_two_two, chi_two_two]
    have hexp_half : Real.exp (-(1 / 2 : ℝ)) ^ 2 = Real.exp (-1) := by
      rw [sq, ← Real.exp_add]
      norm_num
    calc
      (1 / 2 : ℝ) * (c₀ * Real.exp (-(1 / 2))) ^ 2 +
          (1 - 1 / 2) * (0 * (c₀ * Real.exp (-(1 / 2)))) ^ 2
        = (1 / 2) * c₀ ^ 2 * Real.exp (-(1 / 2)) ^ 2 := by ring
      _ = (1 / 2) * c₀ ^ 2 * Real.exp (-1) := by rw [hexp_half]
  rw [hctrl_p, hctrl_half]
  have he_gt_two : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp_neg1_lt : Real.exp (-1) < 1 / 2 := by
    have hmul := mul_lt_mul_of_pos_right he_gt_two (Real.exp_pos (-1))
    have hexp0 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]
      norm_num
    linarith
  have hexp_neg2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  rw [hexp_neg2]
  have hc₀_sq : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀_pos
  have hexp_neg1_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hmul_lt : c₀ ^ 2 * (Real.exp (-1) * Real.exp (-1)) < c₀ ^ 2 * ((1 / 2) * Real.exp (-1)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hexp_neg1_lt hexp_neg1_pos) hc₀_sq
  linarith

end Proposition1

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointSystemWitness

/-- **Joint intended-domain non-vacuity witness**: Simultaneously inhabits every mathematical
component of the paper on a concrete 2D double-integrator control system (`T = 2, v = 2, k = 2`)
operating over a 2D homogeneous PPP with Rayleigh fading:
1. Surjective 2-step controllability matrix (`doubleIntegratorA`, `doubleIntegratorB`) driving the
   state estimate to any target `x_des ∈ ℝ²` whenever `IsBlockControllable` holds;
2. Coupled probability space `(Ω, P)` with a 4-way marked PPP `M` on `EuclideanSpace ℝ (Fin 2) ×
   Fin 4`, Rayleigh fading `h₀_sq ~ expMeasure 1`, active interferer PPP `N` with ground projection
   `activeInterfererProcess M`, and SINR acknowledgment success probability `ϱ ∈ (0, 1)`;
3. Run-length block controllability probability `χ(2, 2, ϱ) = ϱ^2 ∈ (0, 1)` on
   `bernoulliBlockMeasure 2 ϱ`;
4. Multi-block expected peak latency and PAoI on `multiBlockMeasure 2 2 p_slot`;
5. Two-regime Markov chain `controlChainMeasure` with positive instantaneous controllability
   probability, exact conditional peak control latency PMF/expectation, and steady-state limit;
6. Exact current-block conditional expectation `\Theta^{curr}_k` on `blockRegimeOutcomeMeasure`
   and feasible grid-optimal policy selection over `G`. -/
theorem exists_joint_paper_system_witness :
    let T : ℕ := 2
    let v : ℕ := 2
    let k : ℕ := 2
    let ϱ : ℝ := condSlotSuccessProb 1 1 1 3 1 (lambdaEff 0 (1 / 2) (1 / 2) (1 / 4) 1)
    let p_slot : ℕ → ℝ := fun i ↦ if i = 0 then 1 else ϱ
    let π : ℕ → ℝ := fun _ ↦ firstTimeControlProb T v ϱ (1 / 2) (1 / 2)
    let post : ℕ → ℝ := fun _ ↦ chi T v ((1 / 4) * ϱ)
    Function.Surjective (controllabilityMatrix doubleIntegratorA doubleIntegratorB v).mulVec ∧
    (0 < ϱ ∧ ϱ < 1) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × Fin 4))
      (h₀_sq : Ω → ℝ) (N : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)),
      IsPoissonRandomMeasure P M
        ((ENNReal.ofReal (1 : ℝ) • volume).prod
          (modeMarkMeasure ((1 - 0) * (1 / 2)) ((1 - 0) * (1 - 1 / 2) * (1 / 2)) (0 * (1 / 4)))) ∧
      HasLaw h₀_sq (expMeasure 1) P ∧
      IsPoissonRandomMeasure P N
        ((ENNReal.ofReal (lambdaEff 0 (1 / 2) (1 / 2) (1 / 4) 1) • volume).prod (expMeasure 1)) ∧
      (∀ ω, (N ω).map Prod.fst = activeInterfererProcess M ω) ∧
      P.real {ω | ackIndicator true
        (sinr true 1 (h₀_sq ω) 1 3 1 (interfReal 1 3 N ω)) 1 = true} = ϱ) ∧
    (bernoulliBlockMeasure T ϱ).real (hasRunEvent T v) = ϱ ^ 2 ∧
    (∫ ws, (peakLatencyFirstInput (T := T) (k := k) (by omega) ws : ℝ)
      ∂(multiBlockMeasure T k p_slot)[|
        {ws | blockSuccess (ws ⟨k - 1, by omega⟩) = true}]) =
      expectedPeakLatency T k p_slot ∧
    (∫ ws, (paoiFirstInput (T := T) (k := k) (by omega) ws : ℝ)
      ∂(multiBlockMeasure T k p_slot)[|
        {ws | blockSuccess (ws ⟨k - 1, by omega⟩) = true}]) =
      expectedPAoI T k p_slot ∧
    0 < instControlProbSeq π post k ∧
    (∫ bs, (peakControlLatency (k := k) (by omega) bs : ℝ)
      ∂(controlChainMeasure k π post)[|{bs : Fin k → Bool | bs ⟨k - 1, by omega⟩ = true}]) =
      repairedExpectedPeakControlLatency π post k ∧
    Tendsto (fun m ↦ repairedExpectedPeakControlLatency π post m) atTop (𝓝 (1 / post 1)) ∧
    (∫ x, (initialFailureRun x.2 : ℝ)
      ∂(blockRegimeOutcomeMeasure T 0 ϱ (1 / 2) (1 / 2) (1 / 4))[|
        {x | blockSuccess x.2 = true}]) =
      exactThetaCurr T 0 ϱ (1 / 2) (1 / 2) (1 / 4) ∧
    (∃ g_star ∈ ({(1 / 2, 1 / 2, 1 / 4), (1, 0, 1 / 4)} : Finset (ℝ × ℝ × ℝ)),
      IsFeasiblePolicy g_star ∧
      ∀ g ∈ ({(1 / 2, 1 / 2, 1 / 4), (1, 0, 1 / 4)} : Finset (ℝ × ℝ × ℝ)),
        evalCandidateCost T v k 1 1 1 3 1 1 2 (1 / 2) (1 / 2) π post g ≤
          evalCandidateCost T v k 1 1 1 3 1 1 2 (1 / 2) (1 / 2) π post g_star) := by
  intro T v k ϱ p_slot π post
  have hlam : 0 ≤ lambdaEff 0 (1 / 2) (1 / 2) (1 / 4) 1 :=
    lambdaEff_nonneg le_rfl zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      zero_le_one
  have hϱ_pos : 0 < ϱ := condSlotSuccessProb_pos 1 1 1 3 1 _
  have hϱ_lt : ϱ < 1 :=
    condSlotSuccessProb_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one hlam
  obtain ⟨Ω, instM, P, instP, M, h₀_sq, N, hM, hh₀, hN, _, hproj, hsinr⟩ :=
    exists_coupled_sinr_ppp_model (ξ := 1) (N₀ := 1) (r₀ := 1) (α := 3) (γ := 1) (lam := 1)
      (pO := 0) (δB := 1 / 2) (δS := 1 / 2) (δC := 1 / 4)
      zero_lt_one zero_lt_one zero_lt_one (by norm_num) zero_lt_one zero_le_one
      le_rfl zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hrun : (bernoulliBlockMeasure T ϱ).real (hasRunEvent T v) = ϱ ^ 2 := by
    rw [prob_hasRunEvent_eq_chi (by omega) hϱ_pos.le hϱ_lt.le]
    exact chi_two_two ϱ
  have hp0 : p_slot 0 = 1 := rfl
  have hp_seq : ∀ i ∈ Finset.Icc 1 k, 0 < p_slot i ∧ p_slot i ≤ 1 := by
    intro i hi
    have hi1 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    simp only [p_slot, hi1, ↓reduceIte]
    exact ⟨hϱ_pos, hϱ_lt.le⟩
  have hpl := condExp_peakLatencyFirstInput (T := T) (k := k) (by omega) (by omega) hp0 hp_seq
  have hpaoi := condExp_paoiFirstInput (T := T) (k := k) (by omega) (by omega) hp0 hp_seq
  have hπ_bnd : ∀ i, 1 ≤ i → 0 ≤ π i ∧ π i ≤ 1 := fun _ _ ↦
    firstTimeControlProb_mem_Icc (by omega) hϱ_pos.le hϱ_lt.le (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hpost_val : ∀ m, post m = ((1 / 4) * ϱ) ^ 2 := fun _ ↦ chi_two_two _
  have hpost_pos : 0 < post 1 := by
    rw [hpost_val 1]
    positivity
  have hpost_lt : post 1 < 1 := by
    rw [hpost_val 1]
    have h1 : (1 / 4 : ℝ) * ϱ < 1 := by linarith
    have h0 : 0 ≤ (1 / 4 : ℝ) * ϱ := by linarith
    nlinarith
  have hpost_bnd : ∀ i, 1 ≤ i → 0 ≤ post i ∧ post i ≤ 1 := fun _ _ ↦ ⟨hpost_pos.le, hpost_lt.le⟩
  have hπ_pos : 0 < π 1 := by
    dsimp only [π]
    rw [firstTimeControlProb_def, chi_two_two, chi_two_two]
    positivity
  have hinst_pos : 0 < instControlProbSeq π post k := by
    rw [instControlProbSeq_of_pos _ _ (by omega), instControlProb_def]
    have hP1 := cumControlProbSeq_mem_Icc (π := π) (k := k - 1)
      (fun i hi ↦ hπ_bnd i (Finset.mem_Icc.mp hi).1)
    have hπk : π k = π 1 := rfl
    have hpostk : post k = post 1 := rfl
    rw [hπk, hpostk]
    rcases lt_or_eq_of_le hP1.2 with hlt | heq
    · have h1 : 0 < (1 - cumControlProbSeq π (k - 1)) * π 1 := mul_pos (sub_pos.mpr hlt) hπ_pos
      have h2 : 0 ≤ cumControlProbSeq π (k - 1) * post 1 := mul_nonneg hP1.1 hpost_pos.le
      linarith
    · rw [heq]
      linarith
  have hpcl := condExp_peakControlLatency (k := k) (by omega)
    (fun i hi ↦ hπ_bnd i (Finset.mem_Icc.mp hi).1)
    (fun i hi ↦ hpost_bnd i (Finset.mem_Icc.mp hi).1)
  have hsteady := tendsto_expectedPeakControlLatency_steadyState (π := π) (post := post)
    (π_lim := π 1) (c := post 1) hπ_bnd hpost_bnd tendsto_const_nhds hπ_pos
    tendsto_const_nhds hpost_pos hpost_lt
  have hce := condExp_initialFailureRun_eq_exactThetaCurr (T := T) (pO_prev := 0) (δB := 1 / 2)
    (δS := 1 / 2) (δC := 1 / 4) (by omega) le_rfl zero_le_one hϱ_pos.le hϱ_lt.le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let G : Finset (ℝ × ℝ × ℝ) := {(1 / 2, 1 / 2, 1 / 4), (1, 0, 1 / 4)}
  have hG_ne : G.Nonempty := ⟨(1 / 2, 1 / 2, 1 / 4), by simp [G]⟩
  have hG_feas : ∀ g ∈ G, IsFeasiblePolicy g := by
    intro g hg
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp only [isFeasiblePolicy_def, Set.mem_Icc] <;> norm_num
  have hopt := exists_grid_optimal_policy hG_ne hG_feas
    (evalCandidateCost T v k 1 1 1 3 1 1 2 (1 / 2) (1 / 2) π post)
  exact ⟨surjective_mulVec_controllabilityMatrix_doubleIntegrator, ⟨hϱ_pos, hϱ_lt⟩,
    ⟨Ω, instM, P, instP, M, h₀_sq, N, hM, hh₀, hN, hproj, hsinr⟩,
    hrun, hpl, hpaoi, hinst_pos, hpcl, hsteady, hce.2.2.2, hopt⟩

end JointSystemWitness

end Papers.arxiv_2605_28399
