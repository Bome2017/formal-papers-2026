module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malhar A. Managoli, Vinod M. Prabhakaran,
   "Memory Constrained Adversarial Hypothesis Testing", arXiv:2605.12063 (v2),
   https://arxiv.org/abs/2605.12063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12063/README.md.
-/

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2605_12063.LikelihoodRatios

/-!
# Achievability FSM Detector, Filtered Trajectory Space, and Submartingale Analysis

This module formalizes the randomized $S$-state achievability FSM detector,
directional expectation-ratio and boundary-activity parameters, the finite-horizon filtered
probability space on trajectory histories, and the submartingale proof of the end-state balance
bound `\label{eq:correctness_to_error_ratio_0}` for Managoli and Prabhakaran
(`arXiv:2605.12063v2`) under standard Lean axioms.

## Main declarations
* `achievabilityTrans`, `achievabilityTrans_nonneg`, `sum_achievabilityTrans_eq_one`,
  `achievabilityDetector`: randomized $S$-state achievability FSM detector parameterized by
  $(f_+^C, f_-^C)$, $(f_+^\gamma, f_-^\gamma)$, and $\delta, \kappa > 0$.
* `paramC0`, `paramC1`, `paramGamma0`, `paramGamma1`, `rho0Plus`, `rho0Minus`, `rho1Plus`,
  `rho1Minus`, `ofReal_paramC1_mul_paramC0_eq_cObj`,
  `ofReal_paramGamma1_mul_paramGamma0_eq_gammaObj`: directional ratios $C_0, C_1, \gamma_0,
  \gamma_1$, boundary activities $\rho_0^+, \rho_0^-, \rho_1^+, \rho_1^-$, and product identities
  with `cObj` and `gammaObj`.
* `historyTruncateLe`, `historyTruncate`, `historyFiltration`, `historyPMF`, `historyMeasure`,
  `submartingale_of_one_step_drift_nonneg`, `supermartingale_of_one_step_drift_nonpos`,
  `sum_trajectoryProb_zero_le_of_drift_nonneg`, `sum_trajectoryProb_le_zero_of_drift_nonpos`,
  `cumulativeStateSum`, `cesaro_expect_cumulativeStateSum`: finite-horizon filtered probability
  space on `History S X N` and one-step drift criteria.
* `potentialV`, `tildeMTerm`, `tildeM`, `processM`, `stepIncrementM`,
  `one_step_drift_processM_nonneg`, `submartingale_processM`, `cesaroStateProb_zero_ge_ratio`:
  potential $V$, corrected process $M_n = \tilde{M}_n - V(R_n)$, submartingale property under
  $H = 0$, and finite-horizon Cesàro end-state balance bound.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Section IV (`\label{sec:achievability}`, lines 282–455, Figure 1 `\label{fig:pi}`):
    `achievabilityTrans`, `achievabilityDetector`, `paramC0`, `paramC1`, `paramGamma0`,
    `paramGamma1`, `cesaroStateProb_zero_ge_ratio`.
    (Note: `v2` replaces the `v1` martingale argument by limiting occupation measures while proving
    the same detector construction and balance inequality.)

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Achievability FSM Detector and Directional Ratio Parameters -/

/-- Swapping the components of a valid weight pair preserves membership in `validWeightPairs X`. -/
theorem validWeightPairs_swap {X : Type*} {fPlus fMinus : X → ℝ}
    (h : (fPlus, fMinus) ∈ validWeightPairs X) : (fMinus, fPlus) ∈ validWeightPairs X := by
  rcases mem_validWeightPairs_iff.mp h with ⟨hfP, hfM, hsum⟩
  exact mem_validWeightPairs_iff.mpr ⟨hfM, hfP, fun x ↦ by linarith [hsum x]⟩

/-- Transition probability kernel `π(t | s, x)` of the `S`-state achievability FSM detector,
with `0`-indexed states `0, …, S - 1` corresponding to states `1, …, S`. -/
def achievabilityTrans (S : ℕ) {X : Type*} (fPlusC fMinusC fPlusG fMinusG : X → ℝ)
    (δ κ : ℝ) (s : Fin S) (x : X) (t : Fin S) : ℝ :=
  if s.val = 0 then
    if t.val = 1 then δ * fPlusC x else if t.val = 0 then 1 - δ * fPlusC x else 0
  else if s.val = S - 1 then
    if t.val = S - 2 then κ * δ * fMinusC x else if t.val = S - 1 then 1 - κ * δ * fMinusC x else 0
  else
    if t.val = s.val + 1 then fPlusG x
    else if t.val = s.val - 1 then fMinusG x
    else if t.val = s.val then 1 - fPlusG x - fMinusG x else 0

theorem achievabilityTrans_def (S : ℕ) {X : Type*} (fPlusC fMinusC fPlusG fMinusG : X → ℝ)
    (δ κ : ℝ) (s : Fin S) (x : X) (t : Fin S) :
    achievabilityTrans S fPlusC fMinusC fPlusG fMinusG δ κ s x t =
      if s.val = 0 then
        if t.val = 1 then δ * fPlusC x else if t.val = 0 then 1 - δ * fPlusC x else 0
      else if s.val = S - 1 then
        if t.val = S - 2 then κ * δ * fMinusC x
        else if t.val = S - 1 then 1 - κ * δ * fMinusC x else 0
      else
        if t.val = s.val + 1 then fPlusG x
        else if t.val = s.val - 1 then fMinusG x
        else if t.val = s.val then 1 - fPlusG x - fMinusG x else 0 := by rfl

/-- For valid weight pairs and `0 ≤ δ ≤ 1`, `0 ≤ κ`, `κ * δ ≤ 1`, all transition probabilities of
`achievabilityTrans` are non-negative. -/
theorem achievabilityTrans_nonneg (S : ℕ) {X : Type*} {fPlusC fMinusC fPlusG fMinusG : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {δ κ : ℝ} (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1) (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1)
    (s : Fin S) (x : X) (t : Fin S) :
    0 ≤ achievabilityTrans S fPlusC fMinusC fPlusG fMinusG δ κ s x t := by
  rcases mem_validWeightPairs_iff.mp hC with ⟨hfPC, hfMC, hsumC⟩
  rcases mem_validWeightPairs_iff.mp hG with ⟨hfPG, hfMG, hsumG⟩
  have hδf_nn : 0 ≤ δ * fPlusC x := mul_nonneg hδ_nonneg (hfPC x)
  have hδf_le : δ * fPlusC x ≤ 1 :=
    (mul_le_mul hδ_le (by linarith [hfMC x, hsumC x]) (hfPC x) zero_le_one).trans_eq (mul_one 1)
  have hκδf_nn : 0 ≤ κ * δ * fMinusC x := mul_nonneg (mul_nonneg hκ_nonneg hδ_nonneg) (hfMC x)
  have hκδf_le : κ * δ * fMinusC x ≤ 1 :=
    (mul_le_mul hκδ_le (by linarith [hfPC x, hsumC x]) (hfMC x) zero_le_one).trans_eq (mul_one 1)
  rw [achievabilityTrans_def]; split_ifs <;> linarith [hfPG x, hfMG x, hsumG x]

/-- Closed-form sum over `Fin S` of a three-branch `t.val` indicator times `g t`. -/
theorem sum_fin_three_mul {S : ℕ} {i j k : ℕ} (hi : i < S) (hj : j < S) (hk : k < S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : ℝ) (g : Fin S → ℝ) :
    (∑ t : Fin S,
      (if t.val = i then a else if t.val = j then b else if t.val = k then c else 0) * g t) =
      a * g ⟨i, hi⟩ + b * g ⟨j, hj⟩ + c * g ⟨k, hk⟩ := by
  have h_eq : ∀ t : Fin S,
      (if t.val = i then a else if t.val = j then b else if t.val = k then c else 0) * g t =
      (if t = ⟨i, hi⟩ then a * g ⟨i, hi⟩ else 0) + (if t = ⟨j, hj⟩ then b * g ⟨j, hj⟩ else 0) +
        (if t = ⟨k, hk⟩ then c * g ⟨k, hk⟩ else 0) := fun t ↦ by
    by_cases h1 : t = ⟨i, hi⟩
    · subst h1
      simp [show (⟨i, hi⟩ : Fin S) ≠ ⟨j, hj⟩ from fun h ↦ hij (congrArg Fin.val h),
        show (⟨i, hi⟩ : Fin S) ≠ ⟨k, hk⟩ from fun h ↦ hik (congrArg Fin.val h)]
    · have h1v : t.val ≠ i := fun h ↦ h1 (Fin.ext h)
      by_cases h2 : t = ⟨j, hj⟩
      · subst h2
        simp [h1, h1v, show (⟨j, hj⟩ : Fin S) ≠ ⟨k, hk⟩ from fun h ↦ hjk (congrArg Fin.val h)]
      · have h2v : t.val ≠ j := fun h ↦ h2 (Fin.ext h)
        by_cases h3 : t = ⟨k, hk⟩
        · subst h3; simp [h1, h2, h1v, h2v]
        · simp [h1, h2, h3, h1v, h2v, show t.val ≠ k from fun h ↦ h3 (Fin.ext h)]
  simp [h_eq, sum_add_distrib]

private theorem sum_fin_two_mul {S : ℕ} {i j : ℕ} (hi : i < S) (hj : j < S) (hij : i ≠ j)
    (a b : ℝ) (g : Fin S → ℝ) :
    (∑ t : Fin S, (if t.val = i then a else if t.val = j then b else 0) * g t) =
      a * g ⟨i, hi⟩ + b * g ⟨j, hj⟩ := by
  have h_eq : ∀ t : Fin S,
      (if t.val = i then a else if t.val = j then b else 0) * g t =
      (if t = ⟨i, hi⟩ then a * g ⟨i, hi⟩ else 0) +
        (if t = ⟨j, hj⟩ then b * g ⟨j, hj⟩ else 0) := fun t ↦ by
    by_cases h1 : t = ⟨i, hi⟩
    · subst h1; simp [show (⟨i, hi⟩ : Fin S) ≠ ⟨j, hj⟩ from fun h ↦ hij (congrArg Fin.val h)]
    · have h1v : t.val ≠ i := fun h ↦ h1 (Fin.ext h)
      by_cases h2 : t = ⟨j, hj⟩
      · subst h2; simp [h1, h1v]
      · simp [h1, h2, h1v, show t.val ≠ j from fun h ↦ h2 (Fin.ext h)]
  simp [h_eq, sum_add_distrib]

/-- Closed-form sum of `achievabilityTrans S ... s x t * g t` over `t : Fin S` when `3 ≤ S`. -/
theorem sum_achievabilityTrans_mul {S : ℕ} (hS : 3 ≤ S) {X : Type*}
    (fPlusC fMinusC fPlusG fMinusG : X → ℝ) (δ κ : ℝ) (s : Fin S) (x : X) (g : Fin S → ℝ) :
    (∑ t : Fin S, achievabilityTrans S fPlusC fMinusC fPlusG fMinusG δ κ s x t * g t) =
      if hs0 : s.val = 0 then
        δ * fPlusC x * g ⟨1, by omega⟩ + (1 - δ * fPlusC x) * g ⟨0, by omega⟩
      else if hsS : s.val = S - 1 then
        κ * δ * fMinusC x * g ⟨S - 2, by omega⟩ + (1 - κ * δ * fMinusC x) * g ⟨S - 1, by omega⟩
      else
        fPlusG x * g ⟨s.val + 1, by have := s.isLt; omega⟩ +
          fMinusG x * g ⟨s.val - 1, by have := s.isLt; omega⟩ +
          (1 - fPlusG x - fMinusG x) * g s := by
  unfold achievabilityTrans
  by_cases hs0 : s.val = 0
  · simp only [hs0, ↓reduceIte, ↓reduceDIte]
    exact sum_fin_two_mul (by omega) (by omega) (by omega) _ _ g
  · simp only [hs0, ↓reduceIte, ↓reduceDIte]
    by_cases hsS : s.val = S - 1
    · simp only [hsS, ↓reduceIte, ↓reduceDIte]
      exact sum_fin_two_mul (by omega) (by omega) (by omega) _ _ g
    · simp only [hsS, ↓reduceIte, ↓reduceDIte]
      exact sum_fin_three_mul (by have := s.isLt; omega) (by have := s.isLt; omega) s.isLt
        (by omega) (by omega) (by omega) _ _ _ g

/-- Closed-form one-step expectation of `g t` under `p ∈ Δ(X)` and `achievabilityTrans`. -/
theorem sum_chooseDist_achievabilityTrans_mul {S : ℕ} (hS : 3 ≤ S)
    {X : Type*} [Fintype X] (p fPlusC fMinusC fPlusG fMinusG : X → ℝ)
    (hp : IsProbDist p) (δ κ : ℝ) (s : Fin S) (g : Fin S → ℝ) :
    (∑ x : X, ∑ t : Fin S,
      p x * achievabilityTrans S fPlusC fMinusC fPlusG fMinusG δ κ s x t * g t) =
      if hs0 : s.val = 0 then
        δ * distExpect p fPlusC * g ⟨1, by omega⟩ + (1 - δ * distExpect p fPlusC) * g ⟨0, by omega⟩
      else if hsS : s.val = S - 1 then
        κ * δ * distExpect p fMinusC * g ⟨S - 2, by omega⟩ +
          (1 - κ * δ * distExpect p fMinusC) * g ⟨S - 1, by omega⟩
      else
        distExpect p fPlusG * g ⟨s.val + 1, by have := s.isLt; omega⟩ +
          distExpect p fMinusG * g ⟨s.val - 1, by have := s.isLt; omega⟩ +
          (1 - distExpect p fPlusG - distExpect p fMinusG) * g s := by
  simp_rw [mul_assoc, ← mul_sum, sum_achievabilityTrans_mul hS]
  by_cases hs0 : s.val = 0
  · simp only [hs0, ↓reduceDIte]
    calc (∑ x : X, p x * (δ * fPlusC x * g ⟨1, by omega⟩ + (1 - δ * fPlusC x) * g ⟨0, by omega⟩))
        = ∑ x : X, ((δ * g ⟨1, by omega⟩ - δ * g ⟨0, by omega⟩) * (p x * fPlusC x) +
            g ⟨0, by omega⟩ * p x) := sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← distExpect_def, hp.sum_eq_one]; ring
  · simp only [hs0, ↓reduceDIte]
    by_cases hsS : s.val = S - 1
    · simp only [hsS, ↓reduceDIte]
      calc (∑ x : X, p x * (κ * δ * fMinusC x * g ⟨S - 2, by omega⟩ +
            (1 - κ * δ * fMinusC x) * g ⟨S - 1, by omega⟩))
          = ∑ x : X, ((κ * δ * g ⟨S - 2, by omega⟩ - κ * δ * g ⟨S - 1, by omega⟩) *
              (p x * fMinusC x) + g ⟨S - 1, by omega⟩ * p x) := sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← distExpect_def, hp.sum_eq_one]; ring
    · simp only [hsS, ↓reduceDIte, distExpect_def]; conv_rhs => rw [← hp.sum_eq_one]
      simp_rw [← sum_sub_distrib, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring

/-- When `3 ≤ S`, the transition probabilities `achievabilityTrans S ... s x t` sum to `1` over
`t : Fin S`. -/
theorem sum_achievabilityTrans_eq_one (S : ℕ) (hS : 3 ≤ S) {X : Type*}
    (fPlusC fMinusC fPlusG fMinusG : X → ℝ) (δ κ : ℝ) (s : Fin S) (x : X) :
    (∑ t : Fin S, achievabilityTrans S fPlusC fMinusC fPlusG fMinusG δ κ s x t) = 1 := by
  have h := sum_achievabilityTrans_mul hS fPlusC fMinusC fPlusG fMinusG δ κ s x (fun _ ↦ 1)
  simp only [mul_one] at h; rw [h]; split_ifs <;> ring

/-- The `S`-state randomized FSM detector used in the achievability proof, with decision rule
`Ĥ(s) = 1` if `s.val = S - 1` and `Ĥ(s) = 0` otherwise. -/
def achievabilityDetector (S : ℕ) (hS : 3 ≤ S) {X : Type*}
    (fPlusC fMinusC fPlusG fMinusG : X → ℝ)
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    (δ κ : ℝ) (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1)
    (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1) (init : Fin S) : Detector S X where
  trans := achievabilityTrans S fPlusC fMinusC fPlusG fMinusG δ κ
  trans_nonneg := achievabilityTrans_nonneg S hC hG hδ_nonneg hδ_le hκ_nonneg hκδ_le
  trans_sum_eq_one := sum_achievabilityTrans_eq_one S hS fPlusC fMinusC fPlusG fMinusG δ κ
  decide s := if s.val = S - 1 then 1 else 0
  init := init

section DetectorSimp
variable (S : ℕ) (hS : 3 ≤ S) {X : Type*} (fPlusC fMinusC fPlusG fMinusG : X → ℝ)
  (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
  (δ κ : ℝ) (hδ_nonneg : 0 ≤ δ) (hδ_le : δ ≤ 1) (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1)
  (init : Fin S)

@[simp]
theorem achievabilityDetector_trans :
    (achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_nonneg hδ_le hκ_nonneg hκδ_le init).trans =
      achievabilityTrans S fPlusC fMinusC fPlusG fMinusG δ κ := by rfl

@[simp]
theorem achievabilityDetector_decide (s : Fin S) :
    (achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_nonneg hδ_le hκ_nonneg hκδ_le init).decide s =
      if s.val = S - 1 then 1 else 0 := by rfl

@[simp]
theorem achievabilityDetector_init :
    (achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_nonneg hδ_le hκ_nonneg hκδ_le init).init = init := by rfl

end DetectorSimp

/-- Uncoupled boundary ratio `C₀ = inf_{p, p' ∈ P₀} 𝔼_p[f_-^C] / 𝔼_{p'}[f_+^C]` under `H = 0`. -/
noncomputable def paramC0 {X : Type*} [Fintype X] (P0 : Set (X → ℝ))
    (fPlusC fMinusC : X → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p ∈ P0, ∃ p' ∈ P0, r = distExpect p fMinusC / distExpect p' fPlusC}

/-- Uncoupled boundary ratio `C₁ = inf_{q, q' ∈ P₁} 𝔼_q[f_+^C] / 𝔼_{q'}[f_-^C]` under `H = 1`. -/
noncomputable def paramC1 {X : Type*} [Fintype X] (P1 : Set (X → ℝ))
    (fPlusC fMinusC : X → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ q ∈ P1, ∃ q' ∈ P1, r = distExpect q fPlusC / distExpect q' fMinusC}

/-- Coupled internal drift ratio `γ₀ = inf_{p ∈ P₀} 𝔼_p[f_-^γ] / 𝔼_p[f_+^γ]` under `H = 0`. -/
noncomputable def paramGamma0 {X : Type*} [Fintype X] (P0 : Set (X → ℝ))
    (fPlusG fMinusG : X → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ p ∈ P0, r = distExpect p fMinusG / distExpect p fPlusG}

/-- Coupled internal drift ratio `γ₁ = inf_{q ∈ P₁} 𝔼_q[f_+^γ] / 𝔼_q[f_-^γ]` under `H = 1`. -/
noncomputable def paramGamma1 {X : Type*} [Fintype X] (P1 : Set (X → ℝ))
    (fPlusG fMinusG : X → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ q ∈ P1, r = distExpect q fPlusG / distExpect q fMinusG}

/-- Maximum rightward boundary activity `ρ₀⁺ = sup_{p ∈ P₀} 𝔼_p[f_+^C]` under `H = 0`. -/
noncomputable def rho0Plus {X : Type*} [Fintype X] (P0 : Set (X → ℝ)) (fPlusC : X → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ p ∈ P0, r = distExpect p fPlusC}

/-- Maximum leftward boundary activity `ρ₀⁻ = sup_{p ∈ P₀} 𝔼_p[f_-^C]` under `H = 0`. -/
noncomputable def rho0Minus {X : Type*} [Fintype X] (P0 : Set (X → ℝ)) (fMinusC : X → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ p ∈ P0, r = distExpect p fMinusC}

/-- Maximum rightward boundary activity `ρ₁⁺ = sup_{q ∈ P₁} 𝔼_q[f_+^C]` under `H = 1`. -/
noncomputable def rho1Plus {X : Type*} [Fintype X] (P1 : Set (X → ℝ)) (fPlusC : X → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ q ∈ P1, r = distExpect q fPlusC}

/-- Maximum leftward boundary activity `ρ₁⁻ = sup_{q ∈ P₁} 𝔼_q[f_-^C]` under `H = 1`. -/
noncomputable def rho1Minus {X : Type*} [Fintype X] (P1 : Set (X → ℝ)) (fMinusC : X → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ q ∈ P1, r = distExpect q fMinusC}

/-- Swapping `(f_+^C, f_-^C)` identifies `paramC1` with `paramC0`. -/
theorem paramC1_eq_paramC0_swap {X : Type*} [Fintype X] (P1 : Set (X → ℝ))
    (fPlusC fMinusC : X → ℝ) : paramC1 P1 fPlusC fMinusC = paramC0 P1 fMinusC fPlusC := by rfl

/-- Swapping `(f_+^γ, f_-^γ)` identifies `paramGamma1` with `paramGamma0`. -/
theorem paramGamma1_eq_paramGamma0_swap {X : Type*} [Fintype X] (P1 : Set (X → ℝ))
    (fPlusG fMinusG : X → ℝ) : paramGamma1 P1 fPlusG fMinusG = paramGamma0 P1 fMinusG fPlusG := by
  rfl

/-- `rho1Minus` coincides with `rho0Plus` applied to `P₁` and `f_-^C`. -/
theorem rho1Minus_eq_rho0Plus_swap {X : Type*} [Fintype X] (P1 : Set (X → ℝ)) (fMinusC : X → ℝ) :
    rho1Minus P1 fMinusC = rho0Plus P1 fMinusC := by rfl

/-- `rho1Plus` coincides with `rho0Minus` applied to `P₁` and `f_+^C`. -/
theorem rho1Plus_eq_rho0Minus_swap {X : Type*} [Fintype X] (P1 : Set (X → ℝ)) (fPlusC : X → ℝ) :
    rho1Plus P1 fPlusC = rho0Minus P1 fPlusC := by rfl

/-- Non-negativity of `paramGamma0` for `P₀ ⊆ Δ(X)` and valid weights. -/
theorem paramGamma0_nonneg {X : Type*} [Fintype X] {P0 : Set (X → ℝ)} (hP0 : P0 ⊆ probSimplex X)
    {fPlusG fMinusG : X → ℝ} (hG : (fPlusG, fMinusG) ∈ validWeightPairs X) :
    0 ≤ paramGamma0 P0 fPlusG fMinusG := by
  rcases mem_validWeightPairs_iff.mp hG with ⟨hfPG, hfMG, _⟩
  unfold paramGamma0
  by_cases hne : P0.Nonempty
  · rcases hne with ⟨p₀, hp₀⟩
    refine le_csInf ⟨_, p₀, hp₀, rfl⟩ fun _ ⟨p, hp, hr⟩ ↦ hr ▸
      div_nonneg (distExpect_nonneg (hP0 hp).nonneg hfMG) (distExpect_nonneg (hP0 hp).nonneg hfPG)
  · rw [show {r : ℝ | ∃ p ∈ P0, r = distExpect p fMinusG / distExpect p fPlusG} = ∅ by
      ext r; exact ⟨fun ⟨p, hp, _⟩ ↦ hne ⟨p, hp⟩, False.elim⟩, Real.sInf_empty]

/-- Non-negativity of `paramC0` for `P₀ ⊆ Δ(X)` and valid weights. -/
theorem paramC0_nonneg {X : Type*} [Fintype X] {P0 : Set (X → ℝ)} (hP0 : P0 ⊆ probSimplex X)
    {fPlusC fMinusC : X → ℝ} (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) :
    0 ≤ paramC0 P0 fPlusC fMinusC := by
  rcases mem_validWeightPairs_iff.mp hC with ⟨hfPC, hfMC, _⟩
  unfold paramC0
  by_cases hne : P0.Nonempty
  · rcases hne with ⟨p₀, hp₀⟩
    refine le_csInf ⟨_, p₀, hp₀, p₀, hp₀, rfl⟩ fun _ ⟨p, hp, p', hp', hr⟩ ↦ hr ▸
      div_nonneg (distExpect_nonneg (hP0 hp).nonneg hfMC) (distExpect_nonneg (hP0 hp').nonneg hfPC)
  · rw [show {r : ℝ | ∃ p ∈ P0, ∃ p' ∈ P0,
        r = distExpect p fMinusC / distExpect p' fPlusC} = ∅ by
      ext r; exact ⟨fun ⟨p, hp, _⟩ ↦ hne ⟨p, hp⟩, False.elim⟩, Real.sInf_empty]

/-- For every `p ∈ P₀` and valid weight pair `(f_+^γ, f_-^γ)`,
`paramGamma0 P0 fPlusG fMinusG * distExpect p fPlusG ≤ distExpect p fMinusG`. -/
theorem paramGamma0_mul_distExpect_le {X : Type*} [Fintype X] {P0 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) {fPlusG fMinusG : X → ℝ}
    (hG : (fPlusG, fMinusG) ∈ validWeightPairs X) {p : X → ℝ} (hp : p ∈ P0) :
    paramGamma0 P0 fPlusG fMinusG * distExpect p fPlusG ≤ distExpect p fMinusG := by
  rcases mem_validWeightPairs_iff.mp hG with ⟨hfPG, hfMG, _⟩
  by_cases h_zero : distExpect p fPlusG = 0
  · rw [h_zero, mul_zero]; exact distExpect_nonneg (hP0 hp).nonneg hfMG
  · have h_pos : 0 < distExpect p fPlusG :=
      lt_of_le_of_ne (distExpect_nonneg (hP0 hp).nonneg hfPG) (Ne.symm h_zero)
    rw [← le_div_iff₀ h_pos]; unfold paramGamma0
    refine csInf_le ⟨0, fun _ ⟨p', hp', hr⟩ ↦ hr ▸ ?_⟩ ⟨p, hp, rfl⟩
    exact div_nonneg (distExpect_nonneg (hP0 hp').nonneg hfMG)
      (distExpect_nonneg (hP0 hp').nonneg hfPG)

/-- For every `p ∈ P₀` and valid weight pair `(f_+^C, f_-^C)`,
`distExpect p fPlusC ≤ rho0Plus P0 fPlusC`. -/
theorem distExpect_le_rho0Plus {X : Type*} [Fintype X] {P0 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) {fPlusC fMinusC : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) {p : X → ℝ} (hp : p ∈ P0) :
    distExpect p fPlusC ≤ rho0Plus P0 fPlusC := by
  rcases mem_validWeightPairs_iff.mp hC with ⟨_, hfMC, hsumC⟩
  unfold rho0Plus
  refine le_csSup ⟨1, fun _ ⟨p', hp', hr⟩ ↦ hr ▸ ?_⟩ ⟨p, hp, rfl⟩
  exact distExpect_le_of_le_const (hP0 hp') fun x ↦ by linarith [hfMC x, hsumC x]

/-- For every `p ∈ P₀` and valid weight pair `(f_+^C, f_-^C)`,
`distExpect p fMinusC ≤ rho0Minus P0 fMinusC`. -/
theorem distExpect_le_rho0Minus {X : Type*} [Fintype X] {P0 : Set (X → ℝ)}
    (hP0 : P0 ⊆ probSimplex X) {fPlusC fMinusC : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) {p : X → ℝ} (hp : p ∈ P0) :
    distExpect p fMinusC ≤ rho0Minus P0 fMinusC :=
  distExpect_le_rho0Plus hP0 (validWeightPairs_swap hC) hp

/-- Bounds `η ≤ rho0Plus P0 fPlusC ≤ 1` when `∀ x, η ≤ fPlusC x`. -/
theorem eta_le_rho0Plus {X : Type*} [Fintype X] {P0 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0)
    {fPlusC fMinusC : X → ℝ} (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
    {η : ℝ} (hfPC : ∀ x, η ≤ fPlusC x) :
    η ≤ rho0Plus P0 fPlusC ∧ rho0Plus P0 fPlusC ≤ 1 := by
  rcases mem_validWeightPairs_iff.mp hC with ⟨_, hfMC, hsumC⟩
  rcases hP0.nonempty with ⟨p₀, hp₀⟩
  refine ⟨(const_le_distExpect_of_const_le (hP0.isProbDist hp₀) hfPC).trans
    (distExpect_le_rho0Plus hP0.subset_probSimplex hC hp₀), ?_⟩
  unfold rho0Plus
  refine csSup_le ⟨_, p₀, hp₀, rfl⟩ fun _ ⟨p', hp', hr⟩ ↦ hr ▸ ?_
  exact distExpect_le_of_le_const (hP0.isProbDist hp') fun x ↦ by linarith [hfMC x, hsumC x]

/-- Bounds `η ≤ rho0Minus P0 fMinusC ≤ 1` when `∀ x, η ≤ fMinusC x`. -/
theorem eta_le_rho0Minus {X : Type*} [Fintype X] {P0 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0)
    {fPlusC fMinusC : X → ℝ} (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
    {η : ℝ} (hfMC : ∀ x, η ≤ fMinusC x) :
    η ≤ rho0Minus P0 fMinusC ∧ rho0Minus P0 fMinusC ≤ 1 :=
  eta_le_rho0Plus hP0 (validWeightPairs_swap hC) hfMC

/-- Attainment of `rho0Plus P0 fPlusC` on compact `P₀` yields
`paramC0 P0 fPlusC fMinusC * rho0Plus P0 fPlusC ≤ distExpect p fMinusC` for every `p ∈ P₀`. -/
theorem paramC0_mul_rho0Plus_le {X : Type*} [Fintype X] {P0 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) {fPlusC fMinusC : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) {p : X → ℝ} (hp : p ∈ P0) :
    paramC0 P0 fPlusC fMinusC * rho0Plus P0 fPlusC ≤ distExpect p fMinusC := by
  rcases mem_validWeightPairs_iff.mp hC with ⟨hfPC, hfMC, _⟩
  obtain ⟨pMax, hpMax_mem, hpMax_max⟩ :=
    hP0.isCompact.exists_isMaxOn hP0.nonempty (continuous_distExpect_left fPlusC).continuousOn
  have h_rho_eq : rho0Plus P0 fPlusC = distExpect pMax fPlusC := by
    refine le_antisymm ?_ (distExpect_le_rho0Plus hP0.subset_probSimplex hC hpMax_mem)
    unfold rho0Plus
    exact csSup_le ⟨_, pMax, hpMax_mem, rfl⟩ fun _ ⟨p', hp', hr⟩ ↦ hr ▸ hpMax_max hp'
  rw [h_rho_eq]
  by_cases h_zero : distExpect pMax fPlusC = 0
  · rw [h_zero, mul_zero]; exact distExpect_nonneg (hP0.isProbDist hp).nonneg hfMC
  · have h_pos : 0 < distExpect pMax fPlusC :=
      lt_of_le_of_ne (distExpect_nonneg (hP0.isProbDist hpMax_mem).nonneg hfPC) (Ne.symm h_zero)
    rw [← le_div_iff₀ h_pos]; unfold paramC0
    refine csInf_le ⟨0, fun _ ⟨p₁, hp₁, p₂, hp₂, hr⟩ ↦ hr ▸ ?_⟩ ⟨p, hp, pMax, hpMax_mem, rfl⟩
    exact div_nonneg (distExpect_nonneg (hP0.isProbDist hp₁).nonneg hfMC)
      (distExpect_nonneg (hP0.isProbDist hp₂).nonneg hfPC)

/-- Attainment and strict positivity of `paramC0` when `f_+^C, f_-^C ≥ η > 0`. -/
theorem exists_mem_eq_paramC0 {X : Type*} [Fintype X] {P0 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0)
    {fPlusC fMinusC : X → ℝ} (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
    {η : ℝ} (hη : 0 < η) (hfPC : ∀ x, η ≤ fPlusC x) (hfMC : ∀ x, η ≤ fMinusC x) :
    η ≤ paramC0 P0 fPlusC fMinusC ∧
      ∃ pMin ∈ P0, ∃ pMax ∈ P0,
        paramC0 P0 fPlusC fMinusC = distExpect pMin fMinusC / distExpect pMax fPlusC ∧
        ∀ p ∈ P0, ∀ p' ∈ P0,
          paramC0 P0 fPlusC fMinusC ≤ distExpect p fMinusC / distExpect p' fPlusC := by
  rcases mem_validWeightPairs_iff.mp hC with ⟨hfPC_nn, hfMC_nn, hsumC⟩
  obtain ⟨pMin, hpMin_mem, hpMin_min⟩ :=
    hP0.isCompact.exists_isMinOn hP0.nonempty (continuous_distExpect_left fMinusC).continuousOn
  obtain ⟨pMax, hpMax_mem, hpMax_max⟩ :=
    hP0.isCompact.exists_isMaxOn hP0.nonempty (continuous_distExpect_left fPlusC).continuousOn
  have hpMax_pos : 0 < distExpect pMax fPlusC :=
    lt_of_lt_of_le hη (const_le_distExpect_of_const_le (hP0.isProbDist hpMax_mem) hfPC)
  have hpMax_le1 : distExpect pMax fPlusC ≤ 1 :=
    distExpect_le_of_le_const (hP0.isProbDist hpMax_mem) fun x ↦ by linarith [hfMC_nn x, hsumC x]
  have hpMin_ge : η ≤ distExpect pMin fMinusC :=
    const_le_distExpect_of_const_le (hP0.isProbDist hpMin_mem) hfMC
  have h_le_all : ∀ p ∈ P0, ∀ p' ∈ P0,
      distExpect pMin fMinusC / distExpect pMax fPlusC ≤
        distExpect p fMinusC / distExpect p' fPlusC := fun p hp p' hp' ↦ by
    have hp'_pos : 0 < distExpect p' fPlusC :=
      lt_of_lt_of_le hη (const_le_distExpect_of_const_le (hP0.isProbDist hp') hfPC)
    have h1 : distExpect pMin fMinusC ≤ distExpect p fMinusC := hpMin_min hp
    have h2 : distExpect p' fPlusC ≤ distExpect pMax fPlusC := hpMax_max hp'
    exact (div_le_div_iff₀ hpMax_pos hp'_pos).mpr (mul_le_mul h1 h2 hp'_pos.le (by linarith))
  have h_eq : paramC0 P0 fPlusC fMinusC = distExpect pMin fMinusC / distExpect pMax fPlusC := by
    unfold paramC0
    exact le_antisymm (csInf_le ⟨0, fun _ ⟨p, hp, p', hp', hr⟩ ↦ hr ▸ div_nonneg
        (distExpect_nonneg (hP0.isProbDist hp).nonneg hfMC_nn)
        (distExpect_nonneg (hP0.isProbDist hp').nonneg hfPC_nn)⟩
        ⟨pMin, hpMin_mem, pMax, hpMax_mem, rfl⟩)
      (le_csInf ⟨_, pMin, hpMin_mem, pMax, hpMax_mem, rfl⟩
        fun _ ⟨p, hp, p', hp', hr⟩ ↦ hr ▸ h_le_all p hp p' hp')
  refine ⟨?_, pMin, hpMin_mem, pMax, hpMax_mem, h_eq, fun p hp p' hp' ↦ h_eq ▸ h_le_all p hp p' hp'⟩
  rw [h_eq, le_div_iff₀ hpMax_pos]; nlinarith

/-- Attainment and strict positivity of `paramGamma0` when `f_+^γ, f_-^γ ≥ η > 0`. -/
theorem exists_mem_eq_paramGamma0 {X : Type*} [Fintype X] {P0 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) {fPlusG fMinusG : X → ℝ}
    (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {η : ℝ} (hη : 0 < η) (hfPG : ∀ x, η ≤ fPlusG x) (hfMG : ∀ x, η ≤ fMinusG x) :
    η ≤ paramGamma0 P0 fPlusG fMinusG ∧
      ∃ p₀ ∈ P0, paramGamma0 P0 fPlusG fMinusG = distExpect p₀ fMinusG / distExpect p₀ fPlusG ∧
        ∀ p ∈ P0, paramGamma0 P0 fPlusG fMinusG ≤ distExpect p fMinusG / distExpect p fPlusG := by
  rcases mem_validWeightPairs_iff.mp hG with ⟨hfPG_nn, hfMG_nn, hsumG⟩
  have hcont : ContinuousOn (fun p : X → ℝ ↦ distExpect p fMinusG / distExpect p fPlusG) P0 :=
    (continuous_distExpect_left fMinusG).continuousOn.div
      (continuous_distExpect_left fPlusG).continuousOn fun p hp ↦
      (lt_of_lt_of_le hη (const_le_distExpect_of_const_le (hP0.isProbDist hp) hfPG)).ne'
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hP0.isCompact.exists_isMinOn hP0.nonempty hcont
  have hp₀_pos : 0 < distExpect p₀ fPlusG :=
    lt_of_lt_of_le hη (const_le_distExpect_of_const_le (hP0.isProbDist hp₀_mem) hfPG)
  have hp₀_le1 : distExpect p₀ fPlusG ≤ 1 :=
    distExpect_le_of_le_const (hP0.isProbDist hp₀_mem) fun x ↦ by linarith [hfMG_nn x, hsumG x]
  have hp₀_ge : η ≤ distExpect p₀ fMinusG :=
    const_le_distExpect_of_const_le (hP0.isProbDist hp₀_mem) hfMG
  have h_eq : paramGamma0 P0 fPlusG fMinusG = distExpect p₀ fMinusG / distExpect p₀ fPlusG := by
    unfold paramGamma0
    exact le_antisymm (csInf_le ⟨0, fun _ ⟨p, hp, hr⟩ ↦ hr ▸ div_nonneg
        (distExpect_nonneg (hP0.isProbDist hp).nonneg hfMG_nn)
        (distExpect_nonneg (hP0.isProbDist hp).nonneg hfPG_nn)⟩ ⟨p₀, hp₀_mem, rfl⟩)
      (le_csInf ⟨_, p₀, hp₀_mem, rfl⟩ fun _ ⟨p, hp, hr⟩ ↦ hr ▸ hp₀_min hp)
  refine ⟨?_, p₀, hp₀_mem, h_eq, fun p hp ↦ h_eq ▸ hp₀_min hp⟩
  rw [h_eq, le_div_iff₀ hp₀_pos]; nlinarith

/-- For hypothesis sets `P₀, P₁` and valid weight pairs `(f_+^C, f_-^C)` bounded below by `η > 0`,
`ENNReal.ofReal (paramC1 P1 fPlusC fMinusC * paramC0 P0 fPlusC fMinusC)` equals
`cObj P0 P1 fPlusC fMinusC`. -/
theorem ofReal_paramC1_mul_paramC0_eq_cObj {X : Type*} [Fintype X]
    {P0 P1 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {fPlusC fMinusC : X → ℝ} (hC : (fPlusC, fMinusC) ∈ validWeightPairs X)
    {η : ℝ} (hη : 0 < η) (hfPC : ∀ x, η ≤ fPlusC x) (hfMC : ∀ x, η ≤ fMinusC x) :
    ENNReal.ofReal (paramC1 P1 fPlusC fMinusC * paramC0 P0 fPlusC fMinusC) =
      cObj P0 P1 fPlusC fMinusC := by
  have hfPC_nn : ∀ x, 0 ≤ fPlusC x := (mem_validWeightPairs_iff.mp hC).1
  have hfMC_nn : ∀ x, 0 ≤ fMinusC x := (mem_validWeightPairs_iff.mp hC).2.1
  obtain ⟨hC0_ge, pMin, hpMin, pMax, hpMax, hC0_eq, hC0_le⟩ :=
    exists_mem_eq_paramC0 hP0 hC hη hfPC hfMC
  obtain ⟨hC1_ge, qMin, hqMin, qMax, hqMax, hC1_eq, hC1_le⟩ :=
    exists_mem_eq_paramC0 hP1 (validWeightPairs_swap hC) hη hfMC hfPC
  rw [← paramC1_eq_paramC0_swap] at hC1_ge hC1_eq hC1_le
  rw [cObj_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun p hp ↦ le_iInf₂ fun p' hp' ↦ le_iInf₂ fun q hq ↦ le_iInf₂ fun q' hq' ↦ ?_
    have hq'M : 0 < distExpect q' fMinusC :=
      lt_of_lt_of_le hη (const_le_distExpect_of_const_le (hP1.isProbDist hq') hfMC)
    have hp'P : 0 < distExpect p' fPlusC :=
      lt_of_lt_of_le hη (const_le_distExpect_of_const_le (hP0.isProbDist hp') hfPC)
    rw [cRatio_eq_ofReal (distExpect_nonneg (hP1.isProbDist hq).nonneg hfPC_nn) hq'M hp'P]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_mul_comm]
    exact mul_le_mul (hC1_le q hq q' hq') (hC0_le p hp p' hp') (by linarith)
      (div_nonneg (distExpect_nonneg (hP1.isProbDist hq).nonneg hfPC_nn) hq'M.le)
  · calc
      (⨅ p ∈ P0, ⨅ p' ∈ P0, ⨅ q ∈ P1, ⨅ q' ∈ P1, cRatio fPlusC fMinusC p p' q q')
        ≤ cRatio fPlusC fMinusC pMin pMax qMin qMax :=
          (((biInf_le _ hpMin).trans (biInf_le _ hpMax)).trans (biInf_le _ hqMin)).trans
            (biInf_le _ hqMax)
      _ = ENNReal.ofReal (paramC1 P1 fPlusC fMinusC * paramC0 P0 fPlusC fMinusC) := by
          have hqMaxM : 0 < distExpect qMax fMinusC :=
            lt_of_lt_of_le hη (const_le_distExpect_of_const_le (hP1.isProbDist hqMax) hfMC)
          have hpMaxP : 0 < distExpect pMax fPlusC :=
            lt_of_lt_of_le hη (const_le_distExpect_of_const_le (hP0.isProbDist hpMax) hfPC)
          rw [cRatio_eq_ofReal (distExpect_nonneg (hP1.isProbDist hqMin).nonneg hfPC_nn)
            hqMaxM hpMaxP, hC1_eq, hC0_eq, ← mul_div_mul_comm]

/-- For hypothesis sets `P₀, P₁` and valid weight pairs `(f_+^γ, f_-^γ)` bounded below by `η > 0`,
`ENNReal.ofReal (paramGamma1 P1 fPlusG fMinusG * paramGamma0 P0 fPlusG fMinusG)` equals
`gammaObj P0 P1 fPlusG fMinusG`. -/
theorem ofReal_paramGamma1_mul_paramGamma0_eq_gammaObj {X : Type*} [Fintype X]
    {P0 P1 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {fPlusG fMinusG : X → ℝ} (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {η : ℝ} (hη : 0 < η) (hfPG : ∀ x, η ≤ fPlusG x) (hfMG : ∀ x, η ≤ fMinusG x) :
    ENNReal.ofReal (paramGamma1 P1 fPlusG fMinusG * paramGamma0 P0 fPlusG fMinusG) =
      gammaObj P0 P1 fPlusG fMinusG := by
  have hfPG_nn : ∀ x, 0 ≤ fPlusG x := (mem_validWeightPairs_iff.mp hG).1
  have hfMG_nn : ∀ x, 0 ≤ fMinusG x := (mem_validWeightPairs_iff.mp hG).2.1
  obtain ⟨hG0_ge, p₀, hp₀, hG0_eq, hG0_le⟩ :=
    exists_mem_eq_paramGamma0 hP0 hG hη hfPG hfMG
  obtain ⟨hG1_ge, q₀, hq₀, hG1_eq, hG1_le⟩ :=
    exists_mem_eq_paramGamma0 hP1 (validWeightPairs_swap hG) hη hfMG hfPG
  rw [← paramGamma1_eq_paramGamma0_swap] at hG1_ge hG1_eq hG1_le
  rw [gammaObj_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun p hp ↦ le_iInf₂ fun q hq ↦ ?_
    have hqM : 0 < distExpect q fMinusG :=
      lt_of_lt_of_le hη (const_le_distExpect_of_const_le (hP1.isProbDist hq) hfMG)
    have hpP : 0 < distExpect p fPlusG :=
      lt_of_lt_of_le hη (const_le_distExpect_of_const_le (hP0.isProbDist hp) hfPG)
    rw [gammaRatio_eq_ofReal (distExpect_nonneg (hP1.isProbDist hq).nonneg hfPG_nn) hqM hpP]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_mul_comm]
    exact mul_le_mul (hG1_le q hq) (hG0_le p hp) (by linarith)
      (div_nonneg (distExpect_nonneg (hP1.isProbDist hq).nonneg hfPG_nn) hqM.le)
  · calc
      (⨅ p ∈ P0, ⨅ q ∈ P1, gammaRatio fPlusG fMinusG p q)
        ≤ gammaRatio fPlusG fMinusG p₀ q₀ := (biInf_le _ hp₀).trans (biInf_le _ hq₀)
      _ = ENNReal.ofReal (paramGamma1 P1 fPlusG fMinusG * paramGamma0 P0 fPlusG fMinusG) := by
          have hq₀M : 0 < distExpect q₀ fMinusG :=
            lt_of_lt_of_le hη (const_le_distExpect_of_const_le (hP1.isProbDist hq₀) hfMG)
          have hp₀P : 0 < distExpect p₀ fPlusG :=
            lt_of_lt_of_le hη (const_le_distExpect_of_const_le (hP0.isProbDist hp₀) hfPG)
          rw [gammaRatio_eq_ofReal (distExpect_nonneg (hP1.isProbDist hq₀).nonneg hfPG_nn)
            hq₀M hp₀P, hG1_eq, hG0_eq, ← mul_div_mul_comm]

/-! ### Section 2: Finite-Horizon Filtered Probability Space and Martingale Criteria -/

/-- Discrete measurable space structure (`⊤`) on finite trajectory histories `History S X n`. -/
scoped instance instMeasurableSpaceHistory (S : ℕ) (X : Type*) (n : ℕ) :
    MeasurableSpace (History S X n) := ⊤

/-- Singleton sets of trajectory histories are measurable in the discrete measurable space. -/
scoped instance instMeasurableSingletonClassHistory (S : ℕ) (X : Type*) (n : ℕ) :
    MeasurableSingletonClass (History S X n) := ⟨fun _ ↦ trivial⟩

/-- The discrete measurable space on trajectory histories is a `DiscreteMeasurableSpace`. -/
scoped instance instDiscreteMeasurableSpaceHistory (S : ℕ) (X : Type*) (n : ℕ) :
    DiscreteMeasurableSpace (History S X n) := ⟨fun _ ↦ trivial⟩

private theorem historyInit_snd {S : ℕ} {X : Type*} {n : ℕ}
    (h : History S X (n + 1)) (i : Fin (n + 1)) :
    (historyInit h).2 i = h.2 i.castSucc := by
  obtain ⟨⟨h₀, x, t⟩, rfl⟩ := (historySuccEquiv S X n).surjective h
  simp

/-- Prefix truncation of a length-`N` history `ω : History S X N` to length `k ≤ N`, defined
iteratively via `historyInit`. -/
def historyTruncateLe {S : ℕ} {X : Type*} {k : ℕ} :
    ∀ {N : ℕ}, k ≤ N → History S X N → History S X k
  | 0, hk, ω => Nat.eq_zero_of_le_zero hk ▸ ω
  | _ + 1, hk, ω =>
      if h : k = _ + 1 then h ▸ ω
      else historyTruncateLe (Nat.le_of_lt_succ (lt_of_le_of_ne hk h)) (historyInit ω)

@[simp]
private theorem historyTruncateLe_refl {S : ℕ} {X : Type*} {N : ℕ} (ω : History S X N) :
    historyTruncateLe (le_refl N) ω = ω := by
  cases N <;> simp [historyTruncateLe]

private theorem historyTruncateLe_step {S : ℕ} {X : Type*} {k m : ℕ} (hk : k ≤ m)
    (ω : History S X (m + 1)) :
    historyTruncateLe (Nat.le_succ_of_le hk) ω = historyTruncateLe hk (historyInit ω) := by
  simp [historyTruncateLe, show k ≠ m + 1 by omega]

private theorem historyTruncateLe_historySnoc {S : ℕ} {X : Type*} {k m : ℕ} (hk : k ≤ m)
    (h₀ : History S X m) (x : X) (t : Fin S) :
    historyTruncateLe (Nat.le_succ_of_le hk) (historySnoc h₀ x t) = historyTruncateLe hk h₀ := by
  rw [historyTruncateLe_step hk, historyInit_historySnoc]

private theorem historyTruncateLe_trans {S : ℕ} {X : Type*} {j k N : ℕ}
    (hjk : j ≤ k) (hkN : k ≤ N) (ω : History S X N) :
    historyTruncateLe hjk (historyTruncateLe hkN ω) = historyTruncateLe (hjk.trans hkN) ω := by
  induction N, hkN using Nat.le_induction with
  | base => rw [historyTruncateLe_refl]
  | succ m hm ih => rw [historyTruncateLe_step hm, ih, ← historyTruncateLe_step (hjk.trans hm)]

private theorem historyTruncateLe_snd_last {S : ℕ} {X : Type*} {i N : ℕ}
    (hi : i ≤ N) (ω : History S X N) :
    (historyTruncateLe hi ω).2 (Fin.last i) = ω.2 ⟨i, Nat.lt_succ_of_le hi⟩ := by
  induction N, hi using Nat.le_induction with
  | base => rw [historyTruncateLe_refl]; rfl
  | succ m hm ih => rw [historyTruncateLe_step hm, ih, historyInit_snd]; rfl

/-- Prefix truncation of a length-`N` history `ω : History S X N` to time `min n N`. -/
def historyTruncate {S : ℕ} {X : Type*} (N n : ℕ) (ω : History S X N) :
    History S X (min n N) :=
  historyTruncateLe (Nat.min_le_right n N) ω

/-- The prefix filtration `(ℱ_n)_{n ∈ ℕ}` on `History S X N` generated by `historyTruncate N n`. -/
def historyFiltration (S : ℕ) (X : Type*) (N : ℕ) :
    Filtration ℕ (⊤ : MeasurableSpace (History S X N)) where
  seq n := MeasurableSpace.comap (historyTruncate N n) ⊤
  mono' m n hmn := by
    rintro _ ⟨T, _, rfl⟩
    refine ⟨historyTruncateLe (by omega : min m N ≤ min n N) ⁻¹' T, trivial, ?_⟩
    ext ω; simp [historyTruncate, historyTruncateLe_trans]
  le' _ _ _ := trivial

/-- The probability mass function on `History S X n` induced by `trajectoryProb D A n`. -/
noncomputable def historyPMF {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (n : ℕ) :
    PMF (History S X n) :=
  ⟨fun h ↦ ENNReal.ofReal (trajectoryProb D A n h), by
    rw [← ENNReal.ofReal_one, ← sum_trajectoryProb_eq_one D hP A n,
      ENNReal.ofReal_sum_of_nonneg fun h _ ↦ trajectoryProb_nonneg D hP A n h]
    exact hasSum_fintype _⟩

/-- The probability measure on `History S X N` induced by detector `D` and strategy `A`. -/
noncomputable def historyMeasure {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P) (N : ℕ) :
    Measure (History S X N) :=
  (historyPMF D hP A N).toMeasure

/-- The trajectory measure `historyMeasure D hP A N` is a probability measure. -/
instance instIsProbabilityMeasureHistoryMeasure {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X)
    (A : AdvStrategy S X P) (N : ℕ) :
    IsProbabilityMeasure (historyMeasure D hP A N) :=
  PMF.toMeasure.isProbabilityMeasure _

private theorem setIntegral_historyMeasure {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X)
    (A : AdvStrategy S X P) (N : ℕ) (s : Set (History S X N)) (g : History S X N → ℝ) :
    ∫ ω in s, g ω ∂(historyMeasure D hP A N) =
      ∑ ω : History S X N, trajectoryProb D A N ω * s.indicator g ω := by
  rw [← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [measureReal_def, historyMeasure,
    PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  change (ENNReal.ofReal (trajectoryProb D A N ω)).toReal • s.indicator g ω = _
  rw [ENNReal.toReal_ofReal (trajectoryProb_nonneg D hP A N ω), smul_eq_mul]

private theorem sum_trajectoryProb_historyTruncateLe {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P)
    {k N : ℕ} (hk : k ≤ N) (G : History S X k → ℝ) :
    (∑ ω : History S X N, trajectoryProb D A N ω * G (historyTruncateLe hk ω)) =
      ∑ h : History S X k, trajectoryProb D A k h * G h := by
  induction N, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [← Equiv.sum_comp (historySuccEquiv S X m), Fintype.sum_prod_type]
    refine (sum_congr rfl fun h₀ _ ↦ Fintype.sum_prod_type _).trans ?_
    simp only [historySuccEquiv_apply]
    have h_step : ∀ h₀ : History S X m,
        (∑ x : X, ∑ t : Fin S,
          trajectoryProb D A (m + 1) (historySnoc h₀ x t) *
            G (historyTruncateLe (Nat.le_succ_of_le hm) (historySnoc h₀ x t))) =
        trajectoryProb D A m h₀ * G (historyTruncateLe hm h₀) := fun h₀ ↦ by
      simp_rw [historyTruncateLe_historySnoc hm, ← sum_mul, sum_trajectoryProb_step D hP A m h₀]
    exact (sum_congr rfl fun h₀ _ ↦ h_step h₀).trans ih

private theorem sum_trajectoryProb_succ_eq {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (A : AdvStrategy S X P)
    (k : ℕ) (G : History S X (k + 1) → ℝ) :
    (∑ h : History S X (k + 1), trajectoryProb D A (k + 1) h * G h) =
      ∑ h₀ : History S X k, trajectoryProb D A k h₀ *
        (∑ x : X, ∑ t : Fin S,
          A.chooseDist k h₀ x * D.trans (h₀.2 (Fin.last k)) x t *
            G (historySnoc h₀ x t)) := by
  rw [← Equiv.sum_comp (historySuccEquiv S X k), Fintype.sum_prod_type]
  refine sum_congr rfl fun h₀ _ ↦ (Fintype.sum_prod_type _).trans ?_
  simp only [historySuccEquiv_apply, trajectoryProb_historySnoc, mul_assoc, ← mul_sum]

private theorem sum_trajectoryProb_zero_mul {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (A : AdvStrategy S X P) (G : History S X 0 → ℝ) :
    (∑ h : History S X 0, trajectoryProb D A 0 h * G h) =
      G ((Fin.elim0, fun _ ↦ D.init) : History S X 0) := by
  let e : History S X 0 ≃ Fin S :=
    ⟨fun h ↦ h.2 0, fun s ↦ (Fin.elim0, fun _ ↦ s), fun ⟨_, _⟩ ↦
      Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ by fin_cases i; rfl), fun _ ↦ rfl⟩
  rw [← Equiv.sum_comp e.symm]; simp [e]

/-- Expected value of a state function `g : Fin S → ℝ` at time `n` equals
`∑ s : Fin S, stateProb D A n s * g s`. -/
theorem sum_trajectoryProb_state_fun {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (A : AdvStrategy S X P) (n : ℕ) (g : Fin S → ℝ) :
    (∑ h : History S X n, trajectoryProb D A n h * g (h.2 (Fin.last n))) =
      ∑ s : Fin S, stateProb D A n s * g s := by
  simp_rw [stateProb_def, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun h _ ↦ by simp

private theorem stronglyAdapted_historyTruncate {S : ℕ} {X : Type*} (N : ℕ)
    (F : ∀ n, History S X n → ℝ) :
    StronglyAdapted (historyFiltration S X N)
      (fun n ω ↦ F (min n N) (historyTruncate N n ω)) :=
  fun n ↦ Measurable.stronglyMeasurable fun U _ ↦ ⟨F (min n N) ⁻¹' U, trivial, rfl⟩

private theorem setIntegral_historyTruncateLe_le_succ {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P)
    {k N : ℕ} (hk : k + 1 ≤ N) (F : ∀ n, History S X n → ℝ)
    (h_drift : ∀ (h₀ : History S X k),
      0 ≤ ∑ x : X, ∑ t : Fin S,
        A.chooseDist k h₀ x * D.trans (h₀.2 (Fin.last k)) x t *
          (F (k + 1) (historySnoc h₀ x t) - F k h₀))
    (T : Set (History S X k)) :
    ∫ ω in historyTruncateLe (Nat.le_of_succ_le hk) ⁻¹' T,
        F k (historyTruncateLe (Nat.le_of_succ_le hk) ω) ∂(historyMeasure D hP A N) ≤
      ∫ ω in historyTruncateLe (Nat.le_of_succ_le hk) ⁻¹' T,
        F (k + 1) (historyTruncateLe hk ω) ∂(historyMeasure D hP A N) := by
  rw [setIntegral_historyMeasure, setIntegral_historyMeasure]
  have h_init_trunc : ∀ ω : History S X N,
      historyTruncateLe (Nat.le_of_succ_le hk) ω = historyInit (historyTruncateLe hk ω) :=
    fun ω ↦ by
      rw [← historyTruncateLe_trans (Nat.le_succ k) hk, historyTruncateLe_step (le_refl k),
        historyTruncateLe_refl]
  have h_ind1 : ∀ ω : History S X N,
      (historyTruncateLe (Nat.le_of_succ_le hk) ⁻¹' T).indicator
        (fun ω' ↦ F k (historyTruncateLe (Nat.le_of_succ_le hk) ω')) ω =
      T.indicator (F k) (historyTruncateLe (Nat.le_of_succ_le hk) ω) := fun _ ↦ rfl
  have h_ind2 : ∀ ω : History S X N,
      (historyTruncateLe (Nat.le_of_succ_le hk) ⁻¹' T).indicator
        (fun ω' ↦ F (k + 1) (historyTruncateLe hk ω')) ω =
      (historyInit ⁻¹' T).indicator (F (k + 1)) (historyTruncateLe hk ω) := fun ω ↦ by
    by_cases hω : historyTruncateLe (Nat.le_of_succ_le hk) ω ∈ T <;>
      simp [Set.indicator, hω, ← h_init_trunc ω]
  simp_rw [h_ind1, h_ind2, sum_trajectoryProb_historyTruncateLe D hP A (Nat.le_of_succ_le hk),
    sum_trajectoryProb_historyTruncateLe D hP A hk, sum_trajectoryProb_succ_eq]
  refine sum_le_sum fun h₀ _ ↦ mul_le_mul_of_nonneg_left ?_ (trajectoryProb_nonneg D hP A k h₀)
  have h_ind_snoc :
      (∑ x : X, ∑ t : Fin S,
        A.chooseDist k h₀ x * D.trans (h₀.2 (Fin.last k)) x t *
          (historyInit ⁻¹' T).indicator (F (k + 1)) (historySnoc h₀ x t)) =
      T.indicator (fun h₀' ↦ ∑ x : X, ∑ t : Fin S,
        A.chooseDist k h₀' x * D.trans (h₀'.2 (Fin.last k)) x t *
          F (k + 1) (historySnoc h₀' x t)) h₀ := by
    by_cases hT : h₀ ∈ T <;> simp [Set.indicator, hT]
  rw [h_ind_snoc]; refine Set.indicator_le_indicator ?_
  have hp : IsProbDist (A.chooseDist k h₀) := hP (A.chooseDist_mem k h₀)
  have h_const :
      (∑ x : X, ∑ t : Fin S,
        A.chooseDist k h₀ x * D.trans (h₀.2 (Fin.last k)) x t * F k h₀) = F k h₀ := by
    simp_rw [← sum_mul, ← mul_sum, D.trans_sum_eq_one, mul_one, hp.sum_eq_one, one_mul]
  have hd := h_drift h₀; simp_rw [mul_sub, sum_sub_distrib, h_const, sub_nonneg] at hd; exact hd

private theorem historyTruncate_eval_of_le {S : ℕ} {X : Type*} {N n : ℕ} (hN : N ≤ n)
    (F : ∀ k, History S X k → ℝ) (ω : History S X N) :
    F (min n N) (historyTruncate N n ω) = F N ω := by
  unfold historyTruncate
  have h_eq : ∀ (k : ℕ) (hk : k ≤ N), k = N → F k (historyTruncateLe hk ω) = F N ω := by
    rintro _ hk rfl; rw [historyTruncateLe_refl]
  exact h_eq (min n N) (Nat.min_le_right n N) (Nat.min_eq_right hN)

private theorem historyTruncate_eval_of_lt {S : ℕ} {X : Type*} {N n : ℕ} (hn : n < N)
    (F : ∀ k, History S X k → ℝ) (ω : History S X N) :
    F (min n N) (historyTruncate N n ω) = F n (historyTruncateLe hn.le ω) := by
  unfold historyTruncate
  have h_eq : ∀ (k : ℕ) (hk : k ≤ N), k = n →
      F k (historyTruncateLe hk ω) = F n (historyTruncateLe hn.le ω) := by rintro _ _ rfl; rfl
  exact h_eq (min n N) (Nat.min_le_right n N) (Nat.min_eq_left hn.le)

private theorem neg_one_step_drift {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P : Set (X → ℝ)} (A : AdvStrategy S X P) (F : ∀ n, History S X n → ℝ) (n : ℕ)
    (h₀ : History S X n)
    (hd : ∑ x : X, ∑ t : Fin S,
      A.chooseDist n h₀ x * D.trans (h₀.2 (Fin.last n)) x t *
        (F (n + 1) (historySnoc h₀ x t) - F n h₀) ≤ 0) :
    0 ≤ ∑ x : X, ∑ t : Fin S,
      A.chooseDist n h₀ x * D.trans (h₀.2 (Fin.last n)) x t *
        (-F (n + 1) (historySnoc h₀ x t) - -F n h₀) := by
  have h_eq :
      (∑ x : X, ∑ t : Fin S,
        A.chooseDist n h₀ x * D.trans (h₀.2 (Fin.last n)) x t *
          (-F (n + 1) (historySnoc h₀ x t) - -F n h₀)) =
      -(∑ x : X, ∑ t : Fin S,
        A.chooseDist n h₀ x * D.trans (h₀.2 (Fin.last n)) x t *
          (F (n + 1) (historySnoc h₀ x t) - F n h₀)) := by
    simp_rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [h_eq]; linarith

/-- General submartingale criterion for a finite-horizon truncated process on `History S X N` from
non-negative one-step conditional drift. -/
theorem submartingale_of_one_step_drift_nonneg {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P)
    (N : ℕ) (F : ∀ n, History S X n → ℝ)
    (h_drift : ∀ n (h₀ : History S X n),
      0 ≤ ∑ x : X, ∑ t : Fin S,
        A.chooseDist n h₀ x * D.trans (h₀.2 (Fin.last n)) x t *
          (F (n + 1) (historySnoc h₀ x t) - F n h₀)) :
    Submartingale (fun n ω ↦ F (min n N) (historyTruncate N n ω))
      (historyFiltration S X N) (historyMeasure D hP A N) := by
  refine submartingale_of_setIntegral_le_succ (stronglyAdapted_historyTruncate N F)
    (fun _ ↦ Integrable.of_finite) fun n s hs ↦ ?_
  by_cases hn : n < N
  · rcases hs with ⟨T, _, rfl⟩
    have h_pre : ∀ (k : ℕ) (hk : k ≤ N) (T₀ : Set (History S X k)) (hkn : k = n),
        historyTruncateLe hk ⁻¹' T₀ = historyTruncateLe hn.le ⁻¹' (hkn ▸ T₀) := by
      rintro _ _ _ rfl; rfl
    have hs_eq : historyTruncate N n ⁻¹' T =
        historyTruncateLe (Nat.le_of_succ_le hn) ⁻¹' (Nat.min_eq_left hn.le ▸ T) :=
      h_pre (min n N) (Nat.min_le_right n N) T (Nat.min_eq_left hn.le)
    have h2 : ∀ ω, F (min (n + 1) N) (historyTruncate N (n + 1) ω) =
        F (n + 1) (historyTruncateLe hn ω) := fun ω ↦ by
      unfold historyTruncate
      have h_eq : ∀ (k : ℕ) (hk : k ≤ N), k = n + 1 →
          F k (historyTruncateLe hk ω) = F (n + 1) (historyTruncateLe hn ω) := by
        rintro _ _ rfl; rfl
      exact h_eq (min (n + 1) N) (Nat.min_le_right (n + 1) N) (Nat.min_eq_left hn)
    simp_rw [historyTruncate_eval_of_lt hn F, h2, hs_eq]
    exact setIntegral_historyTruncateLe_le_succ D hP A hn F (h_drift n) _
  · have hN : N ≤ n := Nat.le_of_not_lt hn
    simp_rw [historyTruncate_eval_of_le hN F, historyTruncate_eval_of_le (Nat.le_succ_of_le hN) F]
    exact le_rfl

/-- General supermartingale criterion for a finite-horizon truncated process on `History S X N` from
non-positive one-step conditional drift. -/
theorem supermartingale_of_one_step_drift_nonpos {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P)
    (N : ℕ) (F : ∀ n, History S X n → ℝ)
    (h_drift : ∀ n (h₀ : History S X n),
      ∑ x : X, ∑ t : Fin S,
        A.chooseDist n h₀ x * D.trans (h₀.2 (Fin.last n)) x t *
          (F (n + 1) (historySnoc h₀ x t) - F n h₀) ≤ 0) :
    Supermartingale (fun n ω ↦ F (min n N) (historyTruncate N n ω))
      (historyFiltration S X N) (historyMeasure D hP A N) := by
  rw [← neg_neg (fun n ω ↦ F (min n N) (historyTruncate N n ω))]
  exact (submartingale_of_one_step_drift_nonneg D hP A N (fun n h ↦ -F n h)
    fun n h₀ ↦ neg_one_step_drift D A F n h₀ (h_drift n h₀)).neg

/-- Global expectation monotonicity `𝔼[F_0] ≤ 𝔼[F_n]` for a process with non-negative one-step
conditional drift. -/
theorem sum_trajectoryProb_zero_le_of_drift_nonneg {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P)
    (F : ∀ n, History S X n → ℝ)
    (h_drift : ∀ n (h₀ : History S X n),
      0 ≤ ∑ x : X, ∑ t : Fin S,
        A.chooseDist n h₀ x * D.trans (h₀.2 (Fin.last n)) x t *
          (F (n + 1) (historySnoc h₀ x t) - F n h₀)) (n : ℕ) :
    F 0 ((Fin.elim0, fun _ ↦ D.init) : History S X 0) ≤
      ∑ h : History S X n, trajectoryProb D A n h * F n h := by
  rw [← sum_trajectoryProb_zero_mul D A (F 0)]
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    refine ih.trans ?_
    have hstep := setIntegral_historyTruncateLe_le_succ D hP A (le_refl (k + 1)) F
      (h_drift k) Set.univ
    rw [Set.preimage_univ, setIntegral_historyMeasure, setIntegral_historyMeasure] at hstep
    simp_rw [Set.indicator_univ, historyTruncateLe_refl] at hstep
    rwa [sum_trajectoryProb_historyTruncateLe D hP A (Nat.le_succ k) (F k)] at hstep

/-- Global expectation monotonicity `𝔼[F_n] ≤ 𝔼[F_0]` for a process with non-positive one-step
conditional drift. -/
theorem sum_trajectoryProb_le_zero_of_drift_nonpos {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P)
    (F : ∀ n, History S X n → ℝ)
    (h_drift : ∀ n (h₀ : History S X n),
      ∑ x : X, ∑ t : Fin S,
        A.chooseDist n h₀ x * D.trans (h₀.2 (Fin.last n)) x t *
          (F (n + 1) (historySnoc h₀ x t) - F n h₀) ≤ 0) (n : ℕ) :
    (∑ h : History S X n, trajectoryProb D A n h * F n h) ≤
      F 0 ((Fin.elim0, fun _ ↦ D.init) : History S X 0) := by
  have hneg := sum_trajectoryProb_zero_le_of_drift_nonneg D hP A (fun k h ↦ -F k h)
    (fun k h₀ ↦ neg_one_step_drift D A F k h₀ (h_drift k h₀)) n
  simp_rw [mul_neg, sum_neg_distrib, neg_le_neg_iff] at hneg; exact hneg

/-- Cumulative sum `∑_{i=1}^n term(R_i)` along a trajectory history `h : History S X n`. -/
def cumulativeStateSum {S : ℕ} {X : Type*} (term : Fin S → ℝ) (n : ℕ) (h : History S X n) : ℝ :=
  ∑ i ∈ Icc 1 n, if hᵢ : i < n + 1 then term (h.2 ⟨i, hᵢ⟩) else 0

@[simp]
theorem cumulativeStateSum_zero {S : ℕ} {X : Type*} (term : Fin S → ℝ) (h : History S X 0) :
    cumulativeStateSum term 0 h = 0 := by simp [cumulativeStateSum]

/-- Extending a history by `(x, t)` increments `cumulativeStateSum term` by `term t`. -/
theorem cumulativeStateSum_historySnoc {S : ℕ} {X : Type*} (term : Fin S → ℝ) (n : ℕ)
    (h₀ : History S X n) (x : X) (t : Fin S) :
    cumulativeStateSum term (n + 1) (historySnoc h₀ x t) =
      cumulativeStateSum term n h₀ + term t := by
  unfold cumulativeStateSum
  have h_Icc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [h_Icc, sum_insert (show n + 1 ∉ Icc 1 n by simp only [mem_Icc]; omega)]
  have h_prev :
      (∑ i ∈ Icc 1 n,
        if hᵢ : i < n + 1 + 1 then term ((historySnoc h₀ x t).2 ⟨i, hᵢ⟩) else 0) =
      ∑ i ∈ Icc 1 n, if hᵢ : i < n + 1 then term (h₀.2 ⟨i, hᵢ⟩) else 0 :=
    sum_congr rfl fun i hi ↦ by
      have hi_lt : i < n + 1 := by simp only [mem_Icc] at hi; omega
      simp only [show i < n + 1 + 1 by omega, hi_lt, ↓reduceDIte]
      exact congrArg term (historySnoc_snd_castSucc h₀ x t ⟨i, hi_lt⟩)
  have h_last : n + 1 < n + 1 + 1 := Nat.lt_succ_self (n + 1)
  simp only [h_last, ↓reduceDIte]
  rw [show (⟨n + 1, h_last⟩ : Fin (n + 1 + 1)) = Fin.last (n + 1) from rfl,
    historySnoc_snd_last, h_prev, add_comm]

/-- Time-averaged expectation of `cumulativeStateSum term n` equals the Cesàro state expectation
`∑ s : Fin S, cesaroStateProb D A n s * term s`. -/
theorem cesaro_expect_cumulativeStateSum {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (hP : P ⊆ probSimplex X) (A : AdvStrategy S X P)
    (term : Fin S → ℝ) (n : ℕ) :
    (1 / (n : ℝ)) * (∑ h : History S X n, trajectoryProb D A n h * cumulativeStateSum term n h) =
      ∑ s : Fin S, cesaroStateProb D A n s * term s := by
  have h_step : ∀ i ∈ Icc 1 n,
      (∑ h : History S X n,
        trajectoryProb D A n h * (if hᵢ : i < n + 1 then term (h.2 ⟨i, hᵢ⟩) else 0)) =
      ∑ s : Fin S, stateProb D A i s * term s := fun i hi ↦ by
    have hi_le : i ≤ n := (mem_Icc.mp hi).2
    have h_trunc : ∀ h : History S X n,
        (if hᵢ : i < n + 1 then term (h.2 ⟨i, hᵢ⟩) else 0) =
        (fun h' : History S X i ↦ term (h'.2 (Fin.last i))) (historyTruncateLe hi_le h) :=
      fun h ↦ by
        simp only [Nat.lt_succ_of_le hi_le, ↓reduceDIte]
        exact (congrArg term (historyTruncateLe_snd_last hi_le h)).symm
    simp_rw [h_trunc]
    rw [sum_trajectoryProb_historyTruncateLe D hP A hi_le
        (fun h' : History S X i ↦ term (h'.2 (Fin.last i))),
      sum_trajectoryProb_state_fun D A i term]
  have h_inner :
      (∑ h : History S X n, trajectoryProb D A n h * cumulativeStateSum term n h) =
      ∑ i ∈ Icc 1 n, ∑ s : Fin S, stateProb D A i s * term s := by
    unfold cumulativeStateSum; simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl h_step
  rw [h_inner, sum_comm, mul_sum]
  exact sum_congr rfl fun s _ ↦ by rw [cesaroStateProb_def, ← sum_mul, mul_assoc]

/-! ### Section 3: Submartingale Potential `V` and End-State Balance Ratio (`H = 0`) -/

/-- State potential `V : Fin S → ℝ` for the end-state balance submartingale `M_n = M̃_n - V(R_n)`,
using the finite geometric sum `∑ j ∈ range s.val, γ₀ ^ j` so it is well-defined for all `γ₀`
including `γ₀ = 1`. -/
noncomputable def potentialV (S : ℕ) (δ κ C0 γ0 ρ0Plus : ℝ) (s : Fin S) : ℝ :=
  if s.val = 0 then 1
  else if s.val = S - 1 then
    (1 / (δ * ρ0Plus)) * (∑ j ∈ range (S - 1), γ0 ^ j) - κ * C0 * γ0 ^ (S - 2)
  else (1 / (δ * ρ0Plus)) * (∑ j ∈ range s.val, γ0 ^ j)

/-- When `γ₀ ≠ 1`, the geometric sum in `potentialV` at an internal state coincides with
`(γ₀ ^ s.val - 1) / (γ₀ - 1)`. -/
theorem potentialV_internal_eq_geom_div {S : ℕ} (δ κ C0 γ0 ρ0Plus : ℝ) (hγ0 : γ0 ≠ 1)
    (s : Fin S) (hs0 : s.val ≠ 0) (hsS : s.val ≠ S - 1) :
    potentialV S δ κ C0 γ0 ρ0Plus s =
      (1 / (δ * ρ0Plus)) * ((γ0 ^ s.val - 1) / (γ0 - 1)) := by
  unfold potentialV; simp only [hs0, hsS, ↓reduceIte, geom_sum_eq hγ0]

/-- Single-step indicator reward in `M̃_n` upon entering state `t`. -/
noncomputable def tildeMTerm (S : ℕ) (κ C0 γ0 : ℝ) (t : Fin S) : ℝ :=
  (if t.val = 0 then (1 : ℝ) else 0) -
    κ * C0 * γ0 ^ (S - 2) * (if t.val = S - 1 then (1 : ℝ) else 0)

/-- Uncorrected end-state balance process
`M̃_n = ∑_{i=1}^n (1_{R_i = 1} - κ C₀ γ₀^{S-2} 1_{R_i = S})`. -/
noncomputable def tildeM (S : ℕ) {X : Type*} (κ C0 γ0 : ℝ) (n : ℕ) (h : History S X n) : ℝ :=
  cumulativeStateSum (tildeMTerm S κ C0 γ0) n h

/-- Corrected end-state balance process `M_n = M̃_n - V(R_n)`. -/
noncomputable def processM (S : ℕ) {X : Type*} (δ κ C0 γ0 ρ0Plus : ℝ) (n : ℕ)
    (h : History S X n) : ℝ :=
  tildeM S κ C0 γ0 n h - potentialV S δ κ C0 γ0 ρ0Plus (h.2 (Fin.last n))

/-- Single-step increment `M_{n+1} - M_n` upon transitioning from state `s` to state `t`. -/
noncomputable def stepIncrementM (S : ℕ) (δ κ C0 γ0 ρ0Plus : ℝ) (s t : Fin S) : ℝ :=
  tildeMTerm S κ C0 γ0 t - potentialV S δ κ C0 γ0 ρ0Plus t + potentialV S δ κ C0 γ0 ρ0Plus s

/-- Extending a history `h₀` by `(x, t)` changes `processM` by `stepIncrementM`. -/
theorem processM_historySnoc_sub {S : ℕ} {X : Type*} (δ κ C0 γ0 ρ0Plus : ℝ) (n : ℕ)
    (h₀ : History S X n) (x : X) (t : Fin S) :
    processM S δ κ C0 γ0 ρ0Plus (n + 1) (historySnoc h₀ x t) -
      processM S δ κ C0 γ0 ρ0Plus n h₀ =
      stepIncrementM S δ κ C0 γ0 ρ0Plus (h₀.2 (Fin.last n)) t := by
  unfold processM tildeM stepIncrementM
  rw [cumulativeStateSum_historySnoc, historySnoc_snd_last]; ring

private theorem stepIncrementM_values {S : ℕ} (hS : 3 ≤ S) (δ κ C0 γ0 ρ0Plus : ℝ) (s t : Fin S) :
    (s.val = 0 ∧ t.val = 0 → stepIncrementM S δ κ C0 γ0 ρ0Plus s t = 1) ∧
    (s.val = 0 ∧ t.val = 1 → stepIncrementM S δ κ C0 γ0 ρ0Plus s t = 1 - 1 / (δ * ρ0Plus)) ∧
    (s.val = S - 1 ∧ t.val = S - 1 →
      stepIncrementM S δ κ C0 γ0 ρ0Plus s t = -(κ * C0 * γ0 ^ (S - 2))) ∧
    (s.val = S - 1 ∧ t.val = S - 2 →
      stepIncrementM S δ κ C0 γ0 ρ0Plus s t =
        (1 / (δ * ρ0Plus)) * γ0 ^ (S - 2) - κ * C0 * γ0 ^ (S - 2)) ∧
    (0 < s.val ∧ s.val < S - 1 ∧ t.val = s.val → stepIncrementM S δ κ C0 γ0 ρ0Plus s t = 0) ∧
    (0 < s.val ∧ s.val < S - 1 ∧ t.val = s.val - 1 →
      stepIncrementM S δ κ C0 γ0 ρ0Plus s t = (1 / (δ * ρ0Plus)) * γ0 ^ (s.val - 1)) ∧
    (0 < s.val ∧ s.val < S - 1 ∧ t.val = s.val + 1 →
      stepIncrementM S δ κ C0 γ0 ρ0Plus s t = -((1 / (δ * ρ0Plus)) * γ0 ^ s.val)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hs, ht⟩; unfold stepIncrementM tildeMTerm potentialV
    split_ifs <;> first | omega | ring
  · rintro ⟨hs, ht⟩; unfold stepIncrementM tildeMTerm potentialV
    split_ifs <;> first | omega | (rw [ht, sum_range_one, pow_zero]; ring)
  · rintro ⟨hs, ht⟩; unfold stepIncrementM tildeMTerm potentialV
    split_ifs <;> first | omega | ring
  · rintro ⟨hs, ht⟩; have h_range : S - 1 = (S - 2) + 1 := by omega
    unfold stepIncrementM tildeMTerm potentialV
    split_ifs <;> first | omega | (rw [ht, h_range, sum_range_succ]; ring)
  · rintro ⟨hs0, hsS, ht⟩; unfold stepIncrementM tildeMTerm potentialV
    split_ifs <;> first | omega | (rw [ht]; ring)
  · rintro ⟨hs0, hsS, ht⟩; unfold stepIncrementM tildeMTerm potentialV; split_ifs
    all_goals try omega
    · rw [show s.val = 1 by omega, Nat.sub_self, sum_range_one, pow_zero]; ring
    · rw [show s.val = t.val + 1 by omega, Nat.add_sub_cancel, sum_range_succ]; ring
  · rintro ⟨hs0, hsS, ht⟩; unfold stepIncrementM tildeMTerm potentialV; split_ifs
    all_goals try omega
    · rw [show S - 1 = s.val + 1 by omega, sum_range_succ]; ring
    · rw [ht, sum_range_succ]; ring

/-- One-step conditional expectation of `processM` is non-negative under any `H = 0`
strategy `A`. -/
theorem one_step_drift_processM_nonneg {S : ℕ} (hS : 3 ≤ S) {X : Type*} [Fintype X]
    {P0 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) {fPlusC fMinusC fPlusG fMinusG : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {δ κ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1)
    (hρ0_pos : 0 < rho0Plus P0 fPlusC) (init : Fin S)
    (A : AdvStrategy S X P0) (n : ℕ) (h₀ : History S X n) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_nonneg hκδ_le init
    let C0 := paramC0 P0 fPlusC fMinusC
    let γ0 := paramGamma0 P0 fPlusG fMinusG
    let ρ0Plus := rho0Plus P0 fPlusC
    0 ≤ ∑ x : X, ∑ t : Fin S,
      A.chooseDist n h₀ x * D.trans (h₀.2 (Fin.last n)) x t *
        (processM S δ κ C0 γ0 ρ0Plus (n + 1) (historySnoc h₀ x t) -
          processM S δ κ C0 γ0 ρ0Plus n h₀) := by
  intro D C0 γ0 ρ0Plus
  let s := h₀.2 (Fin.last n); let p := A.chooseDist n h₀
  have hp_mem : p ∈ P0 := A.chooseDist_mem n h₀
  have hp_prob : IsProbDist p := hP0.isProbDist hp_mem
  have hγ0_nn : 0 ≤ γ0 := paramGamma0_nonneg hP0.subset_probSimplex hG
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'; have hρ0_ne : ρ0Plus ≠ 0 := hρ0_pos.ne'
  have h_vals := stepIncrementM_values hS δ κ C0 γ0 ρ0Plus s
  simp_rw [processM_historySnoc_sub]
  change 0 ≤ ∑ x : X, ∑ t : Fin S,
    p x * achievabilityTrans S fPlusC fMinusC fPlusG fMinusG δ κ s x t *
      stepIncrementM S δ κ C0 γ0 ρ0Plus s t
  rw [sum_chooseDist_achievabilityTrans_mul hS p fPlusC fMinusC fPlusG fMinusG hp_prob δ κ s]
  by_cases hs0 : s.val = 0
  · simp only [hs0, ↓reduceDIte]
    rw [(h_vals ⟨1, by omega⟩).2.1 ⟨hs0, rfl⟩, (h_vals ⟨0, by omega⟩).1 ⟨hs0, rfl⟩]
    have h_eq :
        δ * distExpect p fPlusC * (1 - 1 / (δ * ρ0Plus)) + (1 - δ * distExpect p fPlusC) * 1 =
        (ρ0Plus - distExpect p fPlusC) / ρ0Plus := by field_simp; ring
    rw [h_eq]
    exact div_nonneg (sub_nonneg.mpr (distExpect_le_rho0Plus hP0.subset_probSimplex hC hp_mem))
      hρ0_pos.le
  · simp only [hs0, ↓reduceDIte]
    by_cases hsS : s.val = S - 1
    · simp only [hsS, ↓reduceDIte]
      rw [(h_vals ⟨S - 2, by omega⟩).2.2.2.1 ⟨hsS, rfl⟩,
        (h_vals ⟨S - 1, by omega⟩).2.2.1 ⟨hsS, rfl⟩]
      have h_eq :
          κ * δ * distExpect p fMinusC *
            ((1 / (δ * ρ0Plus)) * γ0 ^ (S - 2) - κ * C0 * γ0 ^ (S - 2)) +
          (1 - κ * δ * distExpect p fMinusC) * (-(κ * C0 * γ0 ^ (S - 2))) =
          (κ * γ0 ^ (S - 2) / ρ0Plus) * (distExpect p fMinusC - C0 * ρ0Plus) := by field_simp; ring
      rw [h_eq]
      exact mul_nonneg (div_nonneg (mul_nonneg hκ_nonneg (pow_nonneg hγ0_nn _)) hρ0_pos.le)
        (sub_nonneg.mpr (paramC0_mul_rho0Plus_le hP0 hC hp_mem))
    · simp only [hsS, ↓reduceDIte]
      have hs_int : 0 < s.val ∧ s.val < S - 1 := ⟨by omega, by omega⟩
      rw [(h_vals ⟨s.val + 1, by have := s.isLt; omega⟩).2.2.2.2.2.2 ⟨hs_int.1, hs_int.2, rfl⟩,
        (h_vals ⟨s.val - 1, by have := s.isLt; omega⟩).2.2.2.2.2.1 ⟨hs_int.1, hs_int.2, rfl⟩,
        (h_vals s).2.2.2.2.1 ⟨hs_int.1, hs_int.2, rfl⟩]
      have hs_pow : γ0 ^ s.val = γ0 ^ (s.val - 1) * γ0 := by
        conv_lhs => rw [show s.val = (s.val - 1) + 1 by omega, pow_succ]
      have h_eq :
          distExpect p fPlusG * (-((1 / (δ * ρ0Plus)) * γ0 ^ s.val)) +
          distExpect p fMinusG * ((1 / (δ * ρ0Plus)) * γ0 ^ (s.val - 1)) +
          (1 - distExpect p fPlusG - distExpect p fMinusG) * 0 =
          ((1 / (δ * ρ0Plus)) * γ0 ^ (s.val - 1)) *
            (distExpect p fMinusG - γ0 * distExpect p fPlusG) := by rw [hs_pow]; ring
      rw [h_eq]
      exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hγ0_nn _))
        (sub_nonneg.mpr (paramGamma0_mul_distExpect_le hP0.subset_probSimplex hG hp_mem))

/-- Under `H = 0`, the corrected end-state balance process `M_n = M̃_n - V(R_n)` is a
submartingale on every finite horizon `N`. -/
theorem submartingale_processM {S : ℕ} (hS : 3 ≤ S) {X : Type*} [Fintype X]
    {P0 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) {fPlusC fMinusC fPlusG fMinusG : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {δ κ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1)
    (hρ0_pos : 0 < rho0Plus P0 fPlusC) (init : Fin S) (A : AdvStrategy S X P0) (N : ℕ) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_nonneg hκδ_le init
    let C0 := paramC0 P0 fPlusC fMinusC; let γ0 := paramGamma0 P0 fPlusG fMinusG
    let ρ0Plus := rho0Plus P0 fPlusC
    Submartingale
      (fun n ω ↦ processM S δ κ C0 γ0 ρ0Plus (min n N) (historyTruncate N n ω))
      (historyFiltration S X N) (historyMeasure D hP0.subset_probSimplex A N) :=
  submartingale_of_one_step_drift_nonneg _ hP0.subset_probSimplex A N _
    (one_step_drift_processM_nonneg hS hP0 hC hG hδ_pos hδ_le hκ_nonneg hκδ_le hρ0_pos init A)

/-- Finite-horizon Cesàro end-state balance bound under `H = 0`:
`κ * C₀ * γ₀^{S-2} * cesaroStateProb (S-1) - cesaroStateProb 0` is bounded above by the potential
variation `(V(init) - ∑_s stateProb n s * V(s)) / n`. -/
theorem cesaroStateProb_zero_ge_ratio {S : ℕ} (hS : 3 ≤ S) {X : Type*} [Fintype X]
    {P0 : Set (X → ℝ)} (hP0 : IsHypothesisSet P0) {fPlusC fMinusC fPlusG fMinusG : X → ℝ}
    (hC : (fPlusC, fMinusC) ∈ validWeightPairs X) (hG : (fPlusG, fMinusG) ∈ validWeightPairs X)
    {δ κ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hκ_nonneg : 0 ≤ κ) (hκδ_le : κ * δ ≤ 1)
    (hρ0_pos : 0 < rho0Plus P0 fPlusC) (init : Fin S) (A : AdvStrategy S X P0) (n : ℕ) :
    let D := achievabilityDetector S hS fPlusC fMinusC fPlusG fMinusG hC hG δ κ
      hδ_pos.le hδ_le hκ_nonneg hκδ_le init
    let C0 := paramC0 P0 fPlusC fMinusC; let γ0 := paramGamma0 P0 fPlusG fMinusG
    let ρ0Plus := rho0Plus P0 fPlusC
    κ * C0 * γ0 ^ (S - 2) * cesaroStateProb D A n ⟨S - 1, by omega⟩ -
      (potentialV S δ κ C0 γ0 ρ0Plus init -
        ∑ s : Fin S, stateProb D A n s * potentialV S δ κ C0 γ0 ρ0Plus s) / (n : ℝ) ≤
      cesaroStateProb D A n ⟨0, by omega⟩ := by
  intro D C0 γ0 ρ0Plus
  let s0 : Fin S := ⟨0, by omega⟩; let sLast : Fin S := ⟨S - 1, by omega⟩
  change κ * C0 * γ0 ^ (S - 2) * cesaroStateProb D A n sLast -
      (potentialV S δ κ C0 γ0 ρ0Plus init -
        ∑ s : Fin S, stateProb D A n s * potentialV S δ κ C0 γ0 ρ0Plus s) / (n : ℝ) ≤
      cesaroStateProb D A n s0
  have h_global := sum_trajectoryProb_zero_le_of_drift_nonneg D hP0.subset_probSimplex A
    (processM S δ κ C0 γ0 ρ0Plus)
    (one_step_drift_processM_nonneg hS hP0 hC hG hδ_pos hδ_le hκ_nonneg hκδ_le hρ0_pos init A) n
  have h0 : processM S δ κ C0 γ0 ρ0Plus 0 ((Fin.elim0, fun _ ↦ D.init) : History S X 0) =
      -potentialV S δ κ C0 γ0 ρ0Plus init := by unfold processM tildeM; simp [D]
  have hn :
      (∑ h : History S X n, trajectoryProb D A n h * processM S δ κ C0 γ0 ρ0Plus n h) =
      (∑ h : History S X n, trajectoryProb D A n h * tildeM S κ C0 γ0 n h) -
        ∑ s : Fin S, stateProb D A n s * potentialV S δ κ C0 γ0 ρ0Plus s := by
    unfold processM; simp_rw [mul_sub, sum_sub_distrib, sum_trajectoryProb_state_fun]
  rw [h0, hn] at h_global
  have h_div :
      0 ≤ (1 / (n : ℝ)) * (∑ h : History S X n, trajectoryProb D A n h * tildeM S κ C0 γ0 n h) +
        (potentialV S δ κ C0 γ0 ρ0Plus init -
          ∑ s : Fin S, stateProb D A n s * potentialV S δ κ C0 γ0 ρ0Plus s) / (n : ℝ) := by
    have h1 := mul_nonneg (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity) (sub_nonneg.mpr h_global)
    have h2 : (1 / (n : ℝ)) *
        (((∑ h : History S X n, trajectoryProb D A n h * tildeM S κ C0 γ0 n h) -
          ∑ s : Fin S, stateProb D A n s * potentialV S δ κ C0 γ0 ρ0Plus s) -
          -potentialV S δ κ C0 γ0 ρ0Plus init) =
        (1 / (n : ℝ)) * (∑ h : History S X n, trajectoryProb D A n h * tildeM S κ C0 γ0 n h) +
          (potentialV S δ κ C0 γ0 ρ0Plus init -
            ∑ s : Fin S, stateProb D A n s * potentialV S δ κ C0 γ0 ρ0Plus s) / (n : ℝ) := by ring
    rwa [h2] at h1
  unfold tildeM at h_div
  rw [cesaro_expect_cumulativeStateSum D hP0.subset_probSimplex A (tildeMTerm S κ C0 γ0) n] at h_div
  have h_sum_term :
      (∑ s : Fin S, cesaroStateProb D A n s * tildeMTerm S κ C0 γ0 s) =
      cesaroStateProb D A n s0 - κ * C0 * γ0 ^ (S - 2) * cesaroStateProb D A n sLast := by
    have h_rew := sum_fin_two_mul (S := S) (i := 0) (j := S - 1)
      (by omega) (by omega) (by omega) 1 (-(κ * C0 * γ0 ^ (S - 2))) (cesaroStateProb D A n)
    have h_lhs :
        (∑ s : Fin S, cesaroStateProb D A n s * tildeMTerm S κ C0 γ0 s) =
        ∑ t : Fin S,
          (if t.val = 0 then 1 else if t.val = S - 1 then -(κ * C0 * γ0 ^ (S - 2)) else 0) *
            cesaroStateProb D A n t := sum_congr rfl fun t _ ↦ by
      unfold tildeMTerm; split_ifs <;> first | omega | ring
    rw [h_lhs, h_rew]; dsimp [s0, sLast]; ring
  rw [h_sum_term] at h_div; linarith

end Papers.arxiv_2605_12063

end
