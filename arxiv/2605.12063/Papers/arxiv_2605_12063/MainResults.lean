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

public import Papers.arxiv_2605_12063.Examples
public import Papers.arxiv_2605_12063.DeterministicShubertAchievability
import Papers.arxiv_2605_12063.AchievabilityBound
import Papers.arxiv_2605_12063.WeakLFDRatios
import Papers.arxiv_2605_12063.MinimaxConverse
import Papers.arxiv_2605_12063.DeterministicConverse
import Papers.arxiv_2605_12063.HellmanCoverConverse
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Main Theorems: Minimax Risk Characterization, Error Exponent, Weak LFD, and Deterministic FSMs

This module combines the finite-memory converse, martingale achievability bounds, weak-LFD
collapse, and deterministic binary FSM results to expose headline theorems of Managoli and
Prabhakaran (`arXiv:2605.12063v2`) under standard Lean axioms, together with concrete
intended-domain evaluations and non-vacuity witnesses (while Theorem 3 is established in
`MinimaxConverse` via `Sion.minimax'` and Theorem 8 in `TwoStateTight`).

## Main declarations
* `minimaxRisk_characterisation`, `minimaxRisk_characterisation_real`,
  `minimaxRisk_eq_zero_of_advGamma_eq_top`: Theorem 1,
  combining the lower bound and the upper bound for all `S ≥ 2` (using `minimaxRisk_two_le_advC`
  for `S = 2` and `minimaxRisk_upper_bound` for `S ≥ 3`).
* `tendsto_realErrorExponent`, `realErrorExponent_eq`, `tendsto_errorExponent`,
  `errorExponent_eq`: Corollary 1, establishing
  $\Gamma(\mathcal{P}_0, \mathcal{P}_1) = \frac{1}{2} \log \gamma(\mathcal{P}_0, \mathcal{P}_1)$
  in `EReal` for arbitrary hypothesis sets and in `ℝ` whenever $\gamma < \infty$.
* `weakLFD_characterisation`, `minimaxRisk_eq_of_isWeakLFDPair`,
  `minimaxRisk_eq_of_isWeakLFDPair_real`, `minimaxRisk_eq_of_isLFDPair`,
  `minimaxRisk_eq_of_isLFDPair_real`, `errorExponent_eq_of_isWeakLFDPair`,
  `minimaxRisk_singleton`, `minimaxRisk_singleton_real`:
  Theorem 2, exact $S \ge 2$ minimax risk under a weak/strong LFD pair,
  and the Hellman-Cover simple-vs-simple formula.
* `nonIndicator_minimaxRisk_bounds`, `nonIndicator_errorExponent_eq`,
  `weakLFDExample_minimaxRisk_and_exponent`, `deterministic_ber_nonvacuity`:
  non-vacuity and exact evaluations on the 3-letter non-indicator model, the 5-letter weak-LFD
  (no strong-LFD) model, and the Section VII deterministic Bernoulli interval problem (Theorems
  4–7).

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`):
  - Section II-A (`\label{eq:hellman_result}`, lines 144–146): `minimaxRisk_singleton`,
    `minimaxRisk_singleton_real`.
  - Section III:
    - Theorem 1 (`\label{thm:error_characterisation}`, lines 240–248):
      `minimaxRisk_characterisation`, `minimaxRisk_characterisation_real`.
    - Corollary 1 (`\label{coro:exponent_characterisation}`, lines 264–269):
      `tendsto_errorExponent`, `errorExponent_eq`, `tendsto_realErrorExponent`,
      `realErrorExponent_eq`.
    - Theorem 2 (`\label{thm:weak_LFD}`, lines 272–280) & Appendix A-A:
      `weakLFD_characterisation`, `minimaxRisk_eq_of_isWeakLFDPair`,
      `minimaxRisk_eq_of_isWeakLFDPair_real`.
  - Section VI-A (`\label{sec:example_nonindicator}`, lines 601–611) & Appendix B-A/B-B:
    `nonIndicator_minimaxRisk_bounds`, `nonIndicator_errorExponent_eq`.
  - Section VI-B (`\label{sec:example_weak_vs_strong}`, lines 613–617) & Appendix B-C:
    `weakLFDExample_minimaxRisk_and_exponent`.
  - Section VII (`\label{sec:deterministic}`, lines 619–848): Theorems 4–7 re-exported from
    `DeterministicConverse`, `DeterministicBergAchievability`, `DeterministicShubertAchievability`,
    witnessed jointly by `deterministic_ber_nonvacuity`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Finite-Memory Minimax Risk Characterization -/

/-- Finite-memory minimax risk characterization: for any hypothesis sets `P₀, P₁ ⊆ Δ(X)` and
`S ≥ 2`, the minimax risk satisfies both the converse lower bound
`((1 + γ ^ ((S - 1) / 2))⁻¹).toReal ≤ P_e^*(S)` and the achieving upper bound
`P_e^*(S) ≤ ((1 + (C * γ ^ (S - 2)) ^ (1 / 2))⁻¹).toReal`. -/
theorem minimaxRisk_characterisation {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    (∀ {S : ℕ}, 2 ≤ S →
      ((1 + (advGamma P0 P1) ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal ≤ minimaxRisk P0 P1 S) ∧
    (∀ {S : ℕ}, 2 ≤ S →
      minimaxRisk P0 P1 S ≤
        ((1 + (advC P0 P1 * (advGamma P0 P1) ^ (S - 2)) ^ (1 / 2 : ℝ))⁻¹).toReal) := by
  refine ⟨fun {S} hS ↦ minimaxRisk_lower_bound hP0 hP1 (by omega), fun {S} hS ↦ ?_⟩
  rcases eq_or_lt_of_le hS with rfl | hS3
  · simpa using minimaxRisk_two_le_advC hP0 hP1
  · exact minimaxRisk_upper_bound hP0 hP1 hS3

/-- Finite-`γ` real companion to `minimaxRisk_characterisation`. -/
theorem minimaxRisk_characterisation_real {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) (hfin : advGamma P0 P1 ≠ ⊤) :
    (∀ {S : ℕ}, 2 ≤ S →
      1 / (1 + Real.sqrt ((advGamma P0 P1).toReal ^ (S - 1))) ≤ minimaxRisk P0 P1 S) ∧
    (∀ {S : ℕ}, 2 ≤ S →
      minimaxRisk P0 P1 S ≤
        1 / (1 + Real.sqrt ((advC P0 P1).toReal * (advGamma P0 P1).toReal ^ (S - 2)))) := by
  refine ⟨fun {S} hS ↦ minimaxRisk_lower_bound_real hP0 hP1 (by omega) hfin, fun {S} hS ↦ ?_⟩
  rcases eq_or_lt_of_le hS with rfl | hS3
  · have hC_fin : advC P0 P1 ≠ ⊤ := ne_top_of_le_ne_top hfin (advC_le_advGamma P0 P1)
    simpa using minimaxRisk_two_le_advC_real hP0 hP1 hC_fin
  · exact minimaxRisk_upper_bound_real hP0 hP1 hS3 hfin

/-- When `advGamma P0 P1 = ⊤`, the asymptotic minimax risk vanishes for every `S ≥ 3`. -/
theorem minimaxRisk_eq_zero_of_advGamma_eq_top {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    (htop : advGamma P0 P1 = ⊤) {S : ℕ} (hS : 3 ≤ S) :
    minimaxRisk P0 P1 S = 0 := by
  refine le_antisymm ?_ (minimaxRisk_nonneg hP0.nonempty hP1.nonempty hP0.subset_probSimplex
    hP1.subset_probSimplex (by omega))
  have h_ub := minimaxRisk_upper_bound hP0 hP1 hS
  have hC_ne0 : advC P0 P1 ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_advC hP0.subset_probSimplex hP1.subset_probSimplex)).ne'
  have hpow : (advGamma P0 P1) ^ (S - 2) = ⊤ := by
    rw [htop]
    exact ENNReal.top_pow (by omega)
  have hW : advC P0 P1 * (advGamma P0 P1) ^ (S - 2) = ⊤ := by
    rw [hpow, ENNReal.mul_top hC_ne0]
  rw [hW, ENNReal.top_rpow_of_pos (by norm_num), add_top, ENNReal.inv_top,
    ENNReal.toReal_zero] at h_ub
  exact h_ub

/-! ### Section 2: Asymptotic Error Exponent Characterization -/

private theorem tendsto_const_div_natCast_zero (c : ℝ) :
    Tendsto (fun S : ℕ ↦ c / (S : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Convergence of the real normalized log-risk sequence `-(1 / S) * log P_e^*(S)` to
`(1 / 2) * log γ` whenever `advGamma P0 P1 ≠ ⊤` (finite-exponent regime). -/
theorem tendsto_realErrorExponent {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) (hfin : advGamma P0 P1 ≠ ⊤) :
    Tendsto (fun S : ℕ ↦ -(1 / (S : ℝ)) * Real.log (minimaxRisk P0 P1 S)) atTop
      (𝓝 ((1 / 2 : ℝ) * Real.log (advGamma P0 P1).toReal)) := by
  let c : ℝ := (advC P0 P1).toReal
  let g : ℝ := (advGamma P0 P1).toReal
  have hC_fin : advC P0 P1 ≠ ⊤ := ne_top_of_le_ne_top hfin (advC_le_advGamma P0 P1)
  have hc1 : 1 ≤ c :=
    ENNReal.toReal_one ▸ ENNReal.toReal_mono hC_fin
      (one_le_advC hP0.subset_probSimplex hP1.subset_probSimplex)
  have hg1 : 1 ≤ g :=
    ENNReal.toReal_one ▸ ENNReal.toReal_mono hfin
      (one_le_advGamma hP0.subset_probSimplex hP1.subset_probSimplex)
  have hc_pos : 0 < c := by linarith
  have hg_pos : 0 < g := by linarith
  let L : ℝ := (1 / 2 : ℝ) * Real.log g
  let lo : ℕ → ℝ := fun S ↦ ((1 / 2 : ℝ) * Real.log c) / (S : ℝ) + (1 - 2 / (S : ℝ)) * L
  let hi : ℕ → ℝ := fun S ↦ Real.log 2 / (S : ℝ) + (1 - 1 / (S : ℝ)) * L
  have h_lo_lim : Tendsto lo atTop (𝓝 L) := by
    have h1 := tendsto_const_div_natCast_zero ((1 / 2 : ℝ) * Real.log c)
    have h_sub : Tendsto (fun S : ℕ ↦ (1 : ℝ) - 2 / (S : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_natCast_zero 2)
    have h2 : Tendsto (fun S : ℕ ↦ (1 - 2 / (S : ℝ)) * L) atTop (𝓝 L) := by
      simpa using h_sub.mul_const L
    simpa [lo] using h1.add h2
  have h_hi_lim : Tendsto hi atTop (𝓝 L) := by
    have h1 := tendsto_const_div_natCast_zero (Real.log 2)
    have h_sub : Tendsto (fun S : ℕ ↦ (1 : ℝ) - 1 / (S : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_natCast_zero 1)
    have h2 : Tendsto (fun S : ℕ ↦ (1 - 1 / (S : ℝ)) * L) atTop (𝓝 L) := by
      simpa using h_sub.mul_const L
    simpa [hi] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with S hS
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    have h_ub := minimaxRisk_upper_bound_real hP0 hP1 hS hfin
    have h_lb := minimaxRisk_lower_bound_real hP0 hP1 (by omega : 0 < S) hfin
    have hr_pos : 0 < minimaxRisk P0 P1 S := lt_of_lt_of_le (by positivity) h_lb
    let B : ℝ := Real.sqrt (c * g ^ (S - 2))
    have hB1 : 1 ≤ B := by
      dsimp [B]
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hc1 (one_le_pow₀ hg1))
    have hB_pos : 0 < B := by linarith
    have h_log_B : Real.log B / (S : ℝ) = lo S := by
      dsimp [B, lo, L]
      rw [Real.log_sqrt (by positivity),
        Real.log_mul hc_pos.ne' (pow_ne_zero _ hg_pos.ne'), Real.log_pow,
        Nat.cast_sub (by omega : 2 ≤ S)]
      have hS_ne : (S : ℝ) ≠ 0 := hS_pos.ne'
      field_simp
      ring
    rw [← h_log_B]
    have h_step1 : Real.log B / (S : ℝ) ≤ Real.log (1 + B) / (S : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log hB_pos (by linarith)) hS_pos.le
    have h_step2 :
        Real.log (1 + B) / (S : ℝ) = -(1 / (S : ℝ)) * Real.log (1 / (1 + B)) := by
      rw [one_div (1 + B), Real.log_inv]
      ring
    have h_step3 :
        -(1 / (S : ℝ)) * Real.log (1 / (1 + B)) ≤
          -(1 / (S : ℝ)) * Real.log (minimaxRisk P0 P1 S) :=
      mul_le_mul_of_nonpos_left (Real.log_le_log hr_pos h_ub) (neg_nonpos.mpr (by positivity))
    exact h_step1.trans (h_step2 ▸ h_step3)
  · filter_upwards [eventually_ge_atTop 3] with S hS
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    have h_lb := minimaxRisk_lower_bound_real hP0 hP1 (by omega : 0 < S) hfin
    let A : ℝ := Real.sqrt (g ^ (S - 1))
    have hA1 : 1 ≤ A := by
      dsimp [A]
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (one_le_pow₀ hg1)
    have hA_pos : 0 < A := by linarith
    have h_step1 :
        -(1 / (S : ℝ)) * Real.log (minimaxRisk P0 P1 S) ≤
          -(1 / (S : ℝ)) * Real.log (1 / (1 + A)) :=
      mul_le_mul_of_nonpos_left (Real.log_le_log (by positivity) h_lb)
        (neg_nonpos.mpr (by positivity))
    have h_step2 : -(1 / (S : ℝ)) * Real.log (1 / (1 + A)) = Real.log (1 + A) / (S : ℝ) := by
      rw [one_div (1 + A), Real.log_inv]
      ring
    have h_step3 : Real.log (1 + A) / (S : ℝ) ≤ Real.log (2 * A) / (S : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) hS_pos.le
    have h_log_2A : Real.log (2 * A) / (S : ℝ) = hi S := by
      dsimp [A, hi, L]
      rw [Real.log_mul (by norm_num) hA_pos.ne', Real.log_sqrt (by positivity), Real.log_pow,
        Nat.cast_sub (by omega : 1 ≤ S)]
      have hS_ne : (S : ℝ) ≠ 0 := hS_pos.ne'
      field_simp
      ring
    exact h_step1.trans (h_step2 ▸ h_step3.trans_eq h_log_2A)

/-- Real-valued asymptotic error exponent: when `advGamma P0 P1 ≠ ⊤`,
`realErrorExponent P0 P1 = (1 / 2) * Real.log (advGamma P0 P1).toReal`. -/
theorem realErrorExponent_eq {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) (hfin : advGamma P0 P1 ≠ ⊤) :
    realErrorExponent P0 P1 = (1 / 2 : ℝ) * Real.log (advGamma P0 P1).toReal := by
  rw [realErrorExponent_def]
  exact (tendsto_realErrorExponent hP0 hP1 hfin).limUnder_eq

private theorem half_ereal_eq_coe : (1 / 2 : EReal) = ((1 / 2 : ℝ) : EReal) := by
  have h : (1 / 2 : EReal) = ((1 : ℝ) : EReal) / ((2 : ℝ) : EReal) := rfl
  rw [h, ← EReal.coe_div, one_div]

/-- Convergence of the `EReal` normalized log-risk sequence `-(1 / S) * ENNReal.log (P_e^*(S))`
to `(1 / 2 : EReal) * ENNReal.log (advGamma P0 P1)` for arbitrary hypothesis sets (both finite and
infinite `advGamma`). -/
theorem tendsto_errorExponent {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    Tendsto
      (fun S : ℕ ↦ -(((S : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (minimaxRisk P0 P1 S)))
      atTop (𝓝 ((1 / 2 : EReal) * ENNReal.log (advGamma P0 P1))) := by
  by_cases htop : advGamma P0 P1 = ⊤
  · have h_rhs : (1 / 2 : EReal) * ENNReal.log (advGamma P0 P1) = ⊤ := by
      rw [htop, ENNReal.log_top, half_ereal_eq_coe, EReal.mul_top_of_pos (by norm_num)]
    rw [h_rhs]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with S hS
    have h_zero := minimaxRisk_eq_zero_of_advGamma_eq_top hP0 hP1 htop hS
    have h_neg : -(((S : ℝ)⁻¹ : ℝ) : EReal) < 0 := by
      rw [← EReal.coe_neg]
      exact EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr (by positivity))
    symm
    rw [h_zero, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.mul_bot_of_neg h_neg]
  · have hg1 : 1 ≤ (advGamma P0 P1).toReal :=
      ENNReal.toReal_one ▸ ENNReal.toReal_mono htop
        (one_le_advGamma hP0.subset_probSimplex hP1.subset_probSimplex)
    have hg_pos : 0 < (advGamma P0 P1).toReal := by linarith
    have h_rhs :
        (1 / 2 : EReal) * ENNReal.log (advGamma P0 P1) =
          (((1 / 2 : ℝ) * Real.log (advGamma P0 P1).toReal : ℝ) : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal htop]
      rw [ENNReal.log_ofReal_of_pos hg_pos, half_ereal_eq_coe, ← EReal.coe_mul]
    rw [h_rhs]
    have h_real_lim := EReal.tendsto_coe.mpr (tendsto_realErrorExponent hP0 hP1 htop)
    refine h_real_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with S hS
    have hr_pos : 0 < minimaxRisk P0 P1 S :=
      lt_of_lt_of_le (by positivity) (minimaxRisk_lower_bound_real hP0 hP1 (by omega : 0 < S) htop)
    rw [ENNReal.log_ofReal_of_pos hr_pos, ← EReal.coe_neg, ← EReal.coe_mul, one_div]

/-- Extended-real asymptotic error exponent: for any hypothesis sets `P₀, P₁ ⊆ Δ(X)`,
`errorExponent P0 P1 = (1 / 2) * ENNReal.log (advGamma P0 P1)`. -/
theorem errorExponent_eq {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1) :
    errorExponent P0 P1 = (1 / 2 : EReal) * ENNReal.log (advGamma P0 P1) := by
  rw [errorExponent_def]
  exact (tendsto_errorExponent hP0 hP1).limUnder_eq

/-! ### Section 3: Exact Minimax Risk Under Weak/Strong LFD Pairs and Singletons -/

/-- Weak-LFD collapse: whenever `(p*, q*)` is a weak LFD pair for hypothesis sets `P₀, P₁ ⊆ Δ(X)`,
`advC P0 P1 = advGamma P0 P1 ∧ advGamma P0 P1 = gammaHC p* q*`. -/
theorem weakLFD_characterisation {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {pStar qStar : X → ℝ} (hW : IsWeakLFDPair P0 P1 pStar qStar) :
    advC P0 P1 = advGamma P0 P1 ∧ advGamma P0 P1 = gammaHC pStar qStar :=
  advC_eq_advGamma_eq_gammaHC_of_isWeakLFDPair hP0.subset_probSimplex hP1.subset_probSimplex hW

/-- Exact `S ≥ 2` minimax risk characterization under a weak LFD pair `(p*, q*)`:
`minimaxRisk P0 P1 S = ((1 + (gammaHC p* q*) ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal`. -/
theorem minimaxRisk_eq_of_isWeakLFDPair {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {pStar qStar : X → ℝ} (hW : IsWeakLFDPair P0 P1 pStar qStar)
    {S : ℕ} (hS : 2 ≤ S) :
    minimaxRisk P0 P1 S =
      ((1 + (gammaHC pStar qStar) ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal := by
  have hC_eq := advC_eq_gammaHC_of_isWeakLFDPair hP0.subset_probSimplex hP1.subset_probSimplex hW
  have hG_eq :=
    advGamma_eq_gammaHC_of_isWeakLFDPair hP0.subset_probSimplex hP1.subset_probSimplex hW
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hS with rfl | hS3
    · have h2 := minimaxRisk_two_le_advC hP0 hP1
      rw [hC_eq] at h2
      simpa [show (((2 - 1 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) by norm_num] using h2
    · have h_ub := minimaxRisk_upper_bound hP0 hP1 hS3
      rw [hC_eq, hG_eq] at h_ub
      have h_pow_eq :
          gammaHC pStar qStar * (gammaHC pStar qStar) ^ (S - 2) =
            (gammaHC pStar qStar) ^ (S - 1) := by
        calc
          gammaHC pStar qStar * (gammaHC pStar qStar) ^ (S - 2)
            = (gammaHC pStar qStar) ^ (1 : ℕ) * (gammaHC pStar qStar) ^ (S - 2) := by rw [pow_one]
          _ = (gammaHC pStar qStar) ^ (1 + (S - 2)) := (pow_add _ _ _).symm
          _ = (gammaHC pStar qStar) ^ (S - 1) := by congr 1; omega
      have h_rpow_eq :
          (gammaHC pStar qStar * (gammaHC pStar qStar) ^ (S - 2)) ^ (1 / 2 : ℝ) =
            (gammaHC pStar qStar) ^ (((S - 1 : ℕ) : ℝ) / 2) := by
        rw [h_pow_eq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        ring
      rwa [h_rpow_eq] at h_ub
  · have h_lb := minimaxRisk_lower_bound hP0 hP1 (by omega : 0 < S)
    rwa [hG_eq] at h_lb

/-- Finite-`γ_HC` real companion to `minimaxRisk_eq_of_isWeakLFDPair`. -/
theorem minimaxRisk_eq_of_isWeakLFDPair_real {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {pStar qStar : X → ℝ} (hW : IsWeakLFDPair P0 P1 pStar qStar)
    {S : ℕ} (hS : 2 ≤ S) (hfin : gammaHC pStar qStar ≠ ⊤) :
    minimaxRisk P0 P1 S = 1 / (1 + Real.sqrt ((gammaHC pStar qStar).toReal ^ (S - 1))) := by
  rw [minimaxRisk_eq_of_isWeakLFDPair hP0 hP1 hW hS, inv_one_add_rpow_toReal_eq_sqrt hfin S]

/-- Under a weak LFD pair `(p*, q*)`, the asymptotic error exponent simplifies to
`(1 / 2 : EReal) * ENNReal.log (gammaHC p* q*)`. -/
theorem errorExponent_eq_of_isWeakLFDPair {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {pStar qStar : X → ℝ} (hW : IsWeakLFDPair P0 P1 pStar qStar) :
    errorExponent P0 P1 = (1 / 2 : EReal) * ENNReal.log (gammaHC pStar qStar) := by
  rw [errorExponent_eq hP0 hP1,
    advGamma_eq_gammaHC_of_isWeakLFDPair hP0.subset_probSimplex hP1.subset_probSimplex hW]

/-- Strong-LFD specialization: every strong LFD pair `(p*, q*)` (under the `0 / 0 = 1` convention)
is unconditionally a weak LFD pair, so the exact `S ≥ 2` minimax risk formula holds. -/
theorem minimaxRisk_eq_of_isLFDPair {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {pStar qStar : X → ℝ} (hLFD : IsLFDPair P0 P1 pStar qStar)
    {S : ℕ} (hS : 2 ≤ S) :
    minimaxRisk P0 P1 S =
      ((1 + (gammaHC pStar qStar) ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal :=
  minimaxRisk_eq_of_isWeakLFDPair hP0 hP1
    (hLFD.isWeakLFDPair hP0.subset_probSimplex hP1.subset_probSimplex) hS

/-- Finite-`γ_HC` real companion to `minimaxRisk_eq_of_isLFDPair`. -/
theorem minimaxRisk_eq_of_isLFDPair_real {X : Type*} [Fintype X] {P0 P1 : Set (X → ℝ)}
    (hP0 : IsHypothesisSet P0) (hP1 : IsHypothesisSet P1)
    {pStar qStar : X → ℝ} (hLFD : IsLFDPair P0 P1 pStar qStar) {S : ℕ} (hS : 2 ≤ S)
    (hfin : gammaHC pStar qStar ≠ ⊤) :
    minimaxRisk P0 P1 S = 1 / (1 + Real.sqrt ((gammaHC pStar qStar).toReal ^ (S - 1))) :=
  minimaxRisk_eq_of_isWeakLFDPair_real hP0 hP1
    (hLFD.isWeakLFDPair hP0.subset_probSimplex hP1.subset_probSimplex) hS hfin

/-- Hellman-Cover simple-vs-simple exact minimax risk for `S ≥ 2` and arbitrary distributions
`p, q ∈ Δ(X)`. -/
theorem minimaxRisk_singleton {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {S : ℕ} (hS : 2 ≤ S) :
    minimaxRisk ({p} : Set (X → ℝ)) {q} S =
      ((1 + (gammaHC p q) ^ (((S - 1 : ℕ) : ℝ) / 2))⁻¹).toReal :=
  minimaxRisk_eq_of_isWeakLFDPair (isHypothesisSet_singleton hp) (isHypothesisSet_singleton hq)
    (isWeakLFDPair_singleton p q) hS

/-- Finite-`γ_HC` real companion to `minimaxRisk_singleton`. -/
theorem minimaxRisk_singleton_real {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {S : ℕ} (hS : 2 ≤ S) (hfin : gammaHC p q ≠ ⊤) :
    minimaxRisk ({p} : Set (X → ℝ)) {q} S =
      1 / (1 + Real.sqrt ((gammaHC p q).toReal ^ (S - 1))) :=
  minimaxRisk_eq_of_isWeakLFDPair_real (isHypothesisSet_singleton hp) (isHypothesisSet_singleton hq)
    (isWeakLFDPair_singleton p q) hS hfin

/-! ### Section 4: Concrete Intended-Domain Evaluations and Non-Vacuity Witnesses -/

/-- Joint intended-domain evaluation and non-vacuity on the 3-letter non-indicator composite
model: `(nonIndicatorP0, nonIndicatorP1)` are valid hypothesis sets with `C = 3`, `γ = 4`,
finite-`S` minimax bounds for `S = 2` and `S ≥ 3`, and `P_e^*(1) = 1`. -/
theorem nonIndicator_minimaxRisk_bounds :
    IsHypothesisSet nonIndicatorP0 ∧ IsHypothesisSet nonIndicatorP1 ∧
      advC nonIndicatorP0 nonIndicatorP1 = 3 ∧ advGamma nonIndicatorP0 nonIndicatorP1 = 4 ∧
      minimaxRisk nonIndicatorP0 nonIndicatorP1 1 = 1 ∧
      (1 / 3 : ℝ) ≤ minimaxRisk nonIndicatorP0 nonIndicatorP1 2 ∧
      minimaxRisk nonIndicatorP0 nonIndicatorP1 2 ≤ 1 / (1 + Real.sqrt 3) ∧
      (∀ {S : ℕ}, 3 ≤ S →
        1 / (1 + (2 : ℝ) ^ (S - 1)) ≤ minimaxRisk nonIndicatorP0 nonIndicatorP1 S ∧
        minimaxRisk nonIndicatorP0 nonIndicatorP1 S ≤
          1 / (1 + Real.sqrt (3 * 4 ^ (S - 2)))) := by
  have hP0 := isHypothesisSet_nonIndicatorP0
  have hP1 := isHypothesisSet_nonIndicatorP1
  have hC := advC_nonIndicator_eq_three
  have hG := advGamma_nonIndicator_eq_four
  have hG_fin : advGamma nonIndicatorP0 nonIndicatorP1 ≠ ⊤ := by rw [hG]; norm_num
  refine ⟨hP0, hP1, hC, hG,
    minimaxRisk_one_eq_one hP0.nonempty hP1.nonempty hP0.subset_probSimplex hP1.subset_probSimplex,
    ?_, ?_, fun {S} hS ↦ ?_⟩
  · have h_lb := minimaxRisk_lower_bound_real hP0 hP1 (S := 2) (by omega) hG_fin
    rw [hG, show (4 : ℝ≥0∞).toReal = (2 : ℝ) ^ 2 by norm_num, show (2 - 1 : ℕ) = 1 by norm_num,
      pow_one, Real.sqrt_sq (by norm_num)] at h_lb
    linarith
  · have h_ub := minimaxRisk_two_le_advC_real hP0 hP1 (by rw [hC]; norm_num)
    rw [hC, show (3 : ℝ≥0∞).toReal = 3 by norm_num] at h_ub
    exact h_ub
  · have h_lb := minimaxRisk_lower_bound_real hP0 hP1 (by omega : 0 < S) hG_fin
    have h_ub := minimaxRisk_upper_bound_real hP0 hP1 hS hG_fin
    rw [hG] at h_lb h_ub
    rw [hC] at h_ub
    have h4_eq : Real.sqrt ((4 : ℝ≥0∞).toReal ^ (S - 1)) = (2 : ℝ) ^ (S - 1) := by
      have hpow : (4 : ℝ) ^ (S - 1) = ((2 : ℝ) ^ (S - 1)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [show (4 : ℝ≥0∞).toReal = (4 : ℝ) by norm_num, hpow, Real.sqrt_sq (by positivity)]
    rw [h4_eq] at h_lb
    simp only [ENNReal.toReal_ofNat] at h_ub
    exact ⟨h_lb, h_ub⟩

/-- Exact error exponent evaluation for the 3-letter non-indicator composite model:
`errorExponent nonIndicatorP0 nonIndicatorP1 = ((Real.log 2 : ℝ) : EReal)` and
`realErrorExponent nonIndicatorP0 nonIndicatorP1 = Real.log 2`. -/
theorem nonIndicator_errorExponent_eq :
    errorExponent nonIndicatorP0 nonIndicatorP1 = ((Real.log 2 : ℝ) : EReal) ∧
      realErrorExponent nonIndicatorP0 nonIndicatorP1 = Real.log 2 := by
  have hP0 := isHypothesisSet_nonIndicatorP0
  have hP1 := isHypothesisSet_nonIndicatorP1
  have hG := advGamma_nonIndicator_eq_four
  have hG_fin : advGamma nonIndicatorP0 nonIndicatorP1 ≠ ⊤ := by rw [hG]; norm_num
  have hlog : (1 / 2 : ℝ) * Real.log 4 = Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have h_real : realErrorExponent nonIndicatorP0 nonIndicatorP1 = Real.log 2 := by
    rw [realErrorExponent_eq hP0 hP1 hG_fin, hG]
    simpa using hlog
  have h_ereal : errorExponent nonIndicatorP0 nonIndicatorP1 = ((Real.log 2 : ℝ) : EReal) := by
    rw [errorExponent_eq hP0 hP1, hG, half_ereal_eq_coe,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ENNReal.log_ofReal_of_pos (by norm_num), ← EReal.coe_mul, hlog]
  exact ⟨h_ereal, h_real⟩

/-- Joint intended-domain evaluation and non-vacuity on the 5-letter weak-LFD model:
`(weakLFDExampleP0, weakLFDExampleP1)` are valid hypothesis sets admitting a weak LFD pair (and no
strong LFD pair), satisfy `minimaxRisk ... S = 1 / (1 + 9 ^ (S - 1))` for every `S ≥ 2`,
`minimaxRisk ... 1 = 1`, and have exact error exponent `Real.log 9`. -/
theorem weakLFDExample_minimaxRisk_and_exponent :
    IsHypothesisSet weakLFDExampleP0 ∧ IsHypothesisSet weakLFDExampleP1 ∧
      IsWeakLFDPair weakLFDExampleP0 weakLFDExampleP1 (weakLFDExampleP (1 / 2)) weakLFDExampleQ ∧
      (¬ ∃ pStar qStar, IsLFDPair weakLFDExampleP0 weakLFDExampleP1 pStar qStar) ∧
      minimaxRisk weakLFDExampleP0 weakLFDExampleP1 1 = 1 ∧
      (∀ {S : ℕ}, 2 ≤ S →
        minimaxRisk weakLFDExampleP0 weakLFDExampleP1 S = 1 / (1 + (9 : ℝ) ^ (S - 1))) ∧
      errorExponent weakLFDExampleP0 weakLFDExampleP1 = ((Real.log 9 : ℝ) : EReal) ∧
      realErrorExponent weakLFDExampleP0 weakLFDExampleP1 = Real.log 9 := by
  have hP0 := isHypothesisSet_weakLFDExampleP0
  have hP1 := isHypothesisSet_weakLFDExampleP1
  have h_lam : (1 / 2 : ℝ) ∈ Set.Ioo (2 / 27 : ℝ) (23 / 27) := ⟨by norm_num, by norm_num⟩
  have hW := isWeakLFDPair_weakLFDExample h_lam
  have h_hc : gammaHC (weakLFDExampleP (1 / 2)) weakLFDExampleQ = 81 :=
    gammaHC_weakLFDExample h_lam
  have h_hc_fin : gammaHC (weakLFDExampleP (1 / 2)) weakLFDExampleQ ≠ ⊤ := by
    rw [h_hc]; norm_num
  have hG : advGamma weakLFDExampleP0 weakLFDExampleP1 = 81 := by
    rw [advGamma_eq_gammaHC_of_isWeakLFDPair hP0.subset_probSimplex hP1.subset_probSimplex hW, h_hc]
  have hG_fin : advGamma weakLFDExampleP0 weakLFDExampleP1 ≠ ⊤ := by rw [hG]; norm_num
  have hlog : (1 / 2 : ℝ) * Real.log 81 = Real.log 9 := by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.log_pow]
    ring
  refine ⟨hP0, hP1, hW, not_isLFDPair_weakLFDExample,
    minimaxRisk_one_eq_one hP0.nonempty hP1.nonempty hP0.subset_probSimplex hP1.subset_probSimplex,
    fun {S} hS ↦ ?_, ?_, ?_⟩
  · have h_eq := minimaxRisk_eq_of_isWeakLFDPair_real hP0 hP1 hW hS h_hc_fin
    rw [h_hc] at h_eq
    have h81 : Real.sqrt ((81 : ℝ≥0∞).toReal ^ (S - 1)) = (9 : ℝ) ^ (S - 1) := by
      have hpow : (81 : ℝ) ^ (S - 1) = ((9 : ℝ) ^ (S - 1)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [show (81 : ℝ≥0∞).toReal = (81 : ℝ) by norm_num, hpow, Real.sqrt_sq (by positivity)]
    rwa [h81] at h_eq
  · rw [errorExponent_eq hP0 hP1, hG, half_ereal_eq_coe,
      show (81 : ℝ≥0∞) = ENNReal.ofReal 81 by norm_num,
      ENNReal.log_ofReal_of_pos (by norm_num), ← EReal.coe_mul, hlog]
  · rw [realErrorExponent_eq hP0 hP1 hG_fin, hG]
    simpa using hlog

/-- Joint intended-domain evaluation and non-vacuity for deterministic binary Bernoulli testing
on `berIntervalP0 (1 / 4)` vs `berIntervalP1 (3 / 4)` (`p = 1 / 4`, `q = 3 / 4 = 1 - p`). -/
theorem deterministic_ber_nonvacuity :
    IsHypothesisSet (berIntervalP0 (1 / 4 : ℝ)) ∧
      IsHypothesisSet (berIntervalP1 (3 / 4 : ℝ)) ∧
      IsMonotoneDFSM (bergDFSM 2 2 le_rfl le_rfl) ∧
      IsMonotoneDFSM (shubertDFSM 2 1 (by omega)) ∧
      0 < bergExponent (1 / 4 : ℝ) (3 / 4) ∧
      0 < shubertExponent (1 / 4 : ℝ) ∧
      (bergExponent (1 / 4 : ℝ) (3 / 4) : EReal) ≤
        detErrorExponent (berIntervalP0 (1 / 4 : ℝ)) (berIntervalP1 (3 / 4 : ℝ)) ∧
      (shubertExponent (1 / 4 : ℝ) : EReal) ≤
        detErrorExponent (berIntervalP0 (1 / 4 : ℝ)) (berIntervalP1 (3 / 4 : ℝ)) ∧
      detErrorExponent (berIntervalP0 (1 / 4 : ℝ)) (berIntervalP1 (3 / 4 : ℝ)) ≤
        ((-(Real.log (min (1 / 4 : ℝ) (1 - 1 / 4)) * Real.log (min (3 / 4 : ℝ) (1 - 3 / 4))) /
          (Real.log (min (1 / 4 : ℝ) (1 - 1 / 4)) +
            Real.log (min (3 / 4 : ℝ) (1 - 3 / 4))) : ℝ) : EReal) := by
  have hp0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hph : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hpq : (1 / 4 : ℝ) < 3 / 4 := by norm_num
  have hq1 : (3 / 4 : ℝ) < 1 := by norm_num
  have hsym := adv_bin_det_sym_achievability hp0 hph
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hsym
  exact ⟨isHypothesisSet_berIntervalP0 hp0.le (by norm_num),
    isHypothesisSet_berIntervalP1 (by norm_num) hq1.le,
    isMonotoneDFSM_bergDFSM 2 2 le_rfl le_rfl,
    isMonotoneDFSM_shubertDFSM 2 1 (by omega),
    bergExponent_pos hp0 hpq hq1,
    shubertExponent_pos hp0 hph,
    adv_bin_det_achievability hp0 hpq hq1,
    hsym,
    detErrorExponent_adv_bin_converse hp0 (by norm_num) (by norm_num) hq1⟩

end Papers.arxiv_2605_12063

end
