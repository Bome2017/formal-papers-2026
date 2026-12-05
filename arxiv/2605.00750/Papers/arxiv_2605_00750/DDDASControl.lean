module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Herrera-Marín, "Quenched
   Amplification and Tail Shaping in Networked Systems with Memory and Regime Switching",
   arXiv:2605.00750 (v1), https://arxiv.org/abs/2605.00750. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LogarithmicNorm
public import Papers.arxiv_2605_00750.Indicators

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# DDDAS Hysteresis Policy, Finite-Horizon Tail Truncation, and Exponent Improvement

Formalizes the hysteretic Dynamic Data-Driven Applications Systems (DDDAS) controller, minimum
dwell-time mitigation interval counting, strict mitigation contraction (and its derivation from the
susceptibility condition `μ₂(A_U^(2)) ≤ -κ`), single-window variation-of-constants contraction,
iterated affine alternation bounds, pathwise finite-horizon tail truncation, and tail-index
improvement under reduced effective unfavorable growth rates.

## Main declarations

* `Papers.«arxiv-2605.00750».dddasNextMode`, `HasMinDwell`, `IsMaximalMitigationFamily`,
  `mitigation_interval_count_le_ceil`: hysteresis decision rule, minimum dwell condition, and
  `N ≤ ⌈T / Δ_min⌉` mitigation-window bound.
* `StrictMitigationContraction`, `MitigationSusceptibilityContraction`,
  `strictMitigationContraction_of_susceptibility`: exponential contraction assumptions and bridge
  from `susceptibility A_U2 ≤ -κ`.
* `norm_mitigation_step_le`, `iterated_affine_contraction_bound`,
  `dddasAlternatingBound`, `dddasTruncationBound`, `dddas_pathwise_bound`,
  `dddas_finite_horizon_bound_and_truncation`: single-step contraction, iterated affine bound,
  uniform pathwise bound `M_T`, and almost-sure finite-horizon tail truncation.
* `tail_index_improvement_of_reduced_growth`: strict improvement of the tail exponent `λ_U / γ_eff`
  and algebraic tail factor `b ^ (-λ_U / γ_eff) < b ^ (-λ_U / γ_U)`.

## Source correspondence

* `arxiv_Physica_mathDS.tex` (`arXiv:2605.00750v1`):
  `\label{subsec:dddas_policy}`, `\label{ass:strict_contraction}`,
  `\label{eq:mitigate_contraction}`, `\label{eq:rho_condition}`, `\label{thm:dddas_trunc}`,
  `\label{eq:mitigate_step}`, `\label{rem:tail_index_cone}`, `\label{ass:mitigation_contraction}`,
  `\label{subsec:dddas_results}`, `\label{thm:dddas}`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2605_00750

/-! ### 1. Hysteresis DDDAS Policy and Minimum Dwell Counting -/

section HysteresisPolicy

/-- Hysteretic DDDAS mode transition rule on memory load `L`, susceptibility `S`, lower/upper
thresholds `(τL1, τL2)` and `(τS1, τS2)`, and current mode `curr`. -/
noncomputable def dddasNextMode (τL1 τL2 τS1 τS2 L S : ℝ) (curr : ControlMode) : ControlMode :=
  if τL2 < L ∨ τS2 < S then .mitigate
  else if curr = .mitigate then
    if L ≤ τL1 ∧ S ≤ τS1 then .normal
    else if L ≤ τL2 ∧ S ≤ τS2 then .verify
    else .mitigate
  else if τL1 < L ∨ τS1 < S then .verify
  else if curr = .verify then
    if L ≤ τL1 ∧ S ≤ τS1 then .normal else .verify
  else .normal

/-- Definitional unfolding of `dddasNextMode`. -/
theorem dddasNextMode_def (τL1 τL2 τS1 τS2 L S : ℝ) (curr : ControlMode) :
    dddasNextMode τL1 τL2 τS1 τS2 L S curr =
      if τL2 < L ∨ τS2 < S then .mitigate
      else if curr = .mitigate then
        if L ≤ τL1 ∧ S ≤ τS1 then .normal
        else if L ≤ τL2 ∧ S ≤ τS2 then .verify
        else .mitigate
      else if τL1 < L ∨ τS1 < S then .verify
      else if curr = .verify then
        if L ≤ τL1 ∧ S ≤ τS1 then .normal else .verify
      else .normal := by rfl

/-- Exceeding either upper threshold forces an immediate transition to `.mitigate`. -/
theorem dddasNextMode_eq_mitigate_of_gt {τL1 τL2 τS1 τS2 L S : ℝ}
    (hgt : τL2 < L ∨ τS2 < S) (curr : ControlMode) :
    dddasNextMode τL1 τL2 τS1 τS2 L S curr = .mitigate := by
  simp [dddasNextMode_def, hgt]

/-- Falling below both lower thresholds releases any mode to `.normal` when `τL1 ≤ τL2` and
`τS1 ≤ τS2`. -/
theorem dddasNextMode_eq_normal_of_le_lower {τL1 τL2 τS1 τS2 L S : ℝ}
    (hτL : τL1 ≤ τL2) (hτS : τS1 ≤ τS2) (hL : L ≤ τL1) (hS : S ≤ τS1)
    (curr : ControlMode) :
    dddasNextMode τL1 τL2 τS1 τS2 L S curr = .normal := by
  have hnot2 : ¬(τL2 < L ∨ τS2 < S) := by
    push Not; exact ⟨hL.trans hτL, hS.trans hτS⟩
  have hnot1 : ¬(τL1 < L ∨ τS1 < S) := by
    push Not; exact ⟨hL, hS⟩
  cases curr <;> simp [dddasNextMode_def, hnot2, hnot1, hL, hS]

/-- In the hysteresis band `L ≤ τL2`, `S ≤ τS2`, and `τL1 < L ∨ τS1 < S`, `dddasNextMode`
evaluates to `.verify` regardless of the current mode. -/
theorem dddasNextMode_eq_verify_of_band {τL1 τL2 τS1 τS2 L S : ℝ}
    (hL2 : L ≤ τL2) (hS2 : S ≤ τS2) (hgt1 : τL1 < L ∨ τS1 < S)
    (curr : ControlMode) :
    dddasNextMode τL1 τL2 τS1 τS2 L S curr = .verify := by
  have hnot2 : ¬(τL2 < L ∨ τS2 < S) := by push Not; exact ⟨hL2, hS2⟩
  have hnot1 : ¬(L ≤ τL1 ∧ S ≤ τS1) := by
    intro ⟨hL1, hS1⟩
    rcases hgt1 with h | h <;> linarith
  cases curr <;> simp [dddasNextMode_def, hnot2, hgt1, hnot1, hL2, hS2]

/-- Hysteresis band invariance: when `τL1 < L ≤ τL2` and `τS1 < S ≤ τS2`, the mode `.verify` is
preserved and `.mitigate` does not drop directly to `.normal`. -/
theorem dddasNextMode_band_invariance {τL1 τL2 τS1 τS2 L S : ℝ}
    (hL1 : τL1 < L) (hL2 : L ≤ τL2) (hS1 : τS1 < S) (hS2 : S ≤ τS2) :
    dddasNextMode τL1 τL2 τS1 τS2 L S .verify = .verify ∧
      dddasNextMode τL1 τL2 τS1 τS2 L S .mitigate = .verify ∧
      dddasNextMode τL1 τL2 τS1 τS2 L S .normal = .verify :=
  ⟨dddasNextMode_eq_verify_of_band hL2 hS2 (Or.inl hL1) .verify,
    dddasNextMode_eq_verify_of_band hL2 hS2 (Or.inr hS1) .mitigate,
    dddasNextMode_eq_verify_of_band hL2 hS2 (Or.inl hL1) .normal⟩

/-- Idempotence of the hysteretic transition rule (no chattering at fixed indicators). -/
@[simp]
theorem dddasNextMode_idempotent (τL1 τL2 τS1 τS2 L S : ℝ) (curr : ControlMode) :
    dddasNextMode τL1 τL2 τS1 τS2 L S (dddasNextMode τL1 τL2 τS1 τS2 L S curr) =
      dddasNextMode τL1 τL2 τS1 τS2 L S curr := by
  by_cases h2 : τL2 < L ∨ τS2 < S
  · simp [dddasNextMode_def, h2]
  · have h2le : L ≤ τL2 ∧ S ≤ τS2 := by
      push Not at h2; exact h2
    by_cases h1le : L ≤ τL1 ∧ S ≤ τS1
    · have hnot1 : ¬(τL1 < L ∨ τS1 < S) := by push Not; exact h1le
      cases curr <;> simp [dddasNextMode_def, h2, h1le, hnot1]
    · have h1gt : τL1 < L ∨ τS1 < S := by
        by_contra hcon
        push Not at hcon
        exact h1le hcon
      cases curr <;> simp [dddasNextMode_def, h2, h1le, h1gt, h2le]

/-- Minimum dwell condition on `[0, T]`: every maximal `.mitigate` interval `[a, b) ⊆ [0, T]`
with `b < T` has length at least `Δ_min`, and every terminal one (`b = T`) is non-degenerate. -/
def HasMinDwell (m : ℝ → ControlMode) (T Δ_min : ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ T →
    (∀ t ∈ Set.Ico a b, m t = .mitigate) →
    (a = 0 ∨ ∃ δ > 0, ∀ s ∈ Set.Ioo (a - δ) a, m s ≠ .mitigate) →
    (b = T ∨ ∃ δ > 0, ∀ s ∈ Set.Ioo b (b + δ), m s ≠ .mitigate) →
    (b < T → Δ_min ≤ b - a) ∧ (b = T → 0 < b - a)

/-- Definitional unfolding of `HasMinDwell`. -/
theorem hasMinDwell_def (m : ℝ → ControlMode) (T Δ_min : ℝ) :
    HasMinDwell m T Δ_min =
      (∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ T →
        (∀ t ∈ Set.Ico a b, m t = .mitigate) →
        (a = 0 ∨ ∃ δ > 0, ∀ s ∈ Set.Ioo (a - δ) a, m s ≠ .mitigate) →
        (b = T ∨ ∃ δ > 0, ∀ s ∈ Set.Ioo b (b + δ), m s ≠ .mitigate) →
        (b < T → Δ_min ≤ b - a) ∧ (b = T → 0 < b - a)) := by rfl

/-- Characterization of `HasMinDwell`. -/
theorem hasMinDwell_iff (m : ℝ → ControlMode) (T Δ_min : ℝ) :
    HasMinDwell m T Δ_min ↔
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ T →
        (∀ t ∈ Set.Ico a b, m t = .mitigate) →
        (a = 0 ∨ ∃ δ > 0, ∀ s ∈ Set.Ioo (a - δ) a, m s ≠ .mitigate) →
        (b = T ∨ ∃ δ > 0, ∀ s ∈ Set.Ioo b (b + δ), m s ≠ .mitigate) →
        (b < T → Δ_min ≤ b - a) ∧ (b = T → 0 < b - a) := by rfl

/-- A finite ordered family of `N` disjoint non-degenerate maximal `.mitigate` windows
`[a j, b j) ⊆ [0, T]` for `m`. -/
def IsMaximalMitigationFamily (m : ℝ → ControlMode) (T : ℝ)
    (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  (∀ j < N, 0 ≤ a j ∧ a j < b j ∧ b j ≤ T) ∧
  (∀ j, j + 1 < N → b j ≤ a (j + 1)) ∧
  (∀ j < N, ∀ t ∈ Set.Ico (a j) (b j), m t = .mitigate) ∧
  (∀ j < N, a j = 0 ∨ ∃ δ > 0, ∀ s ∈ Set.Ioo (a j - δ) (a j), m s ≠ .mitigate) ∧
  (∀ j < N, b j = T ∨ ∃ δ > 0, ∀ s ∈ Set.Ioo (b j) (b j + δ), m s ≠ .mitigate)

/-- Definitional unfolding of `IsMaximalMitigationFamily`. -/
theorem isMaximalMitigationFamily_def (m : ℝ → ControlMode) (T : ℝ)
    (N : ℕ) (a b : ℕ → ℝ) :
    IsMaximalMitigationFamily m T N a b =
      ((∀ j < N, 0 ≤ a j ∧ a j < b j ∧ b j ≤ T) ∧
      (∀ j, j + 1 < N → b j ≤ a (j + 1)) ∧
      (∀ j < N, ∀ t ∈ Set.Ico (a j) (b j), m t = .mitigate) ∧
      (∀ j < N, a j = 0 ∨ ∃ δ > 0, ∀ s ∈ Set.Ioo (a j - δ) (a j), m s ≠ .mitigate) ∧
      (∀ j < N, b j = T ∨ ∃ δ > 0, ∀ s ∈ Set.Ioo (b j) (b j + δ), m s ≠ .mitigate)) := by rfl

/-- Characterization of `IsMaximalMitigationFamily`. -/
theorem isMaximalMitigationFamily_iff (m : ℝ → ControlMode) (T : ℝ)
    (N : ℕ) (a b : ℕ → ℝ) :
    IsMaximalMitigationFamily m T N a b ↔
      (∀ j < N, 0 ≤ a j ∧ a j < b j ∧ b j ≤ T) ∧
      (∀ j, j + 1 < N → b j ≤ a (j + 1)) ∧
      (∀ j < N, ∀ t ∈ Set.Ico (a j) (b j), m t = .mitigate) ∧
      (∀ j < N, a j = 0 ∨ ∃ δ > 0, ∀ s ∈ Set.Ioo (a j - δ) (a j), m s ≠ .mitigate) ∧
      (∀ j < N, b j = T ∨ ∃ δ > 0, ∀ s ∈ Set.Ioo (b j) (b j + δ), m s ≠ .mitigate) := by rfl

/-- **Mitigation interval counting lemma**: at most `N_max := ⌈T / Δ_min⌉` disjoint
non-degenerate mitigation windows `[a j, b j) ⊆ [0, T]` can occur when every non-terminal
window (`b j < T`) has length at least `Δ_min`. -/
theorem mitigation_interval_count_le_ceil {T Δ_min : ℝ} {N : ℕ} {a b : ℕ → ℝ}
    (_hT : 0 ≤ T) (hΔ : 0 < Δ_min)
    (ha0 : ∀ j < N, 0 ≤ a j) (hab : ∀ j < N, a j < b j) (hbT : ∀ j < N, b j ≤ T)
    (hdisj : ∀ j, j + 1 < N → b j ≤ a (j + 1))
    (hmin : ∀ j < N, b j < T → Δ_min ≤ b j - a j) :
    N ≤ Nat.ceil (T / Δ_min) := by
  cases N with
  | zero => exact Nat.zero_le _
  | succ k =>
      have hkN : k < k + 1 := Nat.lt_succ_self k
      have hsum_le : ∀ m : ℕ, m < k + 1 →
          (∑ j ∈ Finset.range m, (b j - a j)) ≤ a m := by
        intro m
        induction m with
        | zero =>
            intro hm
            simpa only [Finset.range_zero, Finset.sum_empty] using ha0 0 hm
        | succ m ih =>
            intro hm
            rw [Finset.sum_range_succ]
            have hm' : m < k + 1 := Nat.lt_of_succ_lt hm
            have h1 := ih hm'
            have h2 := hdisj m hm
            linarith
      have hsum_ge : (k : ℝ) * Δ_min ≤ ∑ j ∈ Finset.range k, (b j - a j) := by
        calc (k : ℝ) * Δ_min
          _ = ∑ _j ∈ Finset.range k, Δ_min := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range k, (b j - a j) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_lt : j < k := Finset.mem_range.mp hj
              have hjN : j < k + 1 := hj_lt.trans hkN
              have hj1N : j + 1 < k + 1 := Nat.succ_lt_succ hj_lt
              have hbj_lt : b j < T :=
                (hdisj j hj1N).trans_lt ((hab (j + 1) hj1N).trans_le (hbT (j + 1) hj1N))
              exact hmin j hjN hbj_lt
      have hk_lt_T : (k : ℝ) * Δ_min < T :=
        hsum_ge.trans_lt ((hsum_le k hkN).trans_lt ((hab k hkN).trans_le (hbT k hkN)))
      have hk_lt_div : (k : ℝ) < T / Δ_min := (lt_div_iff₀ hΔ).mpr hk_lt_T
      exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr hk_lt_div)

/-- Under `HasMinDwell m T Δ_min`, every `IsMaximalMitigationFamily m T N a b` satisfies
`N ≤ Nat.ceil (T / Δ_min)`. -/
theorem mitigation_interval_count_le_ceil_of_hasMinDwell {m : ℝ → ControlMode}
    {T Δ_min : ℝ} {N : ℕ} {a b : ℕ → ℝ} (hT : 0 ≤ T) (hΔ : 0 < Δ_min)
    (hdwell : HasMinDwell m T Δ_min) (hfam : IsMaximalMitigationFamily m T N a b) :
    N ≤ Nat.ceil (T / Δ_min) := by
  rw [isMaximalMitigationFamily_iff] at hfam
  rw [hasMinDwell_iff] at hdwell
  refine mitigation_interval_count_le_ceil hT hΔ (fun j hj ↦ (hfam.1 j hj).1)
    (fun j hj ↦ (hfam.1 j hj).2.1) (fun j hj ↦ (hfam.1 j hj).2.2) hfam.2.1
    fun j hj hbj ↦ ?_
  exact (hdwell (hfam.1 j hj).1 (hfam.1 j hj).2.1 (hfam.1 j hj).2.2
    (hfam.2.2.1 j hj) (hfam.2.2.2.1 j hj) (hfam.2.2.2.2 j hj)).1 hbj

end HysteresisPolicy

/-! ### 2. Strict Mitigation Contraction and Susceptibility Bridge -/

section ContractionAssumptions

/-- **Strict contraction in mitigate mode** (`\label{ass:strict_contraction}`): exponential decay
`‖exp (t • A_U2)‖ ≤ M_c * exp (-κ * t)` for `t ≥ 0` with `M_c ≥ 1`, `κ > 0`, `Δ_min > 0`, and
`ρ := M_c * exp (-κ * Δ_min) < 1`. -/
def StrictMitigationContraction {n K : ℕ}
    (A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ) (M_c κ Δ_min : ℝ) : Prop :=
  1 ≤ M_c ∧ 0 < κ ∧ 0 < Δ_min ∧
    (∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • Matrix.toLpCLM 2 A_U2)‖ ≤ M_c * Real.exp (-κ * t)) ∧
    M_c * Real.exp (-κ * Δ_min) < 1

/-- Definitional unfolding of `StrictMitigationContraction`. -/
theorem strictMitigationContraction_def {n K : ℕ}
    (A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ) (M_c κ Δ_min : ℝ) :
    StrictMitigationContraction A_U2 M_c κ Δ_min =
      (1 ≤ M_c ∧ 0 < κ ∧ 0 < Δ_min ∧
        (∀ t : ℝ, 0 ≤ t →
          ‖NormedSpace.exp (t • Matrix.toLpCLM 2 A_U2)‖ ≤ M_c * Real.exp (-κ * t)) ∧
        M_c * Real.exp (-κ * Δ_min) < 1) := by rfl

/-- Characterization of `StrictMitigationContraction`. -/
theorem strictMitigationContraction_iff {n K : ℕ}
    (A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ) (M_c κ Δ_min : ℝ) :
    StrictMitigationContraction A_U2 M_c κ Δ_min ↔
      1 ≤ M_c ∧ 0 < κ ∧ 0 < Δ_min ∧
        (∀ t : ℝ, 0 ≤ t →
          ‖NormedSpace.exp (t • Matrix.toLpCLM 2 A_U2)‖ ≤ M_c * Real.exp (-κ * t)) ∧
        M_c * Real.exp (-κ * Δ_min) < 1 := by rfl

/-- **Mitigation susceptibility contraction** (`\label{ass:mitigation_contraction}`):
`0 < κ` and `susceptibility A_U2 ≤ -κ`. -/
def MitigationSusceptibilityContraction {n K : ℕ}
    (A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ susceptibility A_U2 ≤ -κ

/-- Definitional unfolding of `MitigationSusceptibilityContraction`. -/
theorem mitigationSusceptibilityContraction_def {n K : ℕ}
    (A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ) (κ : ℝ) :
    MitigationSusceptibilityContraction A_U2 κ =
      (0 < κ ∧ susceptibility A_U2 ≤ -κ) := by rfl

/-- Characterization of `MitigationSusceptibilityContraction`. -/
theorem mitigationSusceptibilityContraction_iff {n K : ℕ}
    (A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ) (κ : ℝ) :
    MitigationSusceptibilityContraction A_U2 κ ↔
      0 < κ ∧ susceptibility A_U2 ≤ -κ := by rfl

/-- **Susceptibility-to-contraction bridge**: `susceptibility A_U2 ≤ -κ` (`κ > 0`) implies
`StrictMitigationContraction A_U2 1 κ Δ_min` for any `Δ_min > 0` via the Coppel--Lozinskii
logarithmic-norm exponential bound on `ODE.l1LinearPropagator`. -/
theorem strictMitigationContraction_of_susceptibility {n K : ℕ}
    {A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ} {κ Δ_min : ℝ}
    (hsusc : MitigationSusceptibilityContraction A_U2 κ) (hΔ : 0 < Δ_min) :
    StrictMitigationContraction A_U2 1 κ Δ_min := by
  rw [mitigationSusceptibilityContraction_iff] at hsusc
  rw [strictMitigationContraction_iff]
  refine ⟨le_rfl, hsusc.1, hΔ, fun t ht ↦ ?_, ?_⟩
  · let Aclm : EuclideanSpace ℝ (LiftedIdx n K) →L[ℝ] EuclideanSpace ℝ (LiftedIdx n K) :=
      Matrix.toLpCLM 2 A_U2
    have hprop := ODE.norm_l1LinearPropagator_le_exp_logNorm
      (A := fun _ : ℝ ↦ Aclm) (s := 0) (t := t) ht
      aestronglyMeasurable_const (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hconst := ODE.l1LinearPropagator_const Aclm t 0
    rw [sub_zero] at hconst
    rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hprop
    have hlog : Aclm.logNorm ≤ -κ := by
      simpa only [Aclm, ← Matrix.lpLogNorm_def, ← susceptibility_def] using hsusc.2
    have hmul : t * Aclm.logNorm ≤ -κ * t := by
      have := mul_le_mul_of_nonneg_left hlog ht
      linarith
    simpa only [one_mul] using hprop.trans (Real.exp_le_exp.mpr hmul)
  · rw [one_mul, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsusc.1) hΔ

end ContractionAssumptions

/-! ### 3. Single Mitigation Window Contraction and Subinterval Growth -/

section StepAndSubintervalBounds

private lemma integrableOn_of_memLp_top {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Icc 0 T))) : IntegrableOn f (Icc 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp [Real.volume_Icc]⟩
  exact hf.integrable le_top

private lemma ae_norm_embedState_le_eLpNormEssSup {n K : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Icc 0 T))) :
    ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖embedState (K := K) (f s)‖ ≤
      (eLpNormEssSup (fun τ ↦ embedState (K := K) (f τ))
        (volume.restrict (Icc 0 T))).toReal := by
  let g : ℝ → EuclideanSpace ℝ (LiftedIdx n K) := fun τ ↦ embedState (K := K) (f τ)
  have hg_mem : MemLp g ⊤ (volume.restrict (Icc 0 T)) := by
    simpa only [g, Function.comp_def, embedStateCLM_apply] using
      (embedStateCLM (n := n) (K := K)).comp_memLp' hf
  have hlt : eLpNormEssSup g (volume.restrict (Icc 0 T)) < ⊤ := by
    have hlt' := hg_mem.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at hlt'
    · exact hlt'
    · exact hg_mem.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume.restrict (Icc 0 T))] with s hs
  exact (ENNReal.toReal_le_toReal (by simp) hlt.ne).mpr hs

/-- Finite-horizon subinterval growth bound on `[c, d] ⊆ [0, T]` using only the local operator
norm bound on `[c, d]` and `ODE.le_mul_exp_integral_of_le_add_integral_mul_l1`. -/
private lemma norm_subinterval_le_of_opNorm_bound {n K : ℕ}
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T A_star : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol Apath f T X₀ X)
    (hA_star : 0 ≤ A_star)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ T)
    (hA_bdd : ∀ t ∈ Icc c d, ‖Matrix.toLpCLM 2 (Apath t)‖ ≤ A_star) :
    ∀ t ∈ Icc c d,
      ‖X t‖ ≤ Real.exp (A_star * T) * ‖X c‖ +
        T * Real.exp (A_star * T) *
          (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
            (volume.restrict (Icc 0 T))).toReal := by
  let F_inf : ℝ :=
    (eLpNormEssSup (fun s ↦ embedState (K := K) (f s)) (volume.restrict (Icc 0 T))).toReal
  have hF_nn : 0 ≤ F_inf := ENNReal.toReal_nonneg
  have hT : 0 ≤ T := hc.trans (hcd.trans hd)
  let u : ℝ → ℝ := fun r ↦ ‖X r‖
  have hu_ac0 : AbsolutelyContinuousOnInterval u 0 T :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hX.ac
  have hsub_cd : Icc c d ⊆ Icc 0 T := Icc_subset_Icc hc hd
  have hu_sub : AbsolutelyContinuousOnInterval u c d :=
    hu_ac0.mono (by rw [uIcc_of_le hcd, uIcc_of_le hT]; exact hsub_cd)
  have hu_cont : ContinuousOn u (Icc c d) :=
    hu_sub.continuousOn.mono Set.Icc_subset_uIcc
  have hg_ae : ∀ᵐ s ∂volume.restrict (Icc c d),
      ‖embedState (K := K) (f s)‖ ≤ F_inf :=
    ae_restrict_of_ae_restrict_of_subset hsub_cd (ae_norm_embedState_le_eLpNormEssSup hf_mem)
  have hX_ae : ∀ᵐ s ∂volume.restrict (Icc c d),
      HasDerivAt X (Matrix.toLpCLM 2 (Apath s) (X s) + embedState (f s)) s :=
    ae_restrict_of_ae_restrict_of_subset hsub_cd hX.ae_hasDerivAt
  have hu_diff_ae : ∀ᵐ s ∂volume.restrict (Icc c d), DifferentiableAt ℝ u s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hu_sub.ae_differentiableAt] with s hs hscd
    exact hs (uIcc_of_le hcd ▸ hscd)
  have hderiv_ae : ∀ᵐ s ∂volume.restrict (Icc c d),
      deriv u s ≤ A_star * u s + F_inf := by
    filter_upwards [hu_diff_ae, hX_ae, hg_ae, ae_restrict_mem measurableSet_Icc]
      with s hdiff hderiv hgle hscd
    have h1 : deriv u s ≤
        NormedSpace.normTangentPos (X s)
          (Matrix.toLpCLM 2 (Apath s) (X s) + embedState (f s)) :=
      (ODE.deriv_norm_comp_bounds hderiv hdiff).2
    have h2 : NormedSpace.normTangentPos (X s)
        (Matrix.toLpCLM 2 (Apath s) (X s) + embedState (f s)) ≤
        ‖Matrix.toLpCLM 2 (Apath s) (X s) + embedState (f s)‖ :=
      NormedSpace.normTangentPos_le_norm _ _
    have h3 : ‖Matrix.toLpCLM 2 (Apath s) (X s) + embedState (f s)‖ ≤
        A_star * u s + F_inf := by
      calc ‖Matrix.toLpCLM 2 (Apath s) (X s) + embedState (f s)‖
        _ ≤ ‖Matrix.toLpCLM 2 (Apath s) (X s)‖ + ‖embedState (K := K) (f s)‖ :=
            norm_add_le _ _
        _ ≤ ‖Matrix.toLpCLM 2 (Apath s)‖ * ‖X s‖ + F_inf := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ A_star * u s + F_inf := by
            gcongr; exact hA_bdd s hscd
    exact h1.trans (h2.trans h3)
  have hrhs_int : IntervalIntegrable (fun s ↦ A_star * u s + F_inf) volume c d :=
    ((continuousOn_const.mul hu_cont).add continuousOn_const).intervalIntegrable_of_Icc hcd
  have hgr : ∀ t ∈ Icc c d,
      u t ≤ (u c + (d - c) * F_inf) + ∫ s in c..t, A_star * u s := by
    intro t ht
    have hsub_ct : Icc c t ⊆ Icc c d := Icc_subset_Icc_right ht.2
    have hu_t : AbsolutelyContinuousOnInterval u c t :=
      hu_sub.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hcd]; exact hsub_ct)
    have hint_eq : ∫ s in c..t, deriv u s = u t - u c := hu_t.integral_deriv_eq_sub
    have hrhs_t : IntervalIntegrable (fun s ↦ A_star * u s + F_inf) volume c t :=
      hrhs_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hcd]; exact hsub_ct)
    have hmono : ∫ s in c..t, deriv u s ≤ ∫ s in c..t, (A_star * u s + F_inf) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hu_t.intervalIntegrable_deriv)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hrhs_t) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans hsub_ct) hderiv_ae] with s hs
      exact hs
    have hAu_t : IntervalIntegrable (fun s ↦ A_star * u s) volume c t :=
      (continuousOn_const.mul (hu_cont.mono hsub_ct)).intervalIntegrable_of_Icc ht.1
    have hsplit : (∫ s in c..t, (A_star * u s + F_inf)) =
        (∫ s in c..t, A_star * u s) + (t - c) * F_inf := by
      rw [intervalIntegral.integral_add hAu_t intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    have htc_le : (t - c) * F_inf ≤ (d - c) * F_inf :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 c) hF_nn
    linarith
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hA_star) hgr
  intro t ht
  have ht_bound := hgron t ht
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - c) A_star] at ht_bound
  have hexp_le : Real.exp (A_star * (t - c)) ≤ Real.exp (A_star * T) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hA_star)
    linarith [ht.2]
  have hdc_le : d - c ≤ T := by linarith
  calc u t
    _ ≤ (u c + (d - c) * F_inf) * Real.exp (A_star * (t - c)) := ht_bound
    _ ≤ (u c + T * F_inf) * Real.exp (A_star * T) := by
        refine mul_le_mul (by gcongr)
          hexp_le (Real.exp_nonneg _) ?_
        exact add_nonneg (norm_nonneg _) (mul_nonneg hT hF_nn)
    _ = Real.exp (A_star * T) * u c + T * Real.exp (A_star * T) * F_inf := by ring

/-- **Mitigation window exponential bound** on `[a, a + Δ] ⊆ [0, T]` for any `Δ ≥ 0` when
`Apath = A_U2` on `Icc a (a + Δ)`. -/
theorem norm_mitigation_window_le {n K : ℕ}
    {A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T M_c κ Δ_min a Δ : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hstrict : StrictMitigationContraction A_U2 M_c κ Δ_min)
    (hX : IsLiftedODESol Apath f T X₀ X)
    (ha : 0 ≤ a) (hΔ0 : 0 ≤ Δ) (haΔ : a + Δ ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    (hconst : ∀ t ∈ Icc a (a + Δ), Apath t = A_U2) :
    ‖X (a + Δ)‖ ≤ (M_c * Real.exp (-κ * Δ)) * ‖X a‖ +
      (M_c / κ) * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
        (volume.restrict (Icc 0 T))).toReal := by
  rw [strictMitigationContraction_iff] at hstrict
  obtain ⟨hMc, hκ, _, hexp_bdd, _⟩ := hstrict
  have hMc_nn : 0 ≤ M_c := zero_le_one.trans hMc
  have hf_int : IntegrableOn f (Icc 0 T) := integrableOn_of_memLp_top hf_mem
  let F_inf : ℝ :=
    (eLpNormEssSup (fun s ↦ embedState (K := K) (f s)) (volume.restrict (Icc 0 T))).toReal
  have hF_nn : 0 ≤ F_inf := ENNReal.toReal_nonneg
  have hvoc := hX.eq_variationOfConstants_on hf_int ha (le_add_of_nonneg_right hΔ0) haΔ hconst
    (a + Δ) ⟨le_add_of_nonneg_right hΔ0, le_rfl⟩
  rw [add_sub_cancel_left] at hvoc
  let Aclm := Matrix.toLpCLM 2 A_U2
  have hhom : ‖NormedSpace.exp (Δ • Aclm) (X a)‖ ≤ (M_c * Real.exp (-κ * Δ)) * ‖X a‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hexp_bdd Δ hΔ0) (norm_nonneg _))
  have hsub_int : Icc a (a + Δ) ⊆ Icc 0 T := Icc_subset_Icc ha haΔ
  have hg_ae : ∀ᵐ s, s ∈ Ioc a (a + Δ) →
      ‖NormedSpace.exp ((a + Δ - s) • Aclm) (embedState (K := K) (f s))‖ ≤
        M_c * Real.exp (-κ * (a + Δ - s)) * F_inf := by
    have hfae := (ae_restrict_iff' measurableSet_Ioc).mp
      (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans hsub_int)
        (ae_norm_embedState_le_eLpNormEssSup (K := K) hf_mem))
    filter_upwards [hfae] with s hs hsmem
    have hs_diff : 0 ≤ a + Δ - s := sub_nonneg.mpr hsmem.2
    calc ‖NormedSpace.exp ((a + Δ - s) • Aclm) (embedState (K := K) (f s))‖
      _ ≤ ‖NormedSpace.exp ((a + Δ - s) • Aclm)‖ * ‖embedState (K := K) (f s)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M_c * Real.exp (-κ * (a + Δ - s))) * F_inf :=
          mul_le_mul (hexp_bdd _ hs_diff) (hs hsmem) (norm_nonneg _)
            (mul_nonneg hMc_nn (Real.exp_nonneg _))
  have hbound_int :
      IntervalIntegrable (fun s ↦ M_c * Real.exp (-κ * (a + Δ - s)) * F_inf) volume a (a + Δ) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))).mul
      continuous_const).intervalIntegrable a (a + Δ)
  have hint_norm :
      ‖∫ s in a..(a + Δ), NormedSpace.exp ((a + Δ - s) • Aclm) (embedState (K := K) (f s))‖ ≤
        ∫ s in a..(a + Δ), M_c * Real.exp (-κ * (a + Δ - s)) * F_inf :=
    intervalIntegral.norm_integral_le_of_norm_le (le_add_of_nonneg_right hΔ0) hg_ae hbound_int
  have hexp_int : (∫ s in a..(a + Δ), Real.exp (-κ * (a + Δ - s))) =
      (1 - Real.exp (-κ * Δ)) / κ := by
    let Φ : ℝ → ℝ := fun s ↦ κ⁻¹ * Real.exp (-κ * (a + Δ - s))
    have hΦ_d : ∀ s : ℝ, HasDerivAt Φ (Real.exp (-κ * (a + Δ - s))) s := fun s ↦ by
      have harg : HasDerivAt (fun τ : ℝ ↦ -κ * (a + Δ - τ)) κ s := by
        simpa using (((hasDerivAt_const s (a + Δ)).sub (hasDerivAt_id s)).const_mul (-κ))
      have hexp := harg.exp
      refine (hexp.const_mul κ⁻¹).congr_deriv ?_
      rw [mul_left_comm, inv_mul_cancel₀ hκ.ne', mul_one]
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (-κ * (a + Δ - s))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hΦ_d s)
      (hcont.intervalIntegrable a (a + Δ))]
    simp only [Φ, sub_self, mul_zero, Real.exp_zero, mul_one, add_sub_cancel_left]
    ring
  have hscalar_int : (∫ s in a..(a + Δ), M_c * Real.exp (-κ * (a + Δ - s)) * F_inf) ≤
      (M_c / κ) * F_inf := by
    have hrew : (fun s : ℝ ↦ M_c * Real.exp (-κ * (a + Δ - s)) * F_inf) =
        fun s : ℝ ↦ (M_c * F_inf) * Real.exp (-κ * (a + Δ - s)) := by
      funext s; ring
    rw [hrew, intervalIntegral.integral_const_mul, hexp_int]
    have hfrac : (1 - Real.exp (-κ * Δ)) / κ ≤ 1 / κ :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-κ * Δ)]) hκ.le
    calc (M_c * F_inf) * ((1 - Real.exp (-κ * Δ)) / κ)
      _ ≤ (M_c * F_inf) * (1 / κ) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg hMc_nn hF_nn)
      _ = (M_c / κ) * F_inf := by ring
  calc ‖X (a + Δ)‖
    _ ≤ ‖NormedSpace.exp (Δ • Aclm) (X a)‖ +
        ‖∫ s in a..(a + Δ), NormedSpace.exp ((a + Δ - s) • Aclm)
          (embedState (K := K) (f s))‖ := by
        rw [hvoc]; exact norm_add_le _ _
    _ ≤ (M_c * Real.exp (-κ * Δ)) * ‖X a‖ + (M_c / κ) * F_inf :=
        add_le_add hhom (hint_norm.trans hscalar_int)

/-- **Single mitigation window contraction** (`\label{eq:mitigate_step}`): when `Δ ≥ Δ_min` and
`Apath = A_U2` on `Icc a (a + Δ)`,
`‖X (a + Δ)‖ ≤ (M_c * exp (-κ * Δ_min)) * ‖X a‖ + (M_c / κ) * ‖embedState ∘ f‖_∞`. -/
theorem norm_mitigation_step_le {n K : ℕ}
    {A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T M_c κ Δ_min a Δ : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hstrict : StrictMitigationContraction A_U2 M_c κ Δ_min)
    (hX : IsLiftedODESol Apath f T X₀ X)
    (ha : 0 ≤ a) (hΔ : Δ_min ≤ Δ) (haΔ : a + Δ ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    (hconst : ∀ t ∈ Icc a (a + Δ), Apath t = A_U2) :
    ‖X (a + Δ)‖ ≤ (M_c * Real.exp (-κ * Δ_min)) * ‖X a‖ +
      (M_c / κ) * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
        (volume.restrict (Icc 0 T))).toReal := by
  have hstrict' := hstrict
  rw [strictMitigationContraction_iff] at hstrict'
  obtain ⟨hMc, hκ, hΔmin_pos, _, _⟩ := hstrict'
  have hwin := norm_mitigation_window_le hstrict hX ha (hΔmin_pos.le.trans hΔ) haΔ hf_mem hconst
  have hexp_mono : Real.exp (-κ * Δ) ≤ Real.exp (-κ * Δ_min) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  have hcoef : M_c * Real.exp (-κ * Δ) ≤ M_c * Real.exp (-κ * Δ_min) :=
    mul_le_mul_of_nonneg_left hexp_mono (zero_le_one.trans hMc)
  have hmul : M_c * Real.exp (-κ * Δ) * ‖X a‖ ≤ M_c * Real.exp (-κ * Δ_min) * ‖X a‖ :=
    mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  linarith

private lemma isLiftedODESol_update_endpoint {n K : ℕ}
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hX : IsLiftedODESol Apath f T X₀ X)
    (b : ℝ) (A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ) :
    IsLiftedODESol (fun t ↦ if t = b then A_U2 else Apath t) f T X₀ X := by
  rw [isLiftedODESol_iff]
  refine ⟨hX.ac, hX.initial, ?_⟩
  have hne : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ≠ b := by
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (measure_singleton b)
    simpa using ht
  filter_upwards [hX.ae_hasDerivAt, hne] with t ht htb
  simpa [htb] using ht

/-- Half-open `[a, a + Δ)` version of `norm_mitigation_window_le`. -/
theorem norm_mitigation_window_le_Ico {n K : ℕ}
    {A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T M_c κ Δ_min a Δ : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hstrict : StrictMitigationContraction A_U2 M_c κ Δ_min)
    (hX : IsLiftedODESol Apath f T X₀ X)
    (ha : 0 ≤ a) (hΔ0 : 0 ≤ Δ) (haΔ : a + Δ ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    (hconst : ∀ t ∈ Ico a (a + Δ), Apath t = A_U2) :
    ‖X (a + Δ)‖ ≤ (M_c * Real.exp (-κ * Δ)) * ‖X a‖ +
      (M_c / κ) * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
        (volume.restrict (Icc 0 T))).toReal := by
  refine norm_mitigation_window_le hstrict
    (isLiftedODESol_update_endpoint hX (a + Δ) A_U2) ha hΔ0 haΔ hf_mem fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp
  · simp [hlt.ne, hconst t ⟨ht.1, hlt⟩]

/-- Half-open `[a, a + Δ)` version of `norm_mitigation_step_le`. -/
theorem norm_mitigation_step_le_Ico {n K : ℕ}
    {A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T M_c κ Δ_min a Δ : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hstrict : StrictMitigationContraction A_U2 M_c κ Δ_min)
    (hX : IsLiftedODESol Apath f T X₀ X)
    (ha : 0 ≤ a) (hΔ : Δ_min ≤ Δ) (haΔ : a + Δ ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    (hconst : ∀ t ∈ Ico a (a + Δ), Apath t = A_U2) :
    ‖X (a + Δ)‖ ≤ (M_c * Real.exp (-κ * Δ_min)) * ‖X a‖ +
      (M_c / κ) * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
        (volume.restrict (Icc 0 T))).toReal := by
  refine norm_mitigation_step_le hstrict
    (isLiftedODESol_update_endpoint hX (a + Δ) A_U2) ha hΔ haΔ hf_mem fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp
  · simp [hlt.ne, hconst t ⟨ht.1, hlt⟩]

end StepAndSubintervalBounds

/-! ### 4. Iterated Affine Alternation, Finite-Horizon Bound, and Tail Truncation -/

section TailTruncation

/-- Finite-prefix iterated affine contraction bound: if `u (j + 1) ≤ ρ * (G * u j + F_grow) + F_mit`
for all `j < M` (`0 ≤ ρ`, `0 ≤ G`), then for all `k ≤ M`,
`u k ≤ (ρ * G) ^ k * u 0 + (∑ j ∈ Finset.range k, (ρ * G) ^ j) * (ρ * F_grow + F_mit)`. -/
theorem iterated_affine_contraction_bound_le
    {u : ℕ → ℝ} {ρ G F_grow F_mit : ℝ} {M : ℕ}
    (hρ : 0 ≤ ρ) (hG : 0 ≤ G)
    (hstep : ∀ j < M, u (j + 1) ≤ ρ * (G * u j + F_grow) + F_mit) :
    ∀ k ≤ M,
      u k ≤ (ρ * G) ^ k * u 0 +
        (∑ j ∈ Finset.range k, (ρ * G) ^ j) * (ρ * F_grow + F_mit) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
      have hkM : k < M := hk
      have ihk := ih hkM.le
      have hmul : ρ * G * u k ≤ ρ * G * ((ρ * G) ^ k * u 0 +
          (∑ j ∈ Finset.range k, (ρ * G) ^ j) * (ρ * F_grow + F_mit)) :=
        mul_le_mul_of_nonneg_left ihk (mul_nonneg hρ hG)
      have hstep_k := hstep k hkM
      have hexp : u (k + 1) ≤ (ρ * G) ^ (k + 1) * u 0 +
          (1 + ρ * G * ∑ j ∈ Finset.range k, (ρ * G) ^ j) * (ρ * F_grow + F_mit) := by
        calc u (k + 1)
          _ ≤ ρ * G * u k + (ρ * F_grow + F_mit) := by linarith
          _ ≤ ρ * G * ((ρ * G) ^ k * u 0 +
                (∑ j ∈ Finset.range k, (ρ * G) ^ j) * (ρ * F_grow + F_mit)) +
              (ρ * F_grow + F_mit) := by linarith
          _ = (ρ * G) ^ (k + 1) * u 0 +
              (1 + ρ * G * ∑ j ∈ Finset.range k, (ρ * G) ^ j) * (ρ * F_grow + F_mit) := by
              rw [pow_succ']; ring
      have hsum : 1 + ρ * G * ∑ j ∈ Finset.range k, (ρ * G) ^ j =
          ∑ j ∈ Finset.range (k + 1), (ρ * G) ^ j := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ']
      rwa [hsum] at hexp

/-- Global iterated affine contraction bound for a sequence satisfying
`u (j + 1) ≤ ρ * (G * u j + F_grow) + F_mit` for all `j : ℕ`. -/
theorem iterated_affine_contraction_bound
    {u : ℕ → ℝ} {ρ G F_grow F_mit : ℝ}
    (hρ : 0 ≤ ρ) (hG : 0 ≤ G)
    (hstep : ∀ j : ℕ, u (j + 1) ≤ ρ * (G * u j + F_grow) + F_mit) :
    ∀ k : ℕ,
      u k ≤ (ρ * G) ^ k * u 0 +
        (∑ j ∈ Finset.range k, (ρ * G) ^ j) * (ρ * F_grow + F_mit) :=
  fun k ↦ iterated_affine_contraction_bound_le hρ hG (fun j _ ↦ hstep j) k le_rfl

/-- Explicit initial-state amplification constant `C_T` from alternating growth/mitigation
intervals over `[0, T]` with at most `N_max := ⌈T / Δ_min⌉` mitigation windows. -/
noncomputable def dddasConstC (A_star M_c κ Δ_min T : ℝ) : ℝ :=
  let N_max := Nat.ceil (T / Δ_min)
  let ρ := M_c * Real.exp (-κ * Δ_min)
  let G := Real.exp (A_star * T)
  M_c * G * max 1 ((ρ * G) ^ N_max)

/-- Definitional unfolding of `dddasConstC`. -/
theorem dddasConstC_def (A_star M_c κ Δ_min T : ℝ) :
    dddasConstC A_star M_c κ Δ_min T =
      let N_max := Nat.ceil (T / Δ_min)
      let ρ := M_c * Real.exp (-κ * Δ_min)
      let G := Real.exp (A_star * T)
      M_c * G * max 1 ((ρ * G) ^ N_max) := by rfl

/-- Explicit forcing amplification constant `D_T` from alternating growth/mitigation intervals
over `[0, T]` with at most `N_max := ⌈T / Δ_min⌉` mitigation windows. -/
noncomputable def dddasConstD (A_star M_c κ Δ_min T : ℝ) : ℝ :=
  let N_max := Nat.ceil (T / Δ_min)
  let ρ := M_c * Real.exp (-κ * Δ_min)
  let G := Real.exp (A_star * T)
  M_c * G * (∑ j ∈ Finset.range N_max, (ρ * G) ^ j) * (ρ * T * G + M_c / κ) +
    M_c * T * G + M_c / κ

/-- Definitional unfolding of `dddasConstD`. -/
theorem dddasConstD_def (A_star M_c κ Δ_min T : ℝ) :
    dddasConstD A_star M_c κ Δ_min T =
      let N_max := Nat.ceil (T / Δ_min)
      let ρ := M_c * Real.exp (-κ * Δ_min)
      let G := Real.exp (A_star * T)
      M_c * G * (∑ j ∈ Finset.range N_max, (ρ * G) ^ j) * (ρ * T * G + M_c / κ) +
        M_c * T * G + M_c / κ := by rfl

/-- Deterministic alternating growth/mitigation pathwise bound `C_T * ‖X₀‖ + D_T * ‖f̃‖_∞`. -/
noncomputable def dddasAlternatingBound (A_star M_c κ Δ_min T normX0 fEssSup : ℝ) : ℝ :=
  dddasConstC A_star M_c κ Δ_min T * normX0 +
    dddasConstD A_star M_c κ Δ_min T * fEssSup

/-- Definitional unfolding of `dddasAlternatingBound`. -/
theorem dddasAlternatingBound_def (A_star M_c κ Δ_min T normX0 fEssSup : ℝ) :
    dddasAlternatingBound A_star M_c κ Δ_min T normX0 fEssSup =
      dddasConstC A_star M_c κ Δ_min T * normX0 +
        dddasConstD A_star M_c κ Δ_min T * fEssSup := by rfl

/-- Combined deterministic truncation bound `M_T` combining the alternating `N_max`
growth/mitigation bound and the uniform finite-horizon Grönwall bound. -/
noncomputable def dddasTruncationBound (A_star M_c κ Δ_min T normX0 fEssSup : ℝ) : ℝ :=
  min (dddasAlternatingBound A_star M_c κ Δ_min T normX0 fEssSup)
    ((normX0 + T * fEssSup) * Real.exp (A_star * T))

/-- Definitional unfolding of `dddasTruncationBound`. -/
theorem dddasTruncationBound_def (A_star M_c κ Δ_min T normX0 fEssSup : ℝ) :
    dddasTruncationBound A_star M_c κ Δ_min T normX0 fEssSup =
      min (dddasAlternatingBound A_star M_c κ Δ_min T normX0 fEssSup)
        ((normX0 + T * fEssSup) * Real.exp (A_star * T)) := by rfl

private lemma a_mono_of_family {m : ℝ → ControlMode} {T : ℝ} {N : ℕ} {a b : ℕ → ℝ}
    (hfam : IsMaximalMitigationFamily m T N a b) :
    ∀ {i j : ℕ}, i ≤ j → j < N → a i ≤ a j := by
  rw [isMaximalMitigationFamily_iff] at hfam
  intro i j hij
  induction hij with
  | refl => intro _; exact le_rfl
  | @step m hm ih =>
      intro hmN
      exact (ih (Nat.lt_of_succ_lt hmN)).trans
        ((hfam.1 m (Nat.lt_of_succ_lt hmN)).2.1.le.trans (hfam.2.1 m hmN))

private lemma b_mono_of_family {m : ℝ → ControlMode} {T : ℝ} {N : ℕ} {a b : ℕ → ℝ}
    (hfam : IsMaximalMitigationFamily m T N a b) :
    ∀ {i j : ℕ}, i ≤ j → j < N → b i ≤ b j := by
  rw [isMaximalMitigationFamily_iff] at hfam
  intro i j hij
  induction hij with
  | refl => intro _; exact le_rfl
  | @step m hm ih =>
      intro hmN
      exact (ih (Nat.lt_of_succ_lt hmN)).trans
        ((hfam.2.1 m hmN).trans (hfam.1 (m + 1) hmN).2.1.le)

private lemma pow_le_max_one_pow {r : ℝ} (hr : 0 ≤ r) {k N_max : ℕ} (hk : k ≤ N_max) :
    r ^ k ≤ max 1 (r ^ N_max) := by
  rcases le_total r 1 with hr1 | h1r
  · exact (pow_le_one₀ hr hr1).trans (le_max_left _ _)
  · exact (pow_le_pow_right₀ h1r hk).trans (le_max_right _ _)

/-- **Pathwise alternating growth/mitigation bound**: for any single trajectory with `N` maximal
mitigation windows `[a j, b j)` on which `Apath = A_U2` (and uniform bound `A_star` outside open
mitigation interiors), `N ≤ ⌈T / Δ_min⌉` and `sup_{t ∈ [0, T]} ‖X t‖ ≤ dddasAlternatingBound`. -/
theorem dddas_alternating_schedule_bound {n K : ℕ}
    {A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {Apath : ℝ → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {m : ℝ → ControlMode}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T A_star M_c κ Δ_min : ℝ}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    {N : ℕ} {a b : ℕ → ℝ}
    (hA_star : 0 ≤ A_star)
    (hstrict : StrictMitigationContraction A_U2 M_c κ Δ_min)
    (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    (hX : IsLiftedODESol Apath f T X₀ X)
    (hdwell : HasMinDwell m T Δ_min)
    (hfam : IsMaximalMitigationFamily m T N a b)
    (hmit : ∀ j < N, ∀ t ∈ Set.Ico (a j) (b j), Apath t = A_U2)
    (hA_nonmit : ∀ t ∈ Icc 0 T, (∀ j < N, t ∉ Set.Ioo (a j) (b j)) →
      ‖Matrix.toLpCLM 2 (Apath t)‖ ≤ A_star) :
    N ≤ Nat.ceil (T / Δ_min) ∧
      (∀ t ∈ Icc 0 T, ‖X t‖ ≤ dddasAlternatingBound A_star M_c κ Δ_min T ‖X₀‖
        (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
          (volume.restrict (Icc 0 T))).toReal) ∧
      burstSize X T ≤ dddasAlternatingBound A_star M_c κ Δ_min T ‖X₀‖
        (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
          (volume.restrict (Icc 0 T))).toReal := by
  have hstrict' := hstrict
  rw [strictMitigationContraction_iff] at hstrict'
  obtain ⟨hMc, hκ, hΔ, _, _⟩ := hstrict'
  have hMc_nn : 0 ≤ M_c := zero_le_one.trans hMc
  have hN_le : N ≤ Nat.ceil (T / Δ_min) :=
    mitigation_interval_count_le_ceil_of_hasMinDwell hT hΔ hdwell hfam
  let N_max := Nat.ceil (T / Δ_min)
  let ρ := M_c * Real.exp (-κ * Δ_min)
  let G := Real.exp (A_star * T)
  let F_inf : ℝ :=
    (eLpNormEssSup (fun s ↦ embedState (K := K) (f s)) (volume.restrict (Icc 0 T))).toReal
  let F_grow := T * G * F_inf
  let F_mit := (M_c / κ) * F_inf
  have hρ_nn : 0 ≤ ρ := mul_nonneg hMc_nn (Real.exp_nonneg _)
  have hG_nn : 0 ≤ G := Real.exp_nonneg _
  have hF_nn : 0 ≤ F_inf := ENNReal.toReal_nonneg
  have hFg_nn : 0 ≤ F_grow := mul_nonneg (mul_nonneg hT hG_nn) hF_nn
  have hFm_nn : 0 ≤ F_mit := mul_nonneg (div_nonneg hMc_nn hκ.le) hF_nn
  let start : ℕ → ℝ := fun j ↦ if j = 0 then 0 else b (j - 1)
  have hfam' := hfam
  rw [isMaximalMitigationFamily_iff] at hfam'
  have hstart_bounds : ∀ j < N, 0 ≤ start j ∧ start j ≤ a j := by
    intro j hj
    cases j with
    | zero =>
        simp only [start, ↓reduceIte]
        exact ⟨le_rfl, (hfam'.1 0 hj).1⟩
    | succ i =>
        simp only [start, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hiN : i < N := Nat.lt_of_succ_lt hj
        exact ⟨(hfam'.1 i hiN).1.trans (hfam'.1 i hiN).2.1.le, hfam'.2.1 i hj⟩
  have hnonmit_seg : ∀ j < N, ∀ t ∈ Icc (start j) (a j),
      ∀ i < N, t ∉ Set.Ioo (a i) (b i) := by
    intro j hj t ht i hiN hmem
    rcases lt_or_ge i j with hij | hji
    · have hbi : b i ≤ start j := by
        cases j with
        | zero => exact absurd hij (Nat.not_lt_zero i)
        | succ m =>
            simpa only [start, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel] using
              b_mono_of_family hfam (Nat.lt_succ_iff.mp hij) (Nat.lt_of_succ_lt hj)
      linarith [ht.1, hmem.2]
    · have hai : a j ≤ a i := a_mono_of_family hfam hji hiN
      linarith [ht.2, hmem.1]
  have hgrowth_seg : ∀ j < N, ∀ t ∈ Icc (start j) (a j),
      ‖X t‖ ≤ G * ‖X (start j)‖ + F_grow := by
    intro j hj t ht
    have hsb := hstart_bounds j hj
    have haT : a j ≤ T := (hfam'.1 j hj).2.2.trans' (hfam'.1 j hj).2.1.le
    have hsub : Icc (start j) (a j) ⊆ Icc 0 T := Icc_subset_Icc hsb.1 haT
    exact norm_subinterval_le_of_opNorm_bound hX hA_star hf_mem hsb.1 hsb.2 haT
      (fun s hs ↦ hA_nonmit s (hsub hs) (hnonmit_seg j hj s hs)) t ht
  let u : ℕ → ℝ := fun j ↦ if j = 0 then ‖X 0‖ else ‖X (b (j - 1))‖
  have hu0 : u 0 = ‖X₀‖ := by simp [u, hX.initial]
  have hu_start : ∀ j, ‖X (start j)‖ = u j := fun j ↦ by
    cases j <;> simp [start, u]
  let M_full : ℕ := if N = 0 then 0 else if b (N - 1) < T then N else N - 1
  have hM_le_Nmax : M_full ≤ N_max := by
    by_cases hN0 : N = 0
    · simp [M_full, hN0]
    · by_cases hblt : b (N - 1) < T
      · simp only [M_full, hN0, ↓reduceIte, hblt]; exact hN_le
      · simp only [M_full, hN0, ↓reduceIte, hblt]; exact (Nat.sub_le N 1).trans hN_le
  have hu_step : ∀ j < M_full, u (j + 1) ≤ ρ * (G * u j + F_grow) + F_mit := by
    intro j hjM
    have hN0 : N ≠ 0 := by
      intro h0
      simp [M_full, h0] at hjM
    have hjN : j < N := by
      by_cases hblt : b (N - 1) < T
      · simpa [M_full, hN0, hblt] using hjM
      · have : M_full = N - 1 := by simp [M_full, hN0, hblt]
        rw [this] at hjM
        exact hjM.trans_le (Nat.sub_le N 1)
    have hbj_lt : b j < T := by
      by_cases hblt : b (N - 1) < T
      · rcases eq_or_lt_of_le (Nat.lt_iff_le_pred (Nat.pos_of_ne_zero hN0) |>.mp hjN) with
          rfl | hlt
        · exact hblt
        · exact (b_mono_of_family hfam hlt.le (Nat.sub_lt (Nat.pos_of_ne_zero hN0)
            one_pos)).trans_lt hblt
      · have hj_lt_pred : j < N - 1 := by simpa [M_full, hN0, hblt] using hjM
        have hj1N : j + 1 < N := by omega
        exact (hfam'.2.1 j hj1N).trans_lt
          ((hfam'.1 (j + 1) hj1N).2.1.trans_le (hfam'.1 (j + 1) hj1N).2.2)
    have hmin_j : Δ_min ≤ b j - a j := by
      rw [hasMinDwell_iff] at hdwell
      exact (hdwell (hfam'.1 j hjN).1 (hfam'.1 j hjN).2.1 (hfam'.1 j hjN).2.2
        (hfam'.2.2.1 j hjN) (hfam'.2.2.2.1 j hjN) (hfam'.2.2.2.2 j hjN)).1 hbj_lt
    have hXa : ‖X (a j)‖ ≤ G * u j + F_grow := by
      rw [← hu_start j]
      exact hgrowth_seg j hjN (a j) ⟨(hstart_bounds j hjN).2, le_rfl⟩
    have hmit_step := norm_mitigation_step_le_Ico hstrict hX (hfam'.1 j hjN).1 hmin_j
      (by rw [add_sub_cancel]; exact (hfam'.1 j hjN).2.2) hf_mem
      (by rw [add_sub_cancel]; exact hmit j hjN)
    rw [add_sub_cancel] at hmit_step
    have hu_succ : u (j + 1) = ‖X (b j)‖ := by simp [u]
    rw [hu_succ]
    have hmul : ρ * ‖X (a j)‖ ≤ ρ * (G * u j + F_grow) := mul_le_mul_of_nonneg_left hXa hρ_nn
    linarith
  let U_max := max 1 ((ρ * G) ^ N_max) * ‖X₀‖ +
    (∑ i ∈ Finset.range N_max, (ρ * G) ^ i) * (ρ * F_grow + F_mit)
  have hU_nn : 0 ≤ U_max := add_nonneg
    (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (norm_nonneg _))
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (mul_nonneg hρ_nn hG_nn) _)
      (add_nonneg (mul_nonneg hρ_nn hFg_nn) hFm_nn))
  have hu_le_Umax : ∀ k ≤ M_full, u k ≤ U_max := by
    intro k hkM
    have hk_iter := iterated_affine_contraction_bound_le hρ_nn hG_nn hu_step k hkM
    rw [hu0] at hk_iter
    have hpow : (ρ * G) ^ k * ‖X₀‖ ≤ max 1 ((ρ * G) ^ N_max) * ‖X₀‖ :=
      mul_le_mul_of_nonneg_right
        (pow_le_max_one_pow (mul_nonneg hρ_nn hG_nn) (hkM.trans hM_le_Nmax)) (norm_nonneg _)
    have hsum : (∑ i ∈ Finset.range k, (ρ * G) ^ i) * (ρ * F_grow + F_mit) ≤
        (∑ i ∈ Finset.range N_max, (ρ * G) ^ i) * (ρ * F_grow + F_mit) := by
      refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (mul_nonneg hρ_nn hFg_nn) hFm_nn)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (hkM.trans hM_le_Nmax))
        fun _ _ _ ↦ pow_nonneg (mul_nonneg hρ_nn hG_nn) _
    exact hk_iter.trans (add_le_add hpow hsum)
  have hM_eq_alt : M_c * (G * U_max + F_grow) + F_mit =
      dddasAlternatingBound A_star M_c κ Δ_min T ‖X₀‖ F_inf := by
    simp only [dddasAlternatingBound_def, dddasConstC_def, dddasConstD_def,
      U_max, F_grow, F_mit, G, ρ, N_max]
    ring
  have hpt_bound : ∀ t ∈ Icc 0 T,
      ‖X t‖ ≤ dddasAlternatingBound A_star M_c κ Δ_min T ‖X₀‖ F_inf := by
    intro t ht
    rw [← hM_eq_alt]
    by_cases hN0 : N = 0
    · have h0 := norm_subinterval_le_of_opNorm_bound hX hA_star hf_mem le_rfl hT le_rfl
        (fun s hs ↦ hA_nonmit s hs (fun j hj ↦ absurd hj (by omega))) t ht
      have hX0 : G * ‖X 0‖ + F_grow ≤ G * U_max + F_grow := by
        have h0_le : ‖X 0‖ ≤ U_max := by
          have hu0_le := hu_le_Umax 0 (Nat.zero_le _)
          simpa [u] using hu0_le
        have hmul := mul_le_mul_of_nonneg_left h0_le hG_nn
        linarith
      have hG_bound : ‖X t‖ ≤ G * U_max + F_grow := h0.trans hX0
      have hM_ge : G * U_max + F_grow ≤ M_c * (G * U_max + F_grow) + F_mit := by
        have hnn : 0 ≤ G * U_max + F_grow := add_nonneg (mul_nonneg hG_nn hU_nn) hFg_nn
        calc G * U_max + F_grow
          _ = 1 * (G * U_max + F_grow) + 0 := by ring
          _ ≤ M_c * (G * U_max + F_grow) + F_mit :=
              add_le_add (mul_le_mul_of_nonneg_right hMc hnn) hFm_nn
      exact hG_bound.trans hM_ge
    · by_cases hEx : ∃ j : ℕ, j < N ∧ t ≤ b j
      · classical
        have hj_spec : Nat.find hEx < N ∧ t ≤ b (Nat.find hEx) := Nat.find_spec hEx
        set j := Nat.find hEx with hj_def
        have hjN : j < N := hj_spec.1
        have htb : t ≤ b j := hj_spec.2
        have hst_t : start j ≤ t := by
          rcases hj_eq : j with _ | i
          · simpa [start] using ht.1
          · have hilt : i < Nat.find hEx := by omega
            have hi_not : ¬(i < N ∧ t ≤ b i) := Nat.find_min hEx hilt
            have hiN : i < N := by omega
            have hbi_lt : b i < t := lt_of_not_ge fun hle ↦ hi_not ⟨hiN, hle⟩
            simpa [start] using hbi_lt.le
        have hjM : j ≤ M_full := by
          by_cases hblt : b (N - 1) < T
          · simp only [M_full, hN0, ↓reduceIte, hblt]; exact hjN.le
          · simp only [M_full, hN0, ↓reduceIte, hblt]; omega
        have huj_le : u j ≤ U_max := hu_le_Umax j hjM
        by_cases hta : t ≤ a j
        · have hseg := hgrowth_seg j hjN t ⟨hst_t, hta⟩
          rw [hu_start j] at hseg
          have hmul := mul_le_mul_of_nonneg_left huj_le hG_nn
          have hG_bound : ‖X t‖ ≤ G * U_max + F_grow := by linarith
          have hM_ge : G * U_max + F_grow ≤ M_c * (G * U_max + F_grow) + F_mit := by
            have hnn : 0 ≤ G * U_max + F_grow := add_nonneg (mul_nonneg hG_nn hU_nn) hFg_nn
            calc G * U_max + F_grow
              _ = 1 * (G * U_max + F_grow) + 0 := by ring
              _ ≤ M_c * (G * U_max + F_grow) + F_mit :=
                  add_le_add (mul_le_mul_of_nonneg_right hMc hnn) hFm_nn
          exact hG_bound.trans hM_ge
        · have hat : a j ≤ t := (lt_of_not_ge hta).le
          have hXa : ‖X (a j)‖ ≤ G * U_max + F_grow := by
            have hseg := hgrowth_seg j hjN (a j) ⟨(hstart_bounds j hjN).2, le_rfl⟩
            rw [hu_start j] at hseg
            have hmul := mul_le_mul_of_nonneg_left huj_le hG_nn
            linarith
          have hwin := norm_mitigation_window_le_Ico hstrict hX (hfam'.1 j hjN).1
            (sub_nonneg.mpr hat) (by rw [add_sub_cancel]; exact htb.trans (hfam'.1 j hjN).2.2)
            hf_mem (by
              rw [add_sub_cancel]
              intro s hs
              exact hmit j hjN s ⟨hs.1, hs.2.trans_le htb⟩)
          rw [add_sub_cancel] at hwin
          have hexp_le1 : Real.exp (-κ * (t - a j)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (sub_nonneg.mpr hat)
          have hMexp : M_c * Real.exp (-κ * (t - a j)) ≤ M_c := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_le1 hMc_nn
          have hprod : M_c * Real.exp (-κ * (t - a j)) * ‖X (a j)‖ ≤ M_c * (G * U_max + F_grow) :=
            mul_le_mul hMexp hXa (norm_nonneg _) hMc_nn
          linarith
      · push Not at hEx
        have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
        have hpredN : N - 1 < N := Nat.sub_lt hN_pos one_pos
        have hb_lt_t : b (N - 1) < t := hEx (N - 1) hpredN
        have hblt : b (N - 1) < T := hb_lt_t.trans_le ht.2
        have hNM : N ≤ M_full := by simp [M_full, hN0, hblt]
        have huN_le : ‖X (b (N - 1))‖ ≤ U_max := by
          have huN_eq : u N = ‖X (b (N - 1))‖ := by simp [u, hN0]
          rw [← huN_eq]
          exact hu_le_Umax N hNM
        have hsub_tail : Icc (b (N - 1)) T ⊆ Icc 0 T :=
          Icc_subset_Icc ((hfam'.1 (N - 1) hpredN).1.trans (hfam'.1 (N - 1) hpredN).2.1.le)
            le_rfl
        have htail_nonmit : ∀ s ∈ Icc (b (N - 1)) T,
            ∀ i < N, s ∉ Set.Ioo (a i) (b i) := by
          intro s hs i hiN hmem
          have hi_le : i ≤ N - 1 := Nat.lt_succ_iff.mp (by omega)
          have hbi : b i ≤ b (N - 1) := b_mono_of_family hfam hi_le hpredN
          linarith [hs.1, hmem.2]
        have htail := norm_subinterval_le_of_opNorm_bound hX hA_star hf_mem
          ((hfam'.1 (N - 1) hpredN).1.trans (hfam'.1 (N - 1) hpredN).2.1.le)
          (hfam'.1 (N - 1) hpredN).2.2 le_rfl
          (fun s hs ↦ hA_nonmit s (hsub_tail hs) (htail_nonmit s hs)) t ⟨hb_lt_t.le, ht.2⟩
        have hmul := mul_le_mul_of_nonneg_left huN_le hG_nn
        have hG_bound : ‖X t‖ ≤ G * U_max + F_grow := by linarith
        have hM_ge : G * U_max + F_grow ≤ M_c * (G * U_max + F_grow) + F_mit := by
          have hnn : 0 ≤ G * U_max + F_grow := add_nonneg (mul_nonneg hG_nn hU_nn) hFg_nn
          calc G * U_max + F_grow
            _ = 1 * (G * U_max + F_grow) + 0 := by ring
            _ ≤ M_c * (G * U_max + F_grow) + F_mit :=
                add_le_add (mul_le_mul_of_nonneg_right hMc hnn) hFm_nn
        exact hG_bound.trans hM_ge
  refine ⟨hN_le, hpt_bound, burstSize_le_of_forall hT fun t ht ↦ ?_⟩
  exact (energy_le_norm X t).trans (hpt_bound t ht)

/-- **Combined deterministic pathwise bound** for any single trajectory with a maximal mitigation
schedule `(N, a, b)`: proves `N ≤ ⌈T / Δ_min⌉`, `‖X t‖ ≤ M_T` on `[0, T]`, and
`burstSize X T ≤ M_T` where `M_T := dddasTruncationBound`. -/
theorem dddas_pathwise_bound {Z : Type*} {n K : ℕ}
    {A : Z → ControlMode → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {A_star M_c κ Δ_min T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : ℝ → Z} {m : ℝ → ControlMode}
    {X : ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    {N : ℕ} {a b : ℕ → ℝ}
    (hA_star : 0 ≤ A_star)
    (hA_bdd : ∀ (i : Z) (c : ControlMode), ‖Matrix.toLpCLM 2 (A i c)‖ ≤ A_star)
    (hstrict : StrictMitigationContraction A_U2 M_c κ Δ_min)
    (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    (hX : IsLiftedODESol (fun t ↦ A (z t) (m t)) f T X₀ X)
    (hdwell : HasMinDwell m T Δ_min)
    (hfam : IsMaximalMitigationFamily m T N a b)
    (hmit : ∀ j < N, ∀ t ∈ Set.Ico (a j) (b j), A (z t) (m t) = A_U2) :
    N ≤ Nat.ceil (T / Δ_min) ∧
      (∀ t ∈ Icc 0 T, ‖X t‖ ≤ dddasTruncationBound A_star M_c κ Δ_min T ‖X₀‖
        (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
          (volume.restrict (Icc 0 T))).toReal) ∧
      burstSize X T ≤ dddasTruncationBound A_star M_c κ Δ_min T ‖X₀‖
        (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
          (volume.restrict (Icc 0 T))).toReal := by
  have halt := dddas_alternating_schedule_bound hA_star hstrict hT hf_mem hX hdwell hfam hmit
    (fun t _ _ ↦ hA_bdd (z t) (m t))
  have hunif : ∀ t ∈ Icc 0 T, ‖X t‖ ≤
      (‖X₀‖ + T * (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
        (volume.restrict (Icc 0 T))).toReal) * Real.exp (A_star * T) := by
    intro t ht
    have h0 := norm_subinterval_le_of_opNorm_bound hX hA_star hf_mem le_rfl hT le_rfl
      (fun s _ ↦ hA_bdd (z s) (m s)) t ht
    rw [hX.initial] at h0
    linarith
  have hpt : ∀ t ∈ Icc 0 T, ‖X t‖ ≤ dddasTruncationBound A_star M_c κ Δ_min T ‖X₀‖
      (eLpNormEssSup (fun s ↦ embedState (K := K) (f s))
        (volume.restrict (Icc 0 T))).toReal := fun t ht ↦ by
    rw [dddasTruncationBound_def]
    exact le_min (halt.2.1 t ht) (hunif t ht)
  exact ⟨halt.1, hpt, burstSize_le_of_forall hT fun t ht ↦ (energy_le_norm X t).trans (hpt t ht)⟩

/-- **Finite-horizon bound and tail truncation under DDDAS** (`\label{thm:dddas_trunc}`,
`\label{thm:dddas}`): on any probability space `(Ω, P)` with sample-path solutions satisfying
`HasMinDwell` and a pathwise maximal mitigation schedule, every sample path satisfies
`sup_{0 ≤ t ≤ T} ‖X ω t‖ ≤ M_T` and `B_T ≤ M_T`, so `P.real {ω | B_T ≤ M_T} = 1` and
`P.real {ω | b < B_T} = 0` for all `b > M_T`. -/
theorem dddas_finite_horizon_bound_and_truncation {Ω Z : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n K : ℕ}
    {A : Z → ControlMode → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {A_star M_c κ Δ_min T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → Z} {m : Ω → ℝ → ControlMode}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hA_star : 0 ≤ A_star)
    (hA_bdd : ∀ (i : Z) (c : ControlMode), ‖Matrix.toLpCLM 2 (A i c)‖ ≤ A_star)
    (hstrict : StrictMitigationContraction A_U2 M_c κ Δ_min)
    (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    (hX : ∀ ω, IsLiftedODESol (fun t ↦ A (z ω t) (m ω t)) f T X₀ (X ω))
    (hdwell : ∀ ω, HasMinDwell (m ω) T Δ_min)
    (hsched : ∀ ω, ∃ (N : ℕ) (a b : ℕ → ℝ),
      IsMaximalMitigationFamily (m ω) T N a b ∧
      ∀ j < N, ∀ t ∈ Set.Ico (a j) (b j), A (z ω t) (m ω t) = A_U2) :
    let M_T := dddasTruncationBound A_star M_c κ Δ_min T ‖X₀‖
      (eLpNormEssSup (fun s ↦ embedState (K := K) (f s)) (volume.restrict (Icc 0 T))).toReal
    (∀ ω, ∀ t ∈ Icc 0 T, ‖X ω t‖ ≤ M_T) ∧
      (∀ ω, burstSize (X ω) T ≤ M_T) ∧
      P.real {ω | burstSize (X ω) T ≤ M_T} = 1 ∧
      ∀ b > M_T, P.real {ω | b < burstSize (X ω) T} = 0 := by
  intro M_T
  have hpath : ∀ ω, (∀ t ∈ Icc 0 T, ‖X ω t‖ ≤ M_T) ∧ burstSize (X ω) T ≤ M_T := by
    intro ω
    obtain ⟨N, a, b, hfam, hmit⟩ := hsched ω
    have hpb := dddas_pathwise_bound hA_star hA_bdd hstrict hT hf_mem
      (hX ω) (hdwell ω) hfam hmit
    exact ⟨hpb.2.1, hpb.2.2⟩
  have hset1 : {ω | burstSize (X ω) T ≤ M_T} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ω ↦ (hpath ω).2
  refine ⟨fun ω ↦ (hpath ω).1, fun ω ↦ (hpath ω).2, ?_, fun b hb ↦ ?_⟩
  · rw [hset1, measureReal_def, measure_univ, ENNReal.toReal_one]
  · have hsub : {ω | b < burstSize (X ω) T} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (hpath ω).2.trans hb.le
    rw [hsub, measureReal_empty]

/-- Almost-sure variant of `dddas_finite_horizon_bound_and_truncation` (`\label{thm:dddas}`):
if almost every sample path admits a minimum-dwell mitigation schedule, then `B_T ≤ M_T` almost
surely and `P.real {ω | b < B_T} = 0` for all `b > M_T`. -/
theorem dddas_tail_truncation_ae {Ω Z : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n K : ℕ}
    {A : Z → ControlMode → Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {A_U2 : Matrix (LiftedIdx n K) (LiftedIdx n K) ℝ}
    {A_star M_c κ Δ_min T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {X₀ : EuclideanSpace ℝ (LiftedIdx n K)}
    {z : Ω → ℝ → Z} {m : Ω → ℝ → ControlMode}
    {X : Ω → ℝ → EuclideanSpace ℝ (LiftedIdx n K)}
    (hA_star : 0 ≤ A_star)
    (hA_bdd : ∀ (i : Z) (c : ControlMode), ‖Matrix.toLpCLM 2 (A i c)‖ ≤ A_star)
    (hstrict : StrictMitigationContraction A_U2 M_c κ Δ_min)
    (hT : 0 ≤ T)
    (hf_mem : MemLp f ⊤ (volume.restrict (Icc 0 T)))
    (h_ae : ∀ᵐ ω ∂P,
      IsLiftedODESol (fun t ↦ A (z ω t) (m ω t)) f T X₀ (X ω) ∧
      HasMinDwell (m ω) T Δ_min ∧
      ∃ (N : ℕ) (a b : ℕ → ℝ),
        IsMaximalMitigationFamily (m ω) T N a b ∧
        ∀ j < N, ∀ t ∈ Set.Ico (a j) (b j), A (z ω t) (m ω t) = A_U2) :
    let M_T := dddasTruncationBound A_star M_c κ Δ_min T ‖X₀‖
      (eLpNormEssSup (fun s ↦ embedState (K := K) (f s)) (volume.restrict (Icc 0 T))).toReal
    (∀ᵐ ω ∂P, burstSize (X ω) T ≤ M_T) ∧
      ∀ b > M_T, P.real {ω | b < burstSize (X ω) T} = 0 := by
  intro M_T
  have hae_le : ∀ᵐ ω ∂P, burstSize (X ω) T ≤ M_T := by
    filter_upwards [h_ae] with ω ⟨hXω, hdω, N, a, b, hfam, hmit⟩
    exact (dddas_pathwise_bound hA_star hA_bdd hstrict hT hf_mem hXω hdω hfam hmit).2.2
  refine ⟨hae_le, fun b hb ↦ ?_⟩
  have hnull : P {ω | b < burstSize (X ω) T} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_le)
    simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
    exact hb.trans hω
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

end TailTruncation

/-! ### 5. Tail Index Improvement Under Reduced Effective Growth -/

section TailIndexImprovement

/-- **Tail-exponent improvement under DDDAS**: if mitigation reduces the effective unfavorable
growth rate from `γ_U` to `γ_eff ∈ (0, γ_U)`, then the tail exponent increases strictly
(`λ_U / γ_U < λ_U / γ_eff`) and the polynomial tail factor decreases strictly for all `b > 1`
(`b ^ (-λ_U / γ_eff) < b ^ (-λ_U / γ_U)`). -/
theorem tail_index_improvement_of_reduced_growth
    {lam_U γ_eff γ_U : ℝ} (hlam : 0 < lam_U) (hγ_eff : 0 < γ_eff) (hγ_lt : γ_eff < γ_U) :
    lam_U / γ_U < lam_U / γ_eff ∧
      ∀ b : ℝ, 1 < b → b ^ (-lam_U / γ_eff) < b ^ (-lam_U / γ_U) := by
  have hexp : lam_U / γ_U < lam_U / γ_eff := div_lt_div_of_pos_left hlam hγ_eff hγ_lt
  refine ⟨hexp, fun b hb ↦ Real.rpow_lt_rpow_of_exponent_lt hb ?_⟩
  rw [neg_div, neg_div]
  exact neg_lt_neg hexp

end TailIndexImprovement

end Papers.arxiv_2605_00750
