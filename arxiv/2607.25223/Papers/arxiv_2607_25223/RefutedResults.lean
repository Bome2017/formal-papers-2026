module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Tiago Roux
   Oliveira, Miroslav Krstić, Frank Allgöwer, "Event-Triggered Discrete-Time Multivariable
   Extremum Seeking Systems", arXiv:2607.25223, https://arxiv.org/abs/2607.25223. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.DiscreteAveraging
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2607_25223.EventTrigger
public import Papers.arxiv_2607_25223.GradientSystem
public import Papers.arxiv_2607_25223.Stability

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FinCases
import Papers.arxiv_2607_25223.Errata
import Papers.arxiv_2607_25223.PeriodicAveraging
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Refuted Key Results Under Standard Lean Axioms

Formalizes `0`-`sorry`, standard-Lean-axioms disproof theorems under all standing and local
hypotheses of `TAC2026ROKA_v1.tex` (`arXiv:2607.25223v1`).

## Main declarations
- `dampedInvSqrtField`, `dampedInvSqrtField_def`, `dampedInvSqrtField_apply`,
  `corpuschristi2_not_linear_bound`, and `corpuschristi3_not_linear_bound`: refute
  `corpuschristi2` and `corpuschristi3` (`TAC2026ROKA_v1.tex:996-1013`).
- `etGradEst_zero_eq_zero`, `lemC_and_thmMainB_false_at_zero`: refutes `lem:C`
  (`eq:lemC_induction`, `TAC2026ROKA_v1.tex:1089-1092, 1098`) and `thm:mainB` (`eq:main_result`,
  `TAC2026ROKA_v1.tex:1110-1117`).
- `thm_NETESC2_dwellTime_false`: refutes the non-average dwell-time claim `k_{l+1} - k_l ≥ 2` in
  `thm:NETESC_2` (`eq:kstar_final`, `TAC2026ROKA_v1.tex:420-432, 697-700`).

See `Papers.arxiv_2607_25223.RefutedLemmaA` for Appendix B `lem:A(i)` and `lem:A(ii)`.

## Source correspondence
- Appendix A `corpuschristi2` and `corpuschristi3`: Section 1.
- Section V small-`h` Lyapunov helper: Section 2.
- Appendix B `lem:C` and `thm:mainB`: Section 3.
- Section IV `thm:NETESC_2` non-average dwell-time claim: Section 4.
-/

public section

namespace Papers.arxiv_2607_25223

open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix

/-! ### 1. Appendix A `corpuschristi3` Non-Periodic Counterexample -/

section RefutedCorpusChristi3

/-- Damped `(k + 1)^{-1/2}` counterexample vector field
`f(k, x, ε) = -x + (k + 1)^{-1/2}` whose averaged vector field `f_av(x) = -x` is globally
exponentially stable while `eulerOrbit` escapes every `O(ε)` neighborhood of `0`. -/
@[expose] noncomputable def dampedInvSqrtField (k : ℕ) (x _ε : ℝ) : ℝ :=
  -x + (Real.sqrt ((k : ℝ) + 1))⁻¹

/-- Definitional unfolding of `dampedInvSqrtField`. -/
theorem dampedInvSqrtField_def :
    dampedInvSqrtField = fun (k : ℕ) (x _ε : ℝ) ↦ -x + (Real.sqrt ((k : ℝ) + 1))⁻¹ := rfl

/-- Evaluation formula for `dampedInvSqrtField`. -/
@[simp, grind =]
theorem dampedInvSqrtField_apply (k : ℕ) (x ε : ℝ) :
    dampedInvSqrtField k x ε = -x + (Real.sqrt ((k : ℝ) + 1))⁻¹ := rfl

private lemma avgEulerOrbit_neg_id (ε x : ℝ) (k : ℕ) :
    Dynamics.avgEulerOrbit (fun y : ℝ ↦ -y) ε x k = (1 - ε) ^ k * x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Dynamics.avgEulerOrbit_succ, ih, pow_succ']; ring

private lemma pow_one_sub_mul_invSqrtStep_le {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 4 : ℝ))
    (k : ℕ) :
    (1 - ε) ^ k * Dynamics.eulerOrbit Dynamics.invSqrtStepField ε 0 k ≤
      Dynamics.eulerOrbit dampedInvSqrtField ε 0 k := by
  have h1ε_nn : 0 ≤ 1 - ε := by linarith [hε.2]
  have h1ε_le : 1 - ε ≤ 1 := by linarith [hε.1]
  have hpow_le : ∀ m : ℕ, (1 - ε) ^ m ≤ 1 := fun m ↦ pow_le_one₀ h1ε_nn h1ε_le
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Dynamics.eulerOrbit_succ, Dynamics.eulerOrbit_succ, Dynamics.invSqrtStepField_apply,
      dampedInvSqrtField_apply, smul_eq_mul, smul_eq_mul]
    set xk := Dynamics.eulerOrbit dampedInvSqrtField ε 0 k
    set yk := Dynamics.eulerOrbit Dynamics.invSqrtStepField ε 0 k
    set ak := (Real.sqrt ((k : ℝ) + 1))⁻¹
    have hak_nn : 0 ≤ ak := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hεak_nn : 0 ≤ ε * ak := mul_nonneg hε.1.le hak_nn
    have hterm1 : (1 - ε) ^ (k + 1) * yk = (1 - ε) * ((1 - ε) ^ k * yk) := by
      rw [pow_succ']; ring
    have hterm2 : (1 - ε) ^ (k + 1) * (ε * ak) ≤ ε * ak :=
      mul_le_of_le_one_left hεak_nn (hpow_le (k + 1))
    have hstep : (1 - ε) * ((1 - ε) ^ k * yk) ≤ (1 - ε) * xk :=
      mul_le_mul_of_nonneg_left ih h1ε_nn
    calc (1 - ε) ^ (k + 1) * (yk + ε * ak)
        = (1 - ε) * ((1 - ε) ^ k * yk) + (1 - ε) ^ (k + 1) * (ε * ak) := by
          rw [mul_add, hterm1]
      _ ≤ (1 - ε) * xk + ε * ak := add_le_add hstep hterm2
      _ = xk + ε * (-xk + ak) := by ring

private lemma exp_neg_two_mul_le_one_sub {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 4 : ℝ)) :
    Real.exp (-2 * ε) ≤ 1 - ε := by
  have hden_pos : 0 < 2 * ε + 1 := by linarith [hε.1]
  have hexp_ge : 2 * ε + 1 ≤ Real.exp (2 * ε) := Real.add_one_le_exp (2 * ε)
  have hinv_le : (Real.exp (2 * ε))⁻¹ ≤ (2 * ε + 1)⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos _) hden_pos).mpr hexp_ge
  have hmul : 1 ≤ (1 - ε) * (2 * ε + 1) := by
    have hlin : 0 ≤ ε * (1 - 2 * ε) := mul_nonneg hε.1.le (by linarith [hε.2])
    nlinarith
  have hinv_sub : (2 * ε + 1)⁻¹ ≤ 1 - ε := (inv_le_iff_one_le_mul₀ hden_pos).mpr hmul
  rw [show -2 * ε = -(2 * ε) by ring, Real.exp_neg]
  exact hinv_le.trans hinv_sub

private lemma dampedInvSqrtField_ge_exp_neg_two_sqrt {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 4 : ℝ)) :
    Real.exp (-2) * Real.sqrt ε ≤ Dynamics.eulerOrbit dampedInvSqrtField ε 0 ⌊1 / ε⌋₊ := by
  set N : ℕ := ⌊1 / ε⌋₊
  have hεN : ε * (N : ℝ) ≤ 1 := by
    have hfl : (N : ℝ) ≤ 1 / ε := Nat.floor_le (div_pos one_pos hε.1).le
    calc ε * (N : ℝ) ≤ ε * (1 / ε) := mul_le_mul_of_nonneg_left hfl hε.1.le
      _ = 1 := mul_one_div_cancel hε.1.ne'
  have hexp_N : Real.exp (-2) ≤ (1 - ε) ^ N := by
    have hpow := pow_le_pow_left₀ (Real.exp_pos (-2 * ε)).le (exp_neg_two_mul_le_one_sub hε) N
    rw [← Real.exp_nat_mul] at hpow
    have harg : (-2 : ℝ) ≤ (N : ℝ) * (-2 * ε) := by
      have : (N : ℝ) * (-2 * ε) = -2 * (ε * (N : ℝ)) := by ring
      linarith
    exact (Real.exp_le_exp.mpr harg).trans hpow
  have hsqrt := Dynamics.eulerOrbit_invSqrtStep_ge_sqrt hε
  have hpow_ge := pow_one_sub_mul_invSqrtStep_le hε N
  calc Real.exp (-2) * Real.sqrt ε
      ≤ (1 - ε) ^ N * Real.sqrt ε :=
        mul_le_mul_of_nonneg_right hexp_N (Real.sqrt_nonneg ε)
    _ ≤ (1 - ε) ^ N * Dynamics.eulerOrbit Dynamics.invSqrtStepField ε 0 N :=
        mul_le_mul_of_nonneg_left hsqrt (pow_nonneg (by linarith [hε.2]) N)
    _ ≤ Dynamics.eulerOrbit dampedInvSqrtField ε 0 N := hpow_ge

/-- Refutation of Appendix A's finite-horizon basic averaging theorem (`corpuschristi2`,
`TAC2026ROKA_v1.tex:996-1006`): `Dynamics.invSqrtStepField` satisfies `(A1)`-`(A4)` and uniform
Cesàro averaging to `fAv = 0` on `closedBall 0 1`, yet violates any `C * ε` trajectory bound on
`[0, ⌊1 / ε⌋]` even from `x₀ = 0`. -/
theorem corpuschristi2_not_linear_bound :
    let f := Dynamics.invSqrtStepField
    let f₀ : ℕ → ℝ → ℝ := fun k _ ↦ (Real.sqrt ((k : ℝ) + 1))⁻¹
    let fAv : ℝ → ℝ := fun _ ↦ 0
    (∀ k, ∀ x₁ ∈ Metric.closedBall (0 : ℝ) 1, ∀ x₂ ∈ Metric.closedBall (0 : ℝ) 1,
      ∀ ε ∈ Set.Ioc 0 (1 : ℝ), ‖f k x₁ ε - f k x₂ ε‖ ≤ 0 * ‖x₁ - x₂‖) ∧
    (∀ k, ∀ x ∈ Metric.closedBall (0 : ℝ) 1,
      ∀ ε₁ ∈ Set.Ioc 0 (1 : ℝ), ∀ ε₂ ∈ Set.Ioc 0 (1 : ℝ),
        ‖f k x ε₁ - f k x ε₂‖ ≤ 0 * |ε₁ - ε₂| * ‖x‖) ∧
    (∀ k, ∀ x ∈ Metric.closedBall (0 : ℝ) 1, ∀ ε ∈ Set.Ioc 0 (1 : ℝ),
      ‖f k x ε - f₀ k x‖ ≤ 0 * ε * (1 + ‖x‖)) ∧
    (∀ x₁ ∈ Metric.closedBall (0 : ℝ) 1, ∀ x₂ ∈ Metric.closedBall (0 : ℝ) 1,
      ‖fAv x₁ - fAv x₂‖ ≤ 0 * ‖x₁ - x₂‖) ∧
    (∀ δ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ s N : ℕ, N₀ ≤ N →
      ∀ x ∈ Metric.closedBall (0 : ℝ) 1,
        ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.Ico s (s + N), (f₀ k x - fAv x)‖ ≤ δ) ∧
    (¬ ∃ εT > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 εT, ∀ k : ℕ, (k : ℝ) ≤ 1 / ε →
      ‖Dynamics.eulerOrbit f ε 0 k - Dynamics.avgEulerOrbit fAv ε 0 k‖ ≤ C * ε) := by
  obtain ⟨h1, h2, h3, h4, h5, _, hneg⟩ := erratum5_nonperiodic_not_linear_bound
  exact ⟨h1, h2, h3, h4, h5, hneg⟩

/-- Refutation of Appendix A's infinite-horizon residual-set theorem (`corpuschristi3`,
`TAC2026ROKA_v1.tex:1008-1013`): `dampedInvSqrtField` satisfies `(A1)`-`(A4)`, uniform Cesàro
averaging to `fAv(x) = -x`, invariance of `closedBall 0 (1 / 2)`, and uniform global exponential
stability of `avgEulerOrbit fAv`, yet violates both `‖eulerOrbit - avgEulerOrbit‖ ≤ C * ε` and
practical exponential convergence into an `O(ε)` neighborhood of `0` even starting from `x₀ = 0`. -/
theorem corpuschristi3_not_linear_bound :
    let f := dampedInvSqrtField
    let f₀ : ℕ → ℝ → ℝ := fun k x ↦ -x + (Real.sqrt ((k : ℝ) + 1))⁻¹
    let fAv : ℝ → ℝ := fun x ↦ -x
    (∀ k, ∀ x₁ ∈ Metric.closedBall (0 : ℝ) 1, ∀ x₂ ∈ Metric.closedBall (0 : ℝ) 1,
      ∀ ε ∈ Set.Ioc 0 (1 / 4 : ℝ), ‖f k x₁ ε - f k x₂ ε‖ ≤ 1 * ‖x₁ - x₂‖) ∧
    (∀ k, ∀ x ∈ Metric.closedBall (0 : ℝ) 1,
      ∀ ε₁ ∈ Set.Ioc 0 (1 / 4 : ℝ), ∀ ε₂ ∈ Set.Ioc 0 (1 / 4 : ℝ),
        ‖f k x ε₁ - f k x ε₂‖ ≤ 0 * |ε₁ - ε₂| * ‖x‖) ∧
    (∀ k, ∀ x ∈ Metric.closedBall (0 : ℝ) 1, ∀ ε ∈ Set.Ioc 0 (1 / 4 : ℝ),
      ‖f k x ε - f₀ k x‖ ≤ 0 * ε * (1 + ‖x‖)) ∧
    (∀ x₁ ∈ Metric.closedBall (0 : ℝ) 1, ∀ x₂ ∈ Metric.closedBall (0 : ℝ) 1,
      ‖fAv x₁ - fAv x₂‖ ≤ 1 * ‖x₁ - x₂‖) ∧
    (∀ δ > 0, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ s N : ℕ, N₀ ≤ N →
      ∀ x ∈ Metric.closedBall (0 : ℝ) 1,
        ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.Ico s (s + N), (f₀ k x - fAv x)‖ ≤ δ) ∧
    fAv 0 = 0 ∧
    (∀ x₀ ∈ Metric.closedBall (0 : ℝ) (1 / 2), ∀ ε ∈ Set.Ioc 0 (1 / 4 : ℝ), ∀ k : ℕ,
      Dynamics.avgEulerOrbit fAv ε x₀ k ∈ Metric.closedBall (0 : ℝ) (1 / 2)) ∧
    (∀ x₀ : ℝ, ∀ ε ∈ Set.Ioc 0 (1 / 4 : ℝ), ∀ k : ℕ,
      ‖Dynamics.avgEulerOrbit fAv ε x₀ k - 0‖ ≤ 1 * Real.exp (-1 * ε * (k : ℝ)) * ‖x₀ - 0‖) ∧
    (¬ ∃ ε₁ ∈ Set.Ioc (0 : ℝ) (1 / 4 : ℝ), ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₁, ∀ k : ℕ,
      ‖Dynamics.eulerOrbit f ε 0 k - Dynamics.avgEulerOrbit fAv ε 0 k‖ ≤ C * ε) ∧
    (¬ ∃ r₀ > 0, ∃ ε₁ ∈ Set.Ioc (0 : ℝ) (1 / 4 : ℝ), ∃ M' > 0, ∃ c' > 0, ∃ C' > 0,
      ∀ x₀ ∈ Metric.closedBall (0 : ℝ) r₀, ∀ ε ∈ Set.Ioc 0 ε₁, ∀ k : ℕ,
        ‖Dynamics.eulerOrbit f ε x₀ k - 0‖ ≤
          M' * Real.exp (-c' * ε * (k : ℝ)) * ‖x₀ - 0‖ + C' * ε) := by
  intro f f₀ fAv
  have hno_lin : ∀ {ε₁ C : ℝ}, 0 < ε₁ → 0 < C →
      ¬ (∀ ε ∈ Set.Ioc 0 ε₁, ∀ k : ℕ, ‖Dynamics.eulerOrbit f ε 0 k‖ ≤ C * ε) := by
    intro ε₁ C hε₁ hC hbd
    set ε : ℝ := min ε₁ (min (1 / 4 : ℝ) (Real.exp (-4) / (4 * C ^ 2)))
    have hε_pos : 0 < ε := lt_min hε₁ (lt_min (by norm_num) (by positivity))
    have hε_Ioc : ε ∈ Set.Ioc (0 : ℝ) (1 / 4 : ℝ) :=
      ⟨hε_pos, (min_le_right _ _).trans (min_le_left _ _)⟩
    have hup := hbd ε ⟨hε_pos, min_le_left _ _⟩ ⌊1 / ε⌋₊
    have hlo := dampedInvSqrtField_ge_exp_neg_two_sqrt hε_Ioc
    have hnorm_lo : Real.exp (-2) * Real.sqrt ε ≤ ‖Dynamics.eulerOrbit f ε 0 ⌊1 / ε⌋₊‖ :=
      hlo.trans (Real.le_norm_self _)
    have hsqrt_le : Real.sqrt ε ≤ Real.exp (-2) / (2 * C) := by
      refine (Real.sqrt_le_left (by positivity)).mpr ?_
      have hmin : ε ≤ Real.exp (-4) / (4 * C ^ 2) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hsq : (Real.exp (-2) / (2 * C)) ^ 2 = Real.exp (-4) / (4 * C ^ 2) := by
        rw [div_pow, ← Real.exp_nat_mul]; ring_nf
      exact hmin.trans_eq hsq.symm
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    have hC_sqrt : C * Real.sqrt ε ≤ Real.exp (-2) / 2 :=
      (mul_le_mul_of_nonneg_left hsqrt_le hC.le).trans_eq (by field_simp [hC.ne'])
    have hstrict : C * ε < Real.exp (-2) * Real.sqrt ε := by
      calc C * ε = (C * Real.sqrt ε) * Real.sqrt ε := by
            rw [mul_assoc, Real.mul_self_sqrt hε_pos.le]
        _ ≤ (Real.exp (-2) / 2) * Real.sqrt ε := mul_le_mul_of_nonneg_right hC_sqrt hsqrt_pos.le
        _ < Real.exp (-2) * Real.sqrt ε := by
            have he2 : 0 < Real.exp (-2) * Real.sqrt ε := mul_pos (Real.exp_pos _) hsqrt_pos
            linarith
    linarith [hnorm_lo.trans hup]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k x₁ _ x₂ _ ε _
    simp only [f, dampedInvSqrtField_apply, add_sub_add_right_eq_sub, sub_neg_eq_add,
      Real.norm_eq_abs, one_mul]
    rw [show -x₁ + x₂ = -(x₁ - x₂) by ring, abs_neg]
  · intro k x _ ε₁ _ ε₂ _
    simp [f, dampedInvSqrtField_apply]
  · intro k x _ ε _
    simp [f, f₀, dampedInvSqrtField_apply]
  · intro x₁ _ x₂ _
    simp only [fAv, sub_neg_eq_add, Real.norm_eq_abs, one_mul]
    rw [show -x₁ + x₂ = -(x₁ - x₂) by ring, abs_neg]
  · intro δ hδ
    obtain ⟨N₀, hN₀_pos, hN₀⟩ := Dynamics.invSqrtStepField_satisfies_averaging.2.2.2 δ hδ
    refine ⟨N₀, hN₀_pos, fun s N hN x hx ↦ ?_⟩
    simpa [f₀, fAv] using hN₀ s N hN x hx
  · simp [fAv]
  · intro x₀ hx₀ ε hε k
    rw [avgEulerOrbit_neg_id, Metric.mem_closedBall, dist_zero_right, norm_mul,
      Real.norm_of_nonneg (pow_nonneg (by linarith [hε.2]) k)]
    have hx₀_le : ‖x₀‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀
    have hpow : (1 - ε) ^ k ≤ 1 := pow_le_one₀ (by linarith [hε.2]) (by linarith [hε.1])
    calc (1 - ε) ^ k * ‖x₀‖ ≤ 1 * (1 / 2) := mul_le_mul hpow hx₀_le (norm_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  · intro x₀ ε hε k
    rw [sub_zero, sub_zero, avgEulerOrbit_neg_id, norm_mul, one_mul,
      Real.norm_of_nonneg (pow_nonneg (by linarith [hε.2]) k)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x₀)
    simpa using Dynamics.one_sub_mul_pow_le_exp_neg_mul (c := 1) (ε := ε) (by linarith [hε.2]) k
  · rintro ⟨ε₁, hε₁, C, hC, hbd⟩
    refine hno_lin hε₁.1 hC fun ε hε k ↦ ?_
    have hk := hbd ε hε k
    rwa [avgEulerOrbit_neg_id, mul_zero, sub_zero] at hk
  · rintro ⟨r₀, hr₀, ε₁, hε₁, M', _, c', _, C', hC', hbd⟩
    refine hno_lin hε₁.1 hC' fun ε hε k ↦ ?_
    have h0 := hbd 0 (Metric.mem_closedBall_self hr₀.le) ε hε k
    simpa only [sub_zero, norm_zero, mul_zero, zero_add] using h0

end RefutedCorpusChristi3

/-! ### 2. Section V Small-`h` Lyapunov Helper -/

section SectionVSmallH

private noncomputable def secVH : Matrix (Fin 2) (Fin 2) ℝ := !![100, 30; 30, 20]
private noncomputable def secVK' : Matrix (Fin 2) (Fin 2) ℝ := (0.05 : ℝ) • 1
private noncomputable def secVU' : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 10) • !![3, -1; 1, 3]

private lemma secVU'_transpose_mul_self : secVU'ᵀ * secVU' = 1 := by
  have hs : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [secVU', Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.one_apply,
      Fin.sum_univ_two, Fin.isValue, smul_eq_mul, Fin.zero_eta, Fin.mk_one, one_ne_zero,
      zero_ne_one, reduceIte] <;>
    (field_simp; nlinarith)

private lemma conj_secVU'_eq (d₀ d₁ : ℝ) :
    secVU' * Matrix.diagonal ![d₀, d₁] * secVU'ᵀ =
      (1 / 10 : ℝ) • !![9 * d₀ + d₁, 3 * (d₀ - d₁); 3 * (d₀ - d₁), d₀ + 9 * d₁] := by
  have hs : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [secVU', Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Fin.sum_univ_two, Fin.isValue, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      one_ne_zero, zero_ne_one, reduceIte] <;>
    (field_simp; ring_nf; rw [hs]; ring)

private lemma secVU'_mul_transpose : secVU' * secVU'ᵀ = 1 := by
  have h := conj_secVU'_eq 1 1
  have hd : Matrix.diagonal ![(1 : ℝ), 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hd, Matrix.mul_one] at h
  rw [h]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.one_apply, Fin.isValue, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      one_ne_zero, zero_ne_one, reduceIte] <;>
    norm_num

private lemma norm_toEuclideanCLM_secVU' (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) secVU' x‖ = ‖x‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← mul_apply_eq_comp, ← map_mul,
    secVU'_transpose_mul_self, map_one, one_apply_eq_self]

private lemma norm_toEuclideanCLM_secVU'_transpose (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) secVU'ᵀ x‖ = ‖x‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← ContinuousLinearMap.adjoint_inner_right, Matrix.adjoint_toEuclideanCLM,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    ← mul_apply_eq_comp, ← map_mul, secVU'_mul_transpose, map_one, one_apply_eq_self]

private lemma posDef_of_conj_secVU' {M : Matrix (Fin 2) (Fin 2) ℝ} {d₀ d₁ : ℝ}
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hM : M = secVU' * Matrix.diagonal ![d₀, d₁] * secVU'ᵀ) :
    M.PosDef := by
  have hsymm : M.IsHermitian := by
    rw [hM, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  set y : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (𝕜 := ℝ) secVU'ᵀ (WithLp.toLp 2 x)
  have hy_norm : ‖y‖ = ‖WithLp.toLp 2 x‖ := norm_toEuclideanCLM_secVU'_transpose (WithLp.toLp 2 x)
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx <| by
    have h0 : ‖WithLp.toLp 2 x‖ = 0 := by rw [← hy_norm, hy0, norm_zero]
    exact funext fun i ↦ congr_fun (congrArg WithLp.ofLp (norm_eq_zero.mp h0)) i
  have hy_sq : 0 < y 0 ^ 2 + y 1 ^ 2 := by
    have hnorm := norm_pos_iff.mpr hy_ne
    have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    linarith [sq_pos_of_pos hnorm]
  have hdot : star x ⬝ᵥ M *ᵥ x = d₀ * y 0 ^ 2 + d₁ * y 1 ^ 2 := by
    have h1 : star x ⬝ᵥ M *ᵥ x =
        ⟪WithLp.toLp 2 x, Matrix.toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 x)⟫_ℝ := by
      rw [Matrix.inner_toEuclideanCLM]; simp only [star_trivial]
    rw [h1, hM, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.inner_toEuclideanCLM]
    change WithLp.ofLp y ⬝ᵥ Matrix.diagonal ![d₀, d₁] *ᵥ WithLp.ofLp y = _
    simp [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_two]; ring
  rw [hdot]
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun h1 ↦ by simp [h0, h1] at hy_sq
    have : 0 < y 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith
  · have : 0 < y 0 ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (y 1)]

private lemma l2_opNorm_le_of_conj_secVU' {M : Matrix (Fin 2) (Fin 2) ℝ} {d₀ d₁ : ℝ}
    (hM : M = secVU' * Matrix.diagonal ![d₀, d₁] * secVU'ᵀ) :
    ‖M‖ ≤ max |d₀| |d₁| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hnorm_x : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M x‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![d₀, d₁])
        (Matrix.toEuclideanCLM (𝕜 := ℝ) secVU'ᵀ x)‖ := by
    rw [hM, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, norm_toEuclideanCLM_secVU']
  rw [hnorm_x]
  set y : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanCLM (𝕜 := ℝ) secVU'ᵀ x
  have hy_norm : ‖y‖ = ‖x‖ := norm_toEuclideanCLM_secVU'_transpose x
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hd_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![d₀, d₁]) y‖ ^ 2 =
      d₀ ^ 2 * y 0 ^ 2 + d₁ ^ 2 * y 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 := congr_fun (Matrix.ofLp_toEuclideanCLM (Matrix.diagonal ![d₀, d₁]) y) 0
    have h1 := congr_fun (Matrix.ofLp_toEuclideanCLM (Matrix.diagonal ![d₀, d₁]) y) 1
    rw [Matrix.mulVec_diagonal] at h0 h1
    have h0' : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![d₀, d₁]) y) 0 = d₀ * y 0 := h0
    have h1' : (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![d₀, d₁]) y) 1 = d₁ * y 1 := h1
    rw [h0', h1']
    ring
  have hy_sq : ‖x‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [← hy_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [hd_sq, mul_pow, hy_sq]
  have hd₀_le : d₀ ^ 2 ≤ (max |d₀| |d₁|) ^ 2 :=
    (sq_abs d₀).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hd₁_le : d₁ ^ 2 ≤ (max |d₀| |d₁|) ^ 2 :=
    (sq_abs d₁).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

private lemma conj_secVU'_transpose (d₀ d₁ : ℝ) :
    (secVU' * Matrix.diagonal ![d₀, d₁] * secVU'ᵀ)ᵀ =
      secVU' * Matrix.diagonal ![d₀, d₁] * secVU'ᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma conj_secVU'_mul (a₀ a₁ b₀ b₁ : ℝ) :
    (secVU' * Matrix.diagonal ![a₀, a₁] * secVU'ᵀ) *
        (secVU' * Matrix.diagonal ![b₀, b₁] * secVU'ᵀ) =
      secVU' * Matrix.diagonal ![a₀ * b₀, a₁ * b₁] * secVU'ᵀ := by
  calc (secVU' * Matrix.diagonal ![a₀, a₁] * secVU'ᵀ) *
        (secVU' * Matrix.diagonal ![b₀, b₁] * secVU'ᵀ)
      = secVU' * Matrix.diagonal ![a₀, a₁] * (secVU'ᵀ * secVU') *
          Matrix.diagonal ![b₀, b₁] * secVU'ᵀ := by simp only [Matrix.mul_assoc]
    _ = secVU' * (Matrix.diagonal ![a₀, a₁] * Matrix.diagonal ![b₀, b₁]) * secVU'ᵀ := by
          rw [secVU'_transpose_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = secVU' * Matrix.diagonal ![a₀ * b₀, a₁ * b₁] * secVU'ᵀ := by
          rw [Matrix.diagonal_mul_diagonal,
            show (fun i ↦ ![a₀, a₁] i * ![b₀, b₁] i) = ![a₀ * b₀, a₁ * b₁] from
              funext fun i ↦ by fin_cases i <;> rfl]

private lemma conj_secVU'_sub (a₀ a₁ b₀ b₁ : ℝ) :
    secVU' * Matrix.diagonal ![a₀, a₁] * secVU'ᵀ -
        secVU' * Matrix.diagonal ![b₀, b₁] * secVU'ᵀ =
      secVU' * Matrix.diagonal ![a₀ - b₀, a₁ - b₁] * secVU'ᵀ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hdiag : Matrix.diagonal ![a₀, a₁] - Matrix.diagonal ![b₀, b₁] =
      Matrix.diagonal ![a₀ - b₀, a₁ - b₁] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag]

private lemma conj_secVU'_smul (c d₀ d₁ : ℝ) :
    c • (secVU' * Matrix.diagonal ![d₀, d₁] * secVU'ᵀ) =
      secVU' * Matrix.diagonal ![c * d₀, c * d₁] * secVU'ᵀ := by
  simp only [conj_secVU'_eq, smul_smul]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma conj_secVU'_one :
    secVU' * Matrix.diagonal ![(1 : ℝ), 1] * secVU'ᵀ = 1 := by
  have hd : Matrix.diagonal ![(1 : ℝ), 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hd, Matrix.mul_one, secVU'_mul_transpose]

private lemma sectionV_lyapunov_of_le {h : ℝ} (hh0 : 0 < h) (hh15 : h ≤ 0.15) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosDef ∧
      (1 - h • (secVH * secVK')).IsSchurStable ∧
      (1 - h • (secVK' * secVH)).IsSchurStable ∧
      Matrix.steinLinearMap (1 - h • (secVH * secVK')) P = 1 ∧
      alphaLowerBound secVH secVK' P 1 (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) h < 1.70 := by
  let p₀ : ℝ := (1 - (1 - 5.5 * h) ^ 2)⁻¹
  let p₁ : ℝ := (1 - (1 - 0.5 * h) ^ 2)⁻¹
  have hd₀_eq : 1 - (1 - 5.5 * h) ^ 2 = 5.5 * h * (2 - 5.5 * h) := by ring
  have hd₁_eq : 1 - (1 - 0.5 * h) ^ 2 = 0.5 * h * (2 - 0.5 * h) := by ring
  have hd₀_pos : 0 < 1 - (1 - 5.5 * h) ^ 2 := by
    rw [hd₀_eq]; have : 0 < 2 - 5.5 * h := by linarith
    positivity
  have hd₁_pos : 0 < 1 - (1 - 0.5 * h) ^ 2 := by
    rw [hd₁_eq]; have : 0 < 2 - 0.5 * h := by linarith
    positivity
  have hp₀_pos : 0 < p₀ := inv_pos.mpr hd₀_pos
  have hp₁_pos : 0 < p₁ := inv_pos.mpr hd₁_pos
  let P : Matrix (Fin 2) (Fin 2) ℝ := secVU' * Matrix.diagonal ![p₀, p₁] * secVU'ᵀ
  have hP_pos : P.PosDef := posDef_of_conj_secVU' hp₀_pos hp₁_pos rfl
  have hp₀_mul : p₀ * (1 - (1 - 5.5 * h) ^ 2) = 1 := inv_mul_cancel₀ hd₀_pos.ne'
  have hp₁_mul : p₁ * (1 - (1 - 0.5 * h) ^ 2) = 1 := inv_mul_cancel₀ hd₁_pos.ne'
  have hHK_eq : secVH * secVK' = secVU' * Matrix.diagonal ![5.5, 0.5] * secVU'ᵀ := by
    rw [conj_secVU'_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [secVH, secVK'] <;> norm_num
  have hKH_eq : secVK' * secVH = secVH * secVK' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [secVH, secVK']
  have hA_eq : 1 - h • (secVH * secVK') =
      secVU' * Matrix.diagonal ![1 - 5.5 * h, 1 - 0.5 * h] * secVU'ᵀ := by
    rw [hHK_eq, ← conj_secVU'_one, conj_secVU'_smul, conj_secVU'_sub,
      mul_comm h 5.5, mul_comm h 0.5]
  have hstein : Matrix.steinLinearMap (1 - h • (secVH * secVK')) P = 1 := by
    rw [Matrix.steinLinearMap_apply, hA_eq, conj_secVU'_transpose]
    dsimp only [P]
    rw [conj_secVU'_mul, conj_secVU'_mul, conj_secVU'_sub]
    have hdiag :
        ![p₀ - (1 - 5.5 * h) * p₀ * (1 - 5.5 * h),
          p₁ - (1 - 0.5 * h) * p₁ * (1 - 0.5 * h)] = ![(1 : ℝ), 1] := by
      ext i; fin_cases i
      · simp; linarith
      · simp; linarith
    rw [hdiag]
    exact conj_secVU'_one
  have hschur1 : (1 - h • (secVH * secVK')).IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨P, 1, hP_pos, Matrix.PosDef.one, hstein⟩
  have hschur2 : (1 - h • (secVK' * secVH)).IsSchurStable := by rwa [hKH_eq]
  refine ⟨P, hP_pos, hschur1, hschur2, hstein, ?_⟩
  let d₁₀ : ℝ := (1 - 5.5 * h) * p₀ * 5.5
  let d₁₁ : ℝ := (1 - 0.5 * h) * p₁ * 0.5
  let d₂₀ : ℝ := 5.5 * p₀ * 5.5
  let d₂₁ : ℝ := 0.5 * p₁ * 0.5
  have hm1_eq : (1 - h • (secVH * secVK'))ᵀ * P * (secVH * secVK') =
      secVU' * Matrix.diagonal ![d₁₀, d₁₁] * secVU'ᵀ := by
    rw [hA_eq, conj_secVU'_transpose, hHK_eq]
    dsimp only [P, d₁₀, d₁₁]
    rw [conj_secVU'_mul, conj_secVU'_mul]
  have hm2_eq : secVK'ᵀ * secVHᵀ * P * (secVH * secVK') =
      secVU' * Matrix.diagonal ![d₂₀, d₂₁] * secVU'ᵀ := by
    rw [← Matrix.transpose_mul, hHK_eq, conj_secVU'_transpose]
    dsimp only [P, d₂₀, d₂₁]
    rw [conj_secVU'_mul, conj_secVU'_mul]
  have hhd10_eq : h * d₁₀ = (1 - 5.5 * h) / (2 - 5.5 * h) := by
    dsimp only [d₁₀, p₀]
    rw [hd₀_eq]
    have hden : 2 - 5.5 * h ≠ 0 := by linarith
    field_simp [hh0.ne', hden]
  have hhd11_eq : h * d₁₁ = (1 - 0.5 * h) / (2 - 0.5 * h) := by
    dsimp only [d₁₁, p₁]
    rw [hd₁_eq]
    have hden : 2 - 0.5 * h ≠ 0 := by linarith
    field_simp [hh0.ne', hden]
  have hhd10_nn : 0 ≤ h * d₁₀ := by
    rw [hhd10_eq]; exact div_nonneg (by linarith) (by linarith)
  have hhd11_nn : 0 ≤ h * d₁₁ := by
    rw [hhd11_eq]; exact div_nonneg (by linarith) (by linarith)
  have hhd10_le : |h * d₁₀| ≤ 1 / 2 := by
    rw [abs_of_nonneg hhd10_nn, hhd10_eq, div_le_iff₀ (by linarith)]
    linarith
  have hhd11_le : |h * d₁₁| ≤ 1 / 2 := by
    rw [abs_of_nonneg hhd11_nn, hhd11_eq, div_le_iff₀ (by linarith)]
    linarith
  have hm1_bd : h * ‖(1 - h • (secVH * secVK'))ᵀ * P * (secVH * secVK')‖ ≤ 1 / 2 := by
    have hsm := l2_opNorm_le_of_conj_secVU' (conj_secVU'_smul h d₁₀ d₁₁ ▸
      congrArg (fun M ↦ h • M) hm1_eq)
    rw [norm_smul, Real.norm_of_nonneg hh0.le] at hsm
    exact hsm.trans (max_le hhd10_le hhd11_le)
  have hh2d20_eq : h ^ 2 * d₂₀ = (5.5 * h) / (2 - 5.5 * h) := by
    dsimp only [d₂₀, p₀]
    rw [hd₀_eq]
    have hden : 2 - 5.5 * h ≠ 0 := by linarith
    field_simp [hh0.ne', hden]
  have hh2d21_eq : h ^ 2 * d₂₁ = (0.5 * h) / (2 - 0.5 * h) := by
    dsimp only [d₂₁, p₁]
    rw [hd₁_eq]
    have hden : 2 - 0.5 * h ≠ 0 := by linarith
    field_simp [hh0.ne', hden]
  have hh2d20_nn : 0 ≤ h ^ 2 * d₂₀ := by
    rw [hh2d20_eq]; exact div_nonneg (by linarith) (by linarith)
  have hh2d21_nn : 0 ≤ h ^ 2 * d₂₁ := by
    rw [hh2d21_eq]; exact div_nonneg (by linarith) (by linarith)
  have hh2d20_le : |h ^ 2 * d₂₀| ≤ 0.71 := by
    rw [abs_of_nonneg hh2d20_nn, hh2d20_eq, div_le_iff₀ (by linarith)]
    linarith
  have hh2d21_le : |h ^ 2 * d₂₁| ≤ 0.71 := by
    rw [abs_of_nonneg hh2d21_nn, hh2d21_eq, div_le_iff₀ (by linarith)]
    linarith
  have hm2_bd : h ^ 2 * ‖secVK'ᵀ * secVHᵀ * P * (secVH * secVK')‖ ≤ 0.71 := by
    have hsm := l2_opNorm_le_of_conj_secVU' (conj_secVU'_smul (h ^ 2) d₂₀ d₂₁ ▸
      congrArg (fun M ↦ (h ^ 2) • M) hm2_eq)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg h)] at hsm
    exact hsm.trans (max_le hh2d20_le hh2d21_le)
  rw [alphaLowerBound_def, Matrix.IsHermitian.minEigenvalue_one, div_one]
  have hsq_lt : (h * Real.sqrt (4 * ‖(1 - h • (secVH * secVK'))ᵀ * P * (secVH * secVK')‖ ^ 2 +
      2 * 1 * ‖secVK'ᵀ * secVHᵀ * P * (secVH * secVK')‖)) ^ 2 < (1.70 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hpow_bd : (h * ‖(1 - h • (secVH * secVK'))ᵀ * P * (secVH * secVK')‖) ^ 2 ≤
        (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hm1_bd 2
    have hrew : h ^ 2 * (4 * ‖(1 - h • (secVH * secVK'))ᵀ * P * (secVH * secVK')‖ ^ 2 +
          2 * 1 * ‖secVK'ᵀ * secVHᵀ * P * (secVH * secVK')‖) =
        4 * (h * ‖(1 - h • (secVH * secVK'))ᵀ * P * (secVH * secVK')‖) ^ 2 +
          2 * (h ^ 2 * ‖secVK'ᵀ * secVHᵀ * P * (secVH * secVK')‖) := by ring
    rw [hrew]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq_lt

end SectionVSmallH

/-! ### 3. Appendix B `lem:C` (`eq:lemC_induction`) and `thm:mainB` (`eq:main_result`) -/

section RefutedLemCAndMainB

/-- At `k = 0`, the closed-loop gradient estimate `Ĝ[0]` vanishes identically for all plants,
steps, gains, and initial conditions, whereas `Ĝ_av[0] = H* θ̃₀`. -/
theorem etGradEst_zero_eq_zero {n : ℕ} (QStar : ℝ) (HStar K : Matrix (Fin n) (Fin n) ℝ)
    (thetaStar : EuclideanSpace ℝ (Fin n)) (a ω : Fin n → ℝ) (h σ α : ℝ)
    (thetaTilde0 : EuclideanSpace ℝ (Fin n)) :
    etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = 0 := by
  ext i; simp [etGradEst_apply, gradEst_apply]

/-- Refutation of Appendix B `lem:C` (`eq:lemC_induction`, `TAC2026ROKA_v1.tex:1089-1092, 1098`)
and `thm:mainB` (`eq:main_result`, `TAC2026ROKA_v1.tex:1110-1117`):
1. On the exact Section V plant (`h = 0.18`, `θ̃₀ = [0.5, 1]ᵀ`), all Assumptions 1-2 hold, yet
   `Ĝ[0] = 0` while `Ĝ_av[0] = [80, 35]ᵀ` (`‖Ĝ_av[0] - Ĝ[0]‖ = √7625`).
2. For every radius `r₀ > 0`, choosing `θ̃₀ = [min r₀ 1, 0]ᵀ ∈ closedBall 0 r₀` makes
   `‖Ĝ_av[0] - Ĝ[0]‖ ≥ 100 · min r₀ 1 > 0` independent of `h`, while for every `h₁, C > 0` a
   small `h ∈ (0, h₁]` still satisfies all Assumptions 1-2 with `C h < ‖Ĝ_av[0] - Ĝ[0]‖`,
   refuting both `eq:lemC_induction` at `l = 0` and `eq:main_result` at `k = 0`. -/
theorem lemC_and_thmMainB_false_at_zero :
    let QStar : ℝ := 100
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := !![100, 30; 30, 20]
    let K : Matrix (Fin 2) (Fin 2) ℝ := (0.05 : ℝ) • 1
    let thetaStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 4]
    let a : Fin 2 → ℝ := ![0.1, 0.1]
    let ω : Fin 2 → ℝ := ![7, 5]
    let σ : ℝ := 0.8
    let α : ℝ := 1.70
    let thetaSecV : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0.5, 1]
    let augAvg := fun (h : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) ↦
      WithLp.toLp 2 (avgGradEst HStar K h σ α θ₀ k, avgThetaTilde HStar K h σ α θ₀ k)
    (HStar.PosDef ∧ K.PosDef ∧ (∀ i, a i ≠ 0) ∧ IsNonResonantFreq ω ∧
      (∀ i, ω i * 0.18 < Real.pi) ∧ (1 - (0.18 : ℝ) • (HStar * K)).IsSchurStable ∧
      (1 - (0.18 : ℝ) • (K * HStar)).IsSchurStable ∧
      (∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, ∃ hQ : Q.PosDef, P.PosDef ∧
        Matrix.steinLinearMap (1 - (0.18 : ℝ) • (HStar * K)) P = Q ∧
        alphaLowerBound HStar K P Q hQ 0.18 < α) ∧
      0 < σ ∧ σ < 1 ∧ 0 < α ∧
      etGradEst QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0 = 0 ∧
      avgGradEst HStar K 0.18 σ α thetaSecV 0 = WithLp.toLp 2 ![80, 35] ∧
      etGradEst QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0 ≠
        avgGradEst HStar K 0.18 σ α thetaSecV 0 ∧
      ‖avgGradEst HStar K 0.18 σ α thetaSecV 0 -
        etGradEst QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0‖ = Real.sqrt 7625 ∧
      ‖augAvg 0.18 thetaSecV 0 -
        etAugState QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0‖ = Real.sqrt 7625) ∧
    (∀ r₀ > 0, ∃ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀,
      ∀ h₁ > 0, ∀ C > 0, ∃ h ∈ Set.Ioc (0 : ℝ) h₁, ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        (∀ i, ω i * h < Real.pi) ∧
        (1 - h • (HStar * K)).IsSchurStable ∧ (1 - h • (K * HStar)).IsSchurStable ∧
        P.PosDef ∧ Matrix.steinLinearMap (1 - h • (HStar * K)) P = 1 ∧
        alphaLowerBound HStar K P 1 (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) h < α ∧
        C * h < ‖avgGradEst HStar K h σ α thetaTilde0 0 -
          etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0‖ ∧
        C * h < ‖augAvg h thetaTilde0 0 -
          etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 0‖) ∧
    (¬ ∃ r₀ > 0, ∀ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀,
      ∃ h₁ > 0, ∃ C > 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₁,
        (∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, ∃ hQ : Q.PosDef, P.PosDef ∧
          Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q ∧
          alphaLowerBound HStar K P Q hQ h < α) →
          ‖avgGradEst HStar K h σ α thetaTilde0 0 -
            etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0‖ ≤ C * h) ∧
    (¬ ∃ r₀ > 0, ∀ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀,
      ∃ h₁ > 0, ∃ C > 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₁,
        (∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, ∃ hQ : Q.PosDef, P.PosDef ∧
          Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q ∧
          alphaLowerBound HStar K P Q hQ h < α) →
          ∀ k : ℕ, ‖augAvg h thetaTilde0 k -
            etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 k‖ ≤ C * h) := by
  intro QStar HStar K thetaStar a ω σ α thetaSecV augAvg
  have hH : HStar.PosDef := sectionV_HStar_posDef
  have hK : K.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have ha : ∀ i, a i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [a]
  have hcomm : K * HStar = HStar * K := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, HStar]
  have hlt18 : ∀ i, ω i * 0.18 < Real.pi := fun i ↦ by
    have h7 : (7 : ℝ) * 0.18 < Real.pi := by linarith [Real.pi_gt_three]
    fin_cases i
    · exact h7
    · change (5 : ℝ) * 0.18 < Real.pi; linarith
  have hschur18a : (1 - (0.18 : ℝ) • (HStar * K)).IsSchurStable := sectionV_schurStable
  have hschur18b : (1 - (0.18 : ℝ) • (K * HStar)).IsSchurStable := by rwa [hcomm]
  have hlyap18 : ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, ∃ hQ : Q.PosDef, P.PosDef ∧
      Matrix.steinLinearMap (1 - (0.18 : ℝ) • (HStar * K)) P = Q ∧
      alphaLowerBound HStar K P Q hQ 0.18 < α := by
    obtain ⟨hP, hst, hα⟩ := sectionV_lyapunov_witness
    exact ⟨_, 1, Matrix.PosDef.one, hP, hst, hα⟩
  have het0_secV : etGradEst QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0 = 0 :=
    etGradEst_zero_eq_zero _ _ _ _ _ _ _ _ _ _
  have havg0_secV : avgGradEst HStar K 0.18 σ α thetaSecV 0 = WithLp.toLp 2 ![80, 35] := by
    rw [avgGradEst_zero]
    ext i
    have hmul := congr_fun (Matrix.ofLp_toEuclideanCLM HStar thetaSecV) i
    fin_cases i <;>
      simp [HStar, thetaSecV, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hmul ⊢ <;>
      norm_num
  have hne_secV : etGradEst QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0 ≠
      avgGradEst HStar K 0.18 σ α thetaSecV 0 := by
    rw [het0_secV, havg0_secV]
    intro heq
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    norm_num at hc
  have hnorm_secV : ‖avgGradEst HStar K 0.18 σ α thetaSecV 0 -
      etGradEst QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0‖ = Real.sqrt 7625 := by
    rw [het0_secV, havg0_secV, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
    norm_num
  have haug_norm_secV : ‖augAvg 0.18 thetaSecV 0 -
      etAugState QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0‖ = Real.sqrt 7625 := by
    have hdiff : augAvg 0.18 thetaSecV 0 -
        etAugState QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0 =
        WithLp.toLp 2 (avgGradEst HStar K 0.18 σ α thetaSecV 0 -
          etGradEst QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0,
          (0 : EuclideanSpace ℝ (Fin 2))) := by
      apply WithLp.ofLp_injective 2
      ext i
      · simp [augAvg]
      · simp [augAvg]
    rw [hdiff]
    simpa using hnorm_secV
  have hpart1 :
      HStar.PosDef ∧ K.PosDef ∧ (∀ i, a i ≠ 0) ∧ IsNonResonantFreq ω ∧
        (∀ i, ω i * 0.18 < Real.pi) ∧ (1 - (0.18 : ℝ) • (HStar * K)).IsSchurStable ∧
        (1 - (0.18 : ℝ) • (K * HStar)).IsSchurStable ∧
        (∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, ∃ hQ : Q.PosDef, P.PosDef ∧
          Matrix.steinLinearMap (1 - (0.18 : ℝ) • (HStar * K)) P = Q ∧
          alphaLowerBound HStar K P Q hQ 0.18 < α) ∧
        0 < σ ∧ σ < 1 ∧ 0 < α ∧
        etGradEst QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0 = 0 ∧
        avgGradEst HStar K 0.18 σ α thetaSecV 0 = WithLp.toLp 2 ![80, 35] ∧
        etGradEst QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0 ≠
          avgGradEst HStar K 0.18 σ α thetaSecV 0 ∧
        ‖avgGradEst HStar K 0.18 σ α thetaSecV 0 -
          etGradEst QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0‖ = Real.sqrt 7625 ∧
        ‖augAvg 0.18 thetaSecV 0 -
          etAugState QStar HStar K thetaStar a ω 0.18 σ α thetaSecV 0‖ = Real.sqrt 7625 :=
    ⟨hH, hK, ha, isNonResonantFreq_seven_five, hlt18, hschur18a, hschur18b, hlyap18,
      by norm_num [σ], by norm_num [σ], by norm_num [α], het0_secV, havg0_secV, hne_secV,
      hnorm_secV, haug_norm_secV⟩
  have hpart2 :
      ∀ r₀ > 0, ∃ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀,
        ∀ h₁ > 0, ∀ C > 0, ∃ h ∈ Set.Ioc (0 : ℝ) h₁, ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
          (∀ i, ω i * h < Real.pi) ∧
          (1 - h • (HStar * K)).IsSchurStable ∧ (1 - h • (K * HStar)).IsSchurStable ∧
          P.PosDef ∧ Matrix.steinLinearMap (1 - h • (HStar * K)) P = 1 ∧
          alphaLowerBound HStar K P 1 (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) h < α ∧
          C * h < ‖avgGradEst HStar K h σ α thetaTilde0 0 -
            etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0‖ ∧
          C * h < ‖augAvg h thetaTilde0 0 -
            etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 0‖ := by
    intro r₀ hr₀
    set t : ℝ := min r₀ 1
    have ht_pos : 0 < t := lt_min hr₀ one_pos
    let thetaTilde0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
    have hθ_mem : thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, thetaTilde0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, norm_zero, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      rw [Real.sqrt_sq ht_pos.le]
      exact min_le_left _ _
    refine ⟨thetaTilde0, hθ_mem, fun h₁ hh₁ C hC ↦ ?_⟩
    let h : ℝ := min h₁ (min 0.15 ((100 * t) / (2 * C)))
    have hh_pos : 0 < h := lt_min hh₁ (lt_min (by norm_num) (by positivity))
    have hh_le_h₁ : h ≤ h₁ := min_le_left _ _
    have hh_le_15 : h ≤ 0.15 := (min_le_right _ _).trans (min_le_left _ _)
    have hh_le_C : h ≤ (100 * t) / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨P, hP_pos, hsch1, hsch2, hst, hα⟩ := sectionV_lyapunov_of_le hh_pos hh_le_15
    have hlt_pi : ∀ i, ω i * h < Real.pi := fun i ↦ by
      have h7 : (7 : ℝ) * h < Real.pi := by linarith [Real.pi_gt_three]
      fin_cases i
      · exact h7
      · change (5 : ℝ) * h < Real.pi; linarith
    have het0 : etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = 0 :=
      etGradEst_zero_eq_zero _ _ _ _ _ _ _ _ _ _
    have havg0 : avgGradEst HStar K h σ α thetaTilde0 0 = WithLp.toLp 2 ![100 * t, 30 * t] := by
      rw [avgGradEst_zero]
      ext i
      have hmul := congr_fun (Matrix.ofLp_toEuclideanCLM HStar thetaTilde0) i
      fin_cases i <;>
        simp [HStar, thetaTilde0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hmul ⊢ <;>
        ring
    have hnorm_ge : 100 * t ≤
        ‖avgGradEst HStar K h σ α thetaTilde0 0 -
          etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0‖ := by
      rw [het0, sub_zero, havg0, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hsq : (100 * t) ^ 2 ≤
          ‖(WithLp.toLp 2 ![100 * t, 30 * t] : EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 +
            ‖(WithLp.toLp 2 ![100 * t, 30 * t] : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2 := by
        simp only [Fin.isValue, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg ‖(WithLp.toLp 2 ![100 * t, 30 * t] : EuclideanSpace ℝ (Fin 2)) 1‖]
      exact Real.le_sqrt_of_sq_le hsq
    have hCh_lt : C * h < 100 * t := by
      calc C * h ≤ C * ((100 * t) / (2 * C)) := mul_le_mul_of_nonneg_left hh_le_C hC.le
        _ = (100 * t) / 2 := by field_simp [hC.ne']
        _ < 100 * t := by linarith
    have haug_norm :
        ‖augAvg h thetaTilde0 0 - etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 0‖ =
          ‖avgGradEst HStar K h σ α thetaTilde0 0 -
            etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0‖ := by
      have hdiff : augAvg h thetaTilde0 0 -
          etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 0 =
          WithLp.toLp 2 (avgGradEst HStar K h σ α thetaTilde0 0 -
            etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0,
            (0 : EuclideanSpace ℝ (Fin 2))) := by
        apply WithLp.ofLp_injective 2
        ext i
        · simp [augAvg]
        · simp [augAvg]
      rw [hdiff]
      simp
    refine ⟨h, ⟨hh_pos, hh_le_h₁⟩, P, hlt_pi, hsch1, hsch2, hP_pos, hst, ?_, ?_, ?_⟩
    · exact hα
    · exact hCh_lt.trans_le hnorm_ge
    · exact haug_norm.symm ▸ hCh_lt.trans_le hnorm_ge
  have hneg1 : ¬ ∃ r₀ > 0, ∀ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀,
      ∃ h₁ > 0, ∃ C > 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₁,
        (∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, ∃ hQ : Q.PosDef, P.PosDef ∧
          Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q ∧
          alphaLowerBound HStar K P Q hQ h < α) →
          ‖avgGradEst HStar K h σ α thetaTilde0 0 -
            etGradEst QStar HStar K thetaStar a ω h σ α thetaTilde0 0‖ ≤ C * h := by
    rintro ⟨r₀, hr₀, hfor⟩
    obtain ⟨thetaTilde0, hθ_mem, hex⟩ := hpart2 r₀ hr₀
    obtain ⟨h₁, hh₁, C, hC, hbd⟩ := hfor thetaTilde0 hθ_mem
    obtain ⟨h, hh, P, _, _, _, hP_pos, hst, hα, hlt, _⟩ := hex h₁ hh₁ C hC
    exact hlt.not_ge (hbd h hh ⟨P, 1, Matrix.PosDef.one, hP_pos, hst, hα⟩)
  have hneg2 : ¬ ∃ r₀ > 0, ∀ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀,
      ∃ h₁ > 0, ∃ C > 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₁,
        (∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, ∃ hQ : Q.PosDef, P.PosDef ∧
          Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q ∧
          alphaLowerBound HStar K P Q hQ h < α) →
          ∀ k : ℕ, ‖augAvg h thetaTilde0 k -
            etAugState QStar HStar K thetaStar a ω h σ α thetaTilde0 k‖ ≤ C * h := by
    rintro ⟨r₀, hr₀, hfor⟩
    obtain ⟨thetaTilde0, hθ_mem, hex⟩ := hpart2 r₀ hr₀
    obtain ⟨h₁, hh₁, C, hC, hbd⟩ := hfor thetaTilde0 hθ_mem
    obtain ⟨h, hh, P, _, _, _, hP_pos, hst, hα, _, hlt⟩ := hex h₁ hh₁ C hC
    exact hlt.not_ge (hbd h hh ⟨P, 1, Matrix.PosDef.one, hP_pos, hst, hα⟩ 0)
  exact ⟨hpart1, hpart2, hneg1, hneg2⟩

end RefutedLemCAndMainB

/-! ### 4. Section IV `thm:NETESC_2` Non-Average Dwell-Time Counterexample (`eq:kstar_final`) -/

section RefutedDwellTime

/-- Refutation of Section IV `thm:NETESC_2`'s non-average inter-event dwell-time claim
(`TAC2026ROKA_v1.tex:420-432, 697-700`): on the exact Section V plant with equilibrium
initialization `θ̃[0] = 0` (which belongs to `closedBall 0 r₀` for every `r₀ > 0`), ALL standing
Assumptions 1-2 hold both at `h = 0.18` and for arbitrarily small `h ∈ (0, 0.15]`, yet
`etTriggered ... 1 = true` and `etNextTrigger? ... 0 = some 1`, giving `k₁ - k₀ = 1 < 2`. -/
theorem thm_NETESC2_dwellTime_false :
    let QStar : ℝ := 100
    let HStar : Matrix (Fin 2) (Fin 2) ℝ := !![100, 30; 30, 20]
    let K : Matrix (Fin 2) (Fin 2) ℝ := (0.05 : ℝ) • 1
    let thetaStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 4]
    let a : Fin 2 → ℝ := ![0.1, 0.1]
    let ω : Fin 2 → ℝ := ![7, 5]
    let σ : ℝ := 0.8
    let α : ℝ := 1.70
    let theta0 : EuclideanSpace ℝ (Fin 2) := 0
    (HStar.PosDef ∧ K.PosDef ∧ (∀ i, a i ≠ 0) ∧ IsNonResonantFreq ω ∧
      (∀ i, ω i * 0.18 < Real.pi) ∧ (1 - (0.18 : ℝ) • (HStar * K)).IsSchurStable ∧
      (1 - (0.18 : ℝ) • (K * HStar)).IsSchurStable ∧
      (∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, ∃ hQ : Q.PosDef, P.PosDef ∧
        Matrix.steinLinearMap (1 - (0.18 : ℝ) • (HStar * K)) P = Q ∧
        alphaLowerBound HStar K P Q hQ 0.18 < α) ∧
      0 < σ ∧ σ < 1 ∧ 0 < α ∧
      etTriggered QStar HStar K thetaStar a ω 0.18 σ α theta0 1 = true ∧
      etNextTrigger? QStar HStar K thetaStar a ω 0.18 σ α theta0 0 = some 1) ∧
    (∀ r₀ > 0, ∃ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀,
      ∀ h₁ > 0, ∃ h ∈ Set.Ioc (0 : ℝ) h₁, ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        HStar.PosDef ∧ K.PosDef ∧ (∀ i, a i ≠ 0) ∧ IsNonResonantFreq ω ∧
        (∀ i, ω i * h < Real.pi) ∧
        (1 - h • (HStar * K)).IsSchurStable ∧ (1 - h • (K * HStar)).IsSchurStable ∧
        P.PosDef ∧ Matrix.steinLinearMap (1 - h • (HStar * K)) P = 1 ∧
        alphaLowerBound HStar K P 1 (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) h < α ∧
        0 < σ ∧ σ < 1 ∧ 0 < α ∧
        etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 1 = true ∧
        etNextTrigger? QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = some 1) ∧
    (¬ ∃ r₀ > 0, ∀ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀,
      ∃ h₁ > 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₁,
        (∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, ∃ hQ : Q.PosDef, P.PosDef ∧
          Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q ∧
          alphaLowerBound HStar K P Q hQ h < α) →
          ∀ kNext : ℕ, etNextTrigger? QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = some kNext →
            0 + 2 ≤ kNext) := by
  intro QStar HStar K thetaStar a ω σ α theta0
  have hh18_pi : (7 : ℝ) * 0.18 < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨hH, hK, ha, hres, hlt18, hσ0, hσ1, hα0, _, _, htr18, hnxt18⟩ :=
    erratum6c_first_trigger_at_one (by norm_num) hh18_pi
  have hcomm : K * HStar = HStar * K := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, HStar]
  have hsch18a : (1 - (0.18 : ℝ) • (HStar * K)).IsSchurStable := sectionV_schurStable
  have hsch18b : (1 - (0.18 : ℝ) • (K * HStar)).IsSchurStable := by rwa [hcomm]
  have hlyap18 : ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, ∃ hQ : Q.PosDef, P.PosDef ∧
      Matrix.steinLinearMap (1 - (0.18 : ℝ) • (HStar * K)) P = Q ∧
      alphaLowerBound HStar K P Q hQ 0.18 < α := by
    obtain ⟨hP, hst, hα⟩ := sectionV_lyapunov_witness
    exact ⟨_, 1, Matrix.PosDef.one, hP, hst, hα⟩
  have hpart1 :
      HStar.PosDef ∧ K.PosDef ∧ (∀ i, a i ≠ 0) ∧ IsNonResonantFreq ω ∧
        (∀ i, ω i * 0.18 < Real.pi) ∧ (1 - (0.18 : ℝ) • (HStar * K)).IsSchurStable ∧
        (1 - (0.18 : ℝ) • (K * HStar)).IsSchurStable ∧
        (∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, ∃ hQ : Q.PosDef, P.PosDef ∧
          Matrix.steinLinearMap (1 - (0.18 : ℝ) • (HStar * K)) P = Q ∧
          alphaLowerBound HStar K P Q hQ 0.18 < α) ∧
        0 < σ ∧ σ < 1 ∧ 0 < α ∧
        etTriggered QStar HStar K thetaStar a ω 0.18 σ α theta0 1 = true ∧
        etNextTrigger? QStar HStar K thetaStar a ω 0.18 σ α theta0 0 = some 1 :=
    ⟨hH, hK, ha, hres, hlt18, hsch18a, hsch18b, hlyap18, hσ0, hσ1, hα0, htr18, hnxt18⟩
  have hpart2 :
      ∀ r₀ > 0, ∃ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀,
        ∀ h₁ > 0, ∃ h ∈ Set.Ioc (0 : ℝ) h₁, ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
          HStar.PosDef ∧ K.PosDef ∧ (∀ i, a i ≠ 0) ∧ IsNonResonantFreq ω ∧
          (∀ i, ω i * h < Real.pi) ∧
          (1 - h • (HStar * K)).IsSchurStable ∧ (1 - h • (K * HStar)).IsSchurStable ∧
          P.PosDef ∧ Matrix.steinLinearMap (1 - h • (HStar * K)) P = 1 ∧
          alphaLowerBound HStar K P 1 (Matrix.PosDef.one (n := Fin 2) (R := ℝ)) h < α ∧
          0 < σ ∧ σ < 1 ∧ 0 < α ∧
          etTriggered QStar HStar K thetaStar a ω h σ α thetaTilde0 1 = true ∧
          etNextTrigger? QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = some 1 := by
    intro r₀ hr₀
    refine ⟨0, Metric.mem_closedBall_self hr₀.le, fun h₁ hh₁ ↦ ?_⟩
    let h : ℝ := min h₁ 0.15
    have hh_pos : 0 < h := lt_min hh₁ (by norm_num)
    have hh_15 : h ≤ 0.15 := min_le_right _ _
    have hh_pi : 7 * h < Real.pi := by linarith [Real.pi_gt_three]
    obtain ⟨P, hP_pos, hsch1, hsch2, hst, hα⟩ := sectionV_lyapunov_of_le hh_pos hh_15
    obtain ⟨hH', hK', ha', hres', hlt', hσ0', hσ1', hα0', _, _, htr', hnxt'⟩ :=
      erratum6c_first_trigger_at_one hh_pos hh_pi
    exact ⟨h, ⟨hh_pos, min_le_left _ _⟩, P, hH', hK', ha', hres', hlt', hsch1, hsch2,
      hP_pos, hst, hα, hσ0', hσ1', hα0', htr', hnxt'⟩
  have hneg : ¬ ∃ r₀ > 0, ∀ thetaTilde0 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀,
      ∃ h₁ > 0, ∀ h ∈ Set.Ioc (0 : ℝ) h₁,
        (∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, ∃ hQ : Q.PosDef, P.PosDef ∧
          Matrix.steinLinearMap (1 - h • (HStar * K)) P = Q ∧
          alphaLowerBound HStar K P Q hQ h < α) →
          ∀ kNext : ℕ, etNextTrigger? QStar HStar K thetaStar a ω h σ α thetaTilde0 0 = some kNext →
            0 + 2 ≤ kNext := by
    rintro ⟨r₀, hr₀, hfor⟩
    obtain ⟨thetaTilde0, hθ_mem, hex⟩ := hpart2 r₀ hr₀
    obtain ⟨h₁, hh₁, hbd⟩ := hfor thetaTilde0 hθ_mem
    obtain ⟨h, hh, P, _, _, _, _, _, _, _, hP_pos, hst, hα, _, _, _, _, hnxt⟩ := hex h₁ hh₁
    have hge := hbd h hh ⟨P, 1, Matrix.PosDef.one, hP_pos, hst, hα⟩ 1 hnxt
    omega
  exact ⟨hpart1, hpart2, hneg⟩

end RefutedDwellTime

end Papers.arxiv_2607_25223
