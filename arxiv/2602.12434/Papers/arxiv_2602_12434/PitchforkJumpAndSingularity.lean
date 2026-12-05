module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Ahmed, Maria Cameron, Antonio
   Palacios, Hengyuan Qi, Samir Sahoo, "Effects of Heterogeneity in Two-Cell Feedforward
   Networks", arXiv:2602.12434 (v1), https://arxiv.org/abs/2602.12434. Original paper copyright
   (c) 2026 Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12434.BackgroundAndPitchforkSystem
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import PaperLib.Analysis.ODE.PlanarSource
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Cell Pitchfork Critical Curve, Jump Response, Three-Cell Upgrade, and Singularity Theory

Continuation of `Papers.arxiv_2602_12434.BackgroundAndPitchforkSystem` formalizing Sections
3.2--3.4 and Appendix A of Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, and Samir
Sahoo, *Effects of Heterogeneity in Two-Cell Feedforward Networks* (`arXiv:2602.12434v1`,
2026-02-12) under standard Lean axioms.

## Main declarations

* **Appendix A critical curve `2(μ + ε)^{3/2} = 3√3 λ μ^{1/2}` (`\eqref{eq:sys1:critical}`)**:
  `pitchforkCriticalDerivEq`, `pitchforkCritical_tangency_iff`,
  `pitchforkCritical_eps_eq_zero_iff`, `pitchforkCritical_eps_eq_lam_iff`,
  `pitchforkCritical_lt_of_lam_lt_eps`, `pitchforkCritical_eps_neg_existsUnique`,
  `pitchforkCritical_eps_between_exists_two`,
  `pitchforkCritical_cubic_iff`, `vieteDepressedCubicRoot`,
  `vieteDepressedCubicRoot_eval_eq_zero`,
  `pitchforkCritical_viete_roots`, `tendsto_pitchforkCritRoot₁_div_asymp`.
* **Section 3.3 & Appendix A jump response and three-cell upgrade (`\eqref{eq:system1modified}`)**:
  `pitchforkPosCubic_unique_sink_lt_neg_sqrt`,
  `pitchforkTwoCell_jump_neg_eps_lt_zero`,
  `pitchforkTwoCell_macroscopic_jump_pos`,
  `pitchforkThreeCellField`, `contDiff_pitchforkThreeCellField`,
  `pitchforkThreeCell_symmetry`,
  `existsUnique_globalForwardODESol_pitchforkThreeCellField`,
  `pitchforkThreeCell_macroscopic_jump_threshold_iff`,
  `pitchforkThreeCell_epsilon_choice_counterexample`,
  `pitchforkZeroEps_phi1_typo_counterexample`,
  `pitchforkSmallMu_y0_order_counterexample`.
* **Section 3.4 singularity theory (`\eqref{eq:y_system}`--`\eqref{eq:locus_bif}`)**:
  `pitchforkCellTwoGerm`, `pitchforkCellTwoUnfolding`,
  `pitchforkCellTwoGerm_hysteresis_origin`,
  `pitchforkCellTwoGerm_unique_root`,
  `pitchforkCellTwoUnfolding_singularity_iff`,
  `pitchforkCellTwoUnfolding_singularity_locus_iff`,
  `pitchforkBifLocus_neg_lam_iff`,
  `pitchforkBifLocus_iff_criticalEq`.

## Source correspondence & errata

- `main.tex`: Sections 3.3--3.4 (`\label{sec:system1_jump}`,
  `\eqref{eq:system1modified}`, `\eqref{eq:epsilon_choice}`,
  `\eqref{eq:y_system}`--`\eqref{eq:locus_bif}`) and
  Appendix A (`\label{AppA}`, `\eqref{eq:sys1:critical}`--`\eqref{eq:sys1_three_roots_approx}`).
- Source discrepancies verified with compiling counterexamples:
  1. Appendix A line 1267: for `0 < μ < (3√3/2) λ`, the unique positive root `φ₁(μ)` of
     `y^3 - μ y - λ √μ = 0` satisfies `φ₁(μ) > √μ > √(μ/3)`, not unconditionally `φ₁(μ) > μ/3`
     (counterexample at `λ = 1000, μ = 100` where `μ/3 = 100/3 > 25 > φ₁(100)`).
  2. Appendix A line 1297 (`\eqref{eq:sys1_three_roots_approx}`): for fixed `ε > 0`, `λ > 0`,
     the nonzero-limit roots `y*_{0,1}(μ) = ±√ε - λ√μ/(2ε) + c₂ μ + ...` have `O(μ)` remainder
     with `c₂ = ±(4ε² - 3λ²)/(8 ε^{5/2})` rather than `O(μ^{3/2})` whenever `4ε² ≠ 3λ²`.
  3. Section 3.3 line 364 (`\eqref{eq:epsilon_choice}`): exact `μ₁*(ε) < μ₀` (`0 < μ₀ < λ/2`)
     holds iff `ε < 3 μ₀^{1/3} λ^{2/3} / 4^{1/3} - μ₀`; dropping `- μ₀` fails at
     `(λ, μ₀, ε) = (1, 1/8, 9/10)`.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Real Set Topology
open scoped NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### 1. Appendix A — Critical Curve `2(μ + ε)^{3/2} = 3√3 λ μ^{1/2}` -/

section CriticalCurveAnalysis

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

/-- Tangency derivative equality: `(μ + ε)^{1/2} = λ√3 / (2 μ^{1/2})`. -/
def pitchforkCriticalDerivEq (μ ε lam : ℝ) : Prop :=
  (μ + ε) ^ (1 / 2 : ℝ) = lam * Real.sqrt 3 / (2 * μ ^ (1 / 2 : ℝ))

theorem pitchforkCriticalDerivEq_def (μ ε lam : ℝ) :
    pitchforkCriticalDerivEq μ ε lam =
      ((μ + ε) ^ (1 / 2 : ℝ) = lam * Real.sqrt 3 / (2 * μ ^ (1 / 2 : ℝ))) := rfl

@[simp, grind =]
theorem pitchforkCriticalDerivEq_iff {μ ε lam : ℝ} :
    pitchforkCriticalDerivEq μ ε lam ↔
      (μ + ε) ^ (1 / 2 : ℝ) = lam * Real.sqrt 3 / (2 * μ ^ (1 / 2 : ℝ)) := Iff.rfl

/-- Equivalences between `pitchforkCriticalEq μ ε lam` and polynomial / cubic equations under
nonnegativity (`0 ≤ μ`, `0 ≤ μ + ε`, `0 ≤ lam`). -/
theorem pitchforkCriticalEq_sq_iff {μ ε lam : ℝ} (hμ : 0 ≤ μ) (hsum : 0 ≤ μ + ε) (hlam : 0 ≤ lam) :
    pitchforkCriticalEq μ ε lam ↔ 4 * (μ + ε) ^ 3 = 27 * lam ^ 2 * μ := by
  rw [pitchforkCriticalEq_iff, rpow_three_halves_eq_mul_sqrt hsum, ← Real.sqrt_eq_rpow μ,
    ← mul_assoc]
  constructor
  · intro h
    have hsq := congrArg (· ^ 2) h
    simp only [mul_pow, Real.sq_sqrt hsum, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt hμ] at hsq
    linarith
  · intro h
    have hLHS : 0 ≤ 2 * (μ + ε) * Real.sqrt (μ + ε) := by positivity
    have hRHS : 0 ≤ 3 * Real.sqrt 3 * lam * Real.sqrt μ := by positivity
    refine (sq_eq_sq₀ hLHS hRHS).mp ?_
    simp only [mul_pow, Real.sq_sqrt hsum, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt hμ]
    linarith

/-- Strict inequality equivalence: `2(μ + ε)^{3/2} < 3√3 λ μ^{1/2}` iff `4(μ + ε)^3 < 27 λ^2 μ`
when `0 ≤ μ`, `0 ≤ μ + ε`, `0 ≤ lam`. -/
theorem pitchforkCritical_lt_iff {μ ε lam : ℝ} (hμ : 0 ≤ μ) (hsum : 0 ≤ μ + ε) (hlam : 0 ≤ lam) :
    2 * (μ + ε) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) ↔
      4 * (μ + ε) ^ 3 < 27 * lam ^ 2 * μ := by
  rw [rpow_three_halves_eq_mul_sqrt hsum, ← Real.sqrt_eq_rpow μ]
  have hLHS : 0 ≤ 2 * ((μ + ε) * Real.sqrt (μ + ε)) := by positivity
  have hRHS : 0 ≤ 3 * Real.sqrt 3 * lam * Real.sqrt μ := by positivity
  rw [← sq_lt_sq₀ hLHS hRHS]
  simp only [mul_pow, Real.sq_sqrt hsum, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt hμ]
  constructor <;> intro h <;> linarith

/-- Reverse strict inequality equivalence: `3√3 λ μ^{1/2} < 2(μ + ε)^{3/2}` iff `27 λ^2 μ < 4(μ +
ε)^3` when `0 ≤ μ`, `0 ≤ μ + ε`, `0 ≤ lam`. -/
theorem pitchforkCritical_gt_iff {μ ε lam : ℝ} (hμ : 0 ≤ μ) (hsum : 0 ≤ μ + ε) (hlam : 0 ≤ lam) :
    3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ) ↔
      27 * lam ^ 2 * μ < 4 * (μ + ε) ^ 3 := by
  rw [rpow_three_halves_eq_mul_sqrt hsum, ← Real.sqrt_eq_rpow μ]
  have hLHS : 0 ≤ 3 * Real.sqrt 3 * lam * Real.sqrt μ := by positivity
  have hRHS : 0 ≤ 2 * ((μ + ε) * Real.sqrt (μ + ε)) := by positivity
  rw [← sq_lt_sq₀ hLHS hRHS]
  simp only [mul_pow, Real.sq_sqrt hsum, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt hμ]
  constructor <;> intro h <;> linarith

/-- Tangency condition: for `μ > 0`, `lam > 0`, and `μ + ε ≥ 0`, the critical curve equation and
equality of `μ`-derivatives hold simultaneously if and only if `μ = lam / 2` and `ε = lam`. -/
theorem pitchforkCritical_tangency_iff {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hsum : 0 ≤ μ + ε) :
    (pitchforkCriticalEq μ ε lam ∧ pitchforkCriticalDerivEq μ ε lam) ↔
      μ = lam / 2 ∧ ε = lam := by
  constructor
  · rintro ⟨hcrit, hderiv⟩
    rw [pitchforkCriticalEq_iff, rpow_three_halves_eq_mul_sqrt hsum, ← Real.sqrt_eq_rpow μ] at hcrit
    rw [pitchforkCriticalDerivEq_iff, ← Real.sqrt_eq_rpow (μ + ε), ← Real.sqrt_eq_rpow μ] at hderiv
    have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
    have hmueps : Real.sqrt (μ + ε) * (2 * Real.sqrt μ) = lam * Real.sqrt 3 := by
      rw [hderiv]; field_simp [hsqrt_pos.ne']
    have hcrit' : 2 * (μ + ε) * Real.sqrt (μ + ε) = 3 * Real.sqrt 3 * lam * Real.sqrt μ := by
      linarith
    have hsub : 2 * (μ + ε) * (lam * Real.sqrt 3) =
        3 * Real.sqrt 3 * lam * Real.sqrt μ * (2 * Real.sqrt μ) := by
      calc 2 * (μ + ε) * (lam * Real.sqrt 3)
          = 2 * (μ + ε) * (Real.sqrt (μ + ε) * (2 * Real.sqrt μ)) := by rw [hmueps]
        _ = (2 * (μ + ε) * Real.sqrt (μ + ε)) * (2 * Real.sqrt μ) := by ring
        _ = (3 * Real.sqrt 3 * lam * Real.sqrt μ) * (2 * Real.sqrt μ) := by rw [hcrit']
    have hpos3 : 0 < lam * Real.sqrt 3 := mul_pos hlam (Real.sqrt_pos.mpr (by norm_num))
    have h3μ : μ + ε = 3 * μ := by
      have hsq : Real.sqrt μ * (2 * Real.sqrt μ) = 2 * μ := by
        rw [show Real.sqrt μ * (2 * Real.sqrt μ) = 2 * Real.sqrt μ ^ 2 by ring, Real.sq_sqrt hμ.le]
      have h1 : 2 * (μ + ε) * (lam * Real.sqrt 3) = 6 * μ * (lam * Real.sqrt 3) := by
        calc 2 * (μ + ε) * (lam * Real.sqrt 3)
            = 3 * Real.sqrt 3 * lam * Real.sqrt μ * (2 * Real.sqrt μ) := hsub
          _ = 3 * (lam * Real.sqrt 3) * (Real.sqrt μ * (2 * Real.sqrt μ)) := by ring
          _ = 6 * μ * (lam * Real.sqrt 3) := by rw [hsq]; ring
      linarith [mul_right_cancel₀ hpos3.ne' h1]
    have hsq_deriv : (μ + ε) * (4 * μ) = 3 * lam ^ 2 := by
      have hsq := congrArg (· ^ 2) hmueps
      rw [mul_pow, mul_pow, Real.sq_sqrt hsum, Real.sq_sqrt hμ.le, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
      linarith
    rw [h3μ] at hsq_deriv
    have hlam_sq : (2 * μ) ^ 2 = lam ^ 2 := by linarith
    have h2μ : 2 * μ = lam := (sq_eq_sq₀ (by positivity) hlam.le).mp hlam_sq
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hμ_eq, hε_eq⟩
    rw [hμ_eq, hε_eq]
    have hμ' : 0 < lam / 2 := half_pos hlam
    have hsum' : 0 ≤ lam / 2 + lam := by linarith
    have hcrit : pitchforkCriticalEq (lam / 2) lam lam := by
      rw [pitchforkCriticalEq_sq_iff hμ'.le hsum' hlam.le]; ring
    refine ⟨hcrit, ?_⟩
    rw [pitchforkCriticalDerivEq_iff, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hpos : 0 < Real.sqrt (lam / 2) := Real.sqrt_pos.mpr hμ'
    rw [eq_div_iff (mul_ne_zero two_ne_zero hpos.ne')]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hsum', Real.sq_sqrt hμ'.le,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring

/-- Case `ε = 0`: roots of `pitchforkCriticalEq μ 0 lam` (`lam > 0`, `μ ≥ 0`) are precisely `μ =
0` and `μ = (3√3 / 2) lam`. -/
theorem pitchforkCritical_eps_eq_zero_iff {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam) :
    pitchforkCriticalEq μ 0 lam ↔ μ = 0 ∨ μ = (3 * Real.sqrt 3 / 2) * lam := by
  rw [pitchforkCriticalEq_sq_iff hμ (by linarith) hlam.le, add_zero]
  have hid : 4 * μ ^ 3 - 27 * lam ^ 2 * μ = μ * (4 * μ ^ 2 - 27 * lam ^ 2) := by ring
  constructor
  · intro h
    rcases mul_eq_zero.mp (by linear_combination -hid + h : μ * (4 * μ ^ 2 - 27 * lam ^ 2) = 0)
      with rfl | hsq
    · exact Or.inl rfl
    · right
      have hLHS : 0 ≤ 2 * μ := by linarith
      have hRHS : 0 ≤ 3 * Real.sqrt 3 * lam := by positivity
      have h2 := (sq_eq_sq₀ hLHS hRHS).mp <| by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        linarith
      linarith
  · rintro (rfl | rfl)
    · ring
    · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc 4 * (3 * Real.sqrt 3 / 2 * lam) ^ 3
          = 4 * (27 * Real.sqrt 3 * (Real.sqrt 3 ^ 2) / 8 * lam ^ 3) := by ring
        _ = 27 * lam ^ 2 * (3 * Real.sqrt 3 / 2 * lam) := by rw [h3]; ring

/-- Case `ε = lam` (`lam > 0`, `μ ≥ 0`): unique critical root at `μ = lam / 2`, and strictly above
elsewhere (`27 lam^2 μ < 4 (μ + lam)^3` for `μ ≠ lam / 2`). -/
theorem pitchforkCritical_eps_eq_lam_iff {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam) :
    pitchforkCriticalEq μ lam lam ↔ μ = lam / 2 := by
  rw [pitchforkCriticalEq_sq_iff hμ (by linarith) hlam.le]
  have hid : 4 * (μ + lam) ^ 3 - 27 * lam ^ 2 * μ = (2 * μ - lam) ^ 2 * (μ + 4 * lam) := by ring
  constructor
  · intro h
    have hmul : (2 * μ - lam) ^ 2 * (μ + 4 * lam) = 0 := by linarith
    have hne : μ + 4 * lam ≠ 0 := by linarith
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_right hne)]
  · rintro rfl; ring

/-- Strict inequality `3√3 lam μ^{1/2} < 2(μ + ε)^{3/2}` for all `μ ≥ 0` when `lam < ε`, and for
all `μ ≥ 0, μ ≠ lam / 2` when `ε = lam`. -/
theorem pitchforkCritical_lt_of_lam_lt_eps {μ ε lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (hle : lam ≤ ε) (hne : ε = lam → μ ≠ lam / 2) :
    3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ) := by
  have hsum : 0 ≤ μ + ε := by linarith
  rw [pitchforkCritical_gt_iff hμ hsum hlam.le]
  have hid : 4 * (μ + lam) ^ 3 - 27 * lam ^ 2 * μ = (2 * μ - lam) ^ 2 * (μ + 4 * lam) := by ring
  rcases hle.eq_or_lt with rfl | hlt
  · have h2 : 2 * μ - lam ≠ 0 := fun h ↦ hne rfl (by linarith)
    have hpos : 0 < (2 * μ - lam) ^ 2 * (μ + 4 * lam) :=
      mul_pos (sq_pos_of_ne_zero h2) (by linarith)
    linarith
  · have hnonneg : 0 ≤ 4 * (μ + lam) ^ 3 - 27 * lam ^ 2 * μ := by
      rw [hid]; exact mul_nonneg (sq_nonneg _) (by linarith)
    have hcube : (μ + lam) ^ 3 < (μ + ε) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    linarith

/-- Case `ε < 0` (`lam > 0`): on `[-ε, ∞)`, `pitchforkCriticalEq μ ε lam` has a unique root `μ* >
-ε`, with `2(μ + ε)^{3/2} < 3√3 lam μ^{1/2}` below `μ*` and `>` above `μ*`. -/
theorem pitchforkCritical_eps_neg_existsUnique {ε lam : ℝ} (hε : ε < 0) (hlam : 0 < lam) :
    ∃! μstar : ℝ, -ε < μstar ∧ pitchforkCriticalEq μstar ε lam ∧
      (∀ μ : ℝ, -ε ≤ μ → μ < μstar →
        2 * (μ + ε) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ)) ∧
      (∀ μ : ℝ, μstar < μ →
        3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ)) := by
  let g : ℝ → ℝ := fun μ ↦ 4 * (μ + ε) ^ 3 - 27 * lam ^ 2 * μ
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hga : g (-ε) < 0 := by dsimp [g]; nlinarith [sq_pos_of_pos hlam]
  let K : ℝ := -ε + 27 * lam ^ 2 + 10
  let R : ℝ := K - ε
  have hK_pos : 0 < K := by dsimp [K]; linarith [sq_pos_of_pos hlam]
  have hR_gt : -ε < R := by dsimp [R, K]; linarith [sq_pos_of_pos hlam]
  have hgb : 0 < g R := by
    have hR_le : R ≤ 2 * K := by dsimp [R, K]; linarith [sq_pos_of_pos hlam]
    have hK_sq : 27 * lam ^ 2 < 2 * K ^ 2 := by
      have : 27 * lam ^ 2 < K := by dsimp [K]; linarith
      nlinarith
    have hprod : 27 * lam ^ 2 * R < 4 * K ^ 3 := by
      have : 27 * lam ^ 2 * R ≤ 27 * lam ^ 2 * (2 * K) :=
        mul_le_mul_of_nonneg_left hR_le (by positivity)
      nlinarith
    have hsum : R + ε = K := by dsimp [R]; ring
    dsimp [g]; rw [hsum]; linarith
  obtain ⟨μstar, hmem, hzero⟩ := intermediate_value_Icc hR_gt.le hg_cont.continuousOn
    ⟨hga.le, hgb.le⟩
  have hgt_negε : -ε < μstar := lt_of_le_of_ne hmem.1 fun h ↦ hga.ne (h ▸ hzero)
  have hg_mono_diff : ∀ a b : ℝ, -ε ≤ a → a < b →
      g b - g a =
        (b - a) * (4 * ((b + ε) ^ 2 + (b + ε) * (a + ε) + (a + ε) ^ 2) - 27 * lam ^ 2) :=
    fun a b _ _ ↦ by dsimp [g]; ring
  have hpos_ge : ∀ μ : ℝ, -ε ≤ μ → 4 * (μ + ε) ^ 3 = 27 * lam ^ 2 * μ →
      27 * lam ^ 2 < 12 * (μ + ε) ^ 2 := fun μ hμ hEq ↦ by
    have hμpos : 0 < μ := by linarith
    have hsum_pos : 0 < μ + ε := by
      by_contra hle
      have h0 : μ + ε = 0 := le_antisymm (not_lt.mp hle) (by linarith)
      rw [h0, zero_pow (by norm_num), mul_zero] at hEq
      nlinarith [sq_pos_of_pos hlam]
    have hmul : (12 * (μ + ε) ^ 2 - 27 * lam ^ 2) * μ = 4 * (μ + ε) ^ 2 * (2 * μ - ε) := by
      linarith
    have hpos_rhs : 0 < 4 * (μ + ε) ^ 2 * (2 * μ - ε) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hsum_pos)) (by linarith)
    nlinarith [mul_pos_iff_of_pos_right hμpos |>.mp (hmul ▸ hpos_rhs)]
  have hstrict_gt : ∀ μ : ℝ, μstar < μ → 0 < g μ := fun μ hlt ↦ by
    have h27 : 27 * lam ^ 2 < 12 * (μstar + ε) ^ 2 :=
      hpos_ge μstar hmem.1 (by dsimp [g] at hzero; linarith)
    have hge1 : 0 ≤ μstar + ε := by linarith
    have hge2 : μstar + ε < μ + ε := by linarith
    have hquad : 3 * (μstar + ε) ^ 2 < (μ + ε) ^ 2 + (μ + ε) * (μstar + ε) + (μstar + ε) ^ 2 := by
      nlinarith
    have hfac : 0 < 4 * ((μ + ε) ^ 2 + (μ + ε) * (μstar + ε) + (μstar + ε) ^ 2) - 27 * lam ^ 2 := by
      linarith
    have hdiff := hg_mono_diff μstar μ hmem.1 hlt
    rw [hzero, sub_zero] at hdiff
    rw [hdiff]; exact mul_pos (sub_pos.mpr hlt) hfac
  have hstrict_lt : ∀ μ : ℝ, -ε ≤ μ → μ < μstar → g μ < 0 := fun μ hlo hhi ↦ by
    by_contra hge
    have hge' : 0 ≤ g μ := not_lt.mp hge
    obtain ⟨r, hr_mem, hr_zero⟩ := intermediate_value_Icc hlo hg_cont.continuousOn ⟨hga.le, hge'⟩
    have hr_lt : r < μstar :=
      lt_of_le_of_ne (hr_mem.2.trans_lt hhi).le (fun h ↦ (h ▸ hr_mem.2).not_gt hhi)
    have h27 : 27 * lam ^ 2 < 12 * (r + ε) ^ 2 :=
      hpos_ge r hr_mem.1 (by dsimp [g] at hr_zero; linarith)
    have hge1 : 0 ≤ r + ε := by linarith [hr_mem.1]
    have hge2 : r + ε < μstar + ε := by linarith
    have hquad : 3 * (r + ε) ^ 2 < (μstar + ε) ^ 2 + (μstar + ε) * (r + ε) + (r + ε) ^ 2 := by
      nlinarith
    have hfac : 0 < 4 * ((μstar + ε) ^ 2 + (μstar + ε) * (r + ε) + (r + ε) ^ 2) - 27 * lam ^ 2 := by
      linarith
    have hdiff := hg_mono_diff r μstar hr_mem.1 hr_lt
    rw [hr_zero, hzero, sub_self] at hdiff
    exact (mul_pos (sub_pos.mpr hr_lt) hfac).ne hdiff
  refine ⟨μstar, ⟨hgt_negε,
    (pitchforkCriticalEq_sq_iff (by linarith) (by linarith) hlam.le).mpr
      (by dsimp [g] at hzero; linarith),
    fun μ hlo hlt ↦ (pitchforkCritical_lt_iff (by linarith) (by linarith) hlam.le).mpr
      (by have := hstrict_lt μ hlo hlt; dsimp [g] at this; linarith),
    fun μ hgt ↦ (pitchforkCritical_gt_iff (by linarith) (by linarith) hlam.le).mpr
      (by have := hstrict_gt μ hgt; dsimp [g] at this; linarith)⟩,
    fun μ' ⟨hgt', hcrit', _⟩ ↦ ?_⟩
  rcases lt_trichotomy μ' μstar with hlt | rfl | hgt
  · have hlt' := hstrict_lt μ' hgt'.le hlt
    rw [pitchforkCriticalEq_sq_iff (by linarith) (by linarith) hlam.le] at hcrit'
    dsimp [g] at hlt'; linarith
  · rfl
  · have hgt'' := hstrict_gt μ' hgt
    rw [pitchforkCriticalEq_sq_iff (by linarith) (by linarith) hlam.le] at hcrit'
    dsimp [g] at hgt''; linarith

/-- Case `0 < ε < lam`: `pitchforkCriticalEq μ ε lam` has two distinct positive roots `0 < μ₁ <
lam / 2 < μ₂ < (3√3 / 2) lam`, with `3√3 λ μ^{1/2} < 2(μ + ε)^{3/2}` on `(0, μ₁) ∪ (μ₂, ∞)`
and `2(μ + ε)^{3/2} < 3√3 λ μ^{1/2}` on `(μ₁, μ₂)`. -/
theorem pitchforkCritical_eps_between_exists_two {ε lam : ℝ} (hε0 : 0 < ε) (hεlam : ε < lam) :
    ∃ μ₁ μ₂ : ℝ, 0 < μ₁ ∧ μ₁ < lam / 2 ∧ lam / 2 < μ₂ ∧ μ₂ < (3 * Real.sqrt 3 / 2) * lam ∧
      pitchforkCriticalEq μ₁ ε lam ∧ pitchforkCriticalEq μ₂ ε lam ∧
      (∀ μ : ℝ, 0 ≤ μ → μ < μ₁ →
        3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ)) ∧
      (∀ μ : ℝ, μ₁ < μ → μ < μ₂ →
        2 * (μ + ε) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ)) ∧
      (∀ μ : ℝ, μ₂ < μ →
        3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ) < 2 * (μ + ε) ^ (3 / 2 : ℝ)) := by
  have hlam : 0 < lam := hε0.trans hεlam
  let g : ℝ → ℝ := fun μ ↦ 4 * (μ + ε) ^ 3 - 27 * lam ^ 2 * μ
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg0 : 0 < g 0 := by dsimp [g]; rw [zero_add, mul_zero, sub_zero]; positivity
  have hg_half : g (lam / 2) < 0 := by
    dsimp [g]
    have hquad : 0 < (lam / 2 + ε) ^ 2 + (lam / 2 + ε) * (lam / 2 + lam) + (lam / 2 + lam) ^ 2 := by
      positivity
    have hdiff : 4 * (lam / 2 + ε) ^ 3 - 4 * (lam / 2 + lam) ^ 3 < 0 := by
      nlinarith [mul_lt_mul_of_pos_right hεlam hquad]
    have hlam_eq : 4 * (lam / 2 + lam) ^ 3 = 27 * lam ^ 2 * (lam / 2) := by ring
    linarith
  let M : ℝ := (3 * Real.sqrt 3 / 2) * lam
  have hM_gt : lam / 2 < M := by
    have h3 : (1 : ℝ) < 3 * Real.sqrt 3 := by
      have : (1 : ℝ) < Real.sqrt 3 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    dsimp [M]; nlinarith
  have hgM : 0 < g M := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hM3 : 4 * M ^ 3 = 27 * lam ^ 2 * M := by
      dsimp [M]
      calc 4 * (3 * Real.sqrt 3 / 2 * lam) ^ 3
          = 4 * (27 * Real.sqrt 3 * (Real.sqrt 3 ^ 2) / 8 * lam ^ 3) := by ring
        _ = 27 * lam ^ 2 * (3 * Real.sqrt 3 / 2 * lam) := by rw [h3]; ring
    have hM_nn : 0 < M := by positivity
    have hcube : M ^ 3 < (M + ε) ^ 3 := pow_lt_pow_left₀ (by linarith) hM_nn.le (by norm_num)
    change 0 < 4 * (M + ε) ^ 3 - 27 * lam ^ 2 * M
    linarith
  obtain ⟨μ₁, hμ₁_mem, hμ₁_zero⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ lam / 2)
    hg_cont.continuousOn ⟨hg_half.le, hg0.le⟩
  obtain ⟨μ₂, hμ₂_mem, hμ₂_zero⟩ := intermediate_value_Icc hM_gt.le
    hg_cont.continuousOn ⟨hg_half.le, hgM.le⟩
  have hμ₁_pos : 0 < μ₁ := lt_of_le_of_ne hμ₁_mem.1 fun h ↦ hg0.ne' (h ▸ hμ₁_zero)
  have hμ₁_lt : μ₁ < lam / 2 := lt_of_le_of_ne hμ₁_mem.2 fun h ↦ hg_half.ne (h ▸ hμ₁_zero)
  have hμ₂_gt : lam / 2 < μ₂ := lt_of_le_of_ne hμ₂_mem.1 fun h ↦ hg_half.ne (h ▸ hμ₂_zero)
  have hμ₂_lt : μ₂ < M := lt_of_le_of_ne hμ₂_mem.2 fun h ↦ hgM.ne' (h ▸ hμ₂_zero)
  have hsecant : ∀ a b c : ℝ, 0 ≤ a → a < b → b < c →
      (c - b) * (g b - g a) < (b - a) * (g c - g b) := fun a b c ha hab hbc ↦ by
    have hid : (b - a) * (g c - g b) - (c - b) * (g b - g a) =
        4 * (c - a) * (b - a) * (c - b) * (a + b + c + 3 * ε) := by dsimp [g]; ring
    have hpos : 0 < 4 * (c - a) * (b - a) * (c - b) * (a + b + c + 3 * ε) :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith))
        (by linarith)
    linarith
  have hleft : ∀ μ : ℝ, 0 ≤ μ → μ < μ₁ → 0 < g μ := fun μ h0 hlt ↦ by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hneg | heq
    · have hs := hsecant μ μ₁ μ₂ h0 hlt (hμ₁_lt.trans hμ₂_gt)
      rw [hμ₁_zero, hμ₂_zero, sub_self, mul_zero, zero_sub] at hs
      have hpos1 : 0 < (μ₂ - μ₁) * (-g μ) := mul_pos (by linarith) (by linarith)
      linarith
    · have hs := hsecant μ μ₁ μ₂ h0 hlt (hμ₁_lt.trans hμ₂_gt)
      simp only [heq, hμ₁_zero, hμ₂_zero, sub_self, mul_zero, lt_self_iff_false] at hs
  have hmid : ∀ μ : ℝ, μ₁ < μ → μ < μ₂ → g μ < 0 := fun μ h1 h2 ↦ by
    have hs := hsecant μ₁ μ μ₂ hμ₁_pos.le h1 h2
    rw [hμ₁_zero, hμ₂_zero, sub_zero, zero_sub] at hs
    have hcomb : (μ₂ - μ₁) * g μ < 0 := by nlinarith
    exact neg_of_mul_neg_right hcomb (by linarith)
  have hright : ∀ μ : ℝ, μ₂ < μ → 0 < g μ := fun μ hgt ↦ by
    have hs := hsecant μ₁ μ₂ μ hμ₁_pos.le (hμ₁_lt.trans hμ₂_gt) hgt
    rw [hμ₁_zero, hμ₂_zero, sub_zero, sub_zero] at hs
    have hpos : 0 < (μ₂ - μ₁) * g μ := by
      nlinarith [mul_pos (by linarith : 0 < μ - μ₂) (by norm_num : (0 : ℝ) < 1)]
    exact pos_of_mul_pos_right hpos (by linarith)
  refine ⟨μ₁, μ₂, hμ₁_pos, hμ₁_lt, hμ₂_gt, hμ₂_lt,
    (pitchforkCriticalEq_sq_iff hμ₁_pos.le (by linarith) hlam.le).mpr
      (by dsimp [g] at hμ₁_zero; linarith),
    (pitchforkCriticalEq_sq_iff (by linarith) (by linarith) hlam.le).mpr
      (by dsimp [g] at hμ₂_zero; linarith),
    fun μ h0 h1 ↦ (pitchforkCritical_gt_iff h0 (by linarith) hlam.le).mpr
      (by have := hleft μ h0 h1; dsimp [g] at this; linarith),
    fun μ h1 h2 ↦ (pitchforkCritical_lt_iff (by linarith) (by linarith) hlam.le).mpr
      (by have := hmid μ h1 h2; dsimp [g] at this; linarith),
    fun μ h2 ↦ (pitchforkCritical_gt_iff (by linarith) (by linarith) hlam.le).mpr
      (by have := hright μ h2; dsimp [g] at this; linarith)⟩

/-- Cubic recast: for `t ≥ 0` (`t = μ^{1/3}`), `lam > 0`, and `t^3 + ε ≥ 0`, `pitchforkCriticalEq
(t^3) ε lam` holds iff `t^3 - (3√3 lam / 2)^{2/3} * t + ε = 0`. -/
theorem pitchforkCritical_cubic_iff {t ε lam : ℝ} (ht : 0 ≤ t) (hlam : 0 < lam)
    (hsum : 0 ≤ t ^ 3 + ε) :
    pitchforkCriticalEq (t ^ 3) ε lam ↔
      t ^ 3 - (3 * Real.sqrt 3 * lam / 2) ^ (2 / 3 : ℝ) * t + ε = 0 := by
  let a : ℝ := (3 * Real.sqrt 3 * lam / 2) ^ (2 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have ha3 : 4 * a ^ 3 = 27 * lam ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc 4 * a ^ 3
        = 4 * (((3 * Real.sqrt 3 * lam / 2) ^ (2 / 3 : ℝ)) ^ ((3 : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]
      _ = 4 * (3 * Real.sqrt 3 * lam / 2) ^ (2 / 3 * 3 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = 4 * (3 * Real.sqrt 3 * lam / 2) ^ 2 := by norm_num
      _ = 27 * lam ^ 2 := by
          calc 4 * (3 * Real.sqrt 3 * lam / 2) ^ 2 = 9 * (Real.sqrt 3 ^ 2) * lam ^ 2 := by ring
            _ = 27 * lam ^ 2 := by rw [h3]; ring
  rw [pitchforkCriticalEq_sq_iff (by positivity) hsum hlam.le]
  have hid : 4 * (t ^ 3 + ε) ^ 3 - 27 * lam ^ 2 * t ^ 3 =
      4 * (t ^ 3 + ε - a * t) * ((t ^ 3 + ε) ^ 2 + (t ^ 3 + ε) * (a * t) + (a * t) ^ 2) := by
    rw [← ha3]; ring
  constructor
  · intro h
    have hmul : 4 * (t ^ 3 + ε - a * t) *
        ((t ^ 3 + ε) ^ 2 + (t ^ 3 + ε) * (a * t) + (a * t) ^ 2) = 0 := by
      rw [← hid, h, sub_self]
    rcases mul_eq_zero.mp hmul with h1 | h2
    · change t ^ 3 - a * t + ε = 0
      rcases mul_eq_zero.mp h1 with h4 | h1'
      · norm_num at h4
      · linarith
    · have hprod_nn : 0 ≤ (t ^ 3 + ε) * (a * t) := mul_nonneg hsum (mul_nonneg ha_pos.le ht)
      have hsum_zero : t ^ 3 + ε = 0 ∧ a * t = 0 :=
        ⟨by nlinarith [sq_nonneg (t ^ 3 + ε), sq_nonneg (a * t)],
         by nlinarith [sq_nonneg (t ^ 3 + ε), sq_nonneg (a * t)]⟩
      have ht0 : t = 0 := (mul_eq_zero.mp hsum_zero.2).resolve_left ha_pos.ne'
      change t ^ 3 - a * t + ε = 0
      rw [ht0, zero_pow (by norm_num), mul_zero, sub_zero, zero_add]
      rw [ht0, zero_pow (by norm_num), zero_add] at hsum_zero
      exact hsum_zero.1
  · intro h
    have heq : t ^ 3 + ε - a * t = 0 := by change t ^ 3 - a * t + ε = 0 at h; linarith
    rw [← sub_eq_zero, hid, heq]
    ring

/-- Cubic recast: for `μ ≥ 0`, `μ + ε ≥ 0`, and `lam > 0`, `pitchforkCriticalEq μ ε lam` holds iff
`(μ^(1/3))^3 - (3√3 lam / 2)^{2/3} * μ^(1/3) + ε = 0`. -/
theorem pitchforkCritical_cubic_rpow_iff {μ ε lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (hsum : 0 ≤ μ + ε) :
    pitchforkCriticalEq μ ε lam ↔
      μ - (3 * Real.sqrt 3 * lam / 2) ^ (2 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) + ε = 0 := by
  have ht : 0 ≤ μ ^ (1 / 3 : ℝ) := Real.rpow_nonneg hμ _
  have ht3 : (μ ^ (1 / 3 : ℝ)) ^ 3 = μ := by
    rcases hμ.eq_or_lt with rfl | hpos
    · norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  have hsum' : 0 ≤ (μ ^ (1 / 3 : ℝ)) ^ 3 + ε := by rwa [ht3]
  have hiff := pitchforkCritical_cubic_iff ht hlam hsum'
  rw [ht3] at hiff
  exact hiff

/-- Viète trigonometric formula: `t_k = 2 √(a/3) cos((1/3) arccos(-(3 b / (2 a)) √(3/a)) + 2π k /
3)`. -/
noncomputable def vieteDepressedCubicRoot (a b : ℝ) (k : ℕ) : ℝ :=
  2 * Real.sqrt (a / 3) *
    Real.cos ((1 / 3 : ℝ) * Real.arccos (-(3 * b / (2 * a)) * Real.sqrt (3 / a)) +
      2 * Real.pi * (k : ℝ) / 3)

theorem vieteDepressedCubicRoot_def (a b : ℝ) (k : ℕ) :
    vieteDepressedCubicRoot a b k =
      2 * Real.sqrt (a / 3) *
        Real.cos ((1 / 3 : ℝ) * Real.arccos (-(3 * b / (2 * a)) * Real.sqrt (3 / a)) +
          2 * Real.pi * (k : ℝ) / 3) := rfl

/-- Each Viète root `vieteDepressedCubicRoot a b k` satisfies `t^3 - a * t + b = 0` whenever `0 <
a` and `27 * b^2 ≤ 4 * a^3`. -/
theorem vieteDepressedCubicRoot_eval_eq_zero {a b : ℝ} (ha : 0 < a) (hdisc : 27 * b ^ 2 ≤ 4 * a ^ 3)
    (k : ℕ) :
    vieteDepressedCubicRoot a b k ^ 3 - a * vieteDepressedCubicRoot a b k + b = 0 := by
  let u : ℝ := -(3 * b / (2 * a)) * Real.sqrt (3 / a)
  let θ : ℝ := (1 / 3 : ℝ) * Real.arccos u + 2 * Real.pi * (k : ℝ) / 3
  have h_u_sq : u ^ 2 ≤ 1 := by
    dsimp [u]
    rw [mul_pow, neg_sq, div_pow, Real.sq_sqrt (by positivity)]
    have hden : 0 < 4 * a ^ 3 := by positivity
    rw [show (3 * b) ^ 2 / (2 * a) ^ 2 * (3 / a) = (27 * b ^ 2) / (4 * a ^ 3) by ring,
      div_le_one hden]
    exact hdisc
  have h_u_mem : u ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((sq_le_one_iff_abs_le_one u).mp h_u_sq)
  have hcos3 : Real.cos (3 * θ) = u := by
    rw [show 3 * θ = Real.arccos u + (k : ℝ) * (2 * Real.pi) by dsimp [θ]; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_arccos h_u_mem.1 h_u_mem.2]
  have htriple := Real.cos_three_mul θ
  rw [hcos3] at htriple
  have hsqrt : Real.sqrt (a / 3) ^ 2 = a / 3 := Real.sq_sqrt (by positivity)
  have hprod : 2 * Real.sqrt (a / 3) * u = -b / (a / 3) := by
    dsimp [u]
    have hmul : Real.sqrt (a / 3) * Real.sqrt (3 / a) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show (a / 3) * (3 / a) = 1 by field_simp [ha.ne'],
        Real.sqrt_one]
    calc 2 * Real.sqrt (a / 3) * (-(3 * b / (2 * a)) * Real.sqrt (3 / a))
        = -(3 * b / a) * (Real.sqrt (a / 3) * Real.sqrt (3 / a)) := by ring
      _ = -(3 * b / a) * 1 := by rw [hmul]
      _ = -b / (a / 3) := by field_simp [ha.ne']
  change (2 * Real.sqrt (a / 3) * Real.cos θ) ^ 3 - a * (2 * Real.sqrt (a / 3) * Real.cos θ) + b = 0
  calc (2 * Real.sqrt (a / 3) * Real.cos θ) ^ 3 - a * (2 * Real.sqrt (a / 3) * Real.cos θ) + b
      = 2 * Real.sqrt (a / 3) *
          (Real.sqrt (a / 3) ^ 2 * (4 * Real.cos θ ^ 3) - a * Real.cos θ) + b := by ring
    _ = 2 * Real.sqrt (a / 3) * ((a / 3) * (u + 3 * Real.cos θ) - a * Real.cos θ) + b := by
          rw [hsqrt, show 4 * Real.cos θ ^ 3 = Real.cos (3 * θ) + 3 * Real.cos θ by linarith, hcos3]
    _ = (a / 3) * (2 * Real.sqrt (a / 3) * u) + b := by ring
    _ = (a / 3) * (-b / (a / 3)) + b := by rw [hprod]
    _ = 0 := by field_simp [ha.ne']; ring

/-- For `0 ≤ ε ≤ lam` (`lam > 0`), Viète roots `t₂ = vieteDepressedCubicRoot a ε 2` and `t₀ =
vieteDepressedCubicRoot a ε 0` (with `a = (3√3 lam / 2)^{2/3}`) satisfy `0 ≤ t₂ ≤ t₀` and give
critical curve points `(t₂^3, ε, lam)` and `(t₀^3, ε, lam)`. -/
theorem pitchforkCritical_viete_roots {ε lam : ℝ} (hε0 : 0 ≤ ε) (hεlam : ε ≤ lam) (hlam : 0 < lam) :
    let a : ℝ := (3 * Real.sqrt 3 * lam / 2) ^ (2 / 3 : ℝ)
    let t₂ : ℝ := vieteDepressedCubicRoot a ε 2
    let t₀ : ℝ := vieteDepressedCubicRoot a ε 0
    0 ≤ t₂ ∧ t₂ ≤ t₀ ∧
      pitchforkCriticalEq (t₂ ^ 3) ε lam ∧ pitchforkCriticalEq (t₀ ^ 3) ε lam := by
  intro a t₂ t₀
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have ha3 : 4 * a ^ 3 = 27 * lam ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc 4 * a ^ 3
        = 4 * (((3 * Real.sqrt 3 * lam / 2) ^ (2 / 3 : ℝ)) ^ ((3 : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]
      _ = 4 * (3 * Real.sqrt 3 * lam / 2) ^ (2 / 3 * 3 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = 4 * (3 * Real.sqrt 3 * lam / 2) ^ 2 := by norm_num
      _ = 27 * lam ^ 2 := by
          calc 4 * (3 * Real.sqrt 3 * lam / 2) ^ 2 = 9 * (Real.sqrt 3 ^ 2) * lam ^ 2 := by ring
            _ = 27 * lam ^ 2 := by rw [h3]; ring
  have hdisc : 27 * ε ^ 2 ≤ 4 * a ^ 3 := by
    rw [ha3]; nlinarith [sq_le_sq₀ hε0 hlam.le |>.mpr hεlam]
  let u : ℝ := -(3 * ε / (2 * a)) * Real.sqrt (3 / a)
  have hu_nonpos : u ≤ 0 := by
    dsimp [u]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.sqrt_nonneg _)
  have h_u_sq : u ^ 2 ≤ 1 := by
    dsimp [u]; rw [mul_pow, neg_sq, div_pow, Real.sq_sqrt (by positivity)]
    have hden : 0 < 4 * a ^ 3 := by positivity
    rw [show (3 * ε) ^ 2 / (2 * a) ^ 2 * (3 / a) = 27 * ε ^ 2 / (4 * a ^ 3) by ring,
      div_le_one hden]
    exact hdisc
  have h_u_mem : u ∈ Icc (-1 : ℝ) 1 := abs_le.mp ((sq_le_one_iff_abs_le_one u).mp h_u_sq)
  have harc_ge : Real.pi / 2 ≤ Real.arccos u := by
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos hu_nonpos
  have harc_le : Real.arccos u ≤ Real.pi := Real.arccos_le_pi u
  have hθ2_mem : (1 / 3 : ℝ) * Real.arccos u + 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 ∈
      Icc (3 * Real.pi / 2) (5 * Real.pi / 3) := by
    push_cast; constructor <;> linarith
  have hθ0_mem : (1 / 3 : ℝ) * Real.arccos u + 2 * Real.pi * ((0 : ℕ) : ℝ) / 3 ∈
      Icc (Real.pi / 6) (Real.pi / 3) := by
    constructor <;> linarith
  have ht2_nn : 0 ≤ t₂ := by
    dsimp [t₂, vieteDepressedCubicRoot]
    refine mul_nonneg (by positivity) ?_
    rw [show (1 / 3 : ℝ) * Real.arccos u + 2 * Real.pi * 2 / 3 =
      ((1 / 3 : ℝ) * Real.arccos u + 4 * Real.pi / 3 - 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
    push_cast at hθ2_mem
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ2_mem.1], by linarith [hθ2_mem.2]⟩
  have hcos_le : Real.cos ((1 / 3 : ℝ) * Real.arccos u + 2 * Real.pi * ((2 : ℕ) : ℝ) / 3) ≤
      Real.cos ((1 / 3 : ℝ) * Real.arccos u + 2 * Real.pi * ((0 : ℕ) : ℝ) / 3) := by
    rw [show (1 / 3 : ℝ) * Real.arccos u + 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 =
        2 * Real.pi - (2 * Real.pi / 3 - (1 / 3 : ℝ) * Real.arccos u) by push_cast; ring,
      Real.cos_two_pi_sub]
    push_cast; rw [mul_zero, zero_div, add_zero]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith)
  have ht2_le_t0 : t₂ ≤ t₀ := mul_le_mul_of_nonneg_left hcos_le (by positivity)
  have ht0_nn : 0 ≤ t₀ := ht2_nn.trans ht2_le_t0
  have hev2 := vieteDepressedCubicRoot_eval_eq_zero ha_pos hdisc 2
  have hev0 := vieteDepressedCubicRoot_eval_eq_zero ha_pos hdisc 0
  refine ⟨ht2_nn, ht2_le_t0,
    (pitchforkCritical_cubic_iff ht2_nn hlam (by positivity)).mpr hev2,
    (pitchforkCritical_cubic_iff ht0_nn hlam (by positivity)).mpr hev0⟩

/-- Small-`ε` asymptotic: if `0 < lam` and `μ₁ : ℝ → ℝ` selects positive solutions of
`pitchforkCriticalEq (μ₁ ε) ε lam` with `μ₁ ε ≤ lam / 2` as `ε → 0⁺`, then `μ₁ ε / (4 * ε ^ 3
/ (27 * lam ^ 2)) → 1`. -/
theorem tendsto_pitchforkCritRoot₁_div_asymp {lam : ℝ} (hlam : 0 < lam) {μ₁ : ℝ → ℝ}
    (hcrit : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ μ₁ ε ∧ μ₁ ε ≤ lam / 2 ∧ pitchforkCriticalEq (μ₁ ε) ε lam) :
    Tendsto (fun ε : ℝ ↦ μ₁ ε / (4 * ε ^ 3 / (27 * lam ^ 2))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hsmall_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < lam / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hlam))
  have hev_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 ≤ μ₁ ε / ε ∧ μ₁ ε / ε ≤ 4 * (27 / 23) ^ 2 * ε ^ 2 / (23 * lam ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, hcrit, hsmall_eps] with ε (hε : 0 < ε)
      ⟨hμ0, hμ_le, hc⟩ hε_lt
    have hsq := (pitchforkCriticalEq_sq_iff hμ0 (by linarith) hlam.le).mp hc
    have hsum_le : μ₁ ε + ε ≤ lam := by linarith
    have hcoeff : 23 * lam ^ 2 ≤ 27 * lam ^ 2 - 4 * (μ₁ ε + ε) ^ 2 := by
      have : (μ₁ ε + ε) ^ 2 ≤ lam ^ 2 := sq_le_sq' (by linarith) hsum_le
      linarith
    have hfact : (27 * lam ^ 2 - 4 * (μ₁ ε + ε) ^ 2) * μ₁ ε = 4 * (μ₁ ε + ε) ^ 2 * ε := by
      linear_combination -hsq
    have hμ_le_eps : μ₁ ε ≤ 4 / 23 * ε := by
      have h1 : 23 * lam ^ 2 * μ₁ ε ≤ (27 * lam ^ 2 - 4 * (μ₁ ε + ε) ^ 2) * μ₁ ε :=
        mul_le_mul_of_nonneg_right hcoeff hμ0
      have h2 : 4 * (μ₁ ε + ε) ^ 2 * ε ≤ 4 * lam ^ 2 * ε := by
        have : (μ₁ ε + ε) ^ 2 ≤ lam ^ 2 := sq_le_sq' (by linarith) hsum_le
        nlinarith
      have h3 : lam ^ 2 * (23 * μ₁ ε) ≤ lam ^ 2 * (4 * ε) := by
        linarith [h1.trans (hfact.symm ▸ h2)]
      have h4 := (mul_le_mul_iff_right₀ (sq_pos_of_pos hlam)).mp h3
      linarith
    have hsum_eps : (μ₁ ε + ε) ^ 2 ≤ (27 / 23 : ℝ) ^ 2 * ε ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq' (by linarith) (by linarith)
    refine ⟨div_nonneg hμ0 hε.le, ?_⟩
    rw [div_le_iff₀ hε]
    have h1 : 23 * lam ^ 2 * μ₁ ε ≤ 4 * (μ₁ ε + ε) ^ 2 * ε := by
      nlinarith [mul_le_mul_of_nonneg_right hcoeff hμ0]
    have h2 : 4 * (μ₁ ε + ε) ^ 2 * ε ≤ 4 * ((27 / 23 : ℝ) ^ 2 * ε ^ 2) * ε := by
      nlinarith [hsum_eps]
    have h3 : 23 * lam ^ 2 * μ₁ ε ≤ 4 * ((27 / 23 : ℝ) ^ 2 * ε ^ 2) * ε := h1.trans h2
    have hden : 0 < 23 * lam ^ 2 := by positivity
    rw [← le_div_iff₀' hden] at h3
    calc μ₁ ε ≤ 4 * ((27 / 23 : ℝ) ^ 2 * ε ^ 2) * ε / (23 * lam ^ 2) := h3
      _ = 4 * (27 / 23 : ℝ) ^ 2 * ε ^ 2 / (23 * lam ^ 2) * ε := by ring
  have hq_zero : Tendsto (fun ε : ℝ ↦ μ₁ ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (hev_bound.mono fun _ h ↦ h.1) (hev_bound.mono fun _ h ↦ h.2)
    have h0 : Tendsto (fun ε : ℝ ↦ 4 * (27 / 23 : ℝ) ^ 2 * ε ^ 2 / (23 * lam ^ 2))
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using ((by fun_prop : ContinuousAt
        (fun ε : ℝ ↦ 4 * (27 / 23 : ℝ) ^ 2 * ε ^ 2 / (23 * lam ^ 2)) 0).tendsto)
    exact h0.mono_left nhdsWithin_le_nhds
  have hcube : Tendsto (fun ε : ℝ ↦ (μ₁ ε / ε + 1) ^ 3) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using ((hq_zero.add (tendsto_const_nhds (x := (1 : ℝ)))).pow 3)
  refine hcube.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hcrit] with ε (hε : 0 < ε) ⟨hμ0, _, hc⟩
  have hsq := (pitchforkCriticalEq_sq_iff hμ0 (by linarith) hlam.le).mp hc
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  have hε3 : ε ^ 3 ≠ 0 := pow_ne_zero 3 hε.ne'
  calc (μ₁ ε / ε + 1) ^ 3
      = (μ₁ ε + ε) ^ 3 / ε ^ 3 := by field_simp [hε.ne']
    _ = (4 * (μ₁ ε + ε) ^ 3) / (4 * ε ^ 3) := by field_simp
    _ = (27 * lam ^ 2 * μ₁ ε) / (4 * ε ^ 3) := by rw [hsq]
    _ = μ₁ ε / (4 * ε ^ 3 / (27 * lam ^ 2)) := by field_simp [hlam2, hε3]

end CriticalCurveAnalysis

/-! ### 2. Section 3.3 & Appendix A — Jump Response, Three-Cell Upgrade, and Errata -/

section JumpResponseAndThreeCell

/-- Any negative root `-φ₁` (`φ₁ > 0`) of `p₊(y) = (μ + ε) y - y^3 - lam √μ` with `μ > 0`, `lam >
0`, and `μ + ε > 0` satisfies `√(μ + ε) < φ₁`; in particular, in the single-root regime `2(μ +
ε)^{3/2} < 3√3 lam μ^{1/2}`, the unique root `y₀` satisfies `y₀ < -√(μ + ε)`. -/
theorem pitchforkPosCubic_unique_sink_lt_neg_sqrt {μ ε lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hsum : 0 < μ + ε)
    (hlt : 2 * (μ + ε) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ)) :
    ∃! y₀ : ℝ, (pitchforkPosCubic μ ε lam).eval y₀ = 0 ∧ y₀ < -Real.sqrt (μ + ε) ∧
      μ + ε - 3 * y₀ ^ 2 < 0 := by
  obtain ⟨y₀, ⟨hy₀, hall⟩, huniq⟩ :=
    pitchforkPosCubic_unique_root_of_lt_critical hμ hlam hsum hlt
  have hy₀_lt_sqrt : y₀ < -Real.sqrt (μ + ε) := by
    have hneg_lt : (pitchforkPosCubic μ ε lam).eval (-Real.sqrt (μ + ε)) < 0 := by
      rw [pitchforkPosCubic_eval]
      have hsq : Real.sqrt (μ + ε) ^ 2 = μ + ε := Real.sq_sqrt hsum.le
      have hcube : (μ + ε) * (-Real.sqrt (μ + ε)) - (-Real.sqrt (μ + ε)) ^ 3 = 0 := by
        calc (μ + ε) * (-Real.sqrt (μ + ε)) - (-Real.sqrt (μ + ε)) ^ 3
            = -Real.sqrt (μ + ε) * ((μ + ε) - Real.sqrt (μ + ε) ^ 2) := by ring
          _ = 0 := by rw [hsq]; ring
      nlinarith [mul_pos hlam (Real.sqrt_pos.mpr hμ)]
    have hle_y : y₀ ≤ -Real.sqrt (μ + ε) := by
      by_contra hgt
      have hgt' : -Real.sqrt (μ + ε) < y₀ := not_le.mp hgt
      have hy_upper : y₀ < -Real.sqrt ((μ + ε) / 3) := (hall y₀ hy₀).1
      have hsq_pos : 0 < Real.sqrt (μ + ε) := Real.sqrt_pos.mpr hsum
      have hdiv_lt : Real.sqrt ((μ + ε) / 3) < Real.sqrt (μ + ε) :=
        Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have hmono : ∀ a b : ℝ, a ≤ b → b ≤ -Real.sqrt ((μ + ε) / 3) →
          (pitchforkPosCubic μ ε lam).eval b ≤ (pitchforkPosCubic μ ε lam).eval a := by
        intro a b hab hb
        rw [pitchforkPosCubic_eval, pitchforkPosCubic_eval]
        have hba : a ^ 2 + a * b + b ^ 2 ≥ (μ + ε) / 3 := by
          have ha_le : a ≤ -Real.sqrt ((μ + ε) / 3) := hab.trans hb
          have hsq3 : Real.sqrt ((μ + ε) / 3) ^ 2 = (μ + ε) / 3 := Real.sq_sqrt (by positivity)
          have ha2 : (μ + ε) / 3 ≤ a ^ 2 := by
            nlinarith [Real.sqrt_nonneg ((μ + ε) / 3), ha_le, hsq3]
          have hb2 : (μ + ε) / 3 ≤ b ^ 2 := by
            nlinarith [Real.sqrt_nonneg ((μ + ε) / 3), hb, hsq3]
          have hab_nn : (μ + ε) / 3 ≤ a * b := by
            nlinarith [Real.sqrt_nonneg ((μ + ε) / 3), ha_le, hb, hsq3]
          linarith
        have hdiff : (μ + ε) * b - b ^ 3 - lam * Real.sqrt μ -
            ((μ + ε) * a - a ^ 3 - lam * Real.sqrt μ) =
            -(b - a) * (a ^ 2 + a * b + b ^ 2 - (μ + ε)) := by ring
        have hnonneg : 0 ≤ (b - a) * (a ^ 2 + a * b + b ^ 2 - (μ + ε)) := by
          by_cases hμ3 : a ^ 2 + a * b + b ^ 2 - (μ + ε) ≥ 0
          · exact mul_nonneg (sub_nonneg.mpr hab) hμ3
          · exfalso
            have hsq3 : Real.sqrt ((μ + ε) / 3) ^ 2 = (μ + ε) / 3 := Real.sq_sqrt (by positivity)
            have ha_le : a ≤ -Real.sqrt ((μ + ε) / 3) := hab.trans hb
            have h1 : (μ + ε) / 3 ≤ a ^ 2 := by
              nlinarith [Real.sqrt_nonneg ((μ + ε) / 3), ha_le, hsq3]
            have h2 : (μ + ε) / 3 ≤ b ^ 2 := by
              nlinarith [Real.sqrt_nonneg ((μ + ε) / 3), hb, hsq3]
            have h3 : (μ + ε) / 3 ≤ a * b := by
              nlinarith [Real.sqrt_nonneg ((μ + ε) / 3), ha_le, hb, hsq3]
            linarith
        linarith
      have hle_eval := hmono (-Real.sqrt (μ + ε)) y₀ hgt'.le hy_upper.le
      linarith
    exact lt_of_le_of_ne hle_y fun h ↦ hneg_lt.ne (h ▸ hy₀)
  refine ⟨y₀, ⟨hy₀, hy₀_lt_sqrt, (hall y₀ hy₀).2⟩, fun r ⟨hr, _⟩ ↦ ?_⟩
  exact huniq r ⟨hr, hall⟩

/-- For `ε < 0`, `μ > 0`, `lam > 0`, every nonzero-`x` equilibrium `(x, y)` of
`pitchforkTwoCellField μ ε lam` has strictly smaller `|y|` than the `ε = 0` positive root `φ₁
> 0` satisfying `φ₁ ^ 3 - μ * φ₁ = lam * √μ`. -/
theorem pitchforkTwoCell_jump_neg_eps_lt_zero {μ ε lam φ₁ x y : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hε : ε < 0) (hφ₁_pos : 0 < φ₁) (hφ₁ : (pitchforkPosCubic μ 0 lam).eval (-φ₁) = 0)
    (heq : pitchforkTwoCellField μ ε lam (x, y) = 0) (hx : x ≠ 0) :
    |y| < φ₁ := by
  rw [pitchforkPosCubic_eval, add_zero] at hφ₁
  have hφ₁_eq : φ₁ ^ 3 - μ * φ₁ = lam * Real.sqrt μ := by linear_combination hφ₁
  have hsq_gt : μ < φ₁ ^ 2 := by
    have hmul : φ₁ * (φ₁ ^ 2 - μ) = lam * Real.sqrt μ := by linear_combination hφ₁_eq
    have hrhs_pos : 0 < lam * Real.sqrt μ := mul_pos hlam (Real.sqrt_pos.mpr hμ)
    nlinarith
  have hsqrtμ_lt : Real.sqrt μ < φ₁ :=
    lt_of_pow_lt_pow_left₀ 2 hφ₁_pos.le (by rw [Real.sq_sqrt hμ.le]; exact hsq_gt)
  have hsqrtμ_sq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hy_eq : y ^ 3 - (μ + ε) * y = -lam * Real.sqrt μ ∨
      y ^ 3 - (μ + ε) * y = lam * Real.sqrt μ := by
    rw [pitchforkTwoCellField_eq_zero_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨_, (⟨_, hy⟩ | ⟨_, hy⟩)⟩
    · exact absurd rfl hx
    · rw [pitchforkPosCubic_eval] at hy; left; linear_combination -hy
    · rw [pitchforkNegCubic_eval] at hy; right; linear_combination -hy
  have hbound : ∀ t : ℝ, 0 ≤ t → t ^ 3 - (μ + ε) * t ≤ lam * Real.sqrt μ → t < φ₁ := by
    intro t ht hle
    by_contra hge
    have hge' : φ₁ ≤ t := not_lt.mp hge
    have h0_lt : 0 < (-ε) * φ₁ := mul_pos (neg_pos.mpr hε) hφ₁_pos
    have hdiff : t ^ 3 - (μ + ε) * t - (φ₁ ^ 3 - μ * φ₁) =
        (t - φ₁) * (t ^ 2 + t * φ₁ + φ₁ ^ 2 - (μ + ε)) + (-ε) * φ₁ := by ring
    have hfac_pos : 0 ≤ t ^ 2 + t * φ₁ + φ₁ ^ 2 - (μ + ε) := by nlinarith
    have hnonneg : 0 ≤ (t - φ₁) * (t ^ 2 + t * φ₁ + φ₁ ^ 2 - (μ + ε)) :=
      mul_nonneg (sub_nonneg.mpr hge') hfac_pos
    linarith
  rcases abs_cases y with ⟨habs, hy_nn⟩ | ⟨habs, hy_neg⟩
  · rw [habs]
    rcases hy_eq with h | h
    · exact hbound y hy_nn (by linarith [mul_pos hlam (Real.sqrt_pos.mpr hμ)])
    · exact hbound y hy_nn h.le
  · rw [habs]
    have hneg_eq : (-y) ^ 3 - (μ + ε) * (-y) = -(y ^ 3 - (μ + ε) * y) := by ring
    rcases hy_eq with h | h
    · exact hbound (-y) (by linarith) (by rw [hneg_eq, h]; ring_nf; linarith)
    · exact hbound (-y) (by linarith)
        (by rw [hneg_eq, h]; linarith [mul_pos hlam (Real.sqrt_pos.mpr hμ)])

/-- Macroscopic jump for `0 < ε < lam` and `μ₁*(ε) < μ < μ₂*(ε)` (`2(μ+ε)^{3/2} < 3√3 lam √μ`):
starting at `y₀ = √ε` and jumping to the unique sink `y₁ < -√(μ+ε)` of `p₊` gives a jump
magnitude `|y₀ - y₁| > 2 √ε`. -/
theorem pitchforkTwoCell_macroscopic_jump_pos {μ ε lam : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (hlam : 0 < lam)
    (hlt : 2 * (μ + ε) ^ (3 / 2 : ℝ) < 3 * Real.sqrt 3 * lam * μ ^ (1 / 2 : ℝ)) :
    ∃! y₁ : ℝ, (pitchforkPosCubic μ ε lam).eval y₁ = 0 ∧
      2 * Real.sqrt ε < |Real.sqrt ε - y₁| := by
  obtain ⟨y₁, ⟨hy₁, hy₁_lt, _⟩, huniq⟩ :=
    pitchforkPosCubic_unique_sink_lt_neg_sqrt hμ hlam (by linarith) hlt
  have hsqrt_lt : Real.sqrt ε < Real.sqrt (μ + ε) := Real.sqrt_lt_sqrt hε.le (by linarith)
  have hjump : 2 * Real.sqrt ε < |Real.sqrt ε - y₁| := by
    have hpos : 0 < Real.sqrt ε - y₁ := by linarith [Real.sqrt_pos.mpr hε]
    rw [abs_of_pos hpos]; linarith
  refine ⟨y₁, ⟨hy₁, hjump⟩, fun r ⟨hr, _⟩ ↦ ?_⟩
  have huniq0 := pitchforkPosCubic_unique_root_of_lt_critical hμ hlam (by linarith) hlt
  obtain ⟨w, ⟨_, hall⟩, hw_uniq⟩ := huniq0
  have h1 := hw_uniq y₁ ⟨hy₁, hall⟩
  have h2 := hw_uniq r ⟨hr, hall⟩
  exact h2.trans h1.symm

/-- Vector field of the symmetric three-cell upgrade coupling cell 1 to cells 2 and 3 with
opposite coupling strengths `-lam` and `+lam`. -/
def pitchforkThreeCellField (μ ε lam : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (μ * p.1 - p.1 ^ 3,
   (μ + ε) * p.2.1 - p.2.1 ^ 3 - lam * p.1,
   (μ + ε) * p.2.2 - p.2.2 ^ 3 + lam * p.1)

theorem pitchforkThreeCellField_def (μ ε lam : ℝ) (p : ℝ × ℝ × ℝ) :
    pitchforkThreeCellField μ ε lam p =
      (μ * p.1 - p.1 ^ 3,
       (μ + ε) * p.2.1 - p.2.1 ^ 3 - lam * p.1,
       (μ + ε) * p.2.2 - p.2.2 ^ 3 + lam * p.1) := rfl

@[simp, grind =]
theorem pitchforkThreeCellField_apply (μ ε lam x y z : ℝ) :
    pitchforkThreeCellField μ ε lam (x, y, z) =
      (μ * x - x ^ 3, (μ + ε) * y - y ^ 3 - lam * x, (μ + ε) * z - z ^ 3 + lam * x) := rfl

/-- `pitchforkThreeCellField μ ε lam` is `C^∞` on `ℝ × ℝ × ℝ`. -/
theorem contDiff_pitchforkThreeCellField (μ ε lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (pitchforkThreeCellField μ ε lam) := by
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have hz : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ ↦
    (μ * p.1 - p.1 ^ 3,
     (μ + ε) * p.2.1 - p.2.1 ^ 3 - lam * p.1,
     (μ + ε) * p.2.2 - p.2.2 ^ 3 + lam * p.1))
  exact ((contDiff_const.mul hx).sub (hx.pow 3)).prodMk
    ((((contDiff_const.mul hy).sub (hy.pow 3)).sub (contDiff_const.mul hx)).prodMk
      (((contDiff_const.mul hz).sub (hz.pow 3)).add (contDiff_const.mul hx)))

/-- Equivariance of `pitchforkThreeCellField` under `(x, y, z) ↦ (-x, z, y)`. -/
theorem pitchforkThreeCell_symmetry (μ ε lam x y z : ℝ) :
    pitchforkThreeCellField μ ε lam (-x, z, y) =
      (-(pitchforkThreeCellField μ ε lam (x, y, z)).1,
       (pitchforkThreeCellField μ ε lam (x, y, z)).2.2,
       (pitchforkThreeCellField μ ε lam (x, y, z)).2.1) := by
  simp only [pitchforkThreeCellField_apply]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private noncomputable def prod3EuclidCLE : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let toFin : (ℝ × ℝ × ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        if i = 0 then ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
        else if i = 1 then (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
        else (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      ((ContinuousLinearMap.proj (0 : Fin 3)).prod
        ((ContinuousLinearMap.proj (1 : Fin 3)).prod (ContinuousLinearMap.proj (2 : Fin 3))))
      (fun ⟨_, _, _⟩ ↦ rfl) (fun y ↦ by ext i; fin_cases i <;> rfl)
  toFin.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm

private lemma prod3EuclidCLE_apply_zero (p : ℝ × ℝ × ℝ) : prod3EuclidCLE p 0 = p.1 := rfl
private lemma prod3EuclidCLE_apply_one (p : ℝ × ℝ × ℝ) : prod3EuclidCLE p 1 = p.2.1 := rfl
private lemma prod3EuclidCLE_apply_two (p : ℝ × ℝ × ℝ) : prod3EuclidCLE p 2 = p.2.2 := rfl

private lemma prod3EuclidCLE_norm_sq (p : ℝ × ℝ × ℝ) :
    ‖prod3EuclidCLE p‖ ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [prod3EuclidCLE_apply_zero, prod3EuclidCLE_apply_one, prod3EuclidCLE_apply_two]

private lemma prod3EuclidCLE_inner (p q : ℝ × ℝ × ℝ) :
    ⟪prod3EuclidCLE p, prod3EuclidCLE q⟫_ℝ = p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [prod3EuclidCLE_apply_zero, prod3EuclidCLE_apply_one, prod3EuclidCLE_apply_two,
    RCLike.inner_apply, mul_comm]

/-- Global forward ODE existence and uniqueness for `pitchforkThreeCellField μ ε lam`. -/
theorem existsUnique_globalForwardODESol_pitchforkThreeCellField (μ ε lam : ℝ)
    (p₀ : ℝ × ℝ × ℝ) :
    ∃ p : ℝ → ℝ × ℝ × ℝ,
      IsGlobalForwardODESol (pitchforkThreeCellField μ ε lam) univ p₀ p ∧
      ∀ q : ℝ → ℝ × ℝ × ℝ,
        IsGlobalForwardODESol (pitchforkThreeCellField μ ε lam) univ p₀ q → EqOn q p (Ici 0) := by
  let w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ prod3EuclidCLE (pitchforkThreeCellField μ ε lam (prod3EuclidCLE.symm z))
  have hw_lip : LocallyLipschitzOn univ w := by
    have hcw : ContDiff ℝ 1 w :=
      prod3EuclidCLE.contDiff.comp
        (((contDiff_pitchforkThreeCellField μ ε lam).of_le (by simp)).comp
          prod3EuclidCLE.symm.contDiff)
    intro z _
    obtain ⟨K, U, hU, hK⟩ := hcw.contDiffAt.exists_lipschitzOnWith
    exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩
  let R : ℝ := Real.sqrt (3 * (|μ| + |μ + ε| + |lam| + 1))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hw_in : ∀ z : EuclideanSpace ℝ (Fin 3), R < ‖z‖ → ⟪z, w z⟫_ℝ ≤ 0 := fun z hz ↦ by
    let p := prod3EuclidCLE.symm z
    have hnorm : R ^ 2 < ‖z‖ ^ 2 := by nlinarith
    have hR2 : R ^ 2 = 3 * (|μ| + |μ + ε| + |lam| + 1) :=
      Real.sq_sqrt (by positivity)
    have hsum_gt : 3 * (|μ| + |μ + ε| + |lam| + 1) < p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
      have hpz : ‖z‖ ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
        simpa [p] using prod3EuclidCLE_norm_sq p
      linarith
    have hinner : ⟪z, w z⟫_ℝ = p.1 * (μ * p.1 - p.1 ^ 3) +
        p.2.1 * ((μ + ε) * p.2.1 - p.2.1 ^ 3 - lam * p.1) +
        p.2.2 * ((μ + ε) * p.2.2 - p.2.2 ^ 3 + lam * p.1) := by
      simpa [w, p, pitchforkThreeCellField_def] using
        prod3EuclidCLE_inner p (pitchforkThreeCellField μ ε lam p)
    rw [hinner]
    have hcs : (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ^ 2 ≤ 3 * (p.1 ^ 4 + p.2.1 ^ 4 + p.2.2 ^ 4) := by
      nlinarith [sq_nonneg (p.1 ^ 2 - p.2.1 ^ 2), sq_nonneg (p.2.1 ^ 2 - p.2.2 ^ 2),
        sq_nonneg (p.2.2 ^ 2 - p.1 ^ 2)]
    have h1 : μ * p.1 ^ 2 ≤ |μ| * p.1 ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self μ) (sq_nonneg _)
    have h2 : (μ + ε) * p.2.1 ^ 2 ≤ |μ + ε| * p.2.1 ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have h3 : (μ + ε) * p.2.2 ^ 2 ≤ |μ + ε| * p.2.2 ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have h4 : -lam * p.1 * p.2.1 ≤ |lam| / 2 * (p.1 ^ 2 + p.2.1 ^ 2) := by
      have : |lam * p.1 * p.2.1| ≤ |lam| / 2 * (p.1 ^ 2 + p.2.1 ^ 2) := by
        rw [abs_mul, abs_mul]
        nlinarith [abs_nonneg lam, sq_abs p.1, sq_abs p.2.1, sq_nonneg (|p.1| - |p.2.1|)]
      linarith [neg_le_abs (lam * p.1 * p.2.1)]
    have h5 : lam * p.1 * p.2.2 ≤ |lam| / 2 * (p.1 ^ 2 + p.2.2 ^ 2) := by
      have : |lam * p.1 * p.2.2| ≤ |lam| / 2 * (p.1 ^ 2 + p.2.2 ^ 2) := by
        rw [abs_mul, abs_mul]
        nlinarith [abs_nonneg lam, sq_abs p.1, sq_abs p.2.2, sq_nonneg (|p.1| - |p.2.2|)]
      linarith [le_abs_self (lam * p.1 * p.2.2)]
    have hquad_pos : 0 ≤ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by positivity
    have hpow_gt : (|μ| + |μ + ε| + |lam| + 1) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) ≤
        p.1 ^ 4 + p.2.1 ^ 4 + p.2.2 ^ 4 := by nlinarith
    have hexp : p.1 * (μ * p.1 - p.1 ^ 3) +
        p.2.1 * ((μ + ε) * p.2.1 - p.2.1 ^ 3 - lam * p.1) +
        p.2.2 * ((μ + ε) * p.2.2 - p.2.2 ^ 3 + lam * p.1) =
        μ * p.1 ^ 2 + (μ + ε) * p.2.1 ^ 2 + (μ + ε) * p.2.2 ^ 2 - lam * p.1 * p.2.1 +
          lam * p.1 * p.2.2 - (p.1 ^ 4 + p.2.1 ^ 4 + p.2.2 ^ 4) := by ring
    have hlam_sum : |lam| / 2 * (p.1 ^ 2 + p.2.1 ^ 2) + |lam| / 2 * (p.1 ^ 2 + p.2.2 ^ 2) ≤
        |lam| * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
      nlinarith [abs_nonneg lam, sq_nonneg p.2.1, sq_nonneg p.2.2]
    have hmu_sum : |μ| * p.1 ^ 2 + |μ + ε| * p.2.1 ^ 2 + |μ + ε| * p.2.2 ^ 2 ≤
        (|μ| + |μ + ε|) * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
      nlinarith [abs_nonneg μ, abs_nonneg (μ + ε), sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
    linarith
  obtain ⟨y, hy_sol, _, hy_uniq⟩ :=
    existsUnique_globalForwardODESol_of_inner_nonpos hw_lip hR hw_in (prod3EuclidCLE p₀)
  let p : ℝ → ℝ × ℝ × ℝ := fun t ↦ prod3EuclidCLE.symm (y t)
  refine ⟨p, ?_, fun q hq t ht ↦ ?_⟩
  · refine ⟨by simp [p, hy_sol.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
    simpa only [p, w, Function.comp_def, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using
      prod3EuclidCLE.symm.hasFDerivAt.comp_hasDerivWithinAt t (hy_sol.hasDerivWithinAt ht)
  · have hqy : IsGlobalForwardODESol w univ (prod3EuclidCLE p₀) (fun r ↦ prod3EuclidCLE (q r)) :=
      ⟨by simp [hq.apply_zero], fun _ _ ↦ mem_univ _, fun r hr ↦ by
        dsimp [w]
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact prod3EuclidCLE.hasFDerivAt.comp_hasDerivWithinAt r (hq.hasDerivWithinAt hr)⟩
    have heq := hy_uniq _ hqy ht
    dsimp [p]
    rw [← heq, ContinuousLinearEquiv.symm_apply_apply]

/-- Sharp sensitivity threshold for: for `0 < μ₀ < lam / 2` and `0 < ε < lam`, the lower critical
root satisfies `μ₁*(ε) < μ₀` if and only if `ε < 3 * μ₀^{1/3} * lam^{2/3} / 4^{1/3} - μ₀`. -/
theorem pitchforkThreeCell_macroscopic_jump_threshold_iff {μ₀ ε lam : ℝ} (hμ₀ : 0 < μ₀)
    (hμ₀_lt : μ₀ < lam / 2) (hε0 : 0 < ε) (hεlam : ε < lam) :
    (∃ μ₁ : ℝ, 0 < μ₁ ∧ μ₁ < μ₀ ∧ pitchforkCriticalEq μ₁ ε lam) ↔
      ε < 3 * μ₀ ^ (1 / 3 : ℝ) * lam ^ (2 / 3 : ℝ) / (4 : ℝ) ^ (1 / 3 : ℝ) - μ₀ := by
  have hlam : 0 < lam := hε0.trans hεlam
  obtain ⟨μ₁, μ₂, hμ₁_pos, hμ₁_lt, hμ₂_gt, _, hcrit₁, _, hlt₁, hbetween, _⟩ :=
    pitchforkCritical_eps_between_exists_two hε0 hεlam
  have hμ₀_lt_μ₂ : μ₀ < μ₂ := hμ₀_lt.trans hμ₂_gt
  have hcube_iff : 4 * (μ₀ + ε) ^ 3 < 27 * lam ^ 2 * μ₀ ↔
      ε < 3 * μ₀ ^ (1 / 3 : ℝ) * lam ^ (2 / 3 : ℝ) / (4 : ℝ) ^ (1 / 3 : ℝ) - μ₀ := by
    let R : ℝ := 3 * μ₀ ^ (1 / 3 : ℝ) * lam ^ (2 / 3 : ℝ) / (4 : ℝ) ^ (1 / 3 : ℝ)
    have hR_pos : 0 < R := by positivity
    have hR3 : 4 * R ^ 3 = 27 * lam ^ 2 * μ₀ := by
      dsimp [R]
      have h1 : (μ₀ ^ (1 / 3 : ℝ)) ^ 3 = μ₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hμ₀.le]; norm_num
      have h2 : (lam ^ (2 / 3 : ℝ)) ^ 3 = lam ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; norm_num
      have h3 : ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      calc 4 * (3 * μ₀ ^ (1 / 3 : ℝ) * lam ^ (2 / 3 : ℝ) / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3
          = 4 * (27 * (μ₀ ^ (1 / 3 : ℝ)) ^ 3 * (lam ^ (2 / 3 : ℝ)) ^ 3 /
              ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3) := by ring
        _ = 4 * (27 * μ₀ * lam ^ 2 / 4) := by rw [h1, h2, h3]
        _ = 27 * lam ^ 2 * μ₀ := by ring
    change 4 * (μ₀ + ε) ^ 3 < 27 * lam ^ 2 * μ₀ ↔ ε < R - μ₀
    rw [← hR3, mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4)]
    constructor
    · intro h
      have hlt_pow : μ₀ + ε < R := lt_of_pow_lt_pow_left₀ 3 hR_pos.le h
      linarith
    · intro h
      have hlt_pow : μ₀ + ε < R := by linarith
      exact pow_lt_pow_left₀ hlt_pow (by linarith) (by norm_num)
  rw [← hcube_iff, ← pitchforkCritical_lt_iff hμ₀.le (by linarith) hlam.le]
  constructor
  · rintro ⟨μ₁', hμ₁'_pos, hμ₁'_lt, hcrit'⟩
    have hμ₁'_eq : μ₁' = μ₁ := by
      rcases lt_trichotomy μ₁' μ₁ with hlt | rfl | hgt
      · have hs := hlt₁ μ₁' hμ₁'_pos.le hlt
        rw [pitchforkCriticalEq_iff.mp hcrit'] at hs; linarith
      · rfl
      · have hs := hbetween μ₁' hgt (hμ₁'_lt.trans hμ₀_lt_μ₂)
        rw [pitchforkCriticalEq_iff.mp hcrit'] at hs; linarith
    subst hμ₁'_eq
    exact hbetween μ₀ hμ₁'_lt hμ₀_lt_μ₂
  · intro hlt
    have hμ₁_lt_μ₀ : μ₁ < μ₀ := by
      rcases lt_trichotomy μ₁ μ₀ with hlt' | rfl | hgt'
      · exact hlt'
      · rw [pitchforkCriticalEq_iff.mp hcrit₁] at hlt; linarith
      · have hs := hlt₁ μ₀ hμ₀.le hgt'; linarith
    exact ⟨μ₁, hμ₁_pos, hμ₁_lt_μ₀, hcrit₁⟩

/-- Erratum counterexample for Section 3.3 line 364: dropping `- μ₀` from `3 μ₀^{1/3} lam^{2/3} /
4^{1/3} - μ₀` allows `(lam, μ₀, ε) = (1, 1/8, 9/10)`, which satisfies `0 < μ₀ < lam / 2`, `0 <
ε < lam`, and `ε < 3 μ₀^{1/3} lam^{2/3} / 4^{1/3}`, yet has no critical root `μ₁* ≤ μ₀`. -/
theorem pitchforkThreeCell_epsilon_choice_counterexample :
    ∃ lam μ₀ ε : ℝ, 0 < lam ∧ 0 < μ₀ ∧ μ₀ < lam / 2 ∧ 0 < ε ∧ ε < lam ∧
      ε < 3 * μ₀ ^ (1 / 3 : ℝ) * lam ^ (2 / 3 : ℝ) / (4 : ℝ) ^ (1 / 3 : ℝ) ∧
      ¬ ∃ μ₁ : ℝ, 0 < μ₁ ∧ μ₁ ≤ μ₀ ∧ pitchforkCriticalEq μ₁ ε lam := by
  refine ⟨1, 1 / 8, 9 / 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_⟩
  · have hR3 : (3 * (1 / 8 : ℝ) ^ (1 / 3 : ℝ) * (1 : ℝ) ^ (2 / 3 : ℝ) /
        (4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 27 / 32 := by
      have h1 : ((1 / 8 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 1 / 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have h2 : ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [Real.one_rpow, mul_one]
      calc (3 * (1 / 8 : ℝ) ^ (1 / 3 : ℝ) / (4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3
          = 27 * ((1 / 8 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 / ((4 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by ring
        _ = 27 * (1 / 8) / 4 := by rw [h1, h2]
        _ = 27 / 32 := by norm_num
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [hR3]; norm_num
  · rintro ⟨μ₁, hμ₁_pos, hμ₁_le, hcrit⟩
    have hsq := (pitchforkCriticalEq_sq_iff hμ₁_pos.le (by linarith) (by norm_num)).mp hcrit
    have hlow : (9 / 10 : ℝ) ^ 3 < (μ₁ + 9 / 10) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have h12 : (27 : ℝ) * 1 ^ 2 * μ₁ = 27 * μ₁ := by ring
    have hμ₁_gt : 1 / 10 < μ₁ := by norm_num at hlow; linarith
    have hlow2 : (1 : ℝ) ^ 3 < (μ₁ + 9 / 10) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    norm_num at hlow2; linarith

/-- Sharp universal lower bound for Appendix A line 1267 (`ε = 0`): any positive root `φ₁` of `φ₁
^ 3 - μ * φ₁ = lam * √μ` (`μ > 0`, `lam > 0`) satisfies `φ₁ > √μ` (hence `φ₁ > √(μ / 3)`). -/
theorem pitchforkZeroEps_phi1_gt_sqrt {μ lam φ₁ : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hφ₁_pos : 0 < φ₁) (hφ₁ : (pitchforkPosCubic μ 0 lam).eval (-φ₁) = 0) :
    Real.sqrt μ < φ₁ := by
  rw [pitchforkPosCubic_eval, add_zero] at hφ₁
  have hmul : φ₁ * (φ₁ ^ 2 - μ) = lam * Real.sqrt μ := by linear_combination hφ₁
  have hpos : 0 < lam * Real.sqrt μ := mul_pos hlam (Real.sqrt_pos.mpr hμ)
  have hsq : μ < φ₁ ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hφ₁_pos.le (by rw [Real.sq_sqrt hμ.le]; exact hsq)

/-- Erratum counterexample for Appendix A line 1267 (`ε = 0`): at `lam = 1000`, `μ = 100`, we have
`0 < μ < (3√3/2) lam`, and the unique root `-φ₁` of `p₊` satisfies `φ₁ < 25 < 100 / 3 = μ /
3`, refuting the printed inequality `φ₁(μ) > μ / 3`. -/
theorem pitchforkZeroEps_phi1_typo_counterexample :
    ∃ lam μ φ₁ : ℝ, 0 < lam ∧ 0 < μ ∧ μ < (3 * Real.sqrt 3 / 2) * lam ∧
      (pitchforkPosCubic μ 0 lam).eval (-φ₁) = 0 ∧ 0 < φ₁ ∧ φ₁ < μ / 3 := by
  have hlt : 2 * ((100 : ℝ) + 0) ^ (3 / 2 : ℝ) <
      3 * Real.sqrt 3 * (1000 : ℝ) * (100 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [add_zero, show (100 : ℝ) = 10 ^ 2 by norm_num, ← Real.sqrt_eq_rpow (10 ^ 2),
      Real.sqrt_sq (by norm_num),
      show ((10 : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (10 : ℝ) ^ 3 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
    have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  obtain ⟨y₀, ⟨hy₀, hall⟩, _⟩ :=
    pitchforkPosCubic_unique_root_of_lt_critical (μ := 100) (ε := 0) (lam := 1000)
      (by norm_num) (by norm_num) (by norm_num) hlt
  have hμ_lt : (100 : ℝ) < (3 * Real.sqrt 3 / 2) * 1000 := by
    have hsqrt3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨1000, 100, -y₀, by norm_num, by norm_num, hμ_lt, ?_, ?_, ?_⟩
  · simpa using hy₀
  · have := (hall y₀ hy₀).1
    linarith [Real.sqrt_nonneg ((100 + 0 : ℝ) / 3)]
  · have hy₀_gt : -25 < y₀ := by
      by_contra hle
      have hle' : y₀ ≤ -25 := not_lt.mp hle
      rw [pitchforkPosCubic_eval, add_zero, show (100 : ℝ) = 10 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)] at hy₀
      have hfac : y₀ ^ 3 - 100 * y₀ + 10000 - ((-25) ^ 3 - 100 * (-25) + 10000) =
          (y₀ + 25) * (y₀ ^ 2 - 25 * y₀ + 525) := by ring
      have hquad : 0 < y₀ ^ 2 - 25 * y₀ + 525 := by nlinarith [sq_nonneg (y₀ - 25 / 2)]
      have hnonpos : (y₀ + 25) * (y₀ ^ 2 - 25 * y₀ + 525) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hquad.le
      linarith
    linarith

/-- Positive part of: any small-`μ` root branch `y₂(μ)` of `p₊` near `0` (bounded by `C √μ`)
satisfies `y₂(μ) - lam √μ / ε = O(μ^{3/2})` as `μ → 0⁺`. -/
theorem pitchforkSmallMu_y2_isBigO {ε lam : ℝ} (hε : 0 < ε) {y₂ : ℝ → ℝ}
    (hroot : ∀ᶠ μ in 𝓝[>] (0 : ℝ), (pitchforkPosCubic μ ε lam).eval (y₂ μ) = 0)
    (hbound : ∃ C : ℝ, ∀ᶠ μ in 𝓝[>] (0 : ℝ), |y₂ μ| ≤ C * Real.sqrt μ) :
    (fun μ ↦ y₂ μ - lam * Real.sqrt μ / ε) =O[𝓝[>] (0 : ℝ)] (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := hbound
  refine Asymptotics.isBigO_iff.mpr ⟨(|C| ^ 3 + |C|) / ε, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hroot, hC] with μ (hμ : 0 < μ) hr hCy
  rw [pitchforkPosCubic_eval] at hr
  have hid : ε * (y₂ μ - lam * Real.sqrt μ / ε) = y₂ μ ^ 3 - μ * y₂ μ := by
    calc ε * (y₂ μ - lam * Real.sqrt μ / ε) = ε * y₂ μ - lam * Real.sqrt μ := by
          field_simp [hε.ne']
      _ = y₂ μ ^ 3 - μ * y₂ μ := by linear_combination hr
  have h1 : |y₂ μ - lam * Real.sqrt μ / ε| = |y₂ μ ^ 3 - μ * y₂ μ| / ε := by
    calc |y₂ μ - lam * Real.sqrt μ / ε|
        = |ε * (y₂ μ - lam * Real.sqrt μ / ε)| / |ε| := by
          rw [abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hε.ne')]
      _ = |y₂ μ ^ 3 - μ * y₂ μ| / ε := by rw [hid, abs_of_pos hε]
  have hCy' : |y₂ μ| ≤ |C| * Real.sqrt μ := hCy.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (Real.sqrt_nonneg μ))
  have hpow3 : |y₂ μ| ^ 3 ≤ |C| ^ 3 * (μ * Real.sqrt μ) := by
    calc |y₂ μ| ^ 3 ≤ (|C| * Real.sqrt μ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hCy' 3
      _ = |C| ^ 3 * (Real.sqrt μ ^ 2 * Real.sqrt μ) := by ring
      _ = |C| ^ 3 * (μ * Real.sqrt μ) := by rw [Real.sq_sqrt hμ.le]
  have hmul : |μ * y₂ μ| ≤ |C| * (μ * Real.sqrt μ) := by
    rw [abs_mul, abs_of_pos hμ]
    exact (mul_le_mul_of_nonneg_left hCy' hμ.le).trans_eq (by ring)
  have hrhs : |y₂ μ ^ 3 - μ * y₂ μ| ≤ (|C| ^ 3 + |C|) * (μ * Real.sqrt μ) := by
    calc |y₂ μ ^ 3 - μ * y₂ μ| ≤ |y₂ μ ^ 3| + |μ * y₂ μ| := abs_sub _ _
      _ = |y₂ μ| ^ 3 + |μ * y₂ μ| := by rw [abs_pow]
      _ ≤ |C| ^ 3 * (μ * Real.sqrt μ) + |C| * (μ * Real.sqrt μ) := add_le_add hpow3 hmul
      _ = (|C| ^ 3 + |C|) * (μ * Real.sqrt μ) := by ring
  have hrpow : ‖μ ^ (3 / 2 : ℝ)‖ = μ * Real.sqrt μ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hμ.le _), rpow_three_halves_eq_mul_sqrt hμ.le]
  rw [Real.norm_eq_abs, hrpow, h1]
  calc |y₂ μ ^ 3 - μ * y₂ μ| / ε
      ≤ (|C| ^ 3 + |C|) * (μ * Real.sqrt μ) / ε := div_le_div_of_nonneg_right hrhs hε.le
    _ = (|C| ^ 3 + |C|) / ε * (μ * Real.sqrt μ) := by ring

private lemma exists_y₀_root_small_mu {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 20) :
    ∃ y ∈ Icc (3 / 4 : ℝ) (5 / 4), (pitchforkPosCubic μ 1 1).eval y = 0 := by
  have h1 : Real.sqrt μ ≤ 1 / 4 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hc : ContinuousOn (fun y : ℝ ↦ (pitchforkPosCubic μ 1 1).eval y) (Icc (3 / 4) (5 / 4)) :=
    (by simp only [pitchforkPosCubic_eval]; fun_prop :
      Continuous (fun y : ℝ ↦ (pitchforkPosCubic μ 1 1).eval y)).continuousOn
  refine intermediate_value_Icc' (by norm_num : (3 / 4 : ℝ) ≤ 5 / 4) hc ⟨?_, ?_⟩
  · rw [pitchforkPosCubic_eval]; nlinarith [Real.sqrt_nonneg μ]
  · rw [pitchforkPosCubic_eval]; nlinarith [Real.sqrt_nonneg μ]

/-- Erratum counterexample for Appendix A line 1297: at `ε = 1`, `lam = 1`, there exists an actual
root branch `y₀(μ)` of `p₊` converging to `+√ε = 1` as `μ → 0⁺` such that `y₀(μ) - (1 - √μ /
2)` is NOT `O(μ^{3/2})` (its `O(μ)` coefficient is `(4 ε^2 - 3 lam^2) / (8 ε^{5/2}) = 1 / 8 ≠
0`). -/
theorem pitchforkSmallMu_y0_order_counterexample :
    ∃ y₀ : ℝ → ℝ,
      (∀ᶠ μ in 𝓝[>] (0 : ℝ), (pitchforkPosCubic μ 1 1).eval (y₀ μ) = 0) ∧
      Tendsto y₀ (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) ∧
      ¬ (fun μ ↦ y₀ μ - (1 - Real.sqrt μ / 2)) =O[𝓝[>] (0 : ℝ)] (fun μ ↦ μ ^ (3 / 2 : ℝ)) := by
  classical
  let y₀ : ℝ → ℝ := fun μ ↦
    if h : 0 < μ ∧ μ < 1 / 20 then Classical.choose (exists_y₀_root_small_mu h.1 h.2) else 1
  have hy₀_spec : ∀ μ : ℝ, 0 < μ → μ < 1 / 20 →
      y₀ μ ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧ (pitchforkPosCubic μ 1 1).eval (y₀ μ) = 0 := by
    intro μ hμ0 hμ1
    dsimp only [y₀]
    split_ifs with h
    · exact Classical.choose_spec (exists_y₀_root_small_mu hμ0 hμ1)
    · exfalso; exact h ⟨hμ0, hμ1⟩
  have hIoo : Ioo (0 : ℝ) (1 / 20) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  have hroot : ∀ᶠ μ in 𝓝[>] (0 : ℝ), (pitchforkPosCubic μ 1 1).eval (y₀ μ) = 0 :=
    mem_of_superset hIoo fun μ hμ ↦ (hy₀_spec μ hμ.1 hμ.2).2
  have h_sub_bound : ∀ μ : ℝ, 0 < μ → μ < 1 / 20 →
      |y₀ μ - 1| ≤ 2 * (μ + Real.sqrt μ) := fun μ hμ0 hμ1 ↦ by
    obtain ⟨hmem, hr⟩ := hy₀_spec μ hμ0 hμ1
    rw [pitchforkPosCubic_eval] at hr
    have hfac : (y₀ μ - 1) * (y₀ μ * (y₀ μ + 1)) = μ * y₀ μ - Real.sqrt μ := by
      linear_combination -hr
    have hden_ge : (1 : ℝ) ≤ y₀ μ * (y₀ μ + 1) := by nlinarith [hmem.1]
    have hnum_le : |μ * y₀ μ - Real.sqrt μ| ≤ 2 * (μ + Real.sqrt μ) := by
      have hy_abs : |y₀ μ| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
      have hmul_le : μ * |y₀ μ| ≤ μ * (5 / 4) := mul_le_mul_of_nonneg_left hy_abs hμ0.le
      calc |μ * y₀ μ - Real.sqrt μ| ≤ |μ * y₀ μ| + |Real.sqrt μ| := abs_sub _ _
        _ = μ * |y₀ μ| + Real.sqrt μ := by
            rw [abs_mul, abs_of_pos hμ0, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ 2 * (μ + Real.sqrt μ) := by linarith [hμ0, Real.sqrt_nonneg μ]
    have hprod_eq : |y₀ μ - 1| * |y₀ μ * (y₀ μ + 1)| = |μ * y₀ μ - Real.sqrt μ| := by
      rw [← abs_mul, hfac]
    have hge1 : |y₀ μ - 1| ≤ |y₀ μ - 1| * |y₀ μ * (y₀ μ + 1)| :=
      le_mul_of_one_le_right (abs_nonneg _) (hden_ge.trans (le_abs_self _))
    exact hge1.trans (hprod_eq.le.trans hnum_le)
  have htend : Tendsto y₀ (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' (a := fun μ : ℝ ↦ 2 * (μ + Real.sqrt μ)) ?_ ?_
    · filter_upwards [hIoo] with μ hμ
      rw [Real.norm_eq_abs]; exact h_sub_bound μ hμ.1 hμ.2
    · have h0 : Tendsto (fun μ : ℝ ↦ 2 * (μ + Real.sqrt μ)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (by fun_prop :
          ContinuousAt (fun μ : ℝ ↦ 2 * (μ + Real.sqrt μ)) 0).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
  refine ⟨y₀, hroot, htend, fun hO ↦ ?_⟩
  have hdiv_zero : Tendsto (fun μ ↦ (y₀ μ - (1 - Real.sqrt μ / 2)) / μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
    refine squeeze_zero_norm' (a := fun μ : ℝ ↦ |C| * Real.sqrt μ) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hC] with μ (hμ : 0 < μ) hCμ
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hμ]
      have h1 : |y₀ μ - (1 - Real.sqrt μ / 2)| ≤ C * (μ * Real.sqrt μ) := by
        have hnr : ‖μ ^ (3 / 2 : ℝ)‖ = μ * Real.sqrt μ := by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hμ.le _), rpow_three_halves_eq_mul_sqrt hμ.le]
        simpa only [Real.norm_eq_abs, hnr] using hCμ
      rw [div_le_iff₀ hμ]
      calc |y₀ μ - (1 - Real.sqrt μ / 2)| ≤ C * (μ * Real.sqrt μ) := h1
        _ = (|C| * Real.sqrt μ) * μ := by
            have hCnn : 0 ≤ C := by
              have hle : 0 ≤ C * (μ * Real.sqrt μ) := (abs_nonneg _).trans h1
              exact nonneg_of_mul_nonneg_left hle (mul_pos hμ (Real.sqrt_pos.mpr hμ))
            rw [abs_of_nonneg hCnn]; ring
    · have h0 : Tendsto (fun μ : ℝ ↦ |C| * Real.sqrt μ) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (by fun_prop : ContinuousAt (fun μ : ℝ ↦ |C| * Real.sqrt μ) 0).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun μ ↦ (y₀ μ - 1) / Real.sqrt μ) (𝓝[>] (0 : ℝ)) (𝓝 (-1 / 2 : ℝ)) := by
    have heq : (fun μ ↦ (y₀ μ - 1) / Real.sqrt μ) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun μ ↦ (μ * y₀ μ / Real.sqrt μ - 1) / (y₀ μ * (y₀ μ + 1))) := by
      filter_upwards [hIoo] with μ ⟨hμ0, hμ1⟩
      obtain ⟨hmem, hr⟩ := hy₀_spec μ hμ0 hμ1
      rw [pitchforkPosCubic_eval] at hr
      have hfac : (y₀ μ - 1) * (y₀ μ * (y₀ μ + 1)) = μ * y₀ μ - Real.sqrt μ := by
        linear_combination -hr
      have hden_ne : y₀ μ * (y₀ μ + 1) ≠ 0 := by nlinarith [hmem.1]
      have hs_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ0).ne'
      have hdiv : y₀ μ - 1 = (μ * y₀ μ - Real.sqrt μ) / (y₀ μ * (y₀ μ + 1)) :=
        eq_div_of_mul_eq hden_ne hfac
      rw [hdiv]
      field_simp [hs_ne, hden_ne]
    refine Tendsto.congr' heq.symm ?_
    have hsqrt_div : Tendsto (fun μ : ℝ ↦ μ * y₀ μ / Real.sqrt μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have heq2 : (fun μ ↦ μ * y₀ μ / Real.sqrt μ) =ᶠ[𝓝[>] (0 : ℝ)]
          (fun μ ↦ Real.sqrt μ * y₀ μ) := by
        filter_upwards [self_mem_nhdsWithin] with μ (hμ0 : 0 < μ)
        have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ0.le
        have hs_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ0).ne'
        calc μ * y₀ μ / Real.sqrt μ
            = (Real.sqrt μ * Real.sqrt μ) * y₀ μ / Real.sqrt μ := by rw [hsq]
          _ = Real.sqrt μ * y₀ μ := by field_simp [hs_ne]
      refine Tendsto.congr' heq2.symm ?_
      have hsr : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using hsr.mul htend
    have hnum := hsqrt_div.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hden := htend.mul (htend.add (tendsto_const_nhds (x := (1 : ℝ))))
    convert hnum.div hden (by norm_num) using 2
    norm_num
  have hdiv_one_eighth :
      Tendsto (fun μ ↦ (y₀ μ - (1 - Real.sqrt μ / 2)) / μ) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 8 : ℝ)) := by
    have heq : (fun μ ↦ (y₀ μ - (1 - Real.sqrt μ / 2)) / μ) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun μ ↦ 1 / (y₀ μ + 1) +
          ((y₀ μ - 1) / Real.sqrt μ) * (y₀ μ + 2) / (2 * y₀ μ * (y₀ μ + 1))) := by
      filter_upwards [hIoo] with μ ⟨hμ0, hμ1⟩
      obtain ⟨hmem, hr⟩ := hy₀_spec μ hμ0 hμ1
      rw [pitchforkPosCubic_eval] at hr
      have hfac : (y₀ μ - 1) * (y₀ μ * (y₀ μ + 1)) = μ * y₀ μ - Real.sqrt μ := by
        linear_combination -hr
      have hs_sq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ0.le
      have hden1 : y₀ μ + 1 ≠ 0 := by linarith [hmem.1]
      have hden0 : y₀ μ ≠ 0 := by linarith [hmem.1]
      have hs_ne : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ0).ne'
      have hden_big : 2 * μ * y₀ μ * (y₀ μ + 1) ≠ 0 := by positivity
      calc (y₀ μ - (1 - Real.sqrt μ / 2)) / μ
          = (2 * y₀ μ * (y₀ μ + 1) * (y₀ μ - 1) + Real.sqrt μ * y₀ μ * (y₀ μ + 1)) /
              (2 * μ * y₀ μ * (y₀ μ + 1)) := by
            field_simp [hμ0.ne', hden1, hden0]; ring
        _ = (2 * (μ * y₀ μ - Real.sqrt μ) + Real.sqrt μ * y₀ μ * (y₀ μ + 1)) /
              (2 * μ * y₀ μ * (y₀ μ + 1)) := by
            rw [show 2 * y₀ μ * (y₀ μ + 1) * (y₀ μ - 1) =
              2 * ((y₀ μ - 1) * (y₀ μ * (y₀ μ + 1))) by ring, hfac]
        _ = (2 * (Real.sqrt μ * Real.sqrt μ) * y₀ μ +
              Real.sqrt μ * (y₀ μ + 2) * (y₀ μ - 1)) / (2 * μ * y₀ μ * (y₀ μ + 1)) := by
            rw [hs_sq]; ring
        _ = 1 / (y₀ μ + 1) +
              ((y₀ μ - 1) / Real.sqrt μ) * (y₀ μ + 2) / (2 * y₀ μ * (y₀ μ + 1)) := by
            field_simp [hμ0.ne', hden1, hden0, hs_ne]; rw [Real.sq_sqrt hμ0.le]; ring
    refine Tendsto.congr' heq.symm ?_
    have ht1 : Tendsto (fun μ ↦ 1 / (y₀ μ + 1)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).div
        (htend.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num) using 2
      norm_num
    have ht2 : Tendsto (fun μ ↦ ((y₀ μ - 1) / Real.sqrt μ) * (y₀ μ + 2) /
        (2 * y₀ μ * (y₀ μ + 1))) (𝓝[>] (0 : ℝ)) (𝓝 (-3 / 8 : ℝ)) := by
      have hnum := hratio.mul (htend.add (tendsto_const_nhds (x := (2 : ℝ))))
      have hden := ((tendsto_const_nhds (x := (2 : ℝ))).mul htend).mul
        (htend.add (tendsto_const_nhds (x := (1 : ℝ))))
      convert hnum.div hden (by norm_num) using 2
      norm_num
    convert ht1.add ht2 using 2
    norm_num
  have heq_lim := tendsto_nhds_unique hdiv_zero hdiv_one_eighth
  norm_num at heq_lim

end JumpResponseAndThreeCell

/-! ### 3. Section 3.4 — Singularity Theory for Cell 2 -/

section SingularityTheoryPitchfork

/-- Unperturbed germ `g(y, λ̂) = -y ^ 3 - λ̂`. -/
def pitchforkCellTwoGerm (y lamHat : ℝ) : ℝ := -y ^ 3 - lamHat

theorem pitchforkCellTwoGerm_def (y lamHat : ℝ) :
    pitchforkCellTwoGerm y lamHat = -y ^ 3 - lamHat := rfl

@[simp, grind =]
theorem pitchforkCellTwoGerm_apply (y lamHat : ℝ) :
    pitchforkCellTwoGerm y lamHat = -y ^ 3 - lamHat := rfl

/-- Universal unfolding `G(y, λ̂, μ̂) = -y ^ 3 + μ̂ y - λ̂`. -/
def pitchforkCellTwoUnfolding (y lamHat muHat : ℝ) : ℝ := -y ^ 3 + muHat * y - lamHat

theorem pitchforkCellTwoUnfolding_def (y lamHat muHat : ℝ) :
    pitchforkCellTwoUnfolding y lamHat muHat = -y ^ 3 + muHat * y - lamHat := rfl

@[simp, grind =]
theorem pitchforkCellTwoUnfolding_apply (y lamHat muHat : ℝ) :
    pitchforkCellTwoUnfolding y lamHat muHat = -y ^ 3 + muHat * y - lamHat := rfl

/-- Matching `pitchforkCellTwoUnfolding` with `p₊(y)` at `λ̂ = lam √μ`, `μ̂ = μ + ε`. -/
theorem pitchforkCellTwoUnfolding_eq_posCubic (μ ε lam y : ℝ) :
    pitchforkCellTwoUnfolding y (lam * Real.sqrt μ) (μ + ε) =
      (pitchforkPosCubic μ ε lam).eval y := by
  simp only [pitchforkCellTwoUnfolding_apply, pitchforkPosCubic_eval]; ring

/-- Hysteresis point at the origin (`g = g_y = g_{yy} = 0` at `(y, λ̂) = (0, 0)`). -/
theorem pitchforkCellTwoGerm_hysteresis_origin :
    pitchforkCellTwoGerm 0 0 = 0 ∧
    deriv (fun y ↦ pitchforkCellTwoGerm y 0) 0 = 0 ∧
    deriv (deriv (fun y ↦ pitchforkCellTwoGerm y 0)) 0 = 0 := by
  have hd1 : (fun y ↦ pitchforkCellTwoGerm y 0) = fun y : ℝ ↦ -y ^ 3 := by
    ext y; simp [pitchforkCellTwoGerm_apply]
  have hd1' : deriv (fun y ↦ pitchforkCellTwoGerm y 0) = fun y : ℝ ↦ -3 * y ^ 2 := by
    ext y; rw [hd1]
    have h := ((hasDerivAt_pow 3 y).neg).deriv
    simp [mul_comm] at h ⊢
  refine ⟨by simp [pitchforkCellTwoGerm_apply], ?_, ?_⟩
  · rw [hd1']; norm_num
  · rw [hd1']
    have h2 : HasDerivAt (fun y : ℝ ↦ -3 * y ^ 2) 0 0 := by
      have h' := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (-3 : ℝ))
      simpa using h'
    exact h2.deriv

/-- Uniqueness of the real equilibrium of the unperturbed germ `g(y, λ̂) = 0`. -/
theorem pitchforkCellTwoGerm_unique_root (lamHat : ℝ) :
    ∃! y : ℝ, pitchforkCellTwoGerm y lamHat = 0 := by
  have hsurj : Function.Surjective (fun y : ℝ ↦ y ^ 3) := by
    intro r
    rcases le_total 0 r with hr | hr
    · refine ⟨r ^ (1 / 3 : ℝ), ?_⟩
      change (r ^ (1 / 3 : ℝ)) ^ 3 = r
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num
    · refine ⟨-((-r) ^ (1 / 3 : ℝ)), ?_⟩
      have h1 : ((-r) ^ (1 / 3 : ℝ)) ^ 3 = -r := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      change (-((-r) ^ (1 / 3 : ℝ))) ^ 3 = r
      linarith [show (-((-r) ^ (1 / 3 : ℝ))) ^ 3 = -(((-r) ^ (1 / 3 : ℝ)) ^ 3) by ring]
  obtain ⟨y₀, hy₀⟩ := hsurj (-lamHat)
  refine ⟨y₀, by simp only [pitchforkCellTwoGerm_apply]; linarith, fun r hr ↦ ?_⟩
  simp only [pitchforkCellTwoGerm_apply] at hr
  have heq : r ^ 3 = y₀ ^ 3 := by linarith
  exact (Odd.strictMono_pow (by decide : Odd 3)).injective heq

/-- Singularity conditions: `G(y₀, λ̂₀, μ̂₀) = G_y(y₀, λ̂₀, μ̂₀) = 0` holds iff `3 y₀^2 = μ̂₀` and
`2 y₀^3 = λ̂₀`; moreover, there exists `y₀` satisfying both equations iff `0 ≤ μ̂₀` and `λ̂₀^2
= (4 / 27) μ̂₀^3`. -/
theorem pitchforkCellTwoUnfolding_singularity_iff (y₀ lamHat₀ muHat₀ : ℝ) :
    (pitchforkCellTwoUnfolding y₀ lamHat₀ muHat₀ = 0 ∧
      deriv (fun y ↦ pitchforkCellTwoUnfolding y lamHat₀ muHat₀) y₀ = 0) ↔
      3 * y₀ ^ 2 = muHat₀ ∧ 2 * y₀ ^ 3 = lamHat₀ := by
  have hd : deriv (fun y ↦ pitchforkCellTwoUnfolding y lamHat₀ muHat₀) y₀ =
      -3 * y₀ ^ 2 + muHat₀ := by
    have hfun : (fun y ↦ pitchforkCellTwoUnfolding y lamHat₀ muHat₀) =
        fun y : ℝ ↦ -y ^ 3 + muHat₀ * y - lamHat₀ := by
      ext y; simp [pitchforkCellTwoUnfolding_apply]
    rw [hfun]
    have h1 := (((hasDerivAt_pow 3 y₀).neg).add ((hasDerivAt_id y₀).const_mul muHat₀)).sub_const
      lamHat₀
    simpa [mul_comm] using h1.deriv
  rw [hd, pitchforkCellTwoUnfolding_apply]
  constructor
  · rintro ⟨hG, hGy⟩
    have hmu : 3 * y₀ ^ 2 = muHat₀ := by linarith
    refine ⟨hmu, ?_⟩
    rw [← hmu] at hG; linarith
  · rintro ⟨hmu, hlam⟩
    refine ⟨?_, by linarith⟩
    rw [← hmu, ← hlam]; ring

/-- Eliminating `y₀` from gives `0 ≤ μ̂₀` and `λ̂₀ ^ 2 = (4 / 27) * μ̂₀ ^ 3`. -/
theorem pitchforkCellTwoUnfolding_singularity_locus_iff (lamHat₀ muHat₀ : ℝ) :
    (∃ y₀ : ℝ, pitchforkCellTwoUnfolding y₀ lamHat₀ muHat₀ = 0 ∧
      deriv (fun y ↦ pitchforkCellTwoUnfolding y lamHat₀ muHat₀) y₀ = 0) ↔
      0 ≤ muHat₀ ∧ lamHat₀ ^ 2 = (4 / 27 : ℝ) * muHat₀ ^ 3 := by
  simp only [pitchforkCellTwoUnfolding_singularity_iff]
  constructor
  · rintro ⟨y₀, rfl, rfl⟩
    exact ⟨by positivity, by ring⟩
  · rintro ⟨hmu, hsq⟩
    let r : ℝ := Real.sqrt (muHat₀ / 3)
    have hr_sq : r ^ 2 = muHat₀ / 3 := Real.sq_sqrt (by positivity)
    have hr3_sq : (2 * r ^ 3) ^ 2 = lamHat₀ ^ 2 := by
      calc (2 * r ^ 3) ^ 2 = 4 * (r ^ 2) ^ 3 := by ring
        _ = 4 * (muHat₀ / 3) ^ 3 := by rw [hr_sq]
        _ = (4 / 27 : ℝ) * muHat₀ ^ 3 := by ring
        _ = lamHat₀ ^ 2 := hsq.symm
    rcases le_total 0 lamHat₀ with hnonneg | hneg
    · refine ⟨r, by linarith, ?_⟩
      exact (sq_eq_sq₀ (by positivity) hnonneg).mp hr3_sq
    · refine ⟨-r, by linarith [neg_sq r], ?_⟩
      have hneg_pos : 0 ≤ -lamHat₀ := by linarith
      have h2r : 2 * r ^ 3 = -lamHat₀ := (sq_eq_sq₀ (by positivity) hneg_pos).mp
        (by rw [neg_sq]; exact hr3_sq)
      linarith [show 2 * (-r) ^ 3 = -(2 * r ^ 3) by ring]

/-- Invariance of the bifurcation locus under `lam ↦ -lam`. -/
theorem pitchforkBifLocus_neg_lam_iff (μ ε lam : ℝ) :
    lam ^ 2 = (4 / (27 * μ)) * (μ + ε) ^ 3 ↔ (-lam) ^ 2 = (4 / (27 * μ)) * (μ + ε) ^ 3 := by
  rw [neg_sq]

/-- Equivalence of the singularity bifurcation locus with the critical curve `pitchforkCriticalEq
μ ε lam` (for `0 < μ`, `0 ≤ μ + ε`, `0 ≤ lam`). -/
theorem pitchforkBifLocus_iff_criticalEq {μ ε lam : ℝ} (hμ : 0 < μ) (hsum : 0 ≤ μ + ε)
    (hlam : 0 ≤ lam) :
    lam ^ 2 = (4 / (27 * μ)) * (μ + ε) ^ 3 ↔ pitchforkCriticalEq μ ε lam := by
  rw [pitchforkCriticalEq_sq_iff hμ.le hsum hlam]
  have h27 : (27 * μ : ℝ) ≠ 0 := by positivity
  field_simp [h27]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

end SingularityTheoryPitchfork

end Papers.arxiv_2602_12434
