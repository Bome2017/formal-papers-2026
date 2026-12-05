module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yonghui Xia, Meirong Zhang, "A
   dynamical system framework yielding quantitative inverse spectral results for Sturm-Liouville
   operators", arXiv:2603.19824, https://arxiv.org/abs/2603.19824. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19824.EllipticReconstruction
public import Papers.arxiv_2603_19824.UniquenessAndDilation

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Joint Non-Vacuity Witnesses and Source Discrepancy Counterexamples

End-to-end joint non-vacuity witnesses across higher modes (`m = 2`), non-Hilbert Lebesgue
exponents (`p = 3`), the `L^∞` endpoint (`p = ∞`), and all five parameter regimes of the explicit
`L^2` Jacobi elliptic reconstruction (`p = 2, m = 1`), together with compiling genuine-carrier
counterexamples for all five source discrepancies documented in `README.md#formalization-notes`,
proved under standard Lean axioms.

## Main declarations

- **Strict positivity characterization of the quantitative error function**:
  `Papers.arxiv_2603_19824.errorFormula_eq_zero_iff`,
  `Papers.arxiv_2603_19824.errorFormula_pos_iff`.
- **Joint intended-domain non-vacuity witnesses**:
  `Papers.arxiv_2603_19824.witness_lp_mode_two_all_regimes`,
  `Papers.arxiv_2603_19824.witness_l2_elliptic_all_regimes`,
  `Papers.arxiv_2603_19824.witness_linfty_mode_two`.
- **Source discrepancy counterexamples (`README.md#formalization-notes` Items 1–5)**:
  `Papers.arxiv_2603_19824.erratum1_funcV2_funcU2_domain_counterexample`,
  `Papers.arxiv_2603_19824.erratum2_threshold_error_counterexample`,
  `Papers.arxiv_2603_19824.erratum3_funcU_elliptic_counterexamples`,
  `Papers.arxiv_2603_19824.erratum4_jacobi_threshold_and_cn_counterexamples`,
  `Papers.arxiv_2603_19824.erratum5_quarterPeriod_point_counterexample`.

## Source correspondence

- Source file: `isp2603014_final_arxiv.tex` (`arXiv:2603.19824`).
- Sections 2–6 joint verification and `README.md#formalization-notes` Items 1–5.

## Formalization Notes

See `README.md#formalization-notes` (Items 1–5), each disproved here on the canonical carriers
under all standing hypotheses of the paper.
-/

public section

namespace Papers.arxiv_2603_19824

open Filter MeasureTheory Set Topology TauCeti.Real
open scoped ENNReal

/-! ### 1. Strict Positivity Characterization of `errorFormula` -/

/-- For `1 < p` and `1 ≤ m`, `errorFormula p m q₀ lamStar` vanishes if and only if `lamStar`
coincides with the unperturbed prior eigenvalue `q₀ + m² π²`. -/
theorem errorFormula_eq_zero_iff {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) (q₀ lamStar : ℝ) :
    errorFormula p m q₀ lamStar = 0 ↔ lamStar = q₀ + ((m : ℝ) * Real.pi) ^ 2 := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
  obtain ⟨qHat, hsol⟩ :=
    exists_isIOSPSolution_ofReal hp hm lamStar (constPotential (ENNReal.ofReal p) q₀)
  rw [← norm_sub_eq_errorFormula_of_isIOSPSolution hp hm hsol, norm_eq_zero, sub_eq_zero]
  constructor
  · intro hq_eq
    have hev := (isIOSPSolution_iff.mp hsol).1
    rw [hq_eq, slDirichletEigenvalue_constPotential _ q₀ hm] at hev
    exact hev.symm
  · intro hlam
    have hq0_ev : ODE.slDirichletEigenvalue (constPotential (ENNReal.ofReal p) q₀) 0 1 m =
        lamStar := by
      rw [slDirichletEigenvalue_constPotential _ q₀ hm, hlam]
    exact (isIOSPSolution_iff_eq_of_eigenvalue_eq hp1 hq0_ev).mp hsol

/-- For `1 < p` and `1 ≤ m`, `0 < errorFormula p m q₀ lamStar` holds if and only if
`lamStar ≠ q₀ + m² π²`. -/
theorem errorFormula_pos_iff {p : ℝ} (hp : 1 < p) {m : ℕ} (hm : 1 ≤ m) (q₀ lamStar : ℝ) :
    0 < errorFormula p m q₀ lamStar ↔ lamStar ≠ q₀ + ((m : ℝ) * Real.pi) ^ 2 := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨qHat, hsol⟩ :=
    exists_isIOSPSolution_ofReal hp hm lamStar (constPotential (ENNReal.ofReal p) q₀)
  have hnonneg : 0 ≤ errorFormula p m q₀ lamStar := by
    rw [← norm_sub_eq_errorFormula_of_isIOSPSolution hp hm hsol]
    exact norm_nonneg _
  rw [lt_iff_le_and_ne, ne_comm, Ne, errorFormula_eq_zero_iff hp hm q₀ lamStar]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hnonneg, h⟩⟩

/-! ### 2. Joint Non-Vacuity Witnesses Across Modes, Exponents, and Regimes -/

/-- Joint non-vacuity witness at non-Hilbert exponent `p = 3`, higher mode `m = 2`, and nonzero
constant prior `q₀ = 1` across all five spectral regimes (`lamStar > 1 + 4 π²`,
`lamStar = 1 + 4 π²`, `1 < lamStar < 1 + 4 π²`, `lamStar = 1`, and `lamStar < 1`). -/
theorem witness_lp_mode_two_all_regimes :
    let p : ℝ := 3
    let p' : ℝ≥0∞ := ENNReal.ofReal 3
    let q₀ : ℝ := 1
    let lam₁ : ℝ := 1 + (2 * Real.pi) ^ 2 + 5
    let lam₂ : ℝ := 1 + (2 * Real.pi) ^ 2
    let lam₃ : ℝ := 2
    let lam₄ : ℝ := 1
    let lam₅ : ℝ := -2
    (∃! qHat : Lp ℝ p' μ01, IsIOSPSolution p' 2 lam₁ (constPotential p' q₀) qHat) ∧
    (∃! qHat : Lp ℝ p' μ01, IsIOSPSolution p' 2 lam₃ (constPotential p' q₀) qHat) ∧
    (∃! qHat : Lp ℝ p' μ01, IsIOSPSolution p' 2 lam₄ (constPotential p' q₀) qHat) ∧
    (∃! qHat : Lp ℝ p' μ01, IsIOSPSolution p' 2 lam₅ (constPotential p' q₀) qHat) ∧
    0 < errorFormula p 2 q₀ lam₁ ∧
    errorFormula p 2 q₀ lam₂ = 0 ∧
    0 < errorFormula p 2 q₀ lam₃ ∧
    0 < errorFormula p 2 q₀ lam₄ ∧
    0 < errorFormula p 2 q₀ lam₅ ∧
    errorFunc p' 2 (lam₅ - q₀) = 4 * errorFunc p' 1 ((lam₅ - q₀) / 4) ∧
    (∃ u : ℝ → ℝ,
      ODE.IsDirichletHalfWaveOn (lam₁ - q₀) 1 (2 * p.conjExponent - 1) 0 1 2 u ∧
      |u (1 / 4)| = turningAmplitudeFormula p 2 q₀ lam₁ ∧
      deriv u (1 / 4) = 0) := by
  have hp : (1 : ℝ) < 3 := by norm_num
  have hp' : (1 : ℝ≥0∞) < ENNReal.ofReal 3 := ENNReal.one_lt_ofReal.mpr hp
  have hm : 1 ≤ (2 : ℕ) := by decide
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hne₁ : (1 : ℝ) + (2 * Real.pi) ^ 2 + 5 ≠ 1 + ((2 : ℕ) * Real.pi) ^ 2 := by
    push_cast; linarith
  have hne₃ : (2 : ℝ) ≠ 1 + ((2 : ℕ) * Real.pi) ^ 2 := by
    push_cast; nlinarith
  have hne₄ : (1 : ℝ) ≠ 1 + ((2 : ℕ) * Real.pi) ^ 2 := by
    push_cast; nlinarith
  have hne₅ : (-2 : ℝ) ≠ 1 + ((2 : ℕ) * Real.pi) ^ 2 := by
    push_cast; nlinarith
  refine ⟨existsUnique_isIOSPSolution_const_ofReal hp hm 1 _,
    existsUnique_isIOSPSolution_const_ofReal hp hm 1 _,
    existsUnique_isIOSPSolution_const_ofReal hp hm 1 _,
    existsUnique_isIOSPSolution_const_ofReal hp hm 1 _,
    (errorFormula_pos_iff hp hm 1 _).mpr hne₁,
    (errorFormula_eq_zero_iff hp hm 1 _).mpr (by push_cast; rfl),
    (errorFormula_pos_iff hp hm 1 _).mpr hne₃,
    (errorFormula_pos_iff hp hm 1 _).mpr hne₄,
    (errorFormula_pos_iff hp hm 1 _).mpr hne₅, ?_, ?_⟩
  · have hdil := errorFunc_comp_dilationHomeomorph hp' hm (-2 - 1)
    simp only [dilationHomeomorph_apply, Nat.cast_ofNat] at hdil
    norm_num at hdil ⊢
    linarith
  · obtain ⟨u, -, hu⟩ := exists_isDirichletHalfWaveOn_criticalSign hp hm hne₁
    have hqd := halfWave_quarterPeriod_and_max_eq hp hm hne₁ hu
    have hcs : criticalSign 2 1 (1 + (2 * Real.pi) ^ 2 + 5) = 1 := by
      rw [criticalSign_def]
      split_ifs with h
      · rfl
      · exfalso; apply h; push_cast; linarith
    rw [hcs] at hu
    refine ⟨u, hu, ?_, ?_⟩
    · rw [show (1 / 4 : ℝ) = 1 / (2 * ((2 : ℕ) : ℝ)) by norm_num]
      exact hqd.1
    · rw [show (1 / 4 : ℝ) = 1 / (2 * ((2 : ℕ) : ℝ)) by norm_num]
      exact hqd.2.1

/-- Joint non-vacuity witness for the explicit `L^2([0, 1])` Jacobi elliptic optimal potentials
(`p = 2, m = 1, q₀ = 2`) across all five regimes (`lamStar = 5 + π²`, `2 + π²`, `5`, `2`, `0`). -/
theorem witness_l2_elliptic_all_regimes :
    let q₀ : ℝ := 2
    IsIOSPSolution 2 1 (5 + Real.pi ^ 2) (constPotential 2 q₀)
      (explicitOptimalPotentialL2 q₀ (5 + Real.pi ^ 2)) ∧
    0 < ‖explicitOptimalPotentialL2 q₀ (5 + Real.pi ^ 2) - constPotential 2 q₀‖ ∧
    explicitOptimalPotentialL2 q₀ (2 + Real.pi ^ 2) = constPotential 2 q₀ ∧
    IsIOSPSolution 2 1 5 (constPotential 2 q₀) (explicitOptimalPotentialL2 q₀ 5) ∧
    0 < ‖explicitOptimalPotentialL2 q₀ 5 - constPotential 2 q₀‖ ∧
    IsIOSPSolution 2 1 2 (constPotential 2 q₀) (explicitOptimalPotentialL2 q₀ 2) ∧
    0 < ‖explicitOptimalPotentialL2 q₀ 2 - constPotential 2 q₀‖ ∧
    IsIOSPSolution 2 1 0 (constPotential 2 q₀) (explicitOptimalPotentialL2 q₀ 0) ∧
    0 < ‖explicitOptimalPotentialL2 q₀ 0 - constPotential 2 q₀‖ := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsol_prior := isIOSPSolution_explicitOptimalPotentialL2 2 (2 + Real.pi ^ 2)
  have hq0_ev : ODE.slDirichletEigenvalue (constPotential 2 2) 0 1 1 = 2 + Real.pi ^ 2 := by
    simp
  have heq_prior : explicitOptimalPotentialL2 2 (2 + Real.pi ^ 2) = constPotential 2 2 :=
    (isIOSPSolution_iff_eq_of_eigenvalue_eq one_le_two hq0_ev).mp hsol_prior
  refine ⟨isIOSPSolution_explicitOptimalPotentialL2 2 _, ?_, heq_prior,
    isIOSPSolution_explicitOptimalPotentialL2 2 5, ?_,
    isIOSPSolution_explicitOptimalPotentialL2 2 2, ?_,
    isIOSPSolution_explicitOptimalPotentialL2 2 0, ?_⟩
  · rw [norm_explicitOptimalPotentialL2_sub_constPotential]
    exact (errorFormula_pos_iff one_lt_two le_rfl 2 _).mpr (by push_cast; linarith)
  · rw [norm_explicitOptimalPotentialL2_sub_constPotential]
    exact (errorFormula_pos_iff one_lt_two le_rfl 2 5).mpr (by push_cast; nlinarith)
  · rw [norm_explicitOptimalPotentialL2_sub_constPotential]
    exact (errorFormula_pos_iff one_lt_two le_rfl 2 2).mpr (by push_cast; nlinarith)
  · rw [norm_explicitOptimalPotentialL2_sub_constPotential]
    exact (errorFormula_pos_iff one_lt_two le_rfl 2 0).mpr (by push_cast; nlinarith)

/-- Joint non-vacuity witness at the endpoint `p = ∞`, mode `m = 2`, `q₀ = 3`, `lamStar = 1`. -/
theorem witness_linfty_mode_two :
    (∃! qHat : Lp ℝ ∞ μ01, IsIOSPSolution ∞ 2 1 (constPotential ∞ 3) qHat) ∧
    IsIOSPSolution ∞ 2 1 (constPotential ∞ 3)
      (constPotential ∞ (1 - (2 * Real.pi) ^ 2)) ∧
    ‖constPotential ∞ (1 - (2 * Real.pi) ^ 2) - constPotential ∞ 3‖ =
      2 + (2 * Real.pi) ^ 2 ∧
    errorFunc ∞ 2 (-2) = 4 * errorFunc ∞ 1 (-1 / 2) := by
  have hm : 1 ≤ (2 : ℕ) := by decide
  have hsol : IsIOSPSolution ∞ 2 1 (constPotential ∞ 3)
      (constPotential ∞ (1 - (2 * Real.pi) ^ 2)) := by
    rw [isIOSPSolution_top_constPotential_iff 3 1 hm]
    push_cast
    rfl
  refine ⟨existsUnique_isIOSPSolution_const (by simp : (1 : ℝ≥0∞) < ∞) hm 3 1, hsol, ?_, ?_⟩
  · rw [norm_sub_of_isIOSPSolution_top hm hsol]
    have hpos : 0 < 2 + (2 * Real.pi) ^ 2 := by positivity
    push_cast
    rw [show (1 : ℝ) - 3 - (2 * Real.pi) ^ 2 = -(2 + (2 * Real.pi) ^ 2) by ring, abs_neg,
      abs_of_pos hpos]
  · have hdil := errorFunc_comp_dilationHomeomorph (by simp : (1 : ℝ≥0∞) < ∞) hm (-2)
    simp only [dilationHomeomorph_apply, Nat.cast_ofNat] at hdil
    norm_num at hdil ⊢
    linarith

/-! ### 3. Compiling Counterexamples to Source Discrepancies (`README.md#formalization-notes`
Items 1–5) -/

private lemma ellipticKParam_three_quarters_le_pi :
    ellipticKParam (3 / 4) ≤ Real.pi := by
  rw [ellipticKParam_def]
  have hint : IntervalIntegrable (fun θ : ℝ ↦
      (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) volume 0 (Real.pi / 2) := by
    refine Continuous.intervalIntegrable ?_ 0 (Real.pi / 2)
    refine (continuous_const.sub
      (continuous_const.mul (Real.continuous_sin.pow 2))).rpow_const fun θ ↦ Or.inl ?_
    change 1 - (3 / 4 : ℝ) * Real.sin θ ^ 2 ≠ 0
    nlinarith [Real.sin_sq_le_one θ]
  calc (∫ θ in (0 : ℝ)..Real.pi / 2, (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ))
      ≤ ∫ _ in (0 : ℝ)..Real.pi / 2, (2 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by positivity) hint
          intervalIntegrable_const fun θ _ ↦ ?_
        have hbase : (1 / 4 : ℝ) ≤ 1 - (3 / 4 : ℝ) * Real.sin θ ^ 2 := by
          nlinarith [Real.sin_sq_le_one θ]
        calc (1 - (3 / 4 : ℝ) * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)
            ≤ (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hbase (by norm_num)
          _ = 2 := by
              rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
                ← Real.rpow_mul (by norm_num)]
              norm_num
    _ = Real.pi := by simp

/-- Counterexamples showing that neither `(0, 1)` nor `(0, ∞)` is the true domain of `funcV2` and
`funcU2`:
1. In the regime `lamStar > q₀ + m² π²` (`p = 2, m = 1, q₀ = 0, lamStar = 100 > π²`), the unique
   turning amplitude `a₁ = turningAmplitudeFormula 2 1 0 100` satisfies `a₁ ∉ (0, 1)`.
2. For `p = 2, q₀ = 0, lamStar = 1 / 4 > q₀`, `α = 3 / 4 ∈ (0, 1)` makes the radicand of `funcV2`
   strictly negative on `[0, 1)`; and for `lamStar = 16 > π²`, `α = 6 ∈ (0, ∞)` makes the radicand
   of `funcU2` strictly negative on `[0, 1)`. -/
theorem erratum1_funcV2_funcU2_domain_counterexample :
    ((0 : ℝ) + ((1 : ℕ) * Real.pi) ^ 2 < 100 ∧
      turningAmplitudeFormula 2 1 0 100 ∉ Ioo (0 : ℝ) 1) ∧
    (∃ α ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      (1 - t ^ 2) - α ^ (2 * (2 : ℝ).conjExponent - 2) /
        ((2 : ℝ).conjExponent * ((1 / 4 : ℝ) - 0)) *
          (1 - t ^ (2 * (2 : ℝ).conjExponent)) < 0) ∧
    (∃ α ∈ Ioi (0 : ℝ), ∀ t ∈ Ico (0 : ℝ) 1,
      (1 - t ^ 2) - α ^ (2 * (2 : ℝ).conjExponent - 2) /
        ((2 : ℝ).conjExponent * ((16 : ℝ) - 0)) *
          (1 - t ^ (2 * (2 : ℝ).conjExponent)) < 0) := by
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have h100 : (0 : ℝ) + ((1 : ℕ) * Real.pi) ^ 2 < 100 := by
    push_cast; nlinarith [Real.pi_pos]
  have hsqrt100 : Real.sqrt (100 - 0) = 10 := by
    rw [show (100 : ℝ) - 0 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hconj2 : (2 : ℝ).conjExponent = 2 := Real.HolderConjugate.two_two.conjExponent_eq
  refine ⟨⟨h100, ?_⟩, ?_, ?_⟩
  · rw [turningAmplitudeFormula_def, ite_eq_left_iff.mpr fun h ↦ absurd h100 h]
    intro hmem
    have hmono := strictMonoOn_funcV2 one_lt_two (by norm_num : (0 : ℝ) < 100)
    set a₁ := funcV2Inv 2 0 100 (Real.sqrt (100 - 0) / (2 * (1 : ℕ)))
    have hy_gt : Real.pi / 2 < Real.sqrt (100 - 0) / (2 * (1 : ℕ)) := by
      rw [hsqrt100]; push_cast; linarith
    have ha₁_dom : a₁ ∈ Ioo (0 : ℝ) ((100 - 0) ^ (((2 : ℝ) - 1) / 2)) :=
      funcV2Inv_mem_Ioo one_lt_two (by norm_num : (0 : ℝ) < 100) hy_gt
    have h1_dom : (1 : ℝ) ∈ Ioo (0 : ℝ) ((100 - 0) ^ (((2 : ℝ) - 1) / 2)) := by
      have h10 : ((100 : ℝ) - 0) ^ (((2 : ℝ) - 1) / 2) = 10 := by
        rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow, hsqrt100]
      rw [h10]; exact ⟨zero_lt_one, by norm_num⟩
    have hle_v2 : funcV2 2 0 100 a₁ < funcV2 2 0 100 1 :=
      hmono ha₁_dom h1_dom hmem.2
    have hv2_a1 : funcV2 2 0 100 a₁ = 5 := by
      dsimp [a₁]
      rw [funcV2_funcV2Inv one_lt_two (by norm_num : (0 : ℝ) < 100) hy_gt, hsqrt100]
      norm_num
    have hv2_1 : funcV2 2 0 100 1 < 5 := by
      have h1_lt : (1 : ℝ) < Real.sqrt (100 - 0) := by rw [hsqrt100]; norm_num
      rw [funcV2_two_eq (by norm_num : (0 : ℝ) < 100) zero_le_one h1_lt]
      have hE_lt : ellipticKParam ((1 : ℝ) ^ 2 / (2 * (100 - 0)) /
          (1 - (1 : ℝ) ^ 2 / (2 * (100 - 0)))) < ellipticKParam (3 / 4) :=
        strictMonoOn_ellipticKParam (by norm_num : _ < (1 : ℝ)) (by norm_num : (3 / 4 : ℝ) < 1)
          (by norm_num)
      have hE_34 := ellipticKParam_three_quarters_le_pi
      have hsq_gt : (4 / 5 : ℝ) < Real.sqrt (1 - (1 : ℝ) ^ 2 / (2 * (100 - 0))) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hdiv_lt : 1 / Real.sqrt (1 - (1 : ℝ) ^ 2 / (2 * (100 - 0))) < 5 / 4 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have hE_pos : 0 < ellipticKParam ((1 : ℝ) ^ 2 / (2 * (100 - 0)) /
          (1 - (1 : ℝ) ^ 2 / (2 * (100 - 0)))) := ellipticKParam_pos (by norm_num)
      nlinarith
    linarith
  · refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, fun t ht ↦ ?_⟩
    rw [hconj2, show (2 : ℝ) * 2 - 2 = (2 : ℕ) by norm_num,
      show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hfac : (1 - t ^ 2) - (3 / 4 : ℝ) ^ 2 / (2 * (1 / 4 - 0)) * (1 - t ^ 4) =
        (1 - t ^ 2) * (-1 / 8 - 9 / 8 * t ^ 2) := by ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg h1t (by nlinarith [sq_nonneg t])
  · refine ⟨6, by norm_num, fun t ht ↦ ?_⟩
    rw [hconj2, show (2 : ℝ) * 2 - 2 = (2 : ℕ) by norm_num,
      show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hfac : (1 - t ^ 2) - (6 : ℝ) ^ 2 / (2 * (16 - 0)) * (1 - t ^ 4) =
        (1 - t ^ 2) * (-1 / 8 - 9 / 8 * t ^ 2) := by ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg h1t (by nlinarith [sq_nonneg t])

/-- At `p = 2, m = 1, q₀ = 0, lamStar = 0`, the unique optimal potential
`explicitOptimalPotentialL2 0 0` has `L^2` distance from the constant prior strictly unequal to
`(4 m² / p^*)^p I₀^(2p - 1) I₁`. -/
theorem erratum2_threshold_error_counterexample :
    ‖explicitOptimalPotentialL2 0 0 - constPotential 2 0‖ ≠
      (4 * ((1 : ℕ) : ℝ) ^ 2 / (2 : ℝ).conjExponent) ^ (2 : ℝ) *
        thresholdMomentI0 2 ^ (2 * (2 : ℝ) - 1) * thresholdMomentI1 2 := by
  have hconj2 : (2 : ℝ).conjExponent = 2 := Real.HolderConjugate.two_two.conjExponent_eq
  obtain ⟨hI0_pos, hI1_pos⟩ := thresholdMoments_pos one_lt_two
  have herr0 : errorFormula 2 1 0 0 =
      4 * 2 * thresholdMomentI0 2 ^ ((2 * (2 : ℝ) - 1) / 2) *
        thresholdMomentI1 2 ^ ((1 : ℝ) / 2) := by
    rw [errorFormula_def]
    split_ifs with h1 h2 h3 h4
    · exfalso; push_cast at h1; nlinarith [Real.pi_pos]
    · exfalso; push_cast at h2; nlinarith [Real.pi_pos]
    · exact absurd h3 (lt_irrefl 0)
    · rw [hconj2]; norm_num
    · exact absurd rfl h4
  rw [norm_explicitOptimalPotentialL2_sub_constPotential, herr0, hconj2]
  simp only [Nat.cast_one, one_pow, mul_one]
  have hI0_lt : thresholdMomentI0 2 < Real.pi / 2 := by
    have hk4 : thresholdMomentI0 2 = ellipticKParam (-1) := by
      have h1 := ellipticParamK4_eq_thresholdMomentI0
      have h2 := ellipticParamK4_eq_two_mul_legendreK
      have h3 := ellipticKParam_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)
      simp only [neg_neg, Real.sqrt_one, sub_neg_eq_add,
        show (1 : ℝ) + 1 = 2 by norm_num] at h3
      have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have hleg : legendreK (1 / Real.sqrt 2) = Real.sqrt 2 * ellipticKParam (-1) := by
        rw [h3]; field_simp [hs2.ne']
      have hlin : 2 * Real.sqrt 2 * thresholdMomentI0 2 =
          2 * Real.sqrt 2 * ellipticKParam (-1) := by
        calc 2 * Real.sqrt 2 * thresholdMomentI0 2
            = ellipticParamK4 := h1.symm
          _ = 2 * legendreK (1 / Real.sqrt 2) := h2
          _ = 2 * Real.sqrt 2 * ellipticKParam (-1) := by rw [hleg]; ring
      exact mul_left_cancel₀ (by positivity : 2 * Real.sqrt 2 ≠ 0) hlin
    rw [hk4]
    exact ellipticKParam_lt_pi_div_two_of_neg (by norm_num)
  have hI1_le : thresholdMomentI1 2 ≤ 3 * Real.pi / 16 := by
    rw [thresholdMomentI1_def, hconj2, show (2 : ℝ) * 2 = (4 : ℕ) by norm_num,
      ← quarticMoment_four_zero, quarticMoment_def]
    simp_rw [Real.rpow_natCast]
    have ht4_le_sq : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → t ^ 4 ≤ t ^ 2 := fun t ht ↦ by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
        _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg t)
        _ = t ^ 2 := mul_one _
    have hdom := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_quarticMoment_integrand 4 (by norm_num : (-1 : ℝ) < 0))
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ 4 / Real.sqrt (1 - t ^ 4)) volume 0 1 := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        (hdom.mono' ?_ ?_)
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        exact (continuousOn_id.pow 4).div
          ((continuousOn_const.sub (continuousOn_id.pow 4)).sqrt) fun t ht ↦ by
            have hle := ht4_le_sq t (Ioo_subset_Icc_self ht)
            have h1t : 0 < 1 - t ^ 4 := by nlinarith [ht.1, ht.2]
            exact (Real.sqrt_pos.mpr h1t).ne'
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hle := ht4_le_sq t (Ioo_subset_Icc_self ht)
        have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        simp only [zero_div, zero_mul, add_zero]
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))]
        exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr h1t2)
          (Real.sqrt_le_sqrt (by linarith))
    refine intervalIntegral.integral_mono_on zero_le_one hint1
      (intervalIntegrable_quarticMoment_integrand 4 (by norm_num : (-1 : ℝ) < 0)) fun t ht ↦ ?_
    simp only [zero_div, zero_mul, add_zero]
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp
    · have hle := ht4_le_sq t ht
      have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht1]
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr h1t2)
        (Real.sqrt_le_sqrt (by linarith))
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hprod_lt : thresholdMomentI0 2 ^ 3 * thresholdMomentI1 2 < 4 := by
    have hpow_le : thresholdMomentI0 2 ^ 3 ≤ (Real.pi / 2) ^ 3 :=
      pow_le_pow_left₀ hI0_pos.le hI0_lt.le 3
    have hmul_le : thresholdMomentI0 2 ^ 3 * thresholdMomentI1 2 ≤
        (Real.pi / 2) ^ 3 * (3 * Real.pi / 16) :=
      mul_le_mul hpow_le hI1_le hI1_pos.le (by positivity)
    have hpi4 : (Real.pi / 2) ^ 3 * (3 * Real.pi / 16) < 4 := by
      have hp1 : Real.pi ^ 2 < 3.15 ^ 2 :=
        pow_lt_pow_left₀ hpi_lt Real.pi_pos.le two_ne_zero
      nlinarith [Real.pi_pos]
    exact lt_of_le_of_lt hmul_le hpi4
  intro heq
  have hsq_eq : (4 * 2 * thresholdMomentI0 2 ^ ((2 * (2 : ℝ) - 1) / 2) *
      thresholdMomentI1 2 ^ ((1 : ℝ) / 2)) ^ 2 =
      ((4 / 2 : ℝ) ^ (2 : ℝ) * thresholdMomentI0 2 ^ (2 * (2 : ℝ) - 1) *
        thresholdMomentI1 2) ^ 2 := by rw [heq]
  have hL : (4 * 2 * thresholdMomentI0 2 ^ ((2 * (2 : ℝ) - 1) / 2) *
      thresholdMomentI1 2 ^ ((1 : ℝ) / 2)) ^ 2 =
      64 * (thresholdMomentI0 2 ^ 3 * thresholdMomentI1 2) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (thresholdMomentI0 2 ^ _),
      ← Real.rpow_natCast (thresholdMomentI1 2 ^ _),
      ← Real.rpow_mul hI0_pos.le, ← Real.rpow_mul hI1_pos.le,
      show (2 * (2 : ℝ) - 1) / 2 * (2 : ℕ) = (3 : ℕ) by norm_num,
      show (1 : ℝ) / 2 * (2 : ℕ) = 1 by norm_num,
      Real.rpow_natCast, Real.rpow_one]
    ring
  have hR : ((4 / 2 : ℝ) ^ (2 : ℝ) * thresholdMomentI0 2 ^ (2 * (2 : ℝ) - 1) *
      thresholdMomentI1 2) ^ 2 =
      16 * (thresholdMomentI0 2 ^ 3 * thresholdMomentI1 2) ^ 2 := by
    rw [show (4 / 2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
      show 2 * (2 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  rw [hL, hR] at hsq_eq
  have hpos_prod : 0 < thresholdMomentI0 2 ^ 3 * thresholdMomentI1 2 := by positivity
  nlinarith

/-- At `p = 2`, the incomplete-weight elliptic expressions
`4 A / √(1 + A) (E₁(-A/(1+A)) - K₁(-A/(1+A)))`,
`4 A / √(1 - A) (K₁(A/(1-A)) - E₁(A/(1-A)))`, and
`4 B / √(B - 1) (E₁(-B/(B-1)) - K₁(-B/(B-1)))` disagree with `funcU1`, `funcU2`, and `funcU3` at
admissible points in their respective regimes. -/
theorem erratum3_funcU_elliptic_counterexamples :
    (let A := (1 : ℝ) ^ 2 / (2 * ((1 / 16 : ℝ) - 0));
      funcU1 2 0 (1 / 16) 1 ≠ 4 * A / Real.sqrt (1 + A) *
        (ellipticEParam (-A / (1 + A)) - ellipticKParam (-A / (1 + A)))) ∧
    (((0 : ℝ) + ((1 : ℕ) * Real.pi) ^ 2 < 18 ∧
      (3 : ℝ) ∈ Ioo (0 : ℝ) (Real.sqrt (18 - 0))) ∧
      let A := (3 : ℝ) ^ 2 / (2 * ((18 : ℝ) - 0));
      funcU2 2 0 18 3 ≠ 4 * A / Real.sqrt (1 - A) *
        (ellipticKParam (A / (1 - A)) - ellipticEParam (A / (1 - A)))) ∧
    (let B := (4 : ℝ) ^ 2 / (2 * ((1 : ℝ) - 0));
      funcU3 2 1 0 4 ≠ 4 * B / Real.sqrt (B - 1) *
        (ellipticEParam (-B / (B - 1)) - ellipticKParam (-B / (B - 1)))) := by
  have hbound : ∀ s : ℝ, s ≤ 0 → ellipticEParam s ≤ (1 - s) * ellipticKParam s := by
    intro s hs_hi
    rw [ellipticEParam_def, ellipticKParam_def, ← intervalIntegral.integral_const_mul]
    have hintE : IntervalIntegrable (fun θ : ℝ ↦ (1 - s * Real.sin θ ^ 2) ^ (1 / 2 : ℝ))
        volume 0 (Real.pi / 2) := by
      refine Continuous.intervalIntegrable ?_ 0 (Real.pi / 2)
      exact (continuous_const.sub
        (continuous_const.mul (Real.continuous_sin.pow 2))).rpow_const fun _ ↦ Or.inr (by norm_num)
    have hintK : IntervalIntegrable
        (fun θ : ℝ ↦ (1 - s) * (1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ)) volume 0 (Real.pi / 2) := by
      refine (Continuous.intervalIntegrable ?_ 0 (Real.pi / 2)).const_mul (1 - s)
      refine (continuous_const.sub
        (continuous_const.mul (Real.continuous_sin.pow 2))).rpow_const fun θ ↦ Or.inl ?_
      change 1 - s * Real.sin θ ^ 2 ≠ 0
      have h0 : 0 ≤ -s * Real.sin θ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    refine intervalIntegral.integral_mono_on (by positivity) hintE hintK fun θ _ ↦ ?_
    have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have h0 : 0 ≤ -s * Real.sin θ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hpos : 0 < 1 - s * Real.sin θ ^ 2 := by linarith
    have hle : 1 - s * Real.sin θ ^ 2 ≤ 1 - s := by nlinarith
    calc (1 - s * Real.sin θ ^ 2) ^ (1 / 2 : ℝ)
        = (1 - s * Real.sin θ ^ 2) ^ (1 : ℝ) *
            (1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
            rw [← Real.rpow_add hpos]; norm_num
      _ = (1 - s * Real.sin θ ^ 2) * (1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
            rw [Real.rpow_one]
      _ ≤ (1 - s) * (1 - s * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hpos.le _)
  refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · dsimp only
    have hK_pos : 0 < ellipticKParam (-(8 / 9)) := ellipticKParam_pos (by norm_num)
    have hEK := hbound (-(8 / 9)) (by norm_num)
    rw [funcU1_two_eq (by norm_num : (0 : ℝ) < 1 / 16) zero_le_one]
    dsimp only
    have h1 : (1 : ℝ) ^ 2 / (2 * (1 / 16 - 0)) = 8 := by norm_num
    have hs9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h1, show (1 : ℝ) + 8 = 9 by norm_num, show (2 : ℝ) + 8 = 10 by norm_num,
      show (-8 : ℝ) / 9 = -(8 / 9) by norm_num, hs9]
    intro heq
    linarith
  · push_cast
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  · refine ⟨by norm_num, ?_⟩
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · dsimp only
    have hU2_eq : funcU2 2 0 18 3 = (1 / 4 : ℝ) * ODE.halfWaveMoment 4 2 (-1 / 2) := by
      rw [funcU2_eq_halfWavePowerMoment one_lt_two (by norm_num) (by norm_num),
        Real.HolderConjugate.two_two.conjExponent_eq,
        show (2 : ℝ) * 2 - 2 = (2 : ℕ) by norm_num,
        show (2 : ℝ) * 2 = (4 : ℕ) by norm_num,
        Real.rpow_natCast, ← ODE.halfWaveMoment_eq_halfWavePowerMoment]
      norm_num
    have hpaper_eq : 4 * ((3 : ℝ) ^ 2 / (2 * (18 - 0))) /
          Real.sqrt (1 - (3 : ℝ) ^ 2 / (2 * (18 - 0))) *
          (ellipticKParam ((3 : ℝ) ^ 2 / (2 * (18 - 0)) / (1 - (3 : ℝ) ^ 2 / (2 * (18 - 0)))) -
            ellipticEParam ((3 : ℝ) ^ 2 / (2 * (18 - 0)) / (1 - (3 : ℝ) ^ 2 / (2 * (18 - 0))))) =
        (1 / 3 : ℝ) * ODE.halfWaveMoment 2 2 (-1 / 2) := by
      have hsc := ODE.halfWaveScaledV_two_of_nonpos (σ := -1 / 2) (by norm_num) (by norm_num)
      rw [ODE.halfWaveScaledV_apply, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0),
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hsc
      rw [show (3 : ℝ) ^ 2 / (2 * (18 - 0)) = 1 / 4 by norm_num,
        show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
        show (1 / 4 : ℝ) / (3 / 4) = 1 / 3 by norm_num]
      rw [show -(-1 / 2 : ℝ) / (2 + -1 / 2) = 1 / 3 by norm_num,
        show -(-1 / 2 : ℝ) = 1 / 2 by norm_num,
        show (4 : ℝ) + 2 * (-1 / 2) = 3 by norm_num] at hsc
      have hs34 : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
        rw [Real.sqrt_div (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      rw [hs34]
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hsq3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      calc 4 * (1 / 4 : ℝ) / (Real.sqrt 3 / 2) *
            (ellipticKParam (1 / 3) - ellipticEParam (1 / 3))
          = 2 / Real.sqrt 3 * (ellipticKParam (1 / 3) - ellipticEParam (1 / 3)) := by ring
        _ = 1 / 3 * ODE.halfWaveMoment 2 2 (-1 / 2) := by
            rw [mul_comm, ← mul_div_assoc, div_eq_iff hs3_pos.ne']
            have hmul : (ellipticKParam (1 / 3) - ellipticEParam (1 / 3)) * 2 * 3 =
                ODE.halfWaveMoment 2 2 (-1 / 2) * Real.sqrt 3 := by
              have hsc' : Real.sqrt 3 * (ellipticKParam (1 / 3) - ellipticEParam (1 / 3)) =
                  1 / 2 * ODE.halfWaveMoment 2 2 (-1 / 2) := hsc.symm
              calc (ellipticKParam (1 / 3) - ellipticEParam (1 / 3)) * 2 * 3
                  = (ellipticKParam (1 / 3) - ellipticEParam (1 / 3)) * 2 *
                      (Real.sqrt 3 * Real.sqrt 3) := by
                      rw [← sq, hsq3]
                _ = 2 * (Real.sqrt 3 * (ellipticKParam (1 / 3) - ellipticEParam (1 / 3))) *
                      Real.sqrt 3 := by ring
                _ = ODE.halfWaveMoment 2 2 (-1 / 2) * Real.sqrt 3 := by rw [hsc']; ring
            nlinarith [hmul]
    rw [hU2_eq, hpaper_eq]
    have hint4 := ODE.intervalIntegrable_halfWavePowerMoment_integrand (r := 4) one_lt_two
      (by norm_num : (-1 : ℝ) < -1 / 2) (by norm_num)
    have hint2 := ODE.intervalIntegrable_halfWavePowerMoment_integrand (r := 2) one_lt_two
      (by norm_num : (-1 : ℝ) < -1 / 2) (by norm_num)
    simp_rw [show (4 : ℝ) = (4 : ℕ) by norm_num, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast] at hint4 hint2
    have hM_le : ODE.halfWaveMoment 4 2 (-1 / 2) ≤ ODE.halfWaveMoment 2 2 (-1 / 2) := by
      rw [ODE.halfWaveMoment_apply, ODE.halfWaveMoment_apply]
      refine intervalIntegral.integral_mono_on zero_le_one hint4 hint2 fun t ht ↦ ?_
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have ht4 : t ^ 4 ≤ t ^ 2 := by
        calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
          _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg t)
          _ = t ^ 2 := mul_one _
      exact div_le_div_of_nonneg_right ht4 (Real.sqrt_nonneg _)
    have hM2_pos : 0 < ODE.halfWaveMoment 2 2 (-1 / 2) :=
      ODE.halfWaveMoment_pos 2 one_lt_two (by norm_num)
    intro heq
    linarith
  · dsimp only
    have h2lt4 : Real.sqrt (2 * ((1 : ℝ) - 0)) < 4 := by
      rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [funcU3_two_eq (by norm_num : (0 : ℝ) < 1) h2lt4]
    dsimp only
    have hB : (4 : ℝ) ^ 2 / (2 * ((1 : ℝ) - 0)) = 8 := by norm_num
    rw [hB, show (8 : ℝ) - 1 = 7 by norm_num, show (8 : ℝ) - 2 = 6 by norm_num,
      show (-8 : ℝ) / 7 = -(8 / 7) by norm_num]
    have hK_pos : 0 < ellipticKParam (-(8 / 7)) := ellipticKParam_pos (by norm_num)
    have hEK := hbound (-(8 / 7)) (by norm_num)
    have hs7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    have hsq7 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
    intro heq
    field_simp [hs7.ne'] at heq
    nlinarith

/-- Counterexamples for the scaled lemniscatic argument and unsquared elliptic modulus parameter:
1. At `lamStar = q₀`, scaling the lemniscatic argument to `√2 k₄ x` creates an interior zero at
   `x = 1 / √2 ∈ (0, 1)`, so it fails to be a mode-1 Dirichlet half-wave on `[0, 1]` and the
   resulting potential `q₀ - ((k₄ / √2) sn(√2 k₄ x; 1/√2) / dn(√2 k₄ x; 1/√2))²` does not solve
   the `L^2([0, 1])` inverse optimal spectral problem.
2. In the regime `q₀ < lamStar < q₀ + π²` (`q₀ = 0, lamStar = 1`), replacing `K(k₂) = E₁(k₂²)` by
   `E₁(k₂)` in `cn(2 E₁(k₂) x - E₁(k₂); k₂)` violates the Dirichlet boundary condition at `x = 1`
   (`cn(E₁(k₂); k₂) ≠ 0`). -/
theorem erratum4_jacobi_threshold_and_cn_counterexamples (q₀ : ℝ) :
    let uPaper : ℝ → ℝ := fun x ↦ ellipticParamK4 / Real.sqrt 2 *
      (jacobiSn (1 / Real.sqrt 2) (Real.sqrt 2 * ellipticParamK4 * x) /
        jacobiDn (1 / Real.sqrt 2) (Real.sqrt 2 * ellipticParamK4 * x))
    let qPaperFn : ℝ → ℝ := fun x ↦ q₀ - uPaper x ^ 2
    ¬ ODE.IsDirichletHalfWaveOn 0 (-1) 3 0 1 1 uPaper ∧
    (∃ hmem : MemLp qPaperFn 2 μ01,
      ¬ IsIOSPSolution 2 1 q₀ (constPotential 2 q₀) (hmem.toLp qPaperFn)) ∧
    jacobiCn (ellipticModulusK2 0 1)
      (2 * ellipticKParam (ellipticModulusK2 0 1) * 1 -
        ellipticKParam (ellipticModulusK2 0 1)) ≠ 0 := by
  set kL : ℝ := 1 / Real.sqrt 2
  have hkL_sq : kL ^ 2 < 1 := by
    dsimp [kL]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hx0_mem : 1 / Real.sqrt 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos zero_lt_one (zero_lt_one.trans hs2_gt1), (div_lt_one (zero_lt_one.trans hs2_gt1)).mpr
      hs2_gt1⟩
  let uPaper : ℝ → ℝ := fun x ↦ ellipticParamK4 / Real.sqrt 2 *
    (jacobiSn kL (Real.sqrt 2 * ellipticParamK4 * x) /
      jacobiDn kL (Real.sqrt 2 * ellipticParamK4 * x))
  have huPaper_zero : uPaper (1 / Real.sqrt 2) = 0 := by
    dsimp [uPaper]
    have harg : Real.sqrt 2 * ellipticParamK4 * (1 / Real.sqrt 2) =
        2 * legendreK kL := by
      have hs2_ne : Real.sqrt 2 ≠ 0 := (zero_lt_one.trans hs2_gt1).ne'
      rw [ellipticParamK4_eq_two_mul_legendreK]
      dsimp [kL]; field_simp [hs2_ne]
    have hanti := jacobiSn_antiperiodic hkL_sq 0
    rw [zero_add, jacobiSn_zero, neg_zero] at hanti
    rw [harg, hanti, zero_div, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    have hncard := (ODE.isDirichletHalfWaveOn_iff 0 (-1) 3 0 1 1 uPaper).mp hu
    have hmem_zero : (1 / Real.sqrt 2 : ℝ) ∈ {x ∈ Ioo (0 : ℝ) 1 | uPaper x = 0} :=
      ⟨hx0_mem, huPaper_zero⟩
    have hfin := ODE.finite_zeros_of_contDiffOn_planarForceQ zero_lt_one (by norm_num)
      hncard.2.2.1 hncard.2.2.2.1 hncard.2.2.2.2.2.2.1
    have hsub : {x ∈ Ioo (0 : ℝ) 1 | uPaper x = 0} ⊆ {x ∈ Icc (0 : ℝ) 1 | uPaper x = 0} :=
      fun x hx ↦ ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
    have hpos_card : 0 < ({x ∈ Ioo (0 : ℝ) 1 | uPaper x = 0}).ncard :=
      Set.ncard_pos (hfin.subset hsub) |>.mpr ⟨1 / Real.sqrt 2, hmem_zero⟩
    have hzero_card : ({x ∈ Ioo (0 : ℝ) 1 | uPaper x = 0}).ncard = 0 := hncard.2.2.2.2.2.2.2.2
    omega
  · have hcont_u : Continuous uPaper := by
      dsimp [uPaper]
      have hlin : Continuous (fun x : ℝ ↦ Real.sqrt 2 * ellipticParamK4 * x) :=
        continuous_const.mul continuous_id
      have hsn : Continuous (fun x : ℝ ↦ jacobiSn kL (Real.sqrt 2 * ellipticParamK4 * x)) :=
        (Differentiable.continuous fun z ↦ (hasDerivAt_jacobiSn hkL_sq z).differentiableAt).comp
          hlin
      have hdn : Continuous (fun x : ℝ ↦ jacobiDn kL (Real.sqrt 2 * ellipticParamK4 * x)) :=
        (Differentiable.continuous fun z ↦ (hasDerivAt_jacobiDn hkL_sq z).differentiableAt).comp
          hlin
      exact continuous_const.mul (hsn.div hdn fun x ↦ (jacobiDn_pos hkL_sq _).ne')
    have hcont_q : Continuous (fun x : ℝ ↦ q₀ - uPaper x ^ 2) :=
      continuous_const.sub (hcont_u.pow 2)
    have hmem : MemLp (fun x : ℝ ↦ q₀ - uPaper x ^ 2) 2 μ01 :=
      ContinuousOn.memLp_restrict_of_subset_isCompact hcont_q.continuousOn isCompact_Icc
        measurableSet_Icc Subset.rfl 2
    refine ⟨hmem, fun hsol ↦ ?_⟩
    have hae := (isIOSPSolution_two_one_iff_ae_eq q₀ q₀ _).mp hsol
    have hae_fn : (fun x : ℝ ↦ q₀ - uPaper x ^ 2) =ᵐ[μ01] explicitOptimalProfileL2 q₀ q₀ :=
      hmem.coeFn_toLp.symm.trans hae
    have heqOn := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 1) hae_fn
      hcont_q.continuousOn (continuous_explicitOptimalProfileL2 q₀ q₀).continuousOn
    have hval := heqOn (Ioo_subset_Icc_self hx0_mem)
    dsimp only at hval
    rw [explicitOptimalProfileL2_self q₀, huPaper_zero, zero_pow two_ne_zero, sub_zero] at hval
    have hk4_pos : 0 < ellipticParamK4 := by
      rw [ellipticParamK4_eq_two_mul_legendreK]
      exact mul_pos two_pos (legendreK_pos hkL_sq)
    have ham_pos : 0 < jacobiAm kL (ellipticParamK4 * (1 / Real.sqrt 2)) := by
      simpa [jacobiAm_zero] using strictMono_jacobiAm kL (mul_pos hk4_pos hx0_mem.1)
    have ham_lt : jacobiAm kL (ellipticParamK4 * (1 / Real.sqrt 2)) < Real.pi := by
      have h2K : jacobiAm kL (2 * legendreK kL) = Real.pi := by
        simpa [jacobiAm_zero] using jacobiAm_add_two_mul_legendreK hkL_sq 0
      exact h2K ▸ strictMono_jacobiAm kL
        (by rw [ellipticParamK4_eq_two_mul_legendreK]; nlinarith [hx0_mem.2, legendreK_pos hkL_sq])
    have hu_true_pos : 0 < ellipticParamK4 / Real.sqrt 2 *
        (jacobiSn kL (ellipticParamK4 * (1 / Real.sqrt 2)) /
          jacobiDn kL (ellipticParamK4 * (1 / Real.sqrt 2))) :=
      mul_pos (div_pos hk4_pos (zero_lt_one.trans hs2_gt1))
        (div_pos (by rw [jacobiSn_def]; exact Real.sin_pos_of_pos_of_lt_pi ham_pos ham_lt)
          (jacobiDn_pos hkL_sq _))
    have hsq_pos : 0 < (ellipticParamK4 / Real.sqrt 2 *
        (jacobiSn kL (ellipticParamK4 * (1 / Real.sqrt 2)) /
          jacobiDn kL (ellipticParamK4 * (1 / Real.sqrt 2)))) ^ 2 := sq_pos_of_pos hu_true_pos
    dsimp [kL] at hval hsq_pos
    linarith
  · set k₂ : ℝ := ellipticModulusK2 0 1
    have hlt_pi : (1 : ℝ) < 0 + Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    obtain ⟨hk₂_pos, hk₂_sq_half⟩ := ellipticModulusK2_sq_lt_half zero_lt_one hlt_pi
    have hk₂_lt1 : k₂ < 1 := by nlinarith
    have hk₂_sq_lt_k₂ : k₂ ^ 2 < k₂ := by nlinarith
    have hk₂_sq_lt1 : k₂ ^ 2 < 1 := by linarith
    have hK_lt_E : legendreK k₂ < ellipticKParam k₂ := by
      have hK_eq : legendreK k₂ = ellipticKParam (k₂ ^ 2) := by
        rw [ellipticKParam_eq_legendreK (sq_nonneg k₂), Real.sqrt_sq hk₂_pos.le]
      rw [hK_eq]
      exact strictMonoOn_ellipticKParam hk₂_sq_lt1 hk₂_lt1 hk₂_sq_lt_k₂
    have hE_lt_3K : ellipticKParam k₂ < 3 * legendreK k₂ := by
      have hk₂_le : k₂ ≤ 3 / 4 := by nlinarith
      have hE_le : ellipticKParam k₂ ≤ ellipticKParam (3 / 4) :=
        strictMonoOn_ellipticKParam.monotoneOn hk₂_lt1 (by norm_num : (3 / 4 : ℝ) < 1) hk₂_le
      have hE34_le := ellipticKParam_three_quarters_le_pi
      have hK_gt : Real.pi / 2 < legendreK k₂ := by
        have hK_eq : legendreK k₂ = ellipticKParam (k₂ ^ 2) := by
          rw [ellipticKParam_eq_legendreK (sq_nonneg k₂), Real.sqrt_sq hk₂_pos.le]
        rw [hK_eq]
        exact pi_div_two_lt_ellipticKParam_of_pos (sq_pos_of_pos hk₂_pos) hk₂_sq_lt1
      linarith
    rw [show 2 * ellipticKParam k₂ * 1 - ellipticKParam k₂ = ellipticKParam k₂ by ring,
      jacobiCn_def]
    have ham_gt : Real.pi / 2 < jacobiAm k₂ (ellipticKParam k₂) := by
      rw [← jacobiAm_legendreK hk₂_sq_lt1]
      exact strictMono_jacobiAm k₂ hK_lt_E
    have ham_lt : jacobiAm k₂ (ellipticKParam k₂) < 3 * (Real.pi / 2) := by
      have h3K : jacobiAm k₂ (3 * legendreK k₂) = 3 * (Real.pi / 2) := by
        have h := jacobiAm_add_two_mul_legendreK hk₂_sq_lt1 (legendreK k₂)
        rw [show legendreK k₂ + 2 * legendreK k₂ = 3 * legendreK k₂ by ring,
          jacobiAm_legendreK hk₂_sq_lt1] at h
        linarith
      rw [← h3K]
      exact strictMono_jacobiAm k₂ hE_lt_3K
    have hcos_neg : Real.cos (jacobiAm k₂ (ellipticKParam k₂)) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt ham_gt (by linarith)
    exact hcos_neg.ne

/-- At higher mode `m = 2` (`p = 2, q₀ = 0, lamStar = 1`), any mode-2 Dirichlet half-wave `u`
vanishes at `m / 2 = 1`, whereas the quarter-period maximum `turningAmplitudeFormula 2 2 0 1`
attained at `T / 4 = 1 / (2 m) = 1 / 4` is strictly positive. -/
theorem erratum5_quarterPeriod_point_counterexample :
    ∃ u : ℝ → ℝ,
      ODE.IsDirichletHalfWaveOn (1 - 0) (criticalSign 2 0 1)
        (2 * (2 : ℝ).conjExponent - 1) 0 1 2 u ∧
      |u ((2 : ℕ) / 2)| ≠ turningAmplitudeFormula 2 2 0 1 ∧
      |u (1 / (2 * (2 : ℕ)))| = turningAmplitudeFormula 2 2 0 1 := by
  have hm : 1 ≤ (2 : ℕ) := by decide
  have hne : (1 : ℝ) ≠ 0 + ((2 : ℕ) * Real.pi) ^ 2 := by
    push_cast; nlinarith [Real.pi_gt_three]
  obtain ⟨u, -, hu⟩ := exists_isDirichletHalfWaveOn_criticalSign one_lt_two hm hne
  have hqd := halfWave_quarterPeriod_and_max_eq one_lt_two hm hne hu
  have hu1 : u 1 = 0 :=
    ((ODE.isDirichletHalfWaveOn_iff _ _ _ 0 1 2 u).mp hu).2.2.2.2.2.1
  have ha_pos : 0 < turningAmplitudeFormula 2 2 0 1 := by
    rw [turningAmplitudeFormula_def]
    have hn1 : ¬ (0 : ℝ) + ((2 : ℕ) * Real.pi) ^ 2 < 1 := by
      push_cast; nlinarith [Real.pi_gt_three]
    simp only [hn1, hne, zero_lt_one, ↓reduceIte]
    have hy_mem : Real.sqrt (1 - 0) / (2 * (2 : ℕ)) ∈ Ioo 0 (Real.pi / 2) := by
      rw [show (1 : ℝ) - 0 = 1 by ring, Real.sqrt_one]
      push_cast
      exact ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
    exact funcV1Inv_mem_Ioi one_lt_two zero_lt_one hy_mem
  refine ⟨u, hu, ?_, hqd.1⟩
  rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, hu1, abs_zero]
  exact ha_pos.ne

end Papers.arxiv_2603_19824

end
