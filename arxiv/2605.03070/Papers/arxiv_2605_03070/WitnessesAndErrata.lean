module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nihan Aliyev, Shahin Mamedov, "Solution of
   the boundary problem for the axial-vector field in the hard-wall AdS/QCD model",
   arXiv:2605.03070 (v1), https://arxiv.org/abs/2605.03070v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03070.ConjugateAndRelations
public import Papers.arxiv_2605_03070.MainTheorem
public import Papers.arxiv_2605_03070.VolterraIteration

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

Non-vacuity witnesses on physical hard-wall AdS/QCD parameters and compiling counterexamples
demonstrating the three source discrepancies in Nihan Aliyev and Shahin Mamedov, "Solution of the
boundary problem for the axial-vector field in the hard-wall AdS/QCD model" (`arXiv:2605.03070v1`),
verified under standard Lean axioms.

## Main declarations

- Intended-domain Fredholm non-vanishing and physical QCD witnesses:
  - `Papers.arxiv_2605_03070.fredholmCondition_ge_one_of_sq_ge_one`
  - `Papers.arxiv_2605_03070.fredholmCondition_ne_zero_of_sq_ge_one`
  - `Papers.arxiv_2605_03070.physicalQCD_nondegenerate_witness`
  - `Papers.arxiv_2605_03070.physicalQCD_axialPropagator_existsUnique`
  - `Papers.arxiv_2605_03070.flatPotential_closedForm_witness`
  - `Papers.arxiv_2605_03070.flatPotential_originalBVP_witness`
- Lagrange identity lower-endpoint boundary term counterexample:
  - `Papers.arxiv_2605_03070.erratum_lagrange_eq17_counterexample`
- Unrepaired candidate formula and factor-of-2 counterexamples:
  - `Papers.arxiv_2605_03070.sourceFormulaEq66`,
    `Papers.arxiv_2605_03070.sourceFormulaEq66_def`,
    `Papers.arxiv_2605_03070.sourceFormulaEq66_apply`
  - `Papers.arxiv_2605_03070.fredholmKernelK_at_zero_eq`
  - `Papers.arxiv_2605_03070.sourceFormulaEq66_at_zero_eq_half`
  - `Papers.arxiv_2605_03070.not_isAxialRescaledBVP_sourceFormulaEq66`
  - `Papers.arxiv_2605_03070.erratum_main_formula_eq66_counterexample`
- Appendix A second-case kernel bound counterexample:
  - `Papers.arxiv_2605_03070.appendixSecondCaseBound`,
    `Papers.arxiv_2605_03070.appendixSecondCaseBound_def`,
    `Papers.arxiv_2605_03070.appendixSecondCaseBound_apply`
  - `Papers.arxiv_2605_03070.erratum_appendix_second_case_counterexample`

## Source correspondence

In `main.tex` (`arXiv:2605.03070v1`):
- Sections 2–3 and 9 (Eqs. (4)–(5), (14)–(15)):
  `fredholmCondition_ge_one_of_sq_ge_one`, `physicalQCD_nondegenerate_witness`,
  `flatPotential_closedForm_witness`, `flatPotential_originalBVP_witness`.
- Section 4 (Eq. (17), lines 152–163): `erratum_lagrange_eq17_counterexample`.
- Sections 6, 8, and 10 (Eqs. (33), (39), (66), and Theorem, lines 249–258,
  364–367, 511–518): `sourceFormulaEq66`, `sourceFormulaEq66_at_zero_eq_half`,
  `not_isAxialRescaledBVP_sourceFormulaEq66`, `erratum_main_formula_eq66_counterexample`.
- Appendix A (Second Case, lines 545–552): `appendixSecondCaseBound`,
  `erratum_appendix_second_case_counterexample`.

## Formalization Notes

- Erratum 1 (Section 4, Eq. (17), lines 152–163 of `arXiv:2605.03070v1`): the Lagrange
  integration-by-parts identity omits the lower-endpoint contribution `+ 2 A(0) B(0)`. At
  `z₀ = 1` with `A(z) = 1` and `B(z) = 1`, all regularity and boundary assumptions hold, the
  left-hand side equals `0`, and the un-repaired right-hand side equals `-2`
  (`erratum_lagrange_eq17_counterexample`).
- Erratum 2 (Sections 6, 8, and 10, Eqs. (33), (39), (66), and Theorem, lines 249–258, 364–367,
  511–518 of `arXiv:2605.03070v1`): omitting the lower-endpoint term `2 A(0) B(0, 0) = 1` drops a
  factor of `2` in the constant term of Eqs. (33) and (39) and in the numerator of Eq. (66). For
  every parameter choice satisfying `q ≠ 0`, `a ≠ 0`, `0 < z₀`, and Eq. (64), Eq. (66) evaluates
  to `1 / 2` at `t = 0` (`sourceFormulaEq66_at_zero_eq_half`) and therefore fails `A(0) = 1`
  (`not_isAxialRescaledBVP_sourceFormulaEq66`, instantiated on physical QCD parameters in
  `erratum_main_formula_eq66_counterexample`).
- Erratum 3 (Appendix A, Second Case, lines 545–552 of `arXiv:2605.03070v1`): the endpoint bound
  `(z₀ / 2) g₅² ((1 / (2 q)) a m_q + (1 / (2 a q³)) σ z₀²)²` assumes monotonicity on `[0, z₀]`,
  which requires `0 ≤ m_q * σ`. When `m_q` and `σ` have opposite signs, the strict Second Case
  condition `1 < g₅² ((1 / (2 q)) a m_q + (1 / (2 a q³)) σ z²)²` can hold on all of `[0, z₀]`
  while `|F(t, z)|` exceeds `appendixSecondCaseBound` in the interior, as shown on physical QCD
  parameters with `N_c = 3` in `erratum_appendix_second_case_counterexample`.
-/

public section

namespace Papers.arxiv_2605_03070

open MeasureTheory Set
open scoped Topology ContDiff

/-! ### 1. Intended-Domain Fredholm Non-Vanishing and Physical QCD Witnesses -/

/-- Sufficient positivity condition ensuring the Fredholm denominator
$1 + \frac{1}{2} \int_0^{z_0} f(\xi) K(\xi)\,d\xi$ is at least `1` when
$g_5^2 \left(\frac{a m_q}{2q}\right)^2 \ge 1$ and $m_q \sigma \ge 0$. -/
theorem fredholmCondition_ge_one_of_sq_ge_one {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    (hsq : 1 ≤ g₅ ^ 2 * ((1 / (2 * q)) * a * m_q) ^ 2)
    (hmσ : 0 ≤ m_q * σ) :
    1 ≤ 1 + (1 / 2 : ℝ) *
      ∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ := by
  have hf : ∀ ξ ∈ Set.Icc 0 z₀, 0 ≤ axialPotential q g₅ m_q σ a ξ :=
    fun ξ hξ ↦ axialPotential_nonneg_of_nonneg hq ha hsq hmσ hξ.1
  have hK : ∀ ξ ∈ Set.Icc 0 z₀, 1 ≤ fredholmKernelK q g₅ m_q σ a z₀ ξ :=
    fun ξ hξ ↦ fredholmKernelK_ge_one_of_nonneg hq ha hz₀ hf hξ
  have hint : 0 ≤ ∫ ξ in (0 : ℝ)..z₀,
      axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ :=
    intervalIntegral.integral_nonneg hz₀.le fun ξ hξ ↦
      mul_nonneg (hf ξ hξ) (zero_le_one.trans (hK ξ hξ))
  linarith

/-- Non-vanishing of the Fredholm denominator $1 + \frac{1}{2} \int_0^{z_0} f(\xi) K(\xi)\,d\xi$
when $g_5^2 \left(\frac{a m_q}{2q}\right)^2 \ge 1$ and $m_q \sigma \ge 0$. -/
theorem fredholmCondition_ne_zero_of_sq_ge_one {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    (hsq : 1 ≤ g₅ ^ 2 * ((1 / (2 * q)) * a * m_q) ^ 2)
    (hmσ : 0 ≤ m_q * σ) :
    1 + (1 / 2 : ℝ) *
      ∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0 :=
  (zero_lt_one.trans_le (fredholmCondition_ge_one_of_sq_ge_one hq ha hz₀ hsq hmσ)).ne'

private lemma qcdCouplingSq_three : (2 * Real.pi) ^ 2 = qcdCouplingSq 3 := by
  rw [qcdCouplingSq_apply]
  ring

/-- Non-degenerate physical hard-wall AdS/QCD parameter witness with `N_c = 3`,
`a = qcdParamA 3`, `g₅ = 2 * Real.pi` (`g₅ ^ 2 = qcdCouplingSq 3`), `q = 1`, `m_q = 2`,
`σ = 1`, and `z₀ = 1`, verifying parameter non-vanishing, the QCD coupling relation, and the
Fredholm non-vanishing condition. -/
theorem physicalQCD_nondegenerate_witness :
    (1 : ℝ) ≠ 0 ∧
      qcdParamA 3 ≠ 0 ∧
      (0 : ℝ) < 1 ∧
      (2 * Real.pi) ^ 2 = qcdCouplingSq 3 ∧
      1 ≤ 1 + (1 / 2 : ℝ) *
        ∫ ξ in (0 : ℝ)..1,
          axialPotential 1 (2 * Real.pi) 2 1 (qcdParamA 3) ξ *
            fredholmKernelK 1 (2 * Real.pi) 2 1 (qcdParamA 3) 1 ξ ∧
      1 + (1 / 2 : ℝ) *
        ∫ ξ in (0 : ℝ)..1,
          axialPotential 1 (2 * Real.pi) 2 1 (qcdParamA 3) ξ *
            fredholmKernelK 1 (2 * Real.pi) 2 1 (qcdParamA 3) 1 ξ ≠ 0 := by
  have hq : (1 : ℝ) ≠ 0 := one_ne_zero
  have ha : qcdParamA 3 ≠ 0 := qcdParamA_ne_zero (by norm_num)
  have hz₀ : (0 : ℝ) < 1 := zero_lt_one
  have hsq : 1 ≤ (2 * Real.pi) ^ 2 * ((1 / (2 * (1 : ℝ))) * qcdParamA 3 * 2) ^ 2 := by
    rw [qcdParamA_apply]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq :
        (2 * Real.pi) ^ 2 * ((1 / (2 * (1 : ℝ))) * (Real.sqrt 3 / (2 * Real.pi)) * 2) ^ 2 =
          Real.sqrt 3 ^ 2 := by
      field_simp
    rw [heq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hmσ : (0 : ℝ) ≤ 2 * 1 := by norm_num
  exact ⟨hq, ha, hz₀, qcdCouplingSq_three,
    fredholmCondition_ge_one_of_sq_ge_one hq ha hz₀ hsq hmσ,
    fredholmCondition_ne_zero_of_sq_ge_one hq ha hz₀ hsq hmσ⟩

/-- Non-degenerate physical QCD existence and uniqueness witness (`N_c = 3`, `a = qcdParamA 3`,
`g₅ = 2 * Real.pi`, `q = 1`, `m_q = 2`, `σ = 1`, `z_m = 1`, `z₀ = 1`), instantiating both
`existsUnique_isAxialRescaledBVP_of_fredholmNonzero` and
`existsUnique_isAxialOriginalBVP_of_fredholmNonzero` on strictly nonzero physical parameters. -/
theorem physicalQCD_axialPropagator_existsUnique :
    (IsAxialRescaledBVP 1 (2 * Real.pi) 2 1 (qcdParamA 3) 1
        (axialPropagatorSolution 1 (2 * Real.pi) 2 1 (qcdParamA 3) 1) ∧
      ∀ A : ℝ → ℝ,
        IsAxialRescaledBVP 1 (2 * Real.pi) 2 1 (qcdParamA 3) 1 A →
          Set.EqOn A
            (axialPropagatorSolution 1 (2 * Real.pi) 2 1 (qcdParamA 3) 1) (Set.Icc 0 1)) ∧
    (IsAxialOriginalBVP 1 (2 * Real.pi) 2 1 (qcdParamA 3) 1
        (axialPropagatorSolution 1 (2 * Real.pi) 2 1 (qcdParamA 3) (1 * 1)) ∧
      ∀ A : ℝ → ℝ,
        IsAxialOriginalBVP 1 (2 * Real.pi) 2 1 (qcdParamA 3) 1 A →
          Set.EqOn (fun z ↦ A (1 * z))
            (fun z ↦ axialPropagatorSolution 1 (2 * Real.pi) 2 1 (qcdParamA 3) (1 * 1) (1 * z))
            (Set.Icc 0 1)) := by
  obtain ⟨hq, ha, hz₀, _, _, hFred⟩ := physicalQCD_nondegenerate_witness
  have hRes := existsUnique_isAxialRescaledBVP_of_fredholmNonzero hq ha hz₀
    (fun t z ht htz hz ↦
      abs_volterraKernelF_le_explicitKernelBound (t := t) (z := z) hq ha hz₀ ht htz hz)
    hFred
  have hFred_mul :
      1 + (1 / 2 : ℝ) *
        ∫ ξ in (0 : ℝ)..((1 : ℝ) * 1),
          axialPotential 1 (2 * Real.pi) 2 1 (qcdParamA 3) ξ *
            fredholmKernelK 1 (2 * Real.pi) 2 1 (qcdParamA 3) ((1 : ℝ) * 1) ξ ≠ 0 := by
    simpa only [mul_one] using hFred
  have hOrig :=
    existsUnique_isAxialOriginalBVP_of_fredholmNonzero zero_lt_one ha zero_lt_one hFred_mul
  exact ⟨hRes, hOrig⟩

private lemma flatPotential_axialPotential_eq_zero (z : ℝ) :
    axialPotential 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) z = 0 := by
  rw [axialPotential_apply, axialReducedFactor_apply, qcdParamA_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hred :
      (2 * Real.pi) ^ 2 *
          ((1 / (2 * (1 : ℝ))) * (Real.sqrt 3 / (2 * Real.pi)) * (2 / Real.sqrt 3) +
            (1 / (2 * (Real.sqrt 3 / (2 * Real.pi)) * (1 : ℝ) ^ 3)) * 0 * z ^ 2) ^ 2 - 1 =
        0 := by
    field_simp
    ring
  rw [hred, mul_zero]

private lemma flatPotential_fredholmKernelK_eq_one (t : ℝ) :
    fredholmKernelK 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 t = 1 := by
  have hiter : ∀ n : ℕ, ∀ s y : ℝ,
      iteratedKernelF 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) n s y = 0 := by
    intro n
    induction n with
    | zero =>
      intro s y
      rw [iteratedKernelF_zero, volterraKernelF_apply, flatPotential_axialPotential_eq_zero,
        mul_zero]
    | succ n ih =>
      intro s y
      rw [iteratedKernelF_succ]
      simp only [ih, zero_mul, intervalIntegral.integral_zero]
  rw [fredholmKernelK_apply]
  simp only [hiter, tsum_zero, intervalIntegral.integral_zero, add_zero]

private lemma flatPotential_isAxialRescaledBVP :
    IsAxialRescaledBVP 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 (fun _ ↦ 1) := by
  refine isAxialRescaledBVP_of_contDiff (by norm_num) contDiff_const rfl (deriv_const 1 1) ?_
  intro z _
  rw [flatPotential_axialPotential_eq_zero]
  simp

/-- Closed-form flat-potential witness for physical QCD parameters with `N_c = 3`,
`a = qcdParamA 3`, `g₅ = 2 * Real.pi`, `q = 1`, `m_q = 2 / Real.sqrt 3`, `σ = 0`, and `z₀ = 1`:
the rescaled potential vanishes identically, the Fredholm kernel `fredholmKernelK` equals `1`,
and the constant function `fun _ ↦ 1` solves `IsAxialRescaledBVP`. -/
theorem flatPotential_closedForm_witness :
    (∀ z : ℝ, axialPotential 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) z = 0) ∧
      (∀ t : ℝ, fredholmKernelK 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 t = 1) ∧
      IsAxialRescaledBVP 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 (fun _ ↦ 1) :=
  ⟨flatPotential_axialPotential_eq_zero, flatPotential_fredholmKernelK_eq_one,
    flatPotential_isAxialRescaledBVP⟩

/-- Physical coordinate boundary-value problem witness for the flat-potential parameters with
`N_c = 3`, `a = qcdParamA 3`, `g₅ = 2 * Real.pi`, `q = 1`, `m_q = 2 / Real.sqrt 3`, `σ = 0`, and
`z_m = 1`. -/
theorem flatPotential_originalBVP_witness :
    IsAxialOriginalBVP 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 (fun _ ↦ 1) := by
  have ha : qcdParamA 3 ≠ 0 := qcdParamA_ne_zero (by norm_num)
  have hres :
      IsAxialRescaledBVP 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) ((1 : ℝ) * 1)
        (fun _ ↦ 1) := by
    rw [mul_one]
    exact flatPotential_isAxialRescaledBVP
  exact isAxialOriginalBVP_of_isAxialRescaledBVP one_pos ha one_pos hres

/-! ### 2. Erratum 1: Missing Lower-Endpoint Term in the First Lagrange Identity -/

/-- Counterexample demonstrating that omitting the lower-endpoint term `+ 2 * A 0 * B 0` in the
first conjugate integration-by-parts identity fails on `[0, 1]` for `A = fun _ ↦ 1` and
`B = fun _ ↦ 1`: all smoothness and Neumann assumptions hold, the left-hand side is `0`, the
un-repaired right-hand side is `-2`, and restoring `+ 2 * A 0 * B 0` yields `0`. -/
theorem erratum_lagrange_eq17_counterexample :
    ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (fun _ : ℝ ↦ (1 : ℝ)) 0 = 1 ∧
      deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 = 0 ∧
      (∫ z in (0 : ℝ)..1,
        (z * deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) z - deriv (fun _ : ℝ ↦ (1 : ℝ)) z) *
          (fun _ : ℝ ↦ (1 : ℝ)) z) = 0 ∧
      -(fun _ : ℝ ↦ (1 : ℝ)) 1 *
          (deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 * 1 + 2 * (fun _ : ℝ ↦ (1 : ℝ)) 1) +
        (∫ z in (0 : ℝ)..1,
          (fun _ : ℝ ↦ (1 : ℝ)) z * firstConjugateOp (fun _ : ℝ ↦ (1 : ℝ)) z) = -2 ∧
      (∫ z in (0 : ℝ)..1,
        (z * deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) z - deriv (fun _ : ℝ ↦ (1 : ℝ)) z) *
          (fun _ : ℝ ↦ (1 : ℝ)) z) ≠
        -(fun _ : ℝ ↦ (1 : ℝ)) 1 *
            (deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 * 1 + 2 * (fun _ : ℝ ↦ (1 : ℝ)) 1) +
          (∫ z in (0 : ℝ)..1,
            (fun _ : ℝ ↦ (1 : ℝ)) z * firstConjugateOp (fun _ : ℝ ↦ (1 : ℝ)) z) ∧
      (∫ z in (0 : ℝ)..1,
        (z * deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) z - deriv (fun _ : ℝ ↦ (1 : ℝ)) z) *
          (fun _ : ℝ ↦ (1 : ℝ)) z) =
        -(fun _ : ℝ ↦ (1 : ℝ)) 1 *
            (deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 * 1 + 2 * (fun _ : ℝ ↦ (1 : ℝ)) 1) +
          2 * (fun _ : ℝ ↦ (1 : ℝ)) 0 * (fun _ : ℝ ↦ (1 : ℝ)) 0 +
          (∫ z in (0 : ℝ)..1,
            (fun _ : ℝ ↦ (1 : ℝ)) z * firstConjugateOp (fun _ : ℝ ↦ (1 : ℝ)) z) := by
  have hCont : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) := contDiff_const
  have hA0 : (fun _ : ℝ ↦ (1 : ℝ)) 0 = 1 := rfl
  have hA1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 = 0 := deriv_const 1 1
  have hD : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by
    ext z
    exact deriv_const z 1
  have hLHS :
      (∫ z in (0 : ℝ)..1,
        (z * deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) z - deriv (fun _ : ℝ ↦ (1 : ℝ)) z) *
          (fun _ : ℝ ↦ (1 : ℝ)) z) = 0 := by
    simp [hD]
  have hRHS :
      -(fun _ : ℝ ↦ (1 : ℝ)) 1 *
          (deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 * 1 + 2 * (fun _ : ℝ ↦ (1 : ℝ)) 1) +
        (∫ z in (0 : ℝ)..1,
          (fun _ : ℝ ↦ (1 : ℝ)) z * firstConjugateOp (fun _ : ℝ ↦ (1 : ℝ)) z) = -2 := by
    simp only [firstConjugateOp_apply, hD]
    norm_num
  have hNe :
      (∫ z in (0 : ℝ)..1,
        (z * deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) z - deriv (fun _ : ℝ ↦ (1 : ℝ)) z) *
          (fun _ : ℝ ↦ (1 : ℝ)) z) ≠
        -(fun _ : ℝ ↦ (1 : ℝ)) 1 *
            (deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 * 1 + 2 * (fun _ : ℝ ↦ (1 : ℝ)) 1) +
          (∫ z in (0 : ℝ)..1,
            (fun _ : ℝ ↦ (1 : ℝ)) z * firstConjugateOp (fun _ : ℝ ↦ (1 : ℝ)) z) := by
    rw [hLHS, hRHS]
    norm_num
  have hRep :
      (∫ z in (0 : ℝ)..1,
        (z * deriv (deriv (fun _ : ℝ ↦ (1 : ℝ))) z - deriv (fun _ : ℝ ↦ (1 : ℝ)) z) *
          (fun _ : ℝ ↦ (1 : ℝ)) z) =
        -(fun _ : ℝ ↦ (1 : ℝ)) 1 *
            (deriv (fun _ : ℝ ↦ (1 : ℝ)) 1 * 1 + 2 * (fun _ : ℝ ↦ (1 : ℝ)) 1) +
          2 * (fun _ : ℝ ↦ (1 : ℝ)) 0 * (fun _ : ℝ ↦ (1 : ℝ)) 0 +
          (∫ z in (0 : ℝ)..1,
            (fun _ : ℝ ↦ (1 : ℝ)) z * firstConjugateOp (fun _ : ℝ ↦ (1 : ℝ)) z) :=
    integral_firstConjugateOp_eq (by norm_num) hCont hCont hA1
  exact ⟨hCont, hA0, hA1, hLHS, hRHS, hNe, hRep⟩

/-! ### 3. Erratum 2: Missing Factor of `2` in Candidate Solution and Integral Equations -/

/-- Unrepaired candidate solution formula
$K(t) / \bigl(2 + \int_0^{z_0} f(\xi) K(\xi)\,d\xi\bigr)$ omitting the factor of $2$ in the
numerator. -/
@[nolint defsWithUnderscore]
noncomputable def sourceFormulaEq66 (q g₅ m_q σ a z₀ t : ℝ) : ℝ :=
  fredholmKernelK q g₅ m_q σ a z₀ t /
    (2 + ∫ ξ in (0 : ℝ)..z₀,
      axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ)

/-- Definitional equation for `sourceFormulaEq66`. -/
theorem sourceFormulaEq66_def :
    sourceFormulaEq66 = fun q g₅ m_q σ a z₀ t : ℝ ↦
      fredholmKernelK q g₅ m_q σ a z₀ t /
        (2 + ∫ ξ in (0 : ℝ)..z₀,
          axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ) := by rfl

/-- Evaluation lemma for `sourceFormulaEq66`. -/
@[simp, grind =]
theorem sourceFormulaEq66_apply (q g₅ m_q σ a z₀ t : ℝ) :
    sourceFormulaEq66 q g₅ m_q σ a z₀ t =
      fredholmKernelK q g₅ m_q σ a z₀ t /
        (2 + ∫ ξ in (0 : ℝ)..z₀,
          axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ) := by rfl

/-- Exact evaluation of `fredholmKernelK` at `t = 0`:
$K(0) = 1 + \frac{1}{2} \int_0^{z_0} f(\xi) K(\xi)\,d\xi$ whenever `q ≠ 0`, `a ≠ 0`, and
`0 < z₀`. -/
theorem fredholmKernelK_at_zero_eq {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀) :
    fredholmKernelK q g₅ m_q σ a z₀ 0 =
      1 + (1 / 2 : ℝ) *
        ∫ ξ in (0 : ℝ)..z₀,
          axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (2 * z₀) := ⟨le_rfl, by linarith⟩
  have hint := fredholmKernelK_integral_eq (g₅ := g₅) (m_q := m_q) (σ := σ) hq ha hz₀ h0
  have hcongr :
      (∫ z in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a z * ((z ^ 2 - (0 : ℝ) ^ 2) / (2 * z ^ 2)) *
          fredholmKernelK q g₅ m_q σ a z₀ z) =
        (1 / 2 : ℝ) *
          ∫ ξ in (0 : ℝ)..z₀,
            axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    by_cases hz : z = 0
    · subst hz
      simp
    · field_simp
      ring
  rw [hint, hcongr]

/-- For every parameter tuple with `q ≠ 0`, `a ≠ 0`, `0 < z₀` satisfying the Fredholm
non-vanishing condition, the unrepaired candidate `sourceFormulaEq66 q g₅ m_q σ a z₀` evaluates
to `1 / 2` at `t = 0`. -/
theorem sourceFormulaEq66_at_zero_eq_half {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    (hFred : 1 + (1 / 2 : ℝ) *
      ∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0) :
    sourceFormulaEq66 q g₅ m_q σ a z₀ 0 = 1 / 2 := by
  rw [sourceFormulaEq66_apply, fredholmKernelK_at_zero_eq hq ha hz₀]
  set I : ℝ :=
    ∫ ξ in (0 : ℝ)..z₀, axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ
  have hden : 2 + I ≠ 0 := by
    intro h
    apply hFred
    linarith
  field_simp

/-- Universal failure of the ultraviolet boundary condition `A(0) = 1` for the unrepaired
candidate `sourceFormulaEq66 q g₅ m_q σ a z₀` whenever `q ≠ 0`, `a ≠ 0`, `0 < z₀`, and the
Fredholm non-vanishing condition holds. -/
theorem not_isAxialRescaledBVP_sourceFormulaEq66 {q g₅ m_q σ a z₀ : ℝ}
    (hq : q ≠ 0) (ha : a ≠ 0) (hz₀ : 0 < z₀)
    (hFred : 1 + (1 / 2 : ℝ) *
      ∫ ξ in (0 : ℝ)..z₀,
        axialPotential q g₅ m_q σ a ξ * fredholmKernelK q g₅ m_q σ a z₀ ξ ≠ 0) :
    ¬ IsAxialRescaledBVP q g₅ m_q σ a z₀ (sourceFormulaEq66 q g₅ m_q σ a z₀) := by
  intro hBVP
  rw [isAxialRescaledBVP_iff] at hBVP
  have h0 : sourceFormulaEq66 q g₅ m_q σ a z₀ 0 = 1 := hBVP.2.2.2.1
  rw [sourceFormulaEq66_at_zero_eq_half hq ha hz₀ hFred] at h0
  norm_num at h0

/-- Concrete physical QCD counterexample (`N_c = 3`, `a = qcdParamA 3`, `g₅ = 2 * Real.pi`,
`q = 1`, `m_q = 2 / Real.sqrt 3`, `σ = 0`, `z₀ = 1`) showing all hypotheses of the existence
theorem hold with kernel bound `1 / 2`, while the unrepaired candidate `sourceFormulaEq66` takes
value `1 / 2 ≠ 1` at `t = 0` (so it fails `IsAxialRescaledBVP`), and the exact solution
`A = fun _ ↦ 1` violates the unrepaired infrared boundary relation and the unrepaired
Volterra–Fredholm equation at `t = 0`. -/
theorem erratum_main_formula_eq66_counterexample :
    (1 : ℝ) ≠ 0 ∧
      qcdParamA 3 ≠ 0 ∧
      (0 : ℝ) < 1 ∧
      (2 * Real.pi) ^ 2 = qcdCouplingSq 3 ∧
      explicitKernelBound 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 = 1 / 2 ∧
      (∀ t z : ℝ, 0 ≤ t → t ≤ z → z ≤ 1 →
        |volterraKernelF 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) t z| ≤
          (1 / 2 : ℝ)) ∧
      1 + (1 / 2 : ℝ) *
        ∫ ξ in (0 : ℝ)..1,
          axialPotential 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) ξ *
            fredholmKernelK 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 ξ ≠ 0 ∧
      IsAxialRescaledBVP 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 (fun _ ↦ 1) ∧
      sourceFormulaEq66 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 0 = 1 / 2 ∧
      sourceFormulaEq66 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 0 ≠ 1 ∧
      ¬ IsAxialRescaledBVP 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1
        (sourceFormulaEq66 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1) ∧
      (fun _ : ℝ ↦ (1 : ℝ)) 1 ≠
        (1 / 2 : ℝ) - (1 / 2 : ℝ) *
          ∫ z in (0 : ℝ)..1,
            axialPotential 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) z *
              (fun _ : ℝ ↦ (1 : ℝ)) z ∧
      (fun _ : ℝ ↦ (1 : ℝ)) 0 ≠
        (∫ z in (0 : ℝ)..1,
          axialPotential 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) z *
            ((z ^ 2 - (0 : ℝ) ^ 2) / (2 * z ^ 2)) * (fun _ : ℝ ↦ (1 : ℝ)) z) -
          (1 / 2 : ℝ) *
            (∫ z in (0 : ℝ)..1,
              axialPotential 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) z *
                (fun _ : ℝ ↦ (1 : ℝ)) z) +
          1 / 2 := by
  have hq : (1 : ℝ) ≠ 0 := one_ne_zero
  have ha : qcdParamA 3 ≠ 0 := qcdParamA_ne_zero (by norm_num)
  have hz₀ : (0 : ℝ) < 1 := zero_lt_one
  have hbound_val :
      explicitKernelBound 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 = 1 / 2 := by
    rw [explicitKernelBound_apply, qcdParamA_apply]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h1 :
        (2 * Real.pi) ^ 2 *
            ((1 / (2 * (1 : ℝ))) * (Real.sqrt 3 / (2 * Real.pi)) * (2 / Real.sqrt 3)) ^ 2 =
          1 := by
      field_simp
    have h2 :
        (2 * Real.pi) ^ 2 *
            ((1 / (2 * (1 : ℝ))) * (Real.sqrt 3 / (2 * Real.pi)) * (2 / Real.sqrt 3) +
              (1 / (2 * (Real.sqrt 3 / (2 * Real.pi)) * (1 : ℝ) ^ 3)) * 0 * (1 : ℝ) ^ 2) ^ 2 =
          1 := by
      simp only [mul_zero, zero_mul, add_zero]
      exact h1
    rw [h1, h2]
    norm_num
  have hF_bound :
      ∀ t z : ℝ, 0 ≤ t → t ≤ z → z ≤ 1 →
        |volterraKernelF 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) t z| ≤
          (1 / 2 : ℝ) := by
    intro t z ht htz hz
    rw [← hbound_val]
    exact abs_volterraKernelF_le_explicitKernelBound hq ha hz₀ ht htz hz
  have hFred :
      1 + (1 / 2 : ℝ) *
        ∫ ξ in (0 : ℝ)..1,
          axialPotential 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) ξ *
            fredholmKernelK 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 ξ ≠ 0 := by
    simp only [flatPotential_axialPotential_eq_zero, zero_mul, intervalIntegral.integral_zero,
      mul_zero, add_zero]
    exact one_ne_zero
  have hBVP :
      IsAxialRescaledBVP 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 (fun _ ↦ 1) :=
    flatPotential_isAxialRescaledBVP
  have hEq66_0 :
      sourceFormulaEq66 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 0 = 1 / 2 :=
    sourceFormulaEq66_at_zero_eq_half hq ha hz₀ hFred
  have hEq66_ne :
      sourceFormulaEq66 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1 0 ≠ 1 := by
    rw [hEq66_0]
    norm_num
  have hNotBVP :
      ¬ IsAxialRescaledBVP 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1
        (sourceFormulaEq66 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) 1) :=
    not_isAxialRescaledBVP_sourceFormulaEq66 hq ha hz₀ hFred
  have hEq33_fail :
      (fun _ : ℝ ↦ (1 : ℝ)) 1 ≠
        (1 / 2 : ℝ) - (1 / 2 : ℝ) *
          ∫ z in (0 : ℝ)..1,
            axialPotential 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) z *
              (fun _ : ℝ ↦ (1 : ℝ)) z := by
    simp only [flatPotential_axialPotential_eq_zero, zero_mul, intervalIntegral.integral_zero,
      mul_zero, sub_zero]
    norm_num
  have hEq39_fail :
      (fun _ : ℝ ↦ (1 : ℝ)) 0 ≠
        (∫ z in (0 : ℝ)..1,
          axialPotential 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) z *
            ((z ^ 2 - (0 : ℝ) ^ 2) / (2 * z ^ 2)) * (fun _ : ℝ ↦ (1 : ℝ)) z) -
          (1 / 2 : ℝ) *
            (∫ z in (0 : ℝ)..1,
              axialPotential 1 (2 * Real.pi) (2 / Real.sqrt 3) 0 (qcdParamA 3) z *
                (fun _ : ℝ ↦ (1 : ℝ)) z) +
          1 / 2 := by
    simp only [flatPotential_axialPotential_eq_zero, zero_mul, intervalIntegral.integral_zero,
      mul_zero, sub_zero, zero_add]
    norm_num
  exact ⟨hq, ha, hz₀, qcdCouplingSq_three, hbound_val, hF_bound, hFred, hBVP, hEq66_0, hEq66_ne,
    hNotBVP, hEq33_fail, hEq39_fail⟩

/-! ### 4. Erratum 3: Unrestricted Sign in the Appendix Second-Case Kernel Bound -/

/-- Endpoint kernel bound formula
$\frac{z_0}{2} g_5^2 \left(\frac{1}{2q} a m_q + \frac{1}{2 a q^3} \sigma z_0^2\right)^2$
proposed for the second case of the kernel estimate. -/
@[nolint defsWithUnderscore]
noncomputable def appendixSecondCaseBound (q g₅ m_q σ a z₀ : ℝ) : ℝ :=
  (z₀ / 2) * g₅ ^ 2 *
    ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2

/-- Definitional equation for `appendixSecondCaseBound`. -/
theorem appendixSecondCaseBound_def :
    appendixSecondCaseBound = fun q g₅ m_q σ a z₀ : ℝ ↦
      (z₀ / 2) * g₅ ^ 2 *
        ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2 := by rfl

/-- Evaluation lemma for `appendixSecondCaseBound`. -/
@[simp, grind =]
theorem appendixSecondCaseBound_apply (q g₅ m_q σ a z₀ : ℝ) :
    appendixSecondCaseBound q g₅ m_q σ a z₀ =
      (z₀ / 2) * g₅ ^ 2 *
        ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z₀ ^ 2) ^ 2 := by rfl

private lemma erratum3_quad_eq (z : ℝ) :
    (2 * Real.pi) ^ 2 *
        ((1 / (2 * (1 : ℝ))) * qcdParamA 3 * (8 / Real.sqrt 3) +
          (1 / (2 * qcdParamA 3 * (1 : ℝ) ^ 3)) *
            (-(Real.sqrt 3 / Real.pi ^ 2)) * z ^ 2) ^ 2 =
      (4 - 2 * z ^ 2) ^ 2 := by
  rw [qcdParamA_apply]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hinner :
      (1 / (2 * (1 : ℝ))) * (Real.sqrt 3 / (2 * Real.pi)) * (8 / Real.sqrt 3) +
        (1 / (2 * (Real.sqrt 3 / (2 * Real.pi)) * (1 : ℝ) ^ 3)) *
          (-(Real.sqrt 3 / Real.pi ^ 2)) * z ^ 2 =
        (2 - z ^ 2) / Real.pi := by
    field_simp
    ring
  rw [hinner]
  field_simp
  ring

private lemma erratum3_kernel_eval :
    |volterraKernelF 1 (2 * Real.pi) (8 / Real.sqrt 3)
      (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) 0 (1 / 2)| = 45 / 16 := by
  rw [volterraKernelF_apply, axialPotential_apply, axialReducedFactor_apply,
    erratum3_quad_eq (1 / 2)]
  norm_num

/-- Counterexample demonstrating that omitting the sign condition `0 ≤ m_q * σ` in the second
case of the kernel bound fails on physical QCD parameters (`N_c = 3`, `a = qcdParamA 3`,
`g₅ = 2 * Real.pi`, `q = 1`, `z₀ = 1`, `m_q = 8 / Real.sqrt 3`,
`σ = -(Real.sqrt 3 / Real.pi ^ 2)`): the strict second-case inequality
`1 < g₅ ^ 2 * ((1 / (2 * q)) * a * m_q + (1 / (2 * a * q ^ 3)) * σ * z ^ 2) ^ 2` holds on all of
`[0, 1]` (equaling `(4 - 2 * z ^ 2) ^ 2 ≥ 4 > 1`), `appendixSecondCaseBound` evaluates to `2`,
while `|volterraKernelF ... 0 (1 / 2)| = 45 / 16 > 2`, and `explicitKernelBound` remains a valid
uniform bound on `0 ≤ t ≤ z ≤ 1`. -/
theorem erratum_appendix_second_case_counterexample :
    (1 : ℝ) ≠ 0 ∧
      qcdParamA 3 ≠ 0 ∧
      (0 : ℝ) < 1 ∧
      (2 * Real.pi) ^ 2 = qcdCouplingSq 3 ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1,
        (2 * Real.pi) ^ 2 *
          ((1 / (2 * (1 : ℝ))) * qcdParamA 3 * (8 / Real.sqrt 3) +
            (1 / (2 * qcdParamA 3 * (1 : ℝ) ^ 3)) *
              (-(Real.sqrt 3 / Real.pi ^ 2)) * z ^ 2) ^ 2 =
          (4 - 2 * z ^ 2) ^ 2) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1,
        1 < (2 * Real.pi) ^ 2 *
          ((1 / (2 * (1 : ℝ))) * qcdParamA 3 * (8 / Real.sqrt 3) +
            (1 / (2 * qcdParamA 3 * (1 : ℝ) ^ 3)) *
              (-(Real.sqrt 3 / Real.pi ^ 2)) * z ^ 2) ^ 2) ∧
      appendixSecondCaseBound
        1 (2 * Real.pi) (8 / Real.sqrt 3) (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) 1 = 2 ∧
      |volterraKernelF 1 (2 * Real.pi) (8 / Real.sqrt 3)
        (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) 0 (1 / 2)| = 45 / 16 ∧
      appendixSecondCaseBound
          1 (2 * Real.pi) (8 / Real.sqrt 3) (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) 1 <
        |volterraKernelF 1 (2 * Real.pi) (8 / Real.sqrt 3)
          (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) 0 (1 / 2)| ∧
      (∀ t z : ℝ, 0 ≤ t → t ≤ z → z ≤ 1 →
        |volterraKernelF 1 (2 * Real.pi) (8 / Real.sqrt 3)
          (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) t z| ≤
          explicitKernelBound
            1 (2 * Real.pi) (8 / Real.sqrt 3) (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) 1) := by
  have hq : (1 : ℝ) ≠ 0 := one_ne_zero
  have ha : qcdParamA 3 ≠ 0 := qcdParamA_ne_zero (by norm_num)
  have hz₀ : (0 : ℝ) < 1 := zero_lt_one
  have hquad_eq :
      ∀ z ∈ Set.Icc (0 : ℝ) 1,
        (2 * Real.pi) ^ 2 *
          ((1 / (2 * (1 : ℝ))) * qcdParamA 3 * (8 / Real.sqrt 3) +
            (1 / (2 * qcdParamA 3 * (1 : ℝ) ^ 3)) *
              (-(Real.sqrt 3 / Real.pi ^ 2)) * z ^ 2) ^ 2 =
          (4 - 2 * z ^ 2) ^ 2 :=
    fun z _ ↦ erratum3_quad_eq z
  have hquad_gt :
      ∀ z ∈ Set.Icc (0 : ℝ) 1,
        1 < (2 * Real.pi) ^ 2 *
          ((1 / (2 * (1 : ℝ))) * qcdParamA 3 * (8 / Real.sqrt 3) +
            (1 / (2 * qcdParamA 3 * (1 : ℝ) ^ 3)) *
              (-(Real.sqrt 3 / Real.pi ^ 2)) * z ^ 2) ^ 2 := by
    intro z hz
    rw [erratum3_quad_eq z]
    have hz_sq : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    have hbase : 2 ≤ 4 - 2 * z ^ 2 := by linarith
    have hsq : 4 ≤ (4 - 2 * z ^ 2) ^ 2 := by nlinarith
    linarith
  have hbound2 :
      appendixSecondCaseBound
        1 (2 * Real.pi) (8 / Real.sqrt 3) (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) 1 = 2 := by
    rw [appendixSecondCaseBound_apply, mul_assoc, erratum3_quad_eq 1]
    norm_num
  have hkern :
      |volterraKernelF 1 (2 * Real.pi) (8 / Real.sqrt 3)
        (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) 0 (1 / 2)| = 45 / 16 :=
    erratum3_kernel_eval
  have hlt :
      appendixSecondCaseBound
          1 (2 * Real.pi) (8 / Real.sqrt 3) (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) 1 <
        |volterraKernelF 1 (2 * Real.pi) (8 / Real.sqrt 3)
          (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) 0 (1 / 2)| := by
    rw [hbound2, hkern]
    norm_num
  have hexp :
      ∀ t z : ℝ, 0 ≤ t → t ≤ z → z ≤ 1 →
        |volterraKernelF 1 (2 * Real.pi) (8 / Real.sqrt 3)
          (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) t z| ≤
          explicitKernelBound
            1 (2 * Real.pi) (8 / Real.sqrt 3) (-(Real.sqrt 3 / Real.pi ^ 2)) (qcdParamA 3) 1 :=
    fun t z ht htz hz ↦ abs_volterraKernelF_le_explicitKernelBound hq ha hz₀ ht htz hz
  exact ⟨hq, ha, hz₀, qcdCouplingSq_three, hquad_eq, hquad_gt, hbound2, hkern, hlt, hexp⟩

end Papers.arxiv_2605_03070
