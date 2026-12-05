module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ata Keskin, "Comparative Evaluation of SDP,
   SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow",
   arXiv:2602.14136, https://arxiv.org/abs/2602.14136v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2602_14136.JabrSOCP

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Quadratic Convex (QC) Relaxation, Trigonometric/McCormick Envelopes, and QMC Sampling

This module formalizes under standard Lean axioms the Quadratic Convex (QC) relaxation of
market-based AC optimal power flow (ACOPF), its four convex envelopes (sine, cosine, quadratic, and
bilinear McCormick), convexity and the `ACOPF → QC → Jabr` relaxation hierarchy, strict tightening
over Jabr's SOCP relaxation, and global/local quasi-Monte Carlo (QMC) phase-angle bound estimation
with its Jabr fallback and finite-sample strict-approximation theorem, following Ata Keskin,
*Comparative Evaluation of SDP, SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC
Optimal Power Flow* (`arXiv:2602.14136v1`).

## Main declarations

- `Papers.arxiv_2602_14136.qcMaxAbs`, `Papers.arxiv_2602_14136.InSinEnvelope`,
  `Papers.arxiv_2602_14136.InCosEnvelope`, `Papers.arxiv_2602_14136.InSqEnvelope`,
  `Papers.arxiv_2602_14136.InMcCormickEnvelope`, `Papers.arxiv_2602_14136.convex_inSinEnvelope`,
  `Papers.arxiv_2602_14136.convex_inCosEnvelope`, `Papers.arxiv_2602_14136.convex_inSqEnvelope`,
  `Papers.arxiv_2602_14136.convex_inMcCormickEnvelope`,
  `Papers.arxiv_2602_14136.inSqEnvelope_sq`, `Papers.arxiv_2602_14136.inMcCormickEnvelope_mul`,
  `Papers.arxiv_2602_14136.inCosEnvelope_cos`, `Papers.arxiv_2602_14136.inSinEnvelope_sin`:
  the four QC convex envelopes, unconditional convexity, and exact nonlinear graph containment.
- `Papers.arxiv_2602_14136.QCAngleTrigBounds`, `Papers.arxiv_2602_14136.IsAdmissibleQCBounds`,
  `Papers.arxiv_2602_14136.QCVariables`, `Papers.arxiv_2602_14136.IsQCRelaxationFeasible`,
  `Papers.arxiv_2602_14136.IsQCRelaxationFeasible.isJabrSOCPFeasible`,
  `Papers.arxiv_2602_14136.convex_isQCRelaxationFeasible`,
  `Papers.arxiv_2602_14136.convex_marketQCRelaxation`, `Papers.arxiv_2602_14136.qcLiftPolar`,
  `Papers.arxiv_2602_14136.IsConservativeACOPFFeasible.isQCRelaxationFeasible`,
  `Papers.arxiv_2602_14136.exists_isJabrSOCPFeasible_not_qcLiftable`: full QC relaxation system,
  convexity, `ACOPF → QC → Jabr` inclusion chain, and strictness of `QC ⊂ Jabr` on meshed networks.
- `Papers.arxiv_2602_14136.qmcGlobalMag`, `Papers.arxiv_2602_14136.qmcGlobalAngle`,
  `Papers.arxiv_2602_14136.qmcWrappedAngleDiff`,
  `Papers.arxiv_2602_14136.IsQMCSampleThermalFeasible`,
  `Papers.arxiv_2602_14136.qmcEmpiricalBounds`, `Papers.arxiv_2602_14136.qmcLocalMag`,
  `Papers.arxiv_2602_14136.qmcLocalAngle`, `Papers.arxiv_2602_14136.qmcLocalWithJabrFallback`,
  `Papers.arxiv_2602_14136.qmcEmpiricalBounds_not_strict_relaxation`,
  `Papers.arxiv_2602_14136.exists_finite_qmc_strict_approximation`: global and local QMC sampling,
  `arctan(tan(·))` wrapping, empirical bound extraction, monotonicity, Jabr fallback, and proof
  that finite-sample QMC bounds form a strict approximation rather than a valid relaxation.

## Source correspondence

- Section 4.6 (`Quadratic Convex (QC) Relaxation`, lines 663–815):
  - Polar-coupling variables (`\label{qc_c_vwt_def}`–`\label{qc_derived_2}`, lines 670–682):
    `QCVariables`, `qcLiftPolar`.
  - Convex envelopes (`\label{sin_envelope}`–`\label{mccormick_envelope}`, lines 685–729):
    `qcMaxAbs`, `InSinEnvelope`, `InCosEnvelope`, `InSqEnvelope`, `InMcCormickEnvelope`,
    `convex_inSinEnvelope`, `convex_inCosEnvelope`, `convex_inSqEnvelope`,
    `convex_inMcCormickEnvelope`, `inSinEnvelope_sin`, `inCosEnvelope_cos`, `inSqEnvelope_sq`,
    `inMcCormickEnvelope_mul`.
  - Power-flow constraints and hierarchy (`\label{qc_envelope_constraints0}`–`\label{qc_jabr_copy}`,
    lines 732–757): `QCAngleTrigBounds`, `IsAdmissibleQCBounds`, `IsQCRelaxationFeasible`,
    `IsQCRelaxationFeasible.isJabrSOCPFeasible`, `convex_isQCRelaxationFeasible`,
    `IsConservativeACOPFFeasible.isQCRelaxationFeasible`,
    `exists_isJabrSOCPFeasible_not_qcLiftable`.
  - Practical QMC bounds and strict approximation (lines 759–815): `qmcGlobalMag`,
    `qmcGlobalAngle`, `qmcWrappedAngleDiff`, `IsQMCSampleThermalFeasible`, `qmcEmpiricalBounds`,
    `qmcLocalMag`, `qmcLocalAngle`, `qmcLocalWithJabrFallback`,
    `qmcEmpiricalBounds_not_strict_relaxation`, `exists_finite_qmc_strict_approximation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14136

/-! ### 1. The Four QC Convex Envelopes, Convexity, and Nonlinear Graph Containment -/

section Envelopes

/-- Symmetric half-interval magnitude bound `x_M = max(|x_L|, |x_U|)` governing the trigonometric
convex envelopes over `[x_L, x_U]`. -/
noncomputable def qcMaxAbs (xL xU : ℝ) : ℝ := max |xL| |xU|
/-- Definitional expansion of `qcMaxAbs`. -/
lemma qcMaxAbs_def (xL xU : ℝ) : qcMaxAbs xL xU = max |xL| |xU| := rfl
/-- Pointwise evaluation of `qcMaxAbs`. -/
@[simp, grind =] lemma qcMaxAbs_apply (xL xU : ℝ) : qcMaxAbs xL xU = max |xL| |xU| := rfl
/-- `qcMaxAbs xL xU` is nonnegative for all real endpoints `xL, xU`. -/
theorem qcMaxAbs_nonneg (xL xU : ℝ) : 0 ≤ qcMaxAbs xL xU :=
  (abs_nonneg xL).trans (le_max_left _ _)
/-- Symmetry `qcMaxAbs xL xU = qcMaxAbs xU xL` with respect to interval endpoint swap. -/
theorem qcMaxAbs_symm (xL xU : ℝ) : qcMaxAbs xL xU = qcMaxAbs xU xL := max_comm |xL| |xU|
/-- Every `x ∈ [xL, xU]` satisfies `|x| ≤ qcMaxAbs xL xU`. -/
theorem abs_le_qcMaxAbs_of_mem {xL xU x : ℝ} (hxL : xL ≤ x) (hxU : x ≤ xU) :
    |x| ≤ qcMaxAbs xL xU := by
  rw [qcMaxAbs_def]
  exact abs_le.mpr ⟨by linarith [neg_abs_le xL, le_max_left |xL| |xU|],
    by linarith [le_abs_self xU, le_max_right |xL| |xU|]⟩
/-- Monotonicity of `qcMaxAbs` under interval widening `[xL₁, xU₁] ⊆ [xL₂, xU₂]` when
`xL₁ ≤ xU₁`. -/
theorem qcMaxAbs_mono {xL₁ xU₁ xL₂ xU₂ : ℝ} (hL : xL₂ ≤ xL₁) (hU : xU₁ ≤ xU₂)
    (hvalid : xL₁ ≤ xU₁) : qcMaxAbs xL₁ xU₁ ≤ qcMaxAbs xL₂ xU₂ :=
  max_le (abs_le_qcMaxAbs_of_mem hL (hvalid.trans hU))
    (abs_le_qcMaxAbs_of_mem (hL.trans hvalid) hU)

/-- Coffrin–Hijazi linear tangent convex envelope `z ∈ ⟨x; [x_L, x_U]⟩^{sin}` of `sin x` over
`x ∈ [x_L, x_U]` with symmetric half-bound `x_M = qcMaxAbs xL xU`. -/
def InSinEnvelope (xL xU x z : ℝ) : Prop :=
  (xL ≤ x ∧ x ≤ xU) ∧
    z ≤ Real.cos (qcMaxAbs xL xU / 2) * (x - qcMaxAbs xL xU / 2) + Real.sin (qcMaxAbs xL xU / 2) ∧
    Real.cos (qcMaxAbs xL xU / 2) * (x + qcMaxAbs xL xU / 2) - Real.sin (qcMaxAbs xL xU / 2) ≤ z
/-- Definitional expansion of `InSinEnvelope`. -/
lemma inSinEnvelope_def (xL xU x z : ℝ) :
    InSinEnvelope xL xU x z ↔ (xL ≤ x ∧ x ≤ xU) ∧
      z ≤ Real.cos (qcMaxAbs xL xU / 2) * (x - qcMaxAbs xL xU / 2) +
          Real.sin (qcMaxAbs xL xU / 2) ∧
      Real.cos (qcMaxAbs xL xU / 2) * (x + qcMaxAbs xL xU / 2) -
          Real.sin (qcMaxAbs xL xU / 2) ≤ z := Iff.rfl
/-- Equivalence characterization of `InSinEnvelope`. -/
@[simp, grind =] lemma inSinEnvelope_iff {xL xU x z : ℝ} :
    InSinEnvelope xL xU x z ↔ (xL ≤ x ∧ x ≤ xU) ∧
      z ≤ Real.cos (qcMaxAbs xL xU / 2) * (x - qcMaxAbs xL xU / 2) +
          Real.sin (qcMaxAbs xL xU / 2) ∧
      Real.cos (qcMaxAbs xL xU / 2) * (x + qcMaxAbs xL xU / 2) -
          Real.sin (qcMaxAbs xL xU / 2) ≤ z := Iff.rfl

/-- Quadratic-upper / secant-lower convex envelope `z ∈ ⟨x; [x_L, x_U]⟩^{cos}` of `cos x` over
`x ∈ [x_L, x_U]` with `x_M = qcMaxAbs xL xU`. Including `x ∈ [x_L, x_U]` ensures singleton
intervals `x_L = x_U` collapse cleanly to `x = x_L ∧ z = cos x_L`. -/
def InCosEnvelope (xL xU x z : ℝ) : Prop :=
  (xL ≤ x ∧ x ≤ xU) ∧
    z ≤ 1 - ((1 - Real.cos (qcMaxAbs xL xU)) / (qcMaxAbs xL xU) ^ 2) * x ^ 2 ∧
    ((Real.cos xL - Real.cos xU) / (xL - xU)) * (x - xL) + Real.cos xL ≤ z
/-- Definitional expansion of `InCosEnvelope`. -/
lemma inCosEnvelope_def (xL xU x z : ℝ) :
    InCosEnvelope xL xU x z ↔ (xL ≤ x ∧ x ≤ xU) ∧
      z ≤ 1 - ((1 - Real.cos (qcMaxAbs xL xU)) / (qcMaxAbs xL xU) ^ 2) * x ^ 2 ∧
      ((Real.cos xL - Real.cos xU) / (xL - xU)) * (x - xL) + Real.cos xL ≤ z := Iff.rfl
/-- Equivalence characterization of `InCosEnvelope`. -/
@[simp, grind =] lemma inCosEnvelope_iff {xL xU x z : ℝ} :
    InCosEnvelope xL xU x z ↔ (xL ≤ x ∧ x ≤ xU) ∧
      z ≤ 1 - ((1 - Real.cos (qcMaxAbs xL xU)) / (qcMaxAbs xL xU) ^ 2) * x ^ 2 ∧
      ((Real.cos xL - Real.cos xU) / (xL - xU)) * (x - xL) + Real.cos xL ≤ z := Iff.rfl

/-- Secant-upper / parabola-lower convex envelope `z ∈ ⟨x; [x_L, x_U]⟩^{sq}` of `x²` over
`x ∈ [x_L, x_U]`. -/
def InSqEnvelope (xL xU x z : ℝ) : Prop :=
  (xL ≤ x ∧ x ≤ xU) ∧ z ≤ (xL + xU) * x - xL * xU ∧ x ^ 2 ≤ z
/-- Definitional expansion of `InSqEnvelope`. -/
lemma inSqEnvelope_def (xL xU x z : ℝ) :
    InSqEnvelope xL xU x z ↔ (xL ≤ x ∧ x ≤ xU) ∧ z ≤ (xL + xU) * x - xL * xU ∧ x ^ 2 ≤ z := Iff.rfl
/-- Equivalence characterization of `InSqEnvelope`. -/
@[simp, grind =] lemma inSqEnvelope_iff {xL xU x z : ℝ} :
    InSqEnvelope xL xU x z ↔ (xL ≤ x ∧ x ≤ xU) ∧ z ≤ (xL + xU) * x - xL * xU ∧ x ^ 2 ≤ z := Iff.rfl

/-- Polyhedral McCormick convex envelope `z ∈ ⟨x, y; [x_L, x_U], [y_L, y_U]⟩^{mc}` of the bilinear
product `z = x y` over `(x, y) ∈ [x_L, x_U] × [y_L, y_U]`. -/
def InMcCormickEnvelope (xL xU yL yU x y z : ℝ) : Prop :=
  (xL ≤ x ∧ x ≤ xU) ∧ (yL ≤ y ∧ y ≤ yU) ∧
    xL * y + yL * x - xL * yL ≤ z ∧ xU * y + yU * x - xU * yU ≤ z ∧
    z ≤ xL * y + yU * x - xL * yU ∧ z ≤ xU * y + yL * x - xU * yL
/-- Definitional expansion of `InMcCormickEnvelope`. -/
lemma inMcCormickEnvelope_def (xL xU yL yU x y z : ℝ) :
    InMcCormickEnvelope xL xU yL yU x y z ↔ (xL ≤ x ∧ x ≤ xU) ∧ (yL ≤ y ∧ y ≤ yU) ∧
      xL * y + yL * x - xL * yL ≤ z ∧ xU * y + yU * x - xU * yU ≤ z ∧
      z ≤ xL * y + yU * x - xL * yU ∧ z ≤ xU * y + yL * x - xU * yL := Iff.rfl
/-- Equivalence characterization of `InMcCormickEnvelope`. -/
@[simp, grind =] lemma inMcCormickEnvelope_iff {xL xU yL yU x y z : ℝ} :
    InMcCormickEnvelope xL xU yL yU x y z ↔ (xL ≤ x ∧ x ≤ xU) ∧ (yL ≤ y ∧ y ≤ yU) ∧
      xL * y + yL * x - xL * yL ≤ z ∧ xU * y + yU * x - xU * yU ≤ z ∧
      z ≤ xL * y + yU * x - xL * yU ∧ z ≤ xU * y + yL * x - xU * yL := Iff.rfl

private lemma mem_Icc_convex_comb {xL xU x₁ x₂ a b : ℝ} (hx₁ : xL ≤ x₁ ∧ x₁ ≤ xU)
    (hx₂ : xL ≤ x₂ ∧ x₂ ≤ xU) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    xL ≤ a * x₁ + b * x₂ ∧ a * x₁ + b * x₂ ≤ xU :=
  ⟨by linarith [mul_le_mul_of_nonneg_left hx₁.1 ha, mul_le_mul_of_nonneg_left hx₂.1 hb,
      (by linear_combination xL * hab : a * xL + b * xL = xL)],
   by linarith [mul_le_mul_of_nonneg_left hx₁.2 ha, mul_le_mul_of_nonneg_left hx₂.2 hb,
      (by linear_combination xU * hab : a * xU + b * xU = xU)]⟩

private lemma sq_convex_comb (x₁ x₂ : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x₁ + b * x₂) ^ 2 ≤ a * x₁ ^ 2 + b * x₂ ^ 2 := by
  have hdiff : a * x₁ ^ 2 + b * x₂ ^ 2 - (a * x₁ + b * x₂) ^ 2 =
      a * b * (x₁ - x₂) ^ 2 - (a + b - 1) * (a * x₁ ^ 2 + b * x₂ ^ 2) := by ring
  rw [hab, sub_self, zero_mul, sub_zero] at hdiff
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x₁ - x₂))]

private lemma affine_bilinear_comb (cx cy c₀ x₁ y₁ x₂ y₂ a b : ℝ) (hab : a + b = 1) :
    a * (cx * y₁ + cy * x₁ - c₀) + b * (cx * y₂ + cy * x₂ - c₀) =
      cx * (a * y₁ + b * y₂) + cy * (a * x₁ + b * x₂) - c₀ := by linear_combination -c₀ * hab

/-- Unconditional convexity of the sine envelope `{p : ℝ × ℝ | InSinEnvelope xL xU p.1 p.2}`. -/
theorem convex_inSinEnvelope (xL xU : ℝ) :
    Convex ℝ {p : ℝ × ℝ | InSinEnvelope xL xU p.1 p.2} := by
  rintro ⟨x₁, z₁⟩ ⟨hx₁, hu₁, hl₁⟩ ⟨x₂, z₂⟩ ⟨hx₂, hu₂, hl₂⟩ a b ha hb hab
  set xM := qcMaxAbs xL xU; set c := Real.cos (xM / 2); set s := Real.sin (xM / 2)
  refine ⟨mem_Icc_convex_comb hx₁ hx₂ ha hb hab, ?_, ?_⟩
  · change a * z₁ + b * z₂ ≤ c * ((a * x₁ + b * x₂) - xM / 2) + s
    have hlin : a * (c * (x₁ - xM / 2) + s) + b * (c * (x₂ - xM / 2) + s) =
        c * ((a * x₁ + b * x₂) - xM / 2) + s := by linear_combination (s - c * (xM / 2)) * hab
    linarith [mul_le_mul_of_nonneg_left hu₁ ha, mul_le_mul_of_nonneg_left hu₂ hb]
  · change c * ((a * x₁ + b * x₂) + xM / 2) - s ≤ a * z₁ + b * z₂
    have hlin : a * (c * (x₁ + xM / 2) - s) + b * (c * (x₂ + xM / 2) - s) =
        c * ((a * x₁ + b * x₂) + xM / 2) - s := by linear_combination (c * (xM / 2) - s) * hab
    linarith [mul_le_mul_of_nonneg_left hl₁ ha, mul_le_mul_of_nonneg_left hl₂ hb]

/-- Unconditional convexity of the cosine envelope `{p : ℝ × ℝ | InCosEnvelope xL xU p.1 p.2}`. -/
theorem convex_inCosEnvelope (xL xU : ℝ) :
    Convex ℝ {p : ℝ × ℝ | InCosEnvelope xL xU p.1 p.2} := by
  rintro ⟨x₁, z₁⟩ ⟨hx₁, hu₁, hl₁⟩ ⟨x₂, z₂⟩ ⟨hx₂, hu₂, hl₂⟩ a b ha hb hab
  set xM := qcMaxAbs xL xU; set k := (1 - Real.cos xM) / xM ^ 2
  set m := (Real.cos xL - Real.cos xU) / (xL - xU)
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr (Real.cos_le_one xM)) (sq_nonneg xM)
  refine ⟨mem_Icc_convex_comb hx₁ hx₂ ha hb hab, ?_, ?_⟩
  · change a * z₁ + b * z₂ ≤ 1 - k * (a * x₁ + b * x₂) ^ 2
    have hsq := mul_le_mul_of_nonneg_left (sq_convex_comb x₁ x₂ ha hb hab) hk
    have hone : a * 1 + b * 1 = 1 := by linear_combination hab
    linarith [mul_le_mul_of_nonneg_left hu₁ ha, mul_le_mul_of_nonneg_left hu₂ hb]
  · change m * ((a * x₁ + b * x₂) - xL) + Real.cos xL ≤ a * z₁ + b * z₂
    have hlin : a * (m * (x₁ - xL) + Real.cos xL) + b * (m * (x₂ - xL) + Real.cos xL) =
        m * ((a * x₁ + b * x₂) - xL) + Real.cos xL := by
      linear_combination (Real.cos xL - m * xL) * hab
    linarith [mul_le_mul_of_nonneg_left hl₁ ha, mul_le_mul_of_nonneg_left hl₂ hb]

/-- Unconditional convexity of the quadratic envelope `{p : ℝ × ℝ | InSqEnvelope xL xU p.1 p.2}`. -/
theorem convex_inSqEnvelope (xL xU : ℝ) :
    Convex ℝ {p : ℝ × ℝ | InSqEnvelope xL xU p.1 p.2} := by
  rintro ⟨x₁, z₁⟩ ⟨hx₁, hu₁, hl₁⟩ ⟨x₂, z₂⟩ ⟨hx₂, hu₂, hl₂⟩ a b ha hb hab
  refine ⟨mem_Icc_convex_comb hx₁ hx₂ ha hb hab, ?_, ?_⟩
  · change a * z₁ + b * z₂ ≤ (xL + xU) * (a * x₁ + b * x₂) - xL * xU
    linarith [affine_bilinear_comb 0 (xL + xU) (xL * xU) x₁ 0 x₂ 0 a b hab,
      mul_le_mul_of_nonneg_left hu₁ ha, mul_le_mul_of_nonneg_left hu₂ hb]
  · change (a * x₁ + b * x₂) ^ 2 ≤ a * z₁ + b * z₂
    linarith [sq_convex_comb x₁ x₂ ha hb hab, mul_le_mul_of_nonneg_left hl₁ ha,
      mul_le_mul_of_nonneg_left hl₂ hb]

/-- Unconditional convexity of the McCormick bilinear envelope
`{p : ℝ × ℝ × ℝ | InMcCormickEnvelope xL xU yL yU p.1 p.2.1 p.2.2}` for all `xL, xU, yL, yU : ℝ`. -/
theorem convex_inMcCormickEnvelope (xL xU yL yU : ℝ) :
    Convex ℝ {p : ℝ × ℝ × ℝ | InMcCormickEnvelope xL xU yL yU p.1 p.2.1 p.2.2} := by
  rintro ⟨x₁, y₁, z₁⟩ ⟨hx₁, hy₁, hl1₁, hl2₁, hu1₁, hu2₁⟩
    ⟨x₂, y₂, z₂⟩ ⟨hx₂, hy₂, hl1₂, hl2₂, hu1₂, hu2₂⟩ a b ha hb hab
  refine ⟨mem_Icc_convex_comb hx₁ hx₂ ha hb hab, mem_Icc_convex_comb hy₁ hy₂ ha hb hab,
    ?_, ?_, ?_, ?_⟩
  · change xL * (a * y₁ + b * y₂) + yL * (a * x₁ + b * x₂) - xL * yL ≤ a * z₁ + b * z₂
    linarith [affine_bilinear_comb xL yL (xL * yL) x₁ y₁ x₂ y₂ a b hab,
      mul_le_mul_of_nonneg_left hl1₁ ha, mul_le_mul_of_nonneg_left hl1₂ hb]
  · change xU * (a * y₁ + b * y₂) + yU * (a * x₁ + b * x₂) - xU * yU ≤ a * z₁ + b * z₂
    linarith [affine_bilinear_comb xU yU (xU * yU) x₁ y₁ x₂ y₂ a b hab,
      mul_le_mul_of_nonneg_left hl2₁ ha, mul_le_mul_of_nonneg_left hl2₂ hb]
  · change a * z₁ + b * z₂ ≤ xL * (a * y₁ + b * y₂) + yU * (a * x₁ + b * x₂) - xL * yU
    linarith [affine_bilinear_comb xL yU (xL * yU) x₁ y₁ x₂ y₂ a b hab,
      mul_le_mul_of_nonneg_left hu1₁ ha, mul_le_mul_of_nonneg_left hu1₂ hb]
  · change a * z₁ + b * z₂ ≤ xU * (a * y₁ + b * y₂) + yL * (a * x₁ + b * x₂) - xU * yL
    linarith [affine_bilinear_comb xU yL (xU * yL) x₁ y₁ x₂ y₂ a b hab,
      mul_le_mul_of_nonneg_left hu2₁ ha, mul_le_mul_of_nonneg_left hu2₂ hb]

/-- Graph containment for `InSqEnvelope`: for `x ∈ [xL, xU]`, `(x, x²) ∈ InSqEnvelope xL xU`. -/
theorem inSqEnvelope_sq {xL xU x : ℝ} (hx : xL ≤ x ∧ x ≤ xU) : InSqEnvelope xL xU x (x ^ 2) :=
  ⟨hx, by linarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)], le_rfl⟩
/-- Left-endpoint exactness of `InSqEnvelope` when `xL ≤ xU`: at `x = xL`, `z = xL²`. -/
@[grind =] theorem inSqEnvelope_eq_left {xL xU : ℝ} (hLU : xL ≤ xU) (z : ℝ) :
    InSqEnvelope xL xU xL z ↔ z = xL ^ 2 := by
  rw [inSqEnvelope_iff]
  exact ⟨fun ⟨_, hu, hl⟩ ↦ by linarith, fun h ↦ h ▸ ⟨⟨le_rfl, hLU⟩, by linarith, le_rfl⟩⟩
/-- Right-endpoint exactness of `InSqEnvelope` when `xL ≤ xU`: at `x = xU`, `z = xU²`. -/
@[grind =] theorem inSqEnvelope_eq_right {xL xU : ℝ} (hLU : xL ≤ xU) (z : ℝ) :
    InSqEnvelope xL xU xU z ↔ z = xU ^ 2 := by
  rw [inSqEnvelope_iff]
  exact ⟨fun ⟨_, hu, hl⟩ ↦ by linarith, fun h ↦ h ▸ ⟨⟨hLU, le_rfl⟩, by linarith, le_rfl⟩⟩
/-- Interval monotonicity of `InSqEnvelope` when `xL₂ ≤ xL₁` and `xU₁ ≤ xU₂`. -/
theorem InSqEnvelope.mono {xL₁ xU₁ xL₂ xU₂ x z : ℝ} (hL : xL₂ ≤ xL₁) (hU : xU₁ ≤ xU₂)
    (h : InSqEnvelope xL₁ xU₁ x z) : InSqEnvelope xL₂ xU₂ x z := by
  rcases h with ⟨⟨hxL₁, hxU₁⟩, hu, hl⟩
  have hmul : (x - xL₁) * (xU₁ - x) ≤ (x - xL₂) * (xU₂ - x) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨⟨hL.trans hxL₁, hxU₁.trans hU⟩, by linarith, hl⟩

/-- Graph containment for `InMcCormickEnvelope` on `[xL, xU] × [yL, yU]`. -/
theorem inMcCormickEnvelope_mul {xL xU yL yU x y : ℝ} (hx : xL ≤ x ∧ x ≤ xU)
    (hy : yL ≤ y ∧ y ≤ yU) : InMcCormickEnvelope xL xU yL yU x y (x * y) :=
  ⟨hx, hy, by linarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.1)],
   by linarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)],
   by linarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hy.2)],
   by linarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.1)]⟩
/-- Boundary exactness of `InMcCormickEnvelope`: on any box face, `z = x * y`. -/
theorem InMcCormickEnvelope.eq_mul_of_boundary {xL xU yL yU x y z : ℝ}
    (h : InMcCormickEnvelope xL xU yL yU x y z)
    (hbdy : (x = xL ∨ x = xU) ∨ (y = yL ∨ y = yU)) : z = x * y := by
  rcases h with ⟨_, _, hl1, hl2, hu1, hu2⟩
  rcases hbdy with (rfl | rfl) | (rfl | rfl) <;> linarith
/-- Complete boundary characterization of `InMcCormickEnvelope` on `[xL, xU] × [yL, yU]`. -/
theorem inMcCormickEnvelope_iff_eq_mul_of_boundary {xL xU yL yU x y z : ℝ}
    (hx : xL ≤ x ∧ x ≤ xU) (hy : yL ≤ y ∧ y ≤ yU)
    (hbdy : (x = xL ∨ x = xU) ∨ (y = yL ∨ y = yU)) :
    InMcCormickEnvelope xL xU yL yU x y z ↔ z = x * y :=
  ⟨fun h ↦ h.eq_mul_of_boundary hbdy, fun h ↦ h ▸ inMcCormickEnvelope_mul hx hy⟩
/-- Every point in `InMcCormickEnvelope xL xU yL yU` satisfies `(x, y) ∈ [xL, xU] × [yL, yU]`. -/
theorem InMcCormickEnvelope.mem_bounds {xL xU yL yU x y z : ℝ}
    (h : InMcCormickEnvelope xL xU yL yU x y z) : (xL ≤ x ∧ x ≤ xU) ∧ (yL ≤ y ∧ y ≤ yU) :=
  ⟨h.1, h.2.1⟩
/-- Interval monotonicity of `InMcCormickEnvelope` under box widening
`[xL₁, xU₁] × [yL₁, yU₁] ⊆ [xL₂, xU₂] × [yL₂, yU₂]`. -/
theorem InMcCormickEnvelope.mono {xL₁ xU₁ xL₂ xU₂ yL₁ yU₁ yL₂ yU₂ x y z : ℝ}
    (hxL : xL₂ ≤ xL₁) (hxU : xU₁ ≤ xU₂) (hyL : yL₂ ≤ yL₁) (hyU : yU₁ ≤ yU₂)
    (h : InMcCormickEnvelope xL₁ xU₁ yL₁ yU₁ x y z) :
    InMcCormickEnvelope xL₂ xU₂ yL₂ yU₂ x y z := by
  rcases h with ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩, hl1, hl2, hu1, hu2⟩
  have hm1 : (x - xL₁) * (y - yL₁) ≤ (x - xL₂) * (y - yL₂) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hm2 : (xU₁ - x) * (yU₁ - y) ≤ (xU₂ - x) * (yU₂ - y) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hm3 : (x - xL₁) * (yU₁ - y) ≤ (x - xL₂) * (yU₂ - y) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hm4 : (xU₁ - x) * (y - yL₁) ≤ (xU₂ - x) * (y - yL₂) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨⟨hxL.trans hx₁, hx₂.trans hxU⟩, ⟨hyL.trans hy₁, hy₂.trans hyU⟩,
    by linarith, by linarith, by linarith, by linarith⟩

private lemma one_sub_cos_eq_two_sin_sq_half (t : ℝ) :
    1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
  have h := Real.sin_sq_eq_half_sub (t / 2)
  have h2 : 2 * (t / 2) = t := by ring
  rw [h2] at h; linarith

private lemma cos_le_qc_quad_upper {xM x : ℝ} (hx : |x| ≤ xM) (hxM : xM ≤ Real.pi) :
    Real.cos x ≤ 1 - ((1 - Real.cos xM) / xM ^ 2) * x ^ 2 := by
  have hxM_nn : 0 ≤ xM := (abs_nonneg x).trans hx
  rcases eq_or_lt_of_le hxM_nn with rfl | hxM_pos
  · simp [abs_nonpos_iff.mp hx]
  · set u := |x| / 2; set v := xM / 2
    have hv_pos : 0 < v := by positivity
    have huv : u ≤ v := by dsimp [u, v]; linarith
    have hv_pi : v ≤ Real.pi := by dsimp [v]; linarith [Real.pi_pos]
    set t := u / v
    have ht0 : 0 ≤ t := div_nonneg (by positivity) hv_pos.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hv_pos).mpr huv)
    have hconc := strictConcaveOn_sin_Icc.concaveOn.2
      (⟨le_rfl, Real.pi_pos.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi)
      (⟨hv_pos.le, hv_pi⟩ : v ∈ Set.Icc 0 Real.pi) ht1 ht0 (by ring)
    have htv : t * v = u := div_mul_cancel₀ u hv_pos.ne'
    simp only [Real.sin_zero, smul_eq_mul, mul_zero, zero_add, htv] at hconc
    have hlin : |x| * Real.sin v ≤ xM * Real.sin u := by
      have hm := mul_le_mul_of_nonneg_left hconc (by positivity : 0 ≤ 2 * v)
      have hlhs : 2 * v * (t * Real.sin v) = |x| * Real.sin v := by
        dsimp [t, u, v]; field_simp [hv_pos.ne']
      have hrhs : 2 * v * Real.sin u = xM * Real.sin u := by dsimp [v]; ring
      linarith
    have hsin_v_nn : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi hv_pos.le hv_pi
    have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg x) hsin_v_nn) hlin 2
    have hcos : (1 - Real.cos xM) * x ^ 2 ≤ (1 - Real.cos x) * xM ^ 2 := by
      rw [← Real.cos_abs x, ← sq_abs x, one_sub_cos_eq_two_sin_sq_half xM,
        one_sub_cos_eq_two_sin_sq_half |x|]
      dsimp [u, v] at hsq; linarith
    have hdiv : ((1 - Real.cos xM) / xM ^ 2) * x ^ 2 ≤ 1 - Real.cos x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hxM_pos)]; exact hcos
    linarith

/-- **Cosine Envelope Graph Containment**: for every `[xL, xU] ⊆ [-π / 2, π / 2]` and
`x ∈ [xL, xU]`, `(x, cos x)` lies in `InCosEnvelope xL xU`. -/
theorem inCosEnvelope_cos {xL xU x : ℝ} (hL : -(Real.pi / 2) ≤ xL) (hxL : xL ≤ x)
    (hxU : x ≤ xU) (hU : xU ≤ Real.pi / 2) : InCosEnvelope xL xU x (Real.cos x) := by
  have hxM_le : qcMaxAbs xL xU ≤ Real.pi := by
    rw [qcMaxAbs_def]
    have h1 : |xL| ≤ Real.pi / 2 := abs_le.mpr ⟨hL, (hxL.trans hxU).trans hU⟩
    have h2 : |xU| ≤ Real.pi / 2 := abs_le.mpr ⟨hL.trans (hxL.trans hxU), hU⟩
    exact (max_le h1 h2).trans (by linarith [Real.pi_pos])
  refine ⟨⟨hxL, hxU⟩, cos_le_qc_quad_upper (abs_le_qcMaxAbs_of_mem hxL hxU) hxM_le, ?_⟩
  rcases eq_or_lt_of_le (hxL.trans hxU) with hLU_eq | hLU_lt
  · simp [le_antisymm (hxU.trans hLU_eq.symm.le) hxL]
  · have hsub_pos : 0 < xU - xL := sub_pos.mpr hLU_lt
    have hsub_ne : xL - xU ≠ 0 := sub_ne_zero.mpr hLU_lt.ne
    set t := (x - xL) / (xU - xL)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxL) hsub_pos.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hsub_pos).mpr (by linarith))
    have hconc := strictConcaveOn_cos_Icc.concaveOn.2
      ⟨hL, (hxL.trans hxU).trans hU⟩ ⟨hL.trans (hxL.trans hxU), hU⟩ ht1 ht0 (by ring)
    have hcomb : (1 - t) * xL + t * xU = x := by dsimp [t]; field_simp [hsub_pos.ne']; ring
    simp only [smul_eq_mul, hcomb] at hconc
    have hsec : ((Real.cos xL - Real.cos xU) / (xL - xU)) * (x - xL) + Real.cos xL =
        (1 - t) * Real.cos xL + t * Real.cos xU := by
      dsimp [t]; field_simp [hsub_pos.ne', hsub_ne]; ring
    linarith

/-- Singleton-interval exactness of `InCosEnvelope`: at `xL = xU = a`, `(x, z)` lies in
`InCosEnvelope a a` if and only if `x = a` and `z = cos a`. -/
theorem inCosEnvelope_singleton_iff (a x z : ℝ) :
    InCosEnvelope a a x z ↔ x = a ∧ z = Real.cos a := by
  rw [inCosEnvelope_iff]
  constructor
  · rintro ⟨⟨hxL, hxU⟩, hu, hl⟩
    have hax : a = x := le_antisymm hxL hxU
    subst hax
    have hM : qcMaxAbs a a = |a| := max_self |a|
    rw [hM] at hu
    simp only [sub_self, mul_zero, zero_add] at hl
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [abs_zero, Real.cos_zero, sub_self, sq, zero_mul, div_zero] at hu hl
      rw [Real.cos_zero]; exact ⟨rfl, by linarith⟩
    · rw [Real.cos_abs, sq_abs, div_mul_cancel₀ _ (pow_ne_zero 2 ha)] at hu
      exact ⟨rfl, le_antisymm (by linarith) hl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨le_rfl, le_rfl⟩, ?_, by simp⟩
    have hM : qcMaxAbs x x = |x| := max_self |x|
    rw [hM]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Real.cos_abs, sq_abs, div_mul_cancel₀ _ (pow_ne_zero 2 hx)]; linarith

/-- Zero-angle exactness of the `InCosEnvelope` quadratic upper bound (`1 = cos 0`). -/
theorem inCosEnvelope_zero_upper (xL xU : ℝ) :
    1 - ((1 - Real.cos (qcMaxAbs xL xU)) / (qcMaxAbs xL xU) ^ 2) * (0 : ℝ) ^ 2 = Real.cos 0 := by
  simp

private lemma sin_envelope_endpoint_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha_pi : a ≤ Real.pi / 2) :
    0 ≤ Real.cos a * (-2 * a - a) + Real.sin a - Real.sin (-2 * a) := by
  rcases eq_or_lt_of_le ha_pi with rfl | ha_lt
  · have h2 : -2 * (Real.pi / 2) = -Real.pi := by ring
    rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_neg, Real.sin_pi]; norm_num
  · let h : ℝ → ℝ := fun t ↦ Real.sin t / Real.cos t + 2 * Real.sin t - 3 * t
    have hcos_pos : ∀ t ∈ Set.Icc 0 a, 0 < Real.cos t := fun t ht ↦
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], lt_of_le_of_lt ht.2 ha_lt⟩
    have hderiv : ∀ t ∈ Set.Icc 0 a,
        HasDerivAt h (1 / Real.cos t ^ 2 + 2 * Real.cos t - 3) t := fun t ht ↦ by
      have hc_ne : Real.cos t ≠ 0 := (hcos_pos t ht).ne'
      have hdiv := (Real.hasDerivAt_sin t).div (Real.hasDerivAt_cos t) hc_ne
      have hdiv_eq : (Real.cos t * Real.cos t - Real.sin t * -Real.sin t) / Real.cos t ^ 2 =
          1 / Real.cos t ^ 2 := by
        have h1 : Real.cos t * Real.cos t - Real.sin t * -Real.sin t =
            Real.cos t ^ 2 + Real.sin t ^ 2 := by ring
        rw [h1, Real.cos_sq_add_sin_sq]
      rw [hdiv_eq] at hdiv
      have h3t : HasDerivAt (fun x : ℝ ↦ 3 * x) 3 t := by
        simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
      exact (hdiv.add ((Real.hasDerivAt_sin t).const_mul 2)).sub h3t
    have hcont : ContinuousOn h (Set.Icc 0 a) := fun t ht ↦
      (hderiv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ h (interior (Set.Icc 0 a)) := fun t ht ↦
      (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hderiv_nn : ∀ t ∈ interior (Set.Icc 0 a), 0 ≤ deriv h t := fun t ht ↦ by
      have ht_mem : t ∈ Set.Icc 0 a := interior_subset ht
      have hc_pos : 0 < Real.cos t := hcos_pos t ht_mem
      rw [(hderiv t ht_mem).deriv]
      have hfac : 1 / Real.cos t ^ 2 + 2 * Real.cos t - 3 =
          (1 - Real.cos t) ^ 2 * (1 + 2 * Real.cos t) / Real.cos t ^ 2 := by
        field_simp [hc_pos.ne']; ring
      rw [hfac]; exact div_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (sq_nonneg _)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hcont hdiff hderiv_nn
    have hh0 : h 0 = 0 := by simp [h]
    have hha : 0 ≤ h a := hh0 ▸ hmono ⟨le_rfl, ha0⟩ ⟨ha0, le_rfl⟩ ha0
    have hc_a : 0 < Real.cos a := hcos_pos a ⟨ha0, le_rfl⟩
    have hmul := mul_nonneg hc_a.le hha
    have heq : Real.cos a * h a =
        Real.cos a * (-2 * a - a) + Real.sin a - Real.sin (-2 * a) := by
      have h2a : Real.sin (-2 * a) = -(2 * Real.sin a * Real.cos a) := by
        have hn : -2 * a = -(2 * a) := by ring
        rw [hn, Real.sin_neg, Real.sin_two_mul]
      dsimp [h]; rw [h2a]; field_simp [hc_a.ne']; ring
    rwa [heq] at hmul

private lemma sin_le_qc_tangent_upper {a y : ℝ} (ha0 : 0 ≤ a) (ha_pi : a ≤ Real.pi / 2)
    (hyL : -2 * a ≤ y) (hyU : y ≤ 2 * a) :
    Real.sin y ≤ Real.cos a * (y - a) + Real.sin a := by
  let g : ℝ → ℝ := fun t ↦ Real.cos a * (t - a) + Real.sin a - Real.sin t
  suffices hgy : 0 ≤ g y by dsimp [g] at hgy; linarith
  have hderiv : ∀ t : ℝ, HasDerivAt g (Real.cos a - Real.cos t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.cos a * (x - a) + Real.sin a) (Real.cos a) t := by
      simpa using (((hasDerivAt_id t).sub_const a).const_mul (Real.cos a)).add_const (Real.sin a)
    exact h1.sub (Real.hasDerivAt_sin t)
  have hdiff_all : Differentiable ℝ g := fun t ↦ (hderiv t).differentiableAt
  have hga : g a = 0 := by simp [g]
  rcases le_total a y with hay | hya
  · have hmono : MonotoneOn g (Set.Icc a (2 * a)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a (2 * a))
        hdiff_all.continuous.continuousOn hdiff_all.differentiableOn fun t ht ↦ ?_
      have ht_mem : t ∈ Set.Icc a (2 * a) := interior_subset ht
      rw [(hderiv t).deriv]
      have hcos : Real.cos t ≤ Real.cos a :=
        Real.antitoneOn_cos ⟨ha0, by linarith⟩
          ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩ ht_mem.1
      linarith
    exact hga ▸ hmono ⟨le_rfl, by linarith⟩ ⟨hay, hyU⟩ hay
  · rcases le_total (-a) y with hnay | hyna
    · have hanti : AntitoneOn g (Set.Icc (-a) a) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-a) a)
          hdiff_all.continuous.continuousOn hdiff_all.differentiableOn fun t ht ↦ ?_
        have ht_mem : t ∈ Set.Icc (-a) a := interior_subset ht
        rw [(hderiv t).deriv, ← Real.cos_abs t]
        have habs : |t| ≤ a := abs_le.mpr ⟨ht_mem.1, ht_mem.2⟩
        have hcos : Real.cos a ≤ Real.cos |t| :=
          Real.antitoneOn_cos ⟨abs_nonneg t, by linarith⟩ ⟨ha0, by linarith⟩ habs
        linarith
      exact hga ▸ hanti ⟨hnay, hya⟩ ⟨by linarith, le_rfl⟩ hya
    · have hmono : MonotoneOn g (Set.Icc (-2 * a) (-a)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-2 * a) (-a))
          hdiff_all.continuous.continuousOn hdiff_all.differentiableOn fun t ht ↦ ?_
        have ht_mem : t ∈ Set.Icc (-2 * a) (-a) := interior_subset ht
        rw [(hderiv t).deriv, ← Real.cos_neg t]
        have hcos : Real.cos (-t) ≤ Real.cos a :=
          Real.antitoneOn_cos ⟨ha0, by linarith⟩
            ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩ (by linarith [ht_mem.2])
        linarith
      exact (sin_envelope_endpoint_nonneg ha0 ha_pi).trans
        (hmono ⟨le_rfl, by linarith⟩ ⟨hyL, hyna⟩ hyL)

/-- **Sine Envelope Graph Containment**: whenever `x ∈ [xL, xU]` and `qcMaxAbs xL xU ≤ π`,
`(x, sin x)` lies in `InSinEnvelope xL xU`. -/
theorem inSinEnvelope_sin {xL xU x : ℝ} (hx : xL ≤ x ∧ x ≤ xU)
    (hM : qcMaxAbs xL xU ≤ Real.pi) : InSinEnvelope xL xU x (Real.sin x) := by
  let xM := qcMaxAbs xL xU; let a := xM / 2
  have ha0 : 0 ≤ a := div_nonneg (qcMaxAbs_nonneg xL xU) zero_le_two
  have ha_pi : a ≤ Real.pi / 2 := by change xM / 2 ≤ Real.pi / 2; linarith [hM]
  obtain ⟨hxL, hxU⟩ := abs_le.mp (abs_le_qcMaxAbs_of_mem hx.1 hx.2)
  have h2a : 2 * a = xM := by dsimp [a]; ring
  rw [inSinEnvelope_iff]
  refine ⟨hx, ?_⟩
  change Real.sin x ≤ Real.cos a * (x - a) + Real.sin a ∧
    Real.cos a * (x + a) - Real.sin a ≤ Real.sin x
  refine ⟨sin_le_qc_tangent_upper ha0 ha_pi (by linarith) (by linarith), ?_⟩
  have hneg := sin_le_qc_tangent_upper (y := -x) ha0 ha_pi (by linarith) (by linarith)
  rw [Real.sin_neg] at hneg; linarith

/-- Upper-tangency exactness of `InSinEnvelope` at `x = qcMaxAbs xL xU / 2`. -/
theorem inSinEnvelope_tangency_upper (xL xU : ℝ) :
    Real.cos (qcMaxAbs xL xU / 2) * (qcMaxAbs xL xU / 2 - qcMaxAbs xL xU / 2) +
      Real.sin (qcMaxAbs xL xU / 2) = Real.sin (qcMaxAbs xL xU / 2) := by ring

/-- Lower-tangency exactness of `InSinEnvelope` at `x = -(qcMaxAbs xL xU / 2)`. -/
theorem inSinEnvelope_tangency_lower (xL xU : ℝ) :
    Real.cos (qcMaxAbs xL xU / 2) * (-(qcMaxAbs xL xU / 2) + qcMaxAbs xL xU / 2) -
      Real.sin (qcMaxAbs xL xU / 2) = Real.sin (-(qcMaxAbs xL xU / 2)) := by
  rw [Real.sin_neg]; ring

/-- Non-monotonicity of `InSinEnvelope` with respect to interval widening: although
`[-π / 6, π / 6] ⊆ [-π / 3, π / 3]`, shifting the upper tangency point `x_M / 2` from `π / 12` to
`π / 6` strictly tightens the upper envelope at `x = π / 6`, so `InSinEnvelope (-π/6) (π/6)` is not
a subset of `InSinEnvelope (-π/3) (π/3)`. -/
theorem exists_inSinEnvelope_not_mono :
    ∃ x z : ℝ, (-(Real.pi / 6) ≤ x ∧ x ≤ Real.pi / 6) ∧
      InSinEnvelope (-(Real.pi / 6)) (Real.pi / 6) x z ∧
      ¬ InSinEnvelope (-(Real.pi / 3)) (Real.pi / 3) x z := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM1 : qcMaxAbs (-(Real.pi / 6)) (Real.pi / 6) = Real.pi / 6 := by
    simp [qcMaxAbs, abs_of_pos (by positivity : 0 < Real.pi / 6)]
  have hM2 : qcMaxAbs (-(Real.pi / 3)) (Real.pi / 3) = Real.pi / 3 := by
    simp [qcMaxAbs, abs_of_pos (by positivity : 0 < Real.pi / 3)]
  let x : ℝ := Real.pi / 6
  let z : ℝ := Real.cos (Real.pi / 12) * (Real.pi / 12) + Real.sin (Real.pi / 12)
  have hx_mem : -(Real.pi / 6) ≤ x ∧ x ≤ Real.pi / 6 := ⟨by dsimp [x]; linarith, le_rfl⟩
  refine ⟨x, z, hx_mem, ?_, ?_⟩
  · have hsin_in := inSinEnvelope_sin hx_mem (by rw [hM1]; linarith)
    rw [inSinEnvelope_iff, hM1] at hsin_in ⊢
    have h12 : Real.pi / 6 / 2 = Real.pi / 12 := by ring
    have hsub : x - Real.pi / 12 = Real.pi / 12 := by dsimp [x]; ring
    rw [h12] at hsin_in ⊢; rw [hsub] at hsin_in ⊢
    exact ⟨hx_mem, le_rfl, hsin_in.2.2.trans hsin_in.2.1⟩
  · rw [inSinEnvelope_iff, hM2]
    have h6 : Real.pi / 3 / 2 = Real.pi / 6 := by ring
    have hxsub : x - Real.pi / 6 = 0 := by dsimp [x]; ring
    rw [h6, hxsub, mul_zero, zero_add]
    intro ⟨_, hle, _⟩
    have hlt12 : Real.pi / 12 < Real.pi / 6 := by linarith
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.sin hlt12
      Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
    rw [Real.deriv_sin] at hslope
    have hcos_lt : Real.cos c < Real.cos (Real.pi / 12) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith⟩
        ⟨by linarith [hc.1], by linarith [hc.2]⟩ hc.1
    have hdiff_pos : 0 < Real.pi / 6 - Real.pi / 12 := by linarith
    have hsin_diff : Real.sin (Real.pi / 6) - Real.sin (Real.pi / 12) =
        Real.cos c * (Real.pi / 12) := by
      have hmul := (eq_div_iff hdiff_pos.ne').mp hslope; linarith
    have hstrict : Real.sin (Real.pi / 6) < z := by
      dsimp [z]; nlinarith [mul_lt_mul_of_pos_right hcos_lt (by positivity : 0 < Real.pi / 12)]
    linarith

end Envelopes

/-! ### 2. Full QC Relaxation System, Convexity, and `ACOPF → QC → Jabr` Hierarchy -/

/-- Directed edge lower and upper bounds `(Δθ_L, Δθ_U, c'_L, c'_U, s'_L, s'_U)` for bus voltage
phase-angle differences and their cosine and sine values in the QC relaxation. -/
@[ext]
structure QCAngleTrigBounds (V : Type*) where
  /-- Lower bound `(Δθ_L)_{vw}` on voltage phase-angle difference `θ_{vt} - θ_{wt}`. -/
  dThetaL : V → V → ℝ
  /-- Upper bound `(Δθ_U)_{vw}` on voltage phase-angle difference `θ_{vt} - θ_{wt}`. -/
  dThetaU : V → V → ℝ
  /-- Lower bound `(c'_L)_{vw}` on `cos(θ_{vt} - θ_{wt})`. -/
  cPrimeL : V → V → ℝ
  /-- Upper bound `(c'_U)_{vw}` on `cos(θ_{vt} - θ_{wt})`. -/
  cPrimeU : V → V → ℝ
  /-- Lower bound `(s'_L)_{vw}` on `sin(θ_{vt} - θ_{wt})`. -/
  sPrimeL : V → V → ℝ
  /-- Upper bound `(s'_U)_{vw}` on `sin(θ_{vt} - θ_{wt})`. -/
  sPrimeU : V → V → ℝ

/-- Admissibility of `QCAngleTrigBounds` for a phase-angle profile `θ : V → T → ℝ` on all directed
edges `(v, w)` of `net.graph`. -/
def IsAdmissibleQCBounds {V T : Type*} (net : PowerNetwork V) (bds : QCAngleTrigBounds V)
    (θ : V → T → ℝ) : Prop :=
  ∀ (v w : V) (t : T), net.graph.Adj v w →
    (bds.dThetaL v w ≤ θ v t - θ w t ∧ θ v t - θ w t ≤ bds.dThetaU v w) ∧
    (bds.cPrimeL v w ≤ Real.cos (θ v t - θ w t) ∧
      Real.cos (θ v t - θ w t) ≤ bds.cPrimeU v w) ∧
    (bds.sPrimeL v w ≤ Real.sin (θ v t - θ w t) ∧
      Real.sin (θ v t - θ w t) ≤ bds.sPrimeU v w)
/-- Definitional expansion of `IsAdmissibleQCBounds`. -/
lemma isAdmissibleQCBounds_def {V T : Type*} (net : PowerNetwork V) (bds : QCAngleTrigBounds V)
    (θ : V → T → ℝ) :
    IsAdmissibleQCBounds net bds θ ↔
      ∀ (v w : V) (t : T), net.graph.Adj v w →
        (bds.dThetaL v w ≤ θ v t - θ w t ∧ θ v t - θ w t ≤ bds.dThetaU v w) ∧
        (bds.cPrimeL v w ≤ Real.cos (θ v t - θ w t) ∧
          Real.cos (θ v t - θ w t) ≤ bds.cPrimeU v w) ∧
        (bds.sPrimeL v w ≤ Real.sin (θ v t - θ w t) ∧
          Real.sin (θ v t - θ w t) ≤ bds.sPrimeU v w) := Iff.rfl
/-- Equivalence characterization of `IsAdmissibleQCBounds`. -/
@[simp, grind =]
lemma isAdmissibleQCBounds_iff {V T : Type*} {net : PowerNetwork V} {bds : QCAngleTrigBounds V}
    {θ : V → T → ℝ} :
    IsAdmissibleQCBounds net bds θ ↔
      ∀ (v w : V) (t : T), net.graph.Adj v w →
        (bds.dThetaL v w ≤ θ v t - θ w t ∧ θ v t - θ w t ≤ bds.dThetaU v w) ∧
        (bds.cPrimeL v w ≤ Real.cos (θ v t - θ w t) ∧
          Real.cos (θ v t - θ w t) ≤ bds.cPrimeU v w) ∧
        (bds.sPrimeL v w ≤ Real.sin (θ v t - θ w t) ∧
          Real.sin (θ v t - θ w t) ≤ bds.sPrimeU v w) := Iff.rfl

/-- Monotonicity of `IsAdmissibleQCBounds` under interval widening of `QCAngleTrigBounds`. -/
theorem IsAdmissibleQCBounds.mono {V T : Type*} {net : PowerNetwork V}
    {bds₁ bds₂ : QCAngleTrigBounds V} {θ : V → T → ℝ}
    (hd : ∀ v w : V, net.graph.Adj v w →
      bds₂.dThetaL v w ≤ bds₁.dThetaL v w ∧ bds₁.dThetaU v w ≤ bds₂.dThetaU v w)
    (hc : ∀ v w : V, net.graph.Adj v w →
      bds₂.cPrimeL v w ≤ bds₁.cPrimeL v w ∧ bds₁.cPrimeU v w ≤ bds₂.cPrimeU v w)
    (hs : ∀ v w : V, net.graph.Adj v w →
      bds₂.sPrimeL v w ≤ bds₁.sPrimeL v w ∧ bds₁.sPrimeU v w ≤ bds₂.sPrimeU v w)
    (h : IsAdmissibleQCBounds net bds₁ θ) : IsAdmissibleQCBounds net bds₂ θ := fun v w t hadj ↦
  let ⟨hd₁, hc₁, hs₁⟩ := h v w t hadj
  ⟨⟨(hd v w hadj).1.trans hd₁.1, hd₁.2.trans (hd v w hadj).2⟩,
   ⟨(hc v w hadj).1.trans hc₁.1, hc₁.2.trans (hc v w hadj).2⟩,
   ⟨(hs v w hadj).1.trans hs₁.1, hs₁.2.trans (hs v w hadj).2⟩⟩

/-- Optimization variable bundle `(thetaTilde, vMagTilde, cPrime, sPrime, m, jabr)` for the
Quadratic Convex (QC) relaxation over bus set `V` and time horizon `T`. -/
@[ext]
structure QCVariables (V T : Type*) where
  /-- Auxiliary bus phase-angle variable `θ̃_{vt}`. -/
  thetaTilde : V → T → ℝ
  /-- Auxiliary bus voltage-magnitude variable `|Ṽ_{vt}|`. -/
  vMagTilde : V → T → ℝ
  /-- Auxiliary cosine envelope variable `c'_{vwt}` on line `(v, w)` at period `t`. -/
  cPrime : V → V → T → ℝ
  /-- Auxiliary sine envelope variable `s'_{vwt}` on line `(v, w)` at period `t`. -/
  sPrime : V → V → T → ℝ
  /-- Auxiliary bilinear voltage-magnitude product variable `m_{vwt}` on line `(v, w)` at `t`. -/
  m : V → V → T → ℝ
  /-- Underlying Jabr SOCP variable tuple `(c, s, pFlow, qFlow)`. -/
  jabr : JabrVariables V T

section QCLinear

variable {V T : Type*}

/-- Pointwise zero `QCVariables`. -/
instance : Zero (QCVariables V T) := ⟨0, 0, 0, 0, 0, 0⟩
/-- Pointwise addition on `QCVariables`. -/
instance : Add (QCVariables V T) :=
  ⟨fun q₁ q₂ ↦ ⟨q₁.thetaTilde + q₂.thetaTilde, q₁.vMagTilde + q₂.vMagTilde,
    q₁.cPrime + q₂.cPrime, q₁.sPrime + q₂.sPrime, q₁.m + q₂.m, q₁.jabr + q₂.jabr⟩⟩
/-- Pointwise negation on `QCVariables`. -/
instance : Neg (QCVariables V T) :=
  ⟨fun q ↦ ⟨-q.thetaTilde, -q.vMagTilde, -q.cPrime, -q.sPrime, -q.m, -q.jabr⟩⟩
/-- Pointwise subtraction on `QCVariables`. -/
instance : Sub (QCVariables V T) :=
  ⟨fun q₁ q₂ ↦ ⟨q₁.thetaTilde - q₂.thetaTilde, q₁.vMagTilde - q₂.vMagTilde,
    q₁.cPrime - q₂.cPrime, q₁.sPrime - q₂.sPrime, q₁.m - q₂.m, q₁.jabr - q₂.jabr⟩⟩
/-- Pointwise real scalar multiplication on `QCVariables`. -/
instance : SMul ℝ (QCVariables V T) :=
  ⟨fun a q ↦ ⟨a • q.thetaTilde, a • q.vMagTilde, a • q.cPrime, a • q.sPrime,
    a • q.m, a • q.jabr⟩⟩

/-- Pointwise additive commutative group structure on `QCVariables`. -/
instance : AddCommGroup (QCVariables V T) where
  add_assoc _ _ _ := QCVariables.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := QCVariables.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _) (zero_add _)
    (zero_add _)
  add_zero _ := QCVariables.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _) (add_zero _)
    (add_zero _)
  add_comm _ _ := QCVariables.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
    (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := QCVariables.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := QCVariables.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Pointwise real vector space structure on `QCVariables`. -/
instance : Module ℝ (QCVariables V T) where
  one_smul _ := QCVariables.ext (one_smul _ _) (one_smul _ _) (one_smul _ _) (one_smul _ _)
    (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := QCVariables.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
    (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := QCVariables.ext (smul_zero _) (smul_zero _) (smul_zero _) (smul_zero _)
    (smul_zero _) (smul_zero _)
  smul_add _ _ _ := QCVariables.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
    (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := QCVariables.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
    (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := QCVariables.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)
    (zero_smul _ _) (zero_smul _ _)

end QCLinear

section QCFeasibility

variable {V B S LB LS T : Type*}

/-- Complete constraint system of the Quadratic Convex (QC) relaxation over network `net` and
trigonometric/angle bounds `bds`: cosine, sine, quadratic, and McCormick envelopes on buses and
edges together with all Jabr SOCP constraints on `q.jabr`. -/
def IsQCRelaxationFeasible (net : PowerNetwork V) (bds : QCAngleTrigBounds V)
    (q : QCVariables V T) : Prop :=
  (∀ v w t, net.graph.Adj v w → InCosEnvelope (bds.dThetaL v w) (bds.dThetaU v w)
      (q.thetaTilde v t - q.thetaTilde w t) (q.cPrime v w t)) ∧
  (∀ v w t, net.graph.Adj v w → InSinEnvelope (bds.dThetaL v w) (bds.dThetaU v w)
      (q.thetaTilde v t - q.thetaTilde w t) (q.sPrime v w t)) ∧
  (∀ v w t, net.graph.Adj v w → InMcCormickEnvelope (net.vMin v) (net.vMax v)
      (net.vMin w) (net.vMax w) (q.vMagTilde v t) (q.vMagTilde w t) (q.m v w t)) ∧
  (∀ v t, InSqEnvelope (net.vMin v) (net.vMax v) (q.vMagTilde v t) (q.jabr.c v v t)) ∧
  (∀ v w t, net.graph.Adj v w → InMcCormickEnvelope (net.vMin v * net.vMin w)
      (net.vMax v * net.vMax w) (bds.cPrimeL v w) (bds.cPrimeU v w)
      (q.m v w t) (q.cPrime v w t) (q.jabr.c v w t)) ∧
  (∀ v w t, net.graph.Adj v w → InMcCormickEnvelope (net.vMin v * net.vMin w)
      (net.vMax v * net.vMax w) (bds.sPrimeL v w) (bds.sPrimeU v w)
      (q.m v w t) (q.sPrime v w t) (q.jabr.s v w t)) ∧
  IsJabrSOCPFeasible net q.jabr
/-- Definitional expansion of `IsQCRelaxationFeasible`. -/
lemma isQCRelaxationFeasible_def (net : PowerNetwork V) (bds : QCAngleTrigBounds V)
    (q : QCVariables V T) :
    IsQCRelaxationFeasible net bds q ↔
      (∀ v w t, net.graph.Adj v w → InCosEnvelope (bds.dThetaL v w) (bds.dThetaU v w)
          (q.thetaTilde v t - q.thetaTilde w t) (q.cPrime v w t)) ∧
      (∀ v w t, net.graph.Adj v w → InSinEnvelope (bds.dThetaL v w) (bds.dThetaU v w)
          (q.thetaTilde v t - q.thetaTilde w t) (q.sPrime v w t)) ∧
      (∀ v w t, net.graph.Adj v w → InMcCormickEnvelope (net.vMin v) (net.vMax v)
          (net.vMin w) (net.vMax w) (q.vMagTilde v t) (q.vMagTilde w t) (q.m v w t)) ∧
      (∀ v t, InSqEnvelope (net.vMin v) (net.vMax v) (q.vMagTilde v t) (q.jabr.c v v t)) ∧
      (∀ v w t, net.graph.Adj v w → InMcCormickEnvelope (net.vMin v * net.vMin w)
          (net.vMax v * net.vMax w) (bds.cPrimeL v w) (bds.cPrimeU v w)
          (q.m v w t) (q.cPrime v w t) (q.jabr.c v w t)) ∧
      (∀ v w t, net.graph.Adj v w → InMcCormickEnvelope (net.vMin v * net.vMin w)
          (net.vMax v * net.vMax w) (bds.sPrimeL v w) (bds.sPrimeU v w)
          (q.m v w t) (q.sPrime v w t) (q.jabr.s v w t)) ∧
      IsJabrSOCPFeasible net q.jabr := Iff.rfl
/-- Equivalence characterization of `IsQCRelaxationFeasible`. -/
@[simp, grind =] lemma isQCRelaxationFeasible_iff {net : PowerNetwork V}
    {bds : QCAngleTrigBounds V} {q : QCVariables V T} :
    IsQCRelaxationFeasible net bds q ↔
      (∀ v w t, net.graph.Adj v w → InCosEnvelope (bds.dThetaL v w) (bds.dThetaU v w)
          (q.thetaTilde v t - q.thetaTilde w t) (q.cPrime v w t)) ∧
      (∀ v w t, net.graph.Adj v w → InSinEnvelope (bds.dThetaL v w) (bds.dThetaU v w)
          (q.thetaTilde v t - q.thetaTilde w t) (q.sPrime v w t)) ∧
      (∀ v w t, net.graph.Adj v w → InMcCormickEnvelope (net.vMin v) (net.vMax v)
          (net.vMin w) (net.vMax w) (q.vMagTilde v t) (q.vMagTilde w t) (q.m v w t)) ∧
      (∀ v t, InSqEnvelope (net.vMin v) (net.vMax v) (q.vMagTilde v t) (q.jabr.c v v t)) ∧
      (∀ v w t, net.graph.Adj v w → InMcCormickEnvelope (net.vMin v * net.vMin w)
          (net.vMax v * net.vMax w) (bds.cPrimeL v w) (bds.cPrimeU v w)
          (q.m v w t) (q.cPrime v w t) (q.jabr.c v w t)) ∧
      (∀ v w t, net.graph.Adj v w → InMcCormickEnvelope (net.vMin v * net.vMin w)
          (net.vMax v * net.vMax w) (bds.sPrimeL v w) (bds.sPrimeU v w)
          (q.m v w t) (q.sPrime v w t) (q.jabr.s v w t)) ∧
      IsJabrSOCPFeasible net q.jabr := Iff.rfl

/-- **QC-to-Jabr Projection (`QC ⊆ Jabr`)**: every QC-feasible variable tuple `q` projects via
`q.jabr` onto a Jabr SOCP-feasible solution with identical line power flows. -/
theorem IsQCRelaxationFeasible.isJabrSOCPFeasible {net : PowerNetwork V}
    {bds : QCAngleTrigBounds V} {q : QCVariables V T}
    (h : IsQCRelaxationFeasible net bds q) : IsJabrSOCPFeasible net q.jabr := h.2.2.2.2.2.2

/-- Convexity of `{q : QCVariables V T | IsQCRelaxationFeasible net bds q}` for all `net, bds`. -/
theorem convex_isQCRelaxationFeasible (net : PowerNetwork V) (bds : QCAngleTrigBounds V) :
    Convex ℝ {q : QCVariables V T | IsQCRelaxationFeasible net bds q} := by
  rintro q₁ ⟨hcos₁, hsin₁, hm₁, hsq₁, hmc₁, hms₁, hj₁⟩
    q₂ ⟨hcos₂, hsin₂, hm₂, hsq₂, hmc₂, hms₂, hj₂⟩ a b ha hb hab
  have hθ_comb : ∀ (v w : V) (t : T),
      (a • q₁ + b • q₂).thetaTilde v t - (a • q₁ + b • q₂).thetaTilde w t =
        a * (q₁.thetaTilde v t - q₁.thetaTilde w t) +
          b * (q₂.thetaTilde v t - q₂.thetaTilde w t) := fun v w t ↦ by
    change (a * q₁.thetaTilde v t + b * q₂.thetaTilde v t) -
      (a * q₁.thetaTilde w t + b * q₂.thetaTilde w t) = _; ring
  refine ⟨fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, fun v t ↦ ?_,
    fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, convex_isJabrSOCPFeasible net hj₁ hj₂ ha hb hab⟩
  · rw [hθ_comb]
    exact @convex_inCosEnvelope (bds.dThetaL v w) (bds.dThetaU v w)
      (q₁.thetaTilde v t - q₁.thetaTilde w t, q₁.cPrime v w t) (hcos₁ v w t hadj)
      (q₂.thetaTilde v t - q₂.thetaTilde w t, q₂.cPrime v w t) (hcos₂ v w t hadj) a b ha hb hab
  · rw [hθ_comb]
    exact @convex_inSinEnvelope (bds.dThetaL v w) (bds.dThetaU v w)
      (q₁.thetaTilde v t - q₁.thetaTilde w t, q₁.sPrime v w t) (hsin₁ v w t hadj)
      (q₂.thetaTilde v t - q₂.thetaTilde w t, q₂.sPrime v w t) (hsin₂ v w t hadj) a b ha hb hab
  · exact @convex_inMcCormickEnvelope (net.vMin v) (net.vMax v) (net.vMin w) (net.vMax w)
      (q₁.vMagTilde v t, q₁.vMagTilde w t, q₁.m v w t) (hm₁ v w t hadj)
      (q₂.vMagTilde v t, q₂.vMagTilde w t, q₂.m v w t) (hm₂ v w t hadj) a b ha hb hab
  · exact @convex_inSqEnvelope (net.vMin v) (net.vMax v)
      (q₁.vMagTilde v t, q₁.jabr.c v v t) (hsq₁ v t)
      (q₂.vMagTilde v t, q₂.jabr.c v v t) (hsq₂ v t) a b ha hb hab
  · exact @convex_inMcCormickEnvelope (net.vMin v * net.vMin w) (net.vMax v * net.vMax w)
      (bds.cPrimeL v w) (bds.cPrimeU v w)
      (q₁.m v w t, q₁.cPrime v w t, q₁.jabr.c v w t) (hmc₁ v w t hadj)
      (q₂.m v w t, q₂.cPrime v w t, q₂.jabr.c v w t) (hmc₂ v w t hadj) a b ha hb hab
  · exact @convex_inMcCormickEnvelope (net.vMin v * net.vMin w) (net.vMax v * net.vMax w)
      (bds.sPrimeL v w) (bds.sPrimeU v w)
      (q₁.m v w t, q₁.sPrime v w t, q₁.jabr.s v w t) (hms₁ v w t hadj)
      (q₂.m v w t, q₂.sPrime v w t, q₂.jabr.s v w t) (hms₂ v w t hadj) a b ha hb hab

/-- Convexity of the joint continuous market-clearing QC relaxation feasible set. -/
theorem convex_marketQCRelaxation [Fintype V] [Fintype LB] [Fintype LS]
    (net : PowerNetwork V) [DecidableRel net.graph.Adj]
    (mkt : MarketParticipants V B S LB LS T) (bds : QCAngleTrigBounds V) :
    Convex ℝ {x : MarketDispatch V B S LB LS T × QCVariables V T |
      IsMarketBidFeasible mkt x.1 ∧ IsContinuousCommitment x.1 ∧ IsNodalBalanced net mkt x.1 ∧
        x.1.pFlow = x.2.jabr.pFlow ∧ x.1.qFlow = x.2.jabr.qFlow ∧
        IsQCRelaxationFeasible net bds x.2} := by
  rintro ⟨d₁, q₁⟩ ⟨hbid₁, hu₁, hbal₁, hp₁, hq₁, hqc₁⟩
    ⟨d₂, q₂⟩ ⟨hbid₂, hu₂, hbal₂, hp₂, hq₂, hqc₂⟩ a b ha hb hab
  have hm := convex_marketContinuousBase net mkt ⟨hbid₁, hu₁, hbal₁⟩ ⟨hbid₂, hu₂, hbal₂⟩ ha hb hab
  refine ⟨hm.1, hm.2.1, hm.2.2, ?_, ?_, convex_isQCRelaxationFeasible net bds hqc₁ hqc₂ ha hb hab⟩
  · ext v w t
    change a * d₁.pFlow v w t + b * d₂.pFlow v w t =
      a * q₁.jabr.pFlow v w t + b * q₂.jabr.pFlow v w t; rw [hp₁, hp₂]
  · ext v w t
    change a * d₁.qFlow v w t + b * d₂.qFlow v w t =
      a * q₁.jabr.qFlow v w t + b * q₂.jabr.qFlow v w t; rw [hq₁, hq₂]

/-- Polar AC voltage and line-flow lift `(mag, θ, pFlow, qFlow) ↦ QCVariables`. -/
noncomputable def qcLiftPolar (mag θ : V → T → ℝ) (pFlow qFlow : V → V → T → ℝ) : QCVariables V T :=
  ⟨θ, mag, fun v w t ↦ Real.cos (θ v t - θ w t), fun v w t ↦ Real.sin (θ v t - θ w t),
    fun v w t ↦ mag v t * mag w t,
    jabrLiftComplex (fun v t ↦ polarVoltage (mag v t) (θ v t)) pFlow qFlow⟩
/-- Definitional expansion of `qcLiftPolar`. -/
lemma qcLiftPolar_def (mag θ : V → T → ℝ) (pFlow qFlow : V → V → T → ℝ) :
    qcLiftPolar mag θ pFlow qFlow =
      ⟨θ, mag, fun v w t ↦ Real.cos (θ v t - θ w t), fun v w t ↦ Real.sin (θ v t - θ w t),
        fun v w t ↦ mag v t * mag w t,
        jabrLiftComplex (fun v t ↦ polarVoltage (mag v t) (θ v t)) pFlow qFlow⟩ := rfl
/-- `thetaTilde`-component of `qcLiftPolar`. -/
@[simp, grind =] lemma qcLiftPolar_thetaTilde (mag θ : V → T → ℝ) (pFlow qFlow : V → V → T → ℝ) :
    (qcLiftPolar mag θ pFlow qFlow).thetaTilde = θ := rfl
/-- `vMagTilde`-component of `qcLiftPolar`. -/
@[simp, grind =] lemma qcLiftPolar_vMagTilde (mag θ : V → T → ℝ) (pFlow qFlow : V → V → T → ℝ) :
    (qcLiftPolar mag θ pFlow qFlow).vMagTilde = mag := rfl
/-- `cPrime`-component of `qcLiftPolar`. -/
@[simp, grind =] lemma qcLiftPolar_cPrime (mag θ : V → T → ℝ) (pFlow qFlow : V → V → T → ℝ)
    (v w : V) (t : T) : (qcLiftPolar mag θ pFlow qFlow).cPrime v w t = Real.cos (θ v t - θ w t) :=
  rfl
/-- `sPrime`-component of `qcLiftPolar`. -/
@[simp, grind =] lemma qcLiftPolar_sPrime (mag θ : V → T → ℝ) (pFlow qFlow : V → V → T → ℝ)
    (v w : V) (t : T) : (qcLiftPolar mag θ pFlow qFlow).sPrime v w t = Real.sin (θ v t - θ w t) :=
  rfl
/-- `m`-component of `qcLiftPolar`. -/
@[simp, grind =] lemma qcLiftPolar_m (mag θ : V → T → ℝ) (pFlow qFlow : V → V → T → ℝ)
    (v w : V) (t : T) : (qcLiftPolar mag θ pFlow qFlow).m v w t = mag v t * mag w t := rfl
/-- `jabr`-component of `qcLiftPolar`. -/
@[simp, grind =] lemma qcLiftPolar_jabr (mag θ : V → T → ℝ) (pFlow qFlow : V → V → T → ℝ) :
    (qcLiftPolar mag θ pFlow qFlow).jabr =
      jabrLiftComplex (fun v t ↦ polarVoltage (mag v t) (θ v t)) pFlow qFlow := rfl

/-- **ACOPF-to-QC Validity Theorem**: under `0 ≤ net.vMin v`, `[dThetaL, dThetaU] ⊆ [-π/2, π/2]`,
`IsAdmissibleQCBounds net bds θ`, and `0 ≤ mag v t`, every conservative ACOPF-feasible polar
solution lifts via `qcLiftPolar` into `IsQCRelaxationFeasible net bds`. -/
theorem IsConservativeACOPFFeasible.isQCRelaxationFeasible {net : PowerNetwork V}
    {bds : QCAngleTrigBounds V} {mag θ : V → T → ℝ} {pFlow qFlow : V → V → T → ℝ}
    (hvMin : ∀ v : V, 0 ≤ net.vMin v)
    (hdTheta : ∀ v w : V, net.graph.Adj v w →
      -(Real.pi / 2) ≤ bds.dThetaL v w ∧ bds.dThetaU v w ≤ Real.pi / 2)
    (hbds : IsAdmissibleQCBounds net bds θ) (hmag : ∀ (v : V) (t : T), 0 ≤ mag v t)
    (hAC : IsConservativeACOPFFeasible net (fun v t ↦ polarVoltage (mag v t) (θ v t)) pFlow qFlow) :
    IsQCRelaxationFeasible net bds (qcLiftPolar mag θ pFlow qFlow) := by
  have hv_mag : ∀ (v : V) (t : T), net.vMin v ≤ mag v t ∧ mag v t ≤ net.vMax v := fun v t ↦ by
    have hV := hAC.2.1 v t; rwa [norm_polarVoltage, abs_of_nonneg (hmag v t)] at hV
  refine ⟨fun v w t hadj ↦ inCosEnvelope_cos (hdTheta v w hadj).1 (hbds v w t hadj).1.1
      (hbds v w t hadj).1.2 (hdTheta v w hadj).2,
    fun v w t hadj ↦ ?_, fun v w t _ ↦ inMcCormickEnvelope_mul (hv_mag v t) (hv_mag w t),
    fun v t ↦ ?_, fun v w t hadj ↦ ?_, fun v w t hadj ↦ ?_, hAC.isJabrSOCPFeasible hvMin⟩
  · have hLU : bds.dThetaL v w ≤ bds.dThetaU v w :=
      (hbds v w t hadj).1.1.trans (hbds v w t hadj).1.2
    have hL_abs : |bds.dThetaL v w| ≤ Real.pi := (abs_le.mpr ⟨(hdTheta v w hadj).1,
      hLU.trans (hdTheta v w hadj).2⟩).trans (by linarith [Real.pi_pos])
    have hU_abs : |bds.dThetaU v w| ≤ Real.pi := (abs_le.mpr ⟨(hdTheta v w hadj).1.trans hLU,
      (hdTheta v w hadj).2⟩).trans (by linarith [Real.pi_pos])
    exact inSinEnvelope_sin (hbds v w t hadj).1 (by rw [qcMaxAbs_def]; exact max_le hL_abs hU_abs)
  · simp only [qcLiftPolar_vMagTilde, qcLiftPolar_jabr, jabrLiftComplex_c, jabrComplexC_self,
      norm_polarVoltage, sq_abs]; exact inSqEnvelope_sq (hv_mag v t)
  · simp only [qcLiftPolar_m, qcLiftPolar_cPrime, qcLiftPolar_jabr, jabrLiftComplex_c,
      jabrComplexC_polarVoltage, jabrPolarC_apply]
    exact inMcCormickEnvelope_mul
      ⟨mul_le_mul (hv_mag v t).1 (hv_mag w t).1 (hvMin w) (hmag v t),
       mul_le_mul (hv_mag v t).2 (hv_mag w t).2 (hmag w t) ((hmag v t).trans (hv_mag v t).2)⟩
      (hbds v w t hadj).2.1
  · simp only [qcLiftPolar_m, qcLiftPolar_sPrime, qcLiftPolar_jabr, jabrLiftComplex_s,
      jabrComplexS_polarVoltage, jabrPolarS_apply]
    exact inMcCormickEnvelope_mul
      ⟨mul_le_mul (hv_mag v t).1 (hv_mag w t).1 (hvMin w) (hmag v t),
       mul_le_mul (hv_mag v t).2 (hv_mag w t).2 (hmag w t) ((hmag v t).trans (hv_mag v t).2)⟩
      (hbds v w t hadj).2.2

private lemma meshedTriangleNet_unitPolar_conservativeFeasible (θ : Fin 3 → Unit → ℝ)
    (h0 : θ 0 () = 0) :
    let net := meshedTriangleNet 1 (-1);
    let mag : Fin 3 → Unit → ℝ := fun _ _ ↦ 1;
    let Vphasor : Fin 3 → Unit → ℂ := fun v t ↦ polarVoltage (mag v t) (θ v t);
    let pFlow : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
      (acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)).re;
    let qFlow : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
      (acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v t) (Vphasor w t)).im;
    IsConservativeACOPFFeasible net Vphasor pFlow qFlow := by
  intro net mag Vphasor pFlow qFlow
  refine ⟨fun _ _ _ _ ↦ Complex.ext rfl rfl, fun v _ ↦ ?_, fun v w _ _ ↦ ?_, fun _ ↦ ?_⟩
  · change (9 / 10 : ℝ) ≤ ‖polarVoltage 1 (θ v ())‖ ∧ ‖polarVoltage 1 (θ v ())‖ ≤ 11 / 10
    rw [norm_polarVoltage]; norm_num
  · have hi : net.iMax v w * net.vMin v = 9 := by change (10 : ℝ) * (9 / 10) = 9; norm_num
    rw [hi, ← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    have hnorm_flow : pFlow v w () ^ 2 + qFlow v w () ^ 2 =
        ‖acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v ()) (Vphasor w ())‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [pFlow, qFlow]; ring
    rw [hnorm_flow]
    have hY : ‖net.seriesAdmittance v w‖ ≤ 2 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
      change (1 : ℝ) * 1 + (-1) * (-1) ≤ 2 ^ 2; norm_num
    have hVp : ∀ u, ‖Vphasor u ()‖ = 1 := fun _ ↦ by simp [Vphasor, mag]
    have hdiff : ‖Vphasor v () - Vphasor w ()‖ ≤ 2 := by
      have hsub := norm_sub_le (Vphasor v ()) (Vphasor w ())
      rw [hVp v, hVp w] at hsub; linarith
    have hcurr : ‖acComplexPowerFlow (net.seriesAdmittance v w) (Vphasor v ()) (Vphasor w ())‖ ≤
        4 := by
      rw [acComplexPowerFlow_def, lineCurrent_def, norm_mul, norm_star, norm_mul, hVp, one_mul]
      exact (mul_le_mul hY hdiff (norm_nonneg _) (by positivity)).trans_eq (by norm_num)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hcurr 2]
  · change polarVoltage 1 (θ 0 ()) = 1; simp [h0, polarVoltage_def]

/-- Strictness of `QC ⊂ Jabr` on the meshed 3-bus network `meshedTriangleNet 1 (-1)`: under `30°`
(`[-π / 6, π / 6]`) phase-angle bounds, the QC relaxation is non-empty and contains lifted ACOPF
solutions, yet strictly excludes the Jabr-feasible cycle witness `jabrCycleWitness`. -/
theorem exists_isJabrSOCPFeasible_not_qcLiftable :
    let net := meshedTriangleNet 1 (-1);
    let bds : QCAngleTrigBounds (Fin 3) :=
      { dThetaL := fun _ _ ↦ -(Real.pi / 6), dThetaU := fun _ _ ↦ Real.pi / 6
        cPrimeL := fun _ _ ↦ √3 / 2, cPrimeU := fun _ _ ↦ 1
        sPrimeL := fun _ _ ↦ -(1 / 2), sPrimeU := fun _ _ ↦ 1 / 2 };
    net.IsMeshed ∧
      (∃ q : QCVariables (Fin 3) Unit, IsQCRelaxationFeasible net bds q) ∧
      IsJabrSOCPFeasible net jabrCycleWitness ∧
      ¬ ∃ q : QCVariables (Fin 3) Unit,
        IsQCRelaxationFeasible net bds q ∧ q.jabr = jabrCycleWitness := by
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by positivity)
  refine ⟨meshedTriangleNet_isMeshed 1 (-1), ?_,
    jabrCycleWitness_strict_meshed_relaxation.2.2.1, ?_⟩
  · let net := meshedTriangleNet 1 (-1)
    let mag : Fin 3 → Unit → ℝ := fun _ _ ↦ 1
    let θ : Fin 3 → Unit → ℝ := ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0]
    let pFlow : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
      (acComplexPowerFlow (net.seriesAdmittance v w)
        (polarVoltage (mag v t) (θ v t)) (polarVoltage (mag w t) (θ w t))).re
    let qFlow : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
      (acComplexPowerFlow (net.seriesAdmittance v w)
        (polarVoltage (mag v t) (θ v t)) (polarVoltage (mag w t) (θ w t))).im
    have hAC := meshedTriangleNet_unitPolar_conservativeFeasible θ rfl
    refine ⟨qcLiftPolar mag θ pFlow qFlow, hAC.isQCRelaxationFeasible
      (fun _ ↦ by change (0 : ℝ) ≤ 9 / 10; norm_num) (fun _ _ _ ↦ ⟨by linarith, by linarith⟩)
      (fun v w _ _ ↦ ?_) (fun _ _ ↦ zero_le_one)⟩
    have hs3_le : (√3 : ℝ) / 2 ≤ 1 := by nlinarith [Real.sqrt_nonneg 3, hs3_sq]
    have hθ0 : θ v () - θ w () = 0 := by fin_cases v <;> fin_cases w <;> simp [θ]
    dsimp only; rw [hθ0, Real.cos_zero, Real.sin_zero]
    exact ⟨⟨by linarith, by linarith⟩, ⟨hs3_le, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
  · rintro ⟨q, hqc, hj⟩
    have hadj01 : (meshedTriangleNet 1 (-1)).graph.Adj 0 1 :=
      (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
    have hms := hqc.2.2.2.2.2.1 0 1 () hadj01
    rw [hj] at hms
    change InMcCormickEnvelope ((9 / 10) * (9 / 10)) ((11 / 10) * (11 / 10))
      (-(1 / 2)) (1 / 2) (q.m 0 1 ()) (q.sPrime 0 1 ()) (jabrCycleWitness.s 0 1 ()) at hms
    have hs01 : jabrCycleWitness.s 0 1 () = √3 / 2 := rfl
    rw [hs01] at hms
    obtain ⟨⟨_, hm_hi⟩, ⟨_, hs_hi⟩⟩ := hms.mem_bounds
    have hle : √3 / 2 ≤ 121 / 200 := by linarith [hms.2.2.2.2.1]
    nlinarith [hs3_sq, Real.sqrt_nonneg 3]

end QCFeasibility

/-! ### 3. Quasi-Monte Carlo (QMC) Sampling, Bound Extraction, Fallback, and Approximation -/

section QMCSampling

/-- Global QMC bus voltage magnitude `|V_{vt,i}| = V̲_v + ξ (V̅_v - V̲_v)` for `ξ ∈ [0, 1]`. -/
def qmcGlobalMag (vMin vMax xiMag : ℝ) : ℝ := vMin + xiMag * (vMax - vMin)
/-- Definitional expansion of `qmcGlobalMag`. -/
lemma qmcGlobalMag_def (vMin vMax xiMag : ℝ) :
    qmcGlobalMag vMin vMax xiMag = vMin + xiMag * (vMax - vMin) := rfl
/-- Pointwise evaluation of `qmcGlobalMag`. -/
@[simp, grind =] lemma qmcGlobalMag_apply (vMin vMax xiMag : ℝ) :
    qmcGlobalMag vMin vMax xiMag = vMin + xiMag * (vMax - vMin) := rfl
/-- When `vMin ≤ vMax` and `xiMag ∈ [0, 1]`, `qmcGlobalMag vMin vMax xiMag ∈ [vMin, vMax]`. -/
theorem qmcGlobalMag_mem_Icc {vMin vMax xiMag : ℝ} (hv : vMin ≤ vMax)
    (hxi : 0 ≤ xiMag ∧ xiMag ≤ 1) :
    vMin ≤ qmcGlobalMag vMin vMax xiMag ∧ qmcGlobalMag vMin vMax xiMag ≤ vMax := by
  rw [qmcGlobalMag_def]; exact ⟨by nlinarith, by nlinarith⟩

/-- Global QMC sampled bus voltage phase angle `θ_{vt,i} = π (2 ξ - 1)` for `ξ ∈ [0, 1]`. -/
noncomputable def qmcGlobalAngle (xiAng : ℝ) : ℝ := Real.pi * (2 * xiAng - 1)
/-- Definitional expansion of `qmcGlobalAngle`. -/
lemma qmcGlobalAngle_def (xiAng : ℝ) : qmcGlobalAngle xiAng = Real.pi * (2 * xiAng - 1) := rfl
/-- Pointwise evaluation of `qmcGlobalAngle`. -/
@[simp, grind =] lemma qmcGlobalAngle_apply (xiAng : ℝ) :
    qmcGlobalAngle xiAng = Real.pi * (2 * xiAng - 1) := rfl
/-- When `xiAng ∈ [0, 1]`, `qmcGlobalAngle xiAng` lies in `[-π, π]`. -/
theorem qmcGlobalAngle_mem_Icc {xiAng : ℝ} (hxi : 0 ≤ xiAng ∧ xiAng ≤ 1) :
    -Real.pi ≤ qmcGlobalAngle xiAng ∧ qmcGlobalAngle xiAng ≤ Real.pi := by
  rw [qmcGlobalAngle_def]; exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩

/-- Wrapped relative phase-angle difference `Δθ_{vwt,i} = arctan(tan(θ_v - θ_w))` in
`(-π / 2, π / 2)`. -/
noncomputable def qmcWrappedAngleDiff (θ_v θ_w : ℝ) : ℝ := Real.arctan (Real.tan (θ_v - θ_w))
/-- Definitional expansion of `qmcWrappedAngleDiff`. -/
lemma qmcWrappedAngleDiff_def (θ_v θ_w : ℝ) :
    qmcWrappedAngleDiff θ_v θ_w = Real.arctan (Real.tan (θ_v - θ_w)) := rfl
/-- Pointwise evaluation of `qmcWrappedAngleDiff`. -/
@[simp, grind =] lemma qmcWrappedAngleDiff_apply (θ_v θ_w : ℝ) :
    qmcWrappedAngleDiff θ_v θ_w = Real.arctan (Real.tan (θ_v - θ_w)) := rfl
/-- `qmcWrappedAngleDiff θ_v θ_w` strictly lies in `(-π / 2, π / 2)` for **all** `θ_v, θ_w : ℝ`. -/
theorem qmcWrappedAngleDiff_mem_Ioo (θ_v θ_w : ℝ) :
    -(Real.pi / 2) < qmcWrappedAngleDiff θ_v θ_w ∧ qmcWrappedAngleDiff θ_v θ_w < Real.pi / 2 :=
  ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
/-- Exact identity `qmcWrappedAngleDiff θ_v θ_w = θ_v - θ_w` on `(-π / 2, π / 2)`. -/
theorem qmcWrappedAngleDiff_eq_sub {θ_v θ_w : ℝ} (hL : -(Real.pi / 2) < θ_v - θ_w)
    (hU : θ_v - θ_w < Real.pi / 2) : qmcWrappedAngleDiff θ_v θ_w = θ_v - θ_w :=
  Real.arctan_tan hL hU
/-- Zero diagonal evaluation `qmcWrappedAngleDiff θ θ = 0`. -/
@[grind =] theorem qmcWrappedAngleDiff_self (θ : ℝ) : qmcWrappedAngleDiff θ θ = 0 := by
  simp [qmcWrappedAngleDiff]
/-- Skew-symmetry `qmcWrappedAngleDiff θ_v θ_w = -qmcWrappedAngleDiff θ_w θ_v`. -/
theorem qmcWrappedAngleDiff_skew (θ_v θ_w : ℝ) :
    qmcWrappedAngleDiff θ_v θ_w = -qmcWrappedAngleDiff θ_w θ_v := by
  rw [qmcWrappedAngleDiff, ← neg_sub θ_w θ_v, Real.tan_neg, Real.arctan_neg, qmcWrappedAngleDiff]

/-- QMC sample apparent-power thermal feasibility predicate `√(p_{vwt,i}² + q_{vwt,i}²) ≤ S̅_{vw}`
for polar voltages `(mag_v, θ_v)` and `(mag_w, θ_w)` on a line with admittance `G + j B`. -/
def IsQMCSampleThermalFeasible (G B sMax mag_v mag_w θ_v θ_w : ℝ) : Prop :=
  Real.sqrt (
    (acComplexPowerFlow ⟨G, B⟩ (polarVoltage mag_v θ_v) (polarVoltage mag_w θ_w)).re ^ 2 +
    (acComplexPowerFlow ⟨G, B⟩ (polarVoltage mag_v θ_v) (polarVoltage mag_w θ_w)).im ^ 2) ≤ sMax
/-- Definitional expansion of `IsQMCSampleThermalFeasible`. -/
lemma isQMCSampleThermalFeasible_def (G B sMax mag_v mag_w θ_v θ_w : ℝ) :
    IsQMCSampleThermalFeasible G B sMax mag_v mag_w θ_v θ_w ↔
      Real.sqrt (
        (acComplexPowerFlow ⟨G, B⟩ (polarVoltage mag_v θ_v) (polarVoltage mag_w θ_w)).re ^ 2 +
        (acComplexPowerFlow ⟨G, B⟩ (polarVoltage mag_v θ_v) (polarVoltage mag_w θ_w)).im ^ 2) ≤
        sMax := Iff.rfl
/-- Equivalence characterization of `IsQMCSampleThermalFeasible`. -/
@[simp, grind =] lemma isQMCSampleThermalFeasible_iff {G B sMax mag_v mag_w θ_v θ_w : ℝ} :
    IsQMCSampleThermalFeasible G B sMax mag_v mag_w θ_v θ_w ↔
      Real.sqrt (
        (acComplexPowerFlow ⟨G, B⟩ (polarVoltage mag_v θ_v) (polarVoltage mag_w θ_w)).re ^ 2 +
        (acComplexPowerFlow ⟨G, B⟩ (polarVoltage mag_v θ_v) (polarVoltage mag_w θ_w)).im ^ 2) ≤
        sMax := Iff.rfl
/-- Equivalence between `IsQMCSampleThermalFeasible` and `‖acComplexPowerFlow ...‖ ≤ sMax`. -/
theorem isQMCSampleThermalFeasible_iff_norm_le (G B sMax mag_v mag_w θ_v θ_w : ℝ) :
    IsQMCSampleThermalFeasible G B sMax mag_v mag_w θ_v θ_w ↔
      ‖acComplexPowerFlow ⟨G, B⟩ (polarVoltage mag_v θ_v) (polarVoltage mag_w θ_w)‖ ≤ sMax := by
  set S := acComplexPowerFlow ⟨G, B⟩ (polarVoltage mag_v θ_v) (polarVoltage mag_w θ_w)
  have hnorm : Real.sqrt (S.re ^ 2 + S.im ^ 2) = ‖S‖ := by
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _), Real.sq_sqrt (by positivity),
      Complex.sq_norm, Complex.normSq_apply]; ring
  rw [isQMCSampleThermalFeasible_iff, hnorm]

/-- Empirical QC angle-difference and trigonometric bounds extracted via elementwise `inf'` and
`sup'` over a nonempty finite set `F` of retained feasible QMC sample indices. -/
noncomputable def qmcEmpiricalBounds {ι V : Type*} (F : Finset ι) (hF : F.Nonempty)
    (dTheta : ι → V → V → ℝ) : QCAngleTrigBounds V where
  dThetaL := fun v w ↦ F.inf' hF (fun i ↦ dTheta i v w)
  dThetaU := fun v w ↦ F.sup' hF (fun i ↦ dTheta i v w)
  cPrimeL := fun v w ↦ F.inf' hF (fun i ↦ Real.cos (dTheta i v w))
  cPrimeU := fun v w ↦ F.sup' hF (fun i ↦ Real.cos (dTheta i v w))
  sPrimeL := fun v w ↦ F.inf' hF (fun i ↦ Real.sin (dTheta i v w))
  sPrimeU := fun v w ↦ F.sup' hF (fun i ↦ Real.sin (dTheta i v w))
/-- Definitional expansion of `qmcEmpiricalBounds`. -/
lemma qmcEmpiricalBounds_def {ι V : Type*} (F : Finset ι) (hF : F.Nonempty)
    (dTheta : ι → V → V → ℝ) :
    qmcEmpiricalBounds F hF dTheta =
      ⟨fun v w ↦ F.inf' hF (fun i ↦ dTheta i v w), fun v w ↦ F.sup' hF (fun i ↦ dTheta i v w),
       fun v w ↦ F.inf' hF (fun i ↦ Real.cos (dTheta i v w)),
       fun v w ↦ F.sup' hF (fun i ↦ Real.cos (dTheta i v w)),
       fun v w ↦ F.inf' hF (fun i ↦ Real.sin (dTheta i v w)),
       fun v w ↦ F.sup' hF (fun i ↦ Real.sin (dTheta i v w))⟩ := rfl
/-- `dThetaL`-component of `qmcEmpiricalBounds`. -/
@[simp, grind =] lemma qmcEmpiricalBounds_dThetaL {ι V : Type*} (F : Finset ι) (hF : F.Nonempty)
    (dTheta : ι → V → V → ℝ) (v w : V) :
    (qmcEmpiricalBounds F hF dTheta).dThetaL v w = F.inf' hF (fun i ↦ dTheta i v w) := rfl
/-- `dThetaU`-component of `qmcEmpiricalBounds`. -/
@[simp, grind =] lemma qmcEmpiricalBounds_dThetaU {ι V : Type*} (F : Finset ι) (hF : F.Nonempty)
    (dTheta : ι → V → V → ℝ) (v w : V) :
    (qmcEmpiricalBounds F hF dTheta).dThetaU v w = F.sup' hF (fun i ↦ dTheta i v w) := rfl
/-- `cPrimeL`-component of `qmcEmpiricalBounds`. -/
@[simp, grind =] lemma qmcEmpiricalBounds_cPrimeL {ι V : Type*} (F : Finset ι) (hF : F.Nonempty)
    (dTheta : ι → V → V → ℝ) (v w : V) :
    (qmcEmpiricalBounds F hF dTheta).cPrimeL v w =
      F.inf' hF (fun i ↦ Real.cos (dTheta i v w)) := rfl
/-- `cPrimeU`-component of `qmcEmpiricalBounds`. -/
@[simp, grind =] lemma qmcEmpiricalBounds_cPrimeU {ι V : Type*} (F : Finset ι) (hF : F.Nonempty)
    (dTheta : ι → V → V → ℝ) (v w : V) :
    (qmcEmpiricalBounds F hF dTheta).cPrimeU v w =
      F.sup' hF (fun i ↦ Real.cos (dTheta i v w)) := rfl
/-- `sPrimeL`-component of `qmcEmpiricalBounds`. -/
@[simp, grind =] lemma qmcEmpiricalBounds_sPrimeL {ι V : Type*} (F : Finset ι) (hF : F.Nonempty)
    (dTheta : ι → V → V → ℝ) (v w : V) :
    (qmcEmpiricalBounds F hF dTheta).sPrimeL v w =
      F.inf' hF (fun i ↦ Real.sin (dTheta i v w)) := rfl
/-- `sPrimeU`-component of `qmcEmpiricalBounds`. -/
@[simp, grind =] lemma qmcEmpiricalBounds_sPrimeU {ι V : Type*} (F : Finset ι) (hF : F.Nonempty)
    (dTheta : ι → V → V → ℝ) (v w : V) :
    (qmcEmpiricalBounds F hF dTheta).sPrimeU v w =
      F.sup' hF (fun i ↦ Real.sin (dTheta i v w)) := rfl

/-- When all sampled angle differences `dTheta i v w` (`i ∈ F`) lie in `(-π / 2, π / 2)`, the
empirical lower and upper angle bounds satisfy `-(π / 2) < dThetaL v w ≤ dThetaU v w < π / 2`. -/
theorem qmcEmpiricalBounds_dTheta_mem_Ioo {ι V : Type*} {F : Finset ι} (hF : F.Nonempty)
    {dTheta : ι → V → V → ℝ} {v w : V}
    (hIoo : ∀ i ∈ F, -(Real.pi / 2) < dTheta i v w ∧ dTheta i v w < Real.pi / 2) :
    -(Real.pi / 2) < (qmcEmpiricalBounds F hF dTheta).dThetaL v w ∧
      (qmcEmpiricalBounds F hF dTheta).dThetaL v w ≤
        (qmcEmpiricalBounds F hF dTheta).dThetaU v w ∧
      (qmcEmpiricalBounds F hF dTheta).dThetaU v w < Real.pi / 2 := by
  rw [qmcEmpiricalBounds_dThetaL, qmcEmpiricalBounds_dThetaU]
  refine ⟨(Finset.lt_inf'_iff hF).mpr fun i hi ↦ (hIoo i hi).1, ?_,
    (Finset.sup'_lt_iff hF).mpr fun i hi ↦ (hIoo i hi).2⟩
  obtain ⟨i₀, hi₀⟩ := hF
  exact (Finset.inf'_le _ hi₀).trans (Finset.le_sup' (fun i ↦ dTheta i v w) hi₀)

/-- Automatic `(-π / 2, π / 2)` range guarantee for `qmcEmpiricalBounds` extracted from wrapped
angle differences `qmcWrappedAngleDiff`, ensuring that `inCosEnvelope_cos` and `inSinEnvelope_sin`
hypotheses hold unconditionally for any nonempty sample set `F`. -/
theorem qmcEmpiricalBounds_wrapped_mem_Ioo {ι V : Type*} (F : Finset ι) (hF : F.Nonempty)
    (θ : ι → V → ℝ) (v w : V) :
    let bds := qmcEmpiricalBounds F hF (fun i u u' ↦ qmcWrappedAngleDiff (θ i u) (θ i u'));
    -(Real.pi / 2) < bds.dThetaL v w ∧ bds.dThetaL v w ≤ bds.dThetaU v w ∧
      bds.dThetaU v w < Real.pi / 2 :=
  qmcEmpiricalBounds_dTheta_mem_Ioo hF fun i _ ↦ qmcWrappedAngleDiff_mem_Ioo (θ i v) (θ i w)

/-- Pointwise sample coverage: every retained sample index `i ∈ F` lies within all three extracted
intervals (`dTheta`, `cPrime`, and `sPrime`) of `qmcEmpiricalBounds F hF dTheta`. -/
theorem qmcEmpiricalBounds_mem_of_mem {ι V : Type*} {F : Finset ι} (hF : F.Nonempty)
    (dTheta : ι → V → V → ℝ) {i : ι} (hi : i ∈ F) (v w : V) :
    ((qmcEmpiricalBounds F hF dTheta).dThetaL v w ≤ dTheta i v w ∧
      dTheta i v w ≤ (qmcEmpiricalBounds F hF dTheta).dThetaU v w) ∧
    ((qmcEmpiricalBounds F hF dTheta).cPrimeL v w ≤ Real.cos (dTheta i v w) ∧
      Real.cos (dTheta i v w) ≤ (qmcEmpiricalBounds F hF dTheta).cPrimeU v w) ∧
    ((qmcEmpiricalBounds F hF dTheta).sPrimeL v w ≤ Real.sin (dTheta i v w) ∧
      Real.sin (dTheta i v w) ≤ (qmcEmpiricalBounds F hF dTheta).sPrimeU v w) := by
  simp only [qmcEmpiricalBounds_dThetaL, qmcEmpiricalBounds_dThetaU, qmcEmpiricalBounds_cPrimeL,
    qmcEmpiricalBounds_cPrimeU, qmcEmpiricalBounds_sPrimeL, qmcEmpiricalBounds_sPrimeU]
  exact ⟨⟨Finset.inf'_le _ hi, Finset.le_sup' (fun j ↦ dTheta j v w) hi⟩,
    ⟨Finset.inf'_le _ hi, Finset.le_sup' (fun j ↦ Real.cos (dTheta j v w)) hi⟩,
    ⟨Finset.inf'_le _ hi, Finset.le_sup' (fun j ↦ Real.sin (dTheta j v w)) hi⟩⟩

/-- Every sampled phase-angle trajectory `θ i` (`i ∈ F`) whose edge angle differences lie in
`(-π / 2, π / 2)` satisfies `IsAdmissibleQCBounds` under `qmcEmpiricalBounds F hF` extracted from
`qmcWrappedAngleDiff`. -/
theorem isAdmissibleQCBounds_qmcEmpiricalBounds_of_mem {ι V T : Type*} {net : PowerNetwork V}
    {F : Finset ι} (hF : F.Nonempty) {θ : ι → V → T → ℝ} {i : ι} (hi : i ∈ F) (t₀ : T)
    (hconst : ∀ (v w : V) (t : T), net.graph.Adj v w → θ i v t - θ i w t = θ i v t₀ - θ i w t₀)
    (hIoo : ∀ v w : V, net.graph.Adj v w →
      -(Real.pi / 2) < θ i v t₀ - θ i w t₀ ∧ θ i v t₀ - θ i w t₀ < Real.pi / 2) :
    IsAdmissibleQCBounds net
      (qmcEmpiricalBounds F hF (fun j v w ↦ qmcWrappedAngleDiff (θ j v t₀) (θ j w t₀)))
      (θ i) := fun v w t hadj ↦ by
  have hmem := qmcEmpiricalBounds_mem_of_mem hF
    (fun j u u' ↦ qmcWrappedAngleDiff (θ j u t₀) (θ j u' t₀)) hi v w
  rwa [hconst v w t hadj, ← qmcWrappedAngleDiff_eq_sub (hIoo v w hadj).1 (hIoo v w hadj).2]

/-- Sample-set monotonicity of empirical angle-difference intervals for `F₁ ⊆ F₂`. -/
theorem qmcEmpiricalBounds_dTheta_subset {ι V : Type*} {F₁ F₂ : Finset ι}
    (hF₁ : F₁.Nonempty) (hF₂ : F₂.Nonempty) (hsub : F₁ ⊆ F₂)
    (dTheta : ι → V → V → ℝ) (v w : V) :
    Set.Icc ((qmcEmpiricalBounds F₁ hF₁ dTheta).dThetaL v w)
        ((qmcEmpiricalBounds F₁ hF₁ dTheta).dThetaU v w) ⊆
      Set.Icc ((qmcEmpiricalBounds F₂ hF₂ dTheta).dThetaL v w)
        ((qmcEmpiricalBounds F₂ hF₂ dTheta).dThetaU v w) := by
  simp only [qmcEmpiricalBounds_dThetaL, qmcEmpiricalBounds_dThetaU]
  exact Set.Icc_subset_Icc (Finset.inf'_mono _ hsub hF₁) (Finset.sup'_mono _ hsub hF₁)

/-- Sample-set monotonicity of empirical cosine intervals for `F₁ ⊆ F₂`. -/
theorem qmcEmpiricalBounds_cPrime_subset {ι V : Type*} {F₁ F₂ : Finset ι}
    (hF₁ : F₁.Nonempty) (hF₂ : F₂.Nonempty) (hsub : F₁ ⊆ F₂)
    (dTheta : ι → V → V → ℝ) (v w : V) :
    Set.Icc ((qmcEmpiricalBounds F₁ hF₁ dTheta).cPrimeL v w)
        ((qmcEmpiricalBounds F₁ hF₁ dTheta).cPrimeU v w) ⊆
      Set.Icc ((qmcEmpiricalBounds F₂ hF₂ dTheta).cPrimeL v w)
        ((qmcEmpiricalBounds F₂ hF₂ dTheta).cPrimeU v w) := by
  simp only [qmcEmpiricalBounds_cPrimeL, qmcEmpiricalBounds_cPrimeU]
  exact Set.Icc_subset_Icc (Finset.inf'_mono _ hsub hF₁) (Finset.sup'_mono _ hsub hF₁)

/-- Sample-set monotonicity of empirical sine intervals for `F₁ ⊆ F₂`. -/
theorem qmcEmpiricalBounds_sPrime_subset {ι V : Type*} {F₁ F₂ : Finset ι}
    (hF₁ : F₁.Nonempty) (hF₂ : F₂.Nonempty) (hsub : F₁ ⊆ F₂)
    (dTheta : ι → V → V → ℝ) (v w : V) :
    Set.Icc ((qmcEmpiricalBounds F₁ hF₁ dTheta).sPrimeL v w)
        ((qmcEmpiricalBounds F₁ hF₁ dTheta).sPrimeU v w) ⊆
      Set.Icc ((qmcEmpiricalBounds F₂ hF₂ dTheta).sPrimeL v w)
        ((qmcEmpiricalBounds F₂ hF₂ dTheta).sPrimeU v w) := by
  simp only [qmcEmpiricalBounds_sPrimeL, qmcEmpiricalBounds_sPrimeU]
  exact Set.Icc_subset_Icc (Finset.inf'_mono _ hsub hF₁) (Finset.sup'_mono _ hsub hF₁)

/-- Sample-set monotonicity of `IsAdmissibleQCBounds` under `F₁ ⊆ F₂`. -/
theorem isAdmissibleQCBounds_qmcEmpiricalBounds_mono {ι V T : Type*} {net : PowerNetwork V}
    {F₁ F₂ : Finset ι} (hF₁ : F₁.Nonempty) (hF₂ : F₂.Nonempty) (hsub : F₁ ⊆ F₂)
    {dTheta : ι → V → V → ℝ} {θ : V → T → ℝ}
    (h : IsAdmissibleQCBounds net (qmcEmpiricalBounds F₁ hF₁ dTheta) θ) :
    IsAdmissibleQCBounds net (qmcEmpiricalBounds F₂ hF₂ dTheta) θ :=
  h.mono
    (fun v w _ ↦ by
      simp only [qmcEmpiricalBounds_dThetaL, qmcEmpiricalBounds_dThetaU]
      exact ⟨Finset.inf'_mono _ hsub hF₁, Finset.sup'_mono _ hsub hF₁⟩)
    (fun v w _ ↦ by
      simp only [qmcEmpiricalBounds_cPrimeL, qmcEmpiricalBounds_cPrimeU]
      exact ⟨Finset.inf'_mono _ hsub hF₁, Finset.sup'_mono _ hsub hF₁⟩)
    (fun v w _ ↦ by
      simp only [qmcEmpiricalBounds_sPrimeL, qmcEmpiricalBounds_sPrimeU]
      exact ⟨Finset.inf'_mono _ hsub hF₁, Finset.sup'_mono _ hsub hF₁⟩)

/-- Sample-set monotonicity of ACOPF polar-lift coverage: when `F₁ ⊆ F₂` and wrapped QMC bounds are
used, every conservative ACOPF operating point `(mag, θ, pFlow, qFlow)` covered by
`qmcEmpiricalBounds F₁` lifts via `qcLiftPolar` into `IsQCRelaxationFeasible` under
`qmcEmpiricalBounds F₂`. -/
theorem isQCRelaxationFeasible_qcLiftPolar_qmcEmpiricalBounds_mono {ι V T : Type*}
    {net : PowerNetwork V} {F₁ F₂ : Finset ι} (hF₁ : F₁.Nonempty) (hF₂ : F₂.Nonempty)
    (hsub : F₁ ⊆ F₂) {θ_samp : ι → V → ℝ} {mag θ : V → T → ℝ} {pFlow qFlow : V → V → T → ℝ}
    (hvMin : ∀ v : V, 0 ≤ net.vMin v) (hmag : ∀ (v : V) (t : T), 0 ≤ mag v t)
    (hbds₁ : IsAdmissibleQCBounds net
      (qmcEmpiricalBounds F₁ hF₁ (fun i v w ↦ qmcWrappedAngleDiff (θ_samp i v) (θ_samp i w))) θ)
    (hAC : IsConservativeACOPFFeasible net (fun v t ↦ polarVoltage (mag v t) (θ v t))
      pFlow qFlow) :
    IsQCRelaxationFeasible net
      (qmcEmpiricalBounds F₂ hF₂ (fun i v w ↦ qmcWrappedAngleDiff (θ_samp i v) (θ_samp i w)))
      (qcLiftPolar mag θ pFlow qFlow) :=
  hAC.isQCRelaxationFeasible hvMin
    (fun v w _ ↦
      let hIoo := qmcEmpiricalBounds_wrapped_mem_Ioo F₂ hF₂ θ_samp v w
      ⟨hIoo.1.le, hIoo.2.2.le⟩)
    (isAdmissibleQCBounds_qmcEmpiricalBounds_mono hF₁ hF₂ hsub hbds₁) hmag

/-- Local QMC sampled bus voltage magnitude
`|V_{vt,i}| = V_{vt}^{\mathrm{Jabr}} + ε_V ξ ((V̅_v - V̲_v) / 2)` around a Jabr solution. -/
noncomputable def qmcLocalMag (vJabr epsV vMin vMax xiMag : ℝ) : ℝ :=
  vJabr + epsV * xiMag * ((vMax - vMin) / 2)
/-- Definitional expansion of `qmcLocalMag`. -/
lemma qmcLocalMag_def (vJabr epsV vMin vMax xiMag : ℝ) :
    qmcLocalMag vJabr epsV vMin vMax xiMag = vJabr + epsV * xiMag * ((vMax - vMin) / 2) := rfl
/-- Pointwise evaluation of `qmcLocalMag`. -/
@[simp, grind =] lemma qmcLocalMag_apply (vJabr epsV vMin vMax xiMag : ℝ) :
    qmcLocalMag vJabr epsV vMin vMax xiMag = vJabr + epsV * xiMag * ((vMax - vMin) / 2) := rfl
/-- Local QMC magnitude neighborhood bound for `0 ≤ epsV`, `vMin ≤ vMax`, and `xiMag ∈ [0, 1]`. -/
theorem qmcLocalMag_mem_Icc {vJabr epsV vMin vMax xiMag : ℝ} (heps : 0 ≤ epsV)
    (hv : vMin ≤ vMax) (hxi : 0 ≤ xiMag ∧ xiMag ≤ 1) :
    vJabr ≤ qmcLocalMag vJabr epsV vMin vMax xiMag ∧
      qmcLocalMag vJabr epsV vMin vMax xiMag ≤ vJabr + epsV * ((vMax - vMin) / 2) := by
  rw [qmcLocalMag_def]
  have h1 : 0 ≤ epsV * xiMag * ((vMax - vMin) / 2) :=
    mul_nonneg (mul_nonneg heps hxi.1) (by linarith)
  have h2 : epsV * xiMag * ((vMax - vMin) / 2) ≤ epsV * 1 * ((vMax - vMin) / 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxi.2 heps) (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Local QMC sampled bus voltage phase angle
`θ_{vt,i} = θ_{vt}^{\mathrm{Jabr}} + ε_θ π (2 ξ - 1)` around a Jabr solution. -/
noncomputable def qmcLocalAngle (thetaJabr epsTheta xiAng : ℝ) : ℝ :=
  thetaJabr + epsTheta * Real.pi * (2 * xiAng - 1)
/-- Definitional expansion of `qmcLocalAngle`. -/
lemma qmcLocalAngle_def (thetaJabr epsTheta xiAng : ℝ) :
    qmcLocalAngle thetaJabr epsTheta xiAng = thetaJabr + epsTheta * Real.pi * (2 * xiAng - 1) := rfl
/-- Pointwise evaluation of `qmcLocalAngle`. -/
@[simp, grind =] lemma qmcLocalAngle_apply (thetaJabr epsTheta xiAng : ℝ) :
    qmcLocalAngle thetaJabr epsTheta xiAng = thetaJabr + epsTheta * Real.pi * (2 * xiAng - 1) := rfl
/-- Local QMC angle neighborhood bound `|qmcLocalAngle - thetaJabr| ≤ epsTheta * π`. -/
theorem qmcLocalAngle_mem_Icc {thetaJabr epsTheta xiAng : ℝ} (heps : 0 ≤ epsTheta)
    (hxi : 0 ≤ xiAng ∧ xiAng ≤ 1) :
    thetaJabr - epsTheta * Real.pi ≤ qmcLocalAngle thetaJabr epsTheta xiAng ∧
      qmcLocalAngle thetaJabr epsTheta xiAng ≤ thetaJabr + epsTheta * Real.pi := by
  rw [qmcLocalAngle_def]
  have hep : 0 ≤ epsTheta * Real.pi := mul_nonneg heps Real.pi_pos.le
  exact ⟨by nlinarith, by nlinarith⟩
/-- At `thetaJabr = 0` and `epsTheta = 1`, `qmcLocalAngle` recovers `qmcGlobalAngle`. -/
@[grind =] theorem qmcLocalAngle_zero_one (xiAng : ℝ) :
    qmcLocalAngle 0 1 xiAng = qmcGlobalAngle xiAng := by
  simp [qmcLocalAngle, qmcGlobalAngle]

/-- Two-stage local-QMC / Jabr-baseline fallback selector: returns `q.jabr` when `qOpt = some q`
satisfies `IsQCRelaxationFeasible net bds q`, and falls back to `jBase` otherwise. -/
noncomputable def qmcLocalWithJabrFallback {V T : Type*} (net : PowerNetwork V)
    (bds : QCAngleTrigBounds V) (jBase : JabrVariables V T)
    (qOpt : Option (QCVariables V T)) : JabrVariables V T := by
  classical
  exact match qOpt with
  | some q => if IsQCRelaxationFeasible net bds q then q.jabr else jBase
  | none => jBase
/-- Definitional expansion of `qmcLocalWithJabrFallback` at `none`. -/
@[simp, grind =] lemma qmcLocalWithJabrFallback_none {V T : Type*} (net : PowerNetwork V)
    (bds : QCAngleTrigBounds V) (jBase : JabrVariables V T) :
    qmcLocalWithJabrFallback net bds jBase none = jBase := rfl
/-- When `q` is QC-feasible, `qmcLocalWithJabrFallback` selects `q.jabr`. -/
theorem qmcLocalWithJabrFallback_some_of_feasible {V T : Type*} {net : PowerNetwork V}
    {bds : QCAngleTrigBounds V} (jBase : JabrVariables V T) {q : QCVariables V T}
    (hq : IsQCRelaxationFeasible net bds q) :
    qmcLocalWithJabrFallback net bds jBase (some q) = q.jabr := by
  classical
  dsimp [qmcLocalWithJabrFallback]; split_ifs; rfl
/-- When the locally-sampled QC subproblem is infeasible, `qmcLocalWithJabrFallback` returns `jBase`
for every `qOpt`. -/
theorem qmcLocalWithJabrFallback_eq_jBase_of_infeasible {V T : Type*} {net : PowerNetwork V}
    {bds : QCAngleTrigBounds V} (jBase : JabrVariables V T) (qOpt : Option (QCVariables V T))
    (hinfeas : ¬ ∃ q : QCVariables V T, IsQCRelaxationFeasible net bds q) :
    qmcLocalWithJabrFallback net bds jBase qOpt = jBase := by
  classical
  cases qOpt with
  | none => rfl
  | some q =>
    dsimp [qmcLocalWithJabrFallback]
    split_ifs with h
    · exact absurd ⟨q, h⟩ hinfeas
    · rfl
/-- Unconditional Jabr SOCP feasibility guarantee of `qmcLocalWithJabrFallback`. -/
theorem isJabrSOCPFeasible_qmcLocalWithJabrFallback {V T : Type*} {net : PowerNetwork V}
    {bds : QCAngleTrigBounds V} {jBase : JabrVariables V T}
    (hjBase : IsJabrSOCPFeasible net jBase) (qOpt : Option (QCVariables V T)) :
    IsJabrSOCPFeasible net (qmcLocalWithJabrFallback net bds jBase qOpt) := by
  classical
  cases qOpt with
  | none => exact hjBase
  | some q =>
    dsimp [qmcLocalWithJabrFallback]
    split_ifs with hq
    · exact hq.isJabrSOCPFeasible
    · exact hjBase

/-- **Finite-Sample Strict Approximation / Non-Relaxation Theorem**: on the meshed 3-bus AC network
`meshedTriangleNet 1 (-1)`, for **every** nonempty finite sample set `F : Finset ι` and **every**
sampled angle family `θ_samp : ι → Fin 3 → Unit → ℝ`, there exists a conservative- and
classical-ACOPF-feasible polar operating point `(mag, θ, pFlow, qFlow)` with all edge angle
differences strictly inside `(-π / 2, π / 2)` whose polar lift `qcLiftPolar mag θ pFlow qFlow` is
**not** feasible for `IsQCRelaxationFeasible` under `qmcEmpiricalBounds F`. -/
theorem qmcEmpiricalBounds_not_strict_relaxation {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (θ_samp : ι → Fin 3 → Unit → ℝ) :
    let net := meshedTriangleNet 1 (-1);
    let bds := qmcEmpiricalBounds F hF
      (fun i v w ↦ qmcWrappedAngleDiff (θ_samp i v ()) (θ_samp i w ()));
    net.IsMeshed ∧
      ∃ (mag θ : Fin 3 → Unit → ℝ) (pFlow qFlow : Fin 3 → Fin 3 → Unit → ℝ),
        (∀ (v : Fin 3) (t : Unit), 0 < mag v t) ∧
        (∀ v w : Fin 3, net.graph.Adj v w →
          -(Real.pi / 2) < θ v () - θ w () ∧ θ v () - θ w () < Real.pi / 2) ∧
        IsConservativeACOPFFeasible net (fun v t ↦ polarVoltage (mag v t) (θ v t)) pFlow qFlow ∧
        IsClassicalACOPFFeasible net (fun v t ↦ polarVoltage (mag v t) (θ v t)) pFlow qFlow ∧
        ¬ IsQCRelaxationFeasible net bds (qcLiftPolar mag θ pFlow qFlow) := by
  dsimp only
  let net := meshedTriangleNet 1 (-1)
  let dTheta := fun i v w ↦ qmcWrappedAngleDiff (θ_samp i v ()) (θ_samp i w ())
  let bds := qmcEmpiricalBounds F hF dTheta
  obtain ⟨hL, hLU, hU⟩ :
      -(Real.pi / 2) < bds.dThetaL 1 0 ∧ bds.dThetaL 1 0 ≤ bds.dThetaU 1 0 ∧
        bds.dThetaU 1 0 < Real.pi / 2 :=
    qmcEmpiricalBounds_wrapped_mem_Ioo F hF (fun i v ↦ θ_samp i v ()) 1 0
  let δ := (bds.dThetaU 1 0 + Real.pi / 2) / 2
  have hU_lt : bds.dThetaU 1 0 < δ := by dsimp [δ]; linarith
  have hδL : -(Real.pi / 2) < δ := by dsimp [δ]; linarith
  have hδU : δ < Real.pi / 2 := by dsimp [δ]; linarith
  have hsPrimeU_lt : bds.sPrimeU 1 0 < Real.sin δ :=
    (Finset.sup'_lt_iff hF).mpr fun i hi ↦
      Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (qmcWrappedAngleDiff_mem_Ioo (θ_samp i 1 ()) (θ_samp i 0 ())).1.le hδU.le
        ((Finset.le_sup' (fun j ↦ dTheta j 1 0) hi).trans_lt hU_lt)
  let mag : Fin 3 → Unit → ℝ := fun _ _ ↦ 1
  let θ : Fin 3 → Unit → ℝ := ![fun _ ↦ 0, fun _ ↦ δ, fun _ ↦ 0]
  let pFlow : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
    (acComplexPowerFlow (net.seriesAdmittance v w)
      (polarVoltage (mag v t) (θ v t)) (polarVoltage (mag w t) (θ w t))).re
  let qFlow : Fin 3 → Fin 3 → Unit → ℝ := fun v w t ↦
    (acComplexPowerFlow (net.seriesAdmittance v w)
      (polarVoltage (mag v t) (θ v t)) (polarVoltage (mag w t) (θ w t))).im
  have hcons := meshedTriangleNet_unitPolar_conservativeFeasible θ rfl
  have hvMin_pos : ∀ v : Fin 3, 0 < net.vMin v := fun _ ↦ by change (0 : ℝ) < 9 / 10; norm_num
  refine ⟨meshedTriangleNet_isMeshed 1 (-1), mag, θ, pFlow, qFlow,
    fun _ _ ↦ zero_lt_one, ?_, hcons, hcons.isClassicalACOPFFeasible hvMin_pos, ?_⟩
  · intro v w _
    fin_cases v <;> fin_cases w <;> dsimp [θ] <;> constructor <;> linarith [Real.pi_pos]
  · intro hqc
    have hms := hqc.2.2.2.2.2.1 1 0 () (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 0)
    simp only [qcLiftPolar_m, qcLiftPolar_sPrime, qcLiftPolar_jabr, jabrLiftComplex_s,
      jabrComplexS_polarVoltage, jabrPolarS_apply, mag, θ, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, sub_zero, mul_one, one_mul] at hms
    linarith [hms.mem_bounds.2.2]

/-- Concrete instantiated witness of finite-sample QMC strict approximation on the meshed 3-bus
network `meshedTriangleNet 1 (-1)`: there exists a nonempty finite sample set `F : Finset (Fin 2)`
of conservative-ACOPF-feasible polar operating points whose extracted `qmcEmpiricalBounds F` have
strictly non-degenerate angle intervals `dThetaL v w < dThetaU v w` on every edge and cover every
sample in `F` via `qcLiftPolar`, yet exclude another conservative-ACOPF-feasible operating point on
the same network. -/
theorem exists_finite_qmc_strict_approximation :
    let net := meshedTriangleNet 1 (-1);
    ∃ (F : Finset (Fin 2)) (hF : F.Nonempty)
      (mag_s θ_s : Fin 2 → Fin 3 → Unit → ℝ)
      (p_s q_s : Fin 2 → Fin 3 → Fin 3 → Unit → ℝ),
      let bds := qmcEmpiricalBounds F hF
        (fun i v w ↦ qmcWrappedAngleDiff (θ_s i v ()) (θ_s i w ()));
      net.IsMeshed ∧
      (∀ v w : Fin 3, net.graph.Adj v w → bds.dThetaL v w < bds.dThetaU v w) ∧
      (∀ i ∈ F, IsConservativeACOPFFeasible net
        (fun v t ↦ polarVoltage (mag_s i v t) (θ_s i v t)) (p_s i) (q_s i)) ∧
      (∀ i ∈ F, IsQCRelaxationFeasible net bds
        (qcLiftPolar (mag_s i) (θ_s i) (p_s i) (q_s i))) ∧
      (∃ (mag θ : Fin 3 → Unit → ℝ) (pFlow qFlow : Fin 3 → Fin 3 → Unit → ℝ),
        IsConservativeACOPFFeasible net (fun v t ↦ polarVoltage (mag v t) (θ v t)) pFlow qFlow ∧
        ¬ IsQCRelaxationFeasible net bds (qcLiftPolar mag θ pFlow qFlow)) := by
  dsimp only
  let net := meshedTriangleNet 1 (-1)
  let F : Finset (Fin 2) := Finset.univ; have hF : F.Nonempty := Finset.univ_nonempty
  let mag_s : Fin 2 → Fin 3 → Unit → ℝ := fun _ _ _ ↦ 1
  let θ_s : Fin 2 → Fin 3 → Unit → ℝ :=
    ![![fun _ ↦ 0, fun _ ↦ -(Real.pi / 12), fun _ ↦ Real.pi / 12],
      ![fun _ ↦ 0, fun _ ↦ Real.pi / 12, fun _ ↦ -(Real.pi / 12)]]
  let dTheta := fun i v w ↦ qmcWrappedAngleDiff (θ_s i v ()) (θ_s i w ())
  let p_s : Fin 2 → Fin 3 → Fin 3 → Unit → ℝ := fun i v w t ↦
    (acComplexPowerFlow (net.seriesAdmittance v w)
      (polarVoltage (mag_s i v t) (θ_s i v t)) (polarVoltage (mag_s i w t) (θ_s i w t))).re
  let q_s : Fin 2 → Fin 3 → Fin 3 → Unit → ℝ := fun i v w t ↦
    (acComplexPowerFlow (net.seriesAdmittance v w)
      (polarVoltage (mag_s i v t) (θ_s i v t)) (polarVoltage (mag_s i w t) (θ_s i w t))).im
  have hθ_Ioo : ∀ (i : Fin 2) (v w : Fin 3),
      -(Real.pi / 2) < θ_s i v () - θ_s i w () ∧ θ_s i v () - θ_s i w () < Real.pi / 2 :=
    fun i v w ↦ by
      fin_cases i <;> fin_cases v <;> fin_cases w <;> dsimp [θ_s] <;>
        constructor <;> linarith [Real.pi_pos]
  have hcons_s : ∀ i : Fin 2, IsConservativeACOPFFeasible net
      (fun v t ↦ polarVoltage (mag_s i v t) (θ_s i v t)) (p_s i) (q_s i) := fun i ↦
    meshedTriangleNet_unitPolar_conservativeFeasible (θ_s i) (by fin_cases i <;> rfl)
  refine ⟨F, hF, mag_s, θ_s, p_s, q_s, meshedTriangleNet_isMeshed 1 (-1),
    fun v w hadj ↦ ?_, fun i _ ↦ hcons_s i, fun i hi ↦ ?_, ?_⟩
  · change (qmcEmpiricalBounds F hF dTheta).dThetaL v w <
        (qmcEmpiricalBounds F hF dTheta).dThetaU v w
    obtain ⟨⟨hL0, hU0⟩, _⟩ :=
      qmcEmpiricalBounds_mem_of_mem hF dTheta (Finset.mem_univ (0 : Fin 2)) v w
    obtain ⟨⟨hL1, hU1⟩, _⟩ :=
      qmcEmpiricalBounds_mem_of_mem hF dTheta (Finset.mem_univ (1 : Fin 2)) v w
    have hd0 : dTheta 0 v w = _ := qmcWrappedAngleDiff_eq_sub (hθ_Ioo 0 v w).1 (hθ_Ioo 0 v w).2
    have hd1 : dTheta 1 v w = _ := qmcWrappedAngleDiff_eq_sub (hθ_Ioo 1 v w).1 (hθ_Ioo 1 v w).2
    fin_cases v <;> fin_cases w <;>
      first | exact absurd rfl hadj.ne |
        { dsimp [θ_s] at hL0 hU0 hL1 hU1 hd0 hd1 ⊢; linarith [Real.pi_pos] }
  · exact (hcons_s i).isQCRelaxationFeasible
      (fun _ ↦ by change (0 : ℝ) ≤ 9 / 10; norm_num)
      (fun v w _ ↦
        let hIoo := qmcEmpiricalBounds_wrapped_mem_Ioo F hF (fun j u ↦ θ_s j u ()) v w
        ⟨hIoo.1.le, hIoo.2.2.le⟩)
      (isAdmissibleQCBounds_qmcEmpiricalBounds_of_mem hF hi () (fun _ _ _ _ ↦ rfl)
        fun v w _ ↦ hθ_Ioo i v w)
      (fun _ _ ↦ zero_le_one)
  · rcases qmcEmpiricalBounds_not_strict_relaxation F hF θ_s with ⟨_, m, θ, p, q, _, _, hc, _, hn⟩
    exact ⟨m, θ, p, q, hc, hn⟩

end QMCSampling

end Papers.arxiv_2602_14136
