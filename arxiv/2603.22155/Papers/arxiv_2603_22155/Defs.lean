module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhankun Luo, M. Berk Sahin, Antesh
   Upadhyay, Behzad Sharif, Abolfazl Hashemi, "RAMPAGE: RAndomized Mid-Point for debiAsed
   Gradient Extrapolation", arXiv:2603.22155 (v2), https://arxiv.org/abs/2603.22155. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.Minimax.SaddleOperator
public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone
public import PaperLib.Optimization.MonotoneOperator.EnlargementCalculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
# Core Definitions and Conditioning Lemmas for RAMPAGE and RAMPAGE+

Core algorithmic recurrences, operator assumptions, scalar convergence constants, restricted VI gap,
and uniform-step conditioning lemmas for `arXiv:2603.22155v2`.

## Main declarations

- **Operator predicates (`ass:func`, `ass:sfo`)**: `IsLipschitzOp`,
  `IsAlphaSymmetricLipschitz`, `IsMonotoneOp`, `IsCocoerciveOp`, `IsCohypomonotoneOp`,
  `IsStochasticFirstOrderOracle`.
- **Scalar constants**: `prop1K0`, `prop1K1`, `prop1K2`, `alphaC`, `alphaStepSize`,
  `rampageCocoerciveConst`, `rampageCohypoConst`, `rampagePlusCocoerciveConst`,
  `rampagePlusCohypoConst`, `ssConst`.
- **Algorithms**: `egField`, `egStep`, `rampageMid`, `rampageField`, `rampageStep`,
  `rampageSeq`, `rampagePlusAntiMid`, `rampagePlusField`, `rampagePlusStep`, `rampagePlusSeq`,
  `ssRampageMid`, `ssRampageStep`, `ssRampageSeq`, `ssRampagePlusMid`,
  `ssRampagePlusAntiMid`, `ssRampagePlusStep`, `ssRampagePlusSeq`, `sfoRampageMid`,
  `sfoRampageStep`, `sfoRampageSeq`, `sfoRampagePlusMid`, `sfoRampagePlusAntiMid`,
  `sfoRampagePlusStep`, `sfoRampagePlusSeq`, `restrictedGap`, `scaledLineIntegral`.
- **Uniform-step conditioning & prefix integration**: `ae_mem_Icc_of_hasLaw_uniformMeasure`,
  `indepFun_finPrefix_of_iIndepFun`, `integral_comp_finPrefix_step`.

## Source correspondence

Read against `arXiv.tex` (`arXiv:2603.22155v2`):
- Assumption 1 (`ass:func`, Section 2, lines 209–220): `IsLipschitzOp`,
  `IsAlphaSymmetricLipschitz`, `IsMonotoneOp`, `IsCocoerciveOp`, `IsCohypomonotoneOp`.
- Assumption 2 (`ass:sfo`, Section 3.3.2, lines 403–408): `IsStochasticFirstOrderOracle`.
- Proposition 2 / adaptive step constants (Section 2, line 232; Section 3.1, line 304;
  Appendix E.1, line 672): `prop1K0`, `prop1K1`, `prop1K2`, `alphaC`, `alphaStepSize`.
- Rate denominators: `rampagePlusCocoerciveConst` (Theorem 1, line 277), `rampagePlusCohypoConst`
  (Theorem 2, line 285), `ssConst` (Theorems 4 and 10, lines 356, 695), `rampageCocoerciveConst`
  (Theorem 7, line 649), `rampageCohypoConst` (Theorem 8, line 660).
- Unconstrained schemes & line integral: `egField`, `egStep` (`eq:eg`, Section 1.1, lines 80–83);
  `scaledLineIntegral` (`eq:intro_line_integral`, line 107; `eq:generalized_integral`, Appendix D,
  line 583); `rampageMid`, `rampageField`, `rampageStep`, `rampageSeq` (`eq:rampage`, Section 3,
  lines 248–254; Appendix E, lines 636–642); `rampagePlusAntiMid`, `rampagePlusField`,
  `rampagePlusStep`, `rampagePlusSeq` (`eq:rampage+`, Section 3, lines 257–265).
- Constrained VI schemes & gap: `ssRampageMid`, `ssRampageStep`, `ssRampageSeq` (Section 3.2,
  lines 330–336; Appendix E.2, lines 687–692); `ssRampagePlusAntiMid`, `ssRampagePlusStep`,
  `ssRampagePlusSeq` (Section 3.2, lines 340–347); `restrictedGap` (Section 2, line 235).
- Stochastic game schemes: `sfoRampageMid`, `sfoRampageStep`, `sfoRampageSeq`,
  `sfoRampagePlusAntiMid`, `sfoRampagePlusStep`, `sfoRampagePlusSeq` (Section 3.3.2,
  lines 411–420; Appendix E.3.2, lines 726–731; Appendices F.7 & G.7, lines 1093–1155 &
  1493–1553).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2603_22155

section OperatorClassesNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Operator `F : E → E` is `L`-Lipschitz continuous with positive constant `L > 0`. -/
@[expose]
def IsLipschitzOp (L : ℝ) (F : E → E) : Prop :=
  0 < L ∧ ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖

omit [NormedSpace ℝ E] in
/-- Definitional characterization of `IsLipschitzOp`. -/
theorem isLipschitzOp_def (L : ℝ) (F : E → E) :
    IsLipschitzOp L F = (0 < L ∧ ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) := rfl

omit [NormedSpace ℝ E] in
@[simp]
theorem isLipschitzOp_iff {L : ℝ} {F : E → E} :
    IsLipschitzOp L F ↔ 0 < L ∧ ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖ := Iff.rfl

omit [NormedSpace ℝ E] in
/-- Strict positivity of the Lipschitz constant `L` from `IsLipschitzOp L F`. -/
theorem IsLipschitzOp.pos {L : ℝ} {F : E → E} (hF : IsLipschitzOp L F) : 0 < L := hF.1

omit [NormedSpace ℝ E] in
/-- Pointwise Lipschitz bound `‖F x - F y‖ ≤ L * ‖x - y‖`. -/
theorem IsLipschitzOp.norm_sub_le {L : ℝ} {F : E → E} (hF : IsLipschitzOp L F) (x y : E) :
    ‖F x - F y‖ ≤ L * ‖x - y‖ := hF.2 x y

omit [NormedSpace ℝ E] in
/-- Mathlib `LipschitzWith` instance extracted from `IsLipschitzOp L F`. -/
theorem IsLipschitzOp.lipschitzWith {L : ℝ} {F : E → E} (hF : IsLipschitzOp L F) :
    LipschitzWith (Real.toNNReal L) F := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hF.pos.le, dist_eq_norm, dist_eq_norm]
  exact hF.norm_sub_le x y

omit [NormedSpace ℝ E] in
/-- Continuity of an operator satisfying `IsLipschitzOp L F`. -/
theorem IsLipschitzOp.continuous {L : ℝ} {F : E → E} (hF : IsLipschitzOp L F) :
    Continuous F :=
  hF.lipschitzWith.continuous

/-- Operator `F : E → E` is `α`-symmetric `(L₀, L₁)`-Lipschitz (`L₀, L₁ ≥ 0`, `α ∈ (0, 1]`).
Segment boundedness (`BddAbove`) guards `sSup` against totalized `0`. -/
@[expose]
def IsAlphaSymmetricLipschitz (L₀ L₁ α : ℝ) (F : E → E) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ α ∈ Set.Ioc 0 1 ∧
    (∀ x y : E,
      BddAbove ((fun γ : ℝ ↦ ‖F (γ • x + (1 - γ) • y)‖ ^ α) '' Set.Icc 0 1)) ∧
    ∀ x y : E,
      ‖F x - F y‖ ≤
        (L₀ + L₁ * sSup ((fun γ : ℝ ↦ ‖F (γ • x + (1 - γ) • y)‖ ^ α) '' Set.Icc 0 1)) *
          ‖x - y‖

/-- Definitional characterization of `IsAlphaSymmetricLipschitz`. -/
theorem isAlphaSymmetricLipschitz_def (L₀ L₁ α : ℝ) (F : E → E) :
    IsAlphaSymmetricLipschitz L₀ L₁ α F =
      (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ α ∈ Set.Ioc 0 1 ∧
        (∀ x y : E,
          BddAbove ((fun γ : ℝ ↦ ‖F (γ • x + (1 - γ) • y)‖ ^ α) '' Set.Icc 0 1)) ∧
        ∀ x y : E,
          ‖F x - F y‖ ≤
            (L₀ + L₁ * sSup ((fun γ : ℝ ↦ ‖F (γ • x + (1 - γ) • y)‖ ^ α) '' Set.Icc 0 1)) *
              ‖x - y‖) := rfl

@[simp]
theorem isAlphaSymmetricLipschitz_iff {L₀ L₁ α : ℝ} {F : E → E} :
    IsAlphaSymmetricLipschitz L₀ L₁ α F ↔
      0 ≤ L₀ ∧ 0 ≤ L₁ ∧ α ∈ Set.Ioc 0 1 ∧
        (∀ x y : E,
          BddAbove ((fun γ : ℝ ↦ ‖F (γ • x + (1 - γ) • y)‖ ^ α) '' Set.Icc 0 1)) ∧
        ∀ x y : E,
          ‖F x - F y‖ ≤
            (L₀ + L₁ * sSup ((fun γ : ℝ ↦ ‖F (γ • x + (1 - γ) • y)‖ ^ α) '' Set.Icc 0 1)) *
              ‖x - y‖ := Iff.rfl

/-- Constructs `IsAlphaSymmetricLipschitz L₀ L₁ α F` for a continuous operator `F` using
compactness of the unit interval `[0, 1]`. -/
theorem isAlphaSymmetricLipschitz_of_continuous {L₀ L₁ α : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hα : α ∈ Set.Ioc 0 1) {F : E → E} (hF : Continuous F)
    (hbound : ∀ x y : E,
      ‖F x - F y‖ ≤
        (L₀ + L₁ * sSup ((fun γ : ℝ ↦ ‖F (γ • x + (1 - γ) • y)‖ ^ α) '' Set.Icc 0 1)) *
          ‖x - y‖) :
    IsAlphaSymmetricLipschitz L₀ L₁ α F := by
  refine ⟨hL₀, hL₁, hα, fun x y ↦ ?_, hbound⟩
  have hcont : Continuous (fun γ : ℝ ↦ ‖F (γ • x + (1 - γ) • y)‖ ^ α) :=
    ((hF.comp ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const))).norm).rpow_const
      fun _ ↦ Or.inr hα.1.le
  exact (isCompact_Icc.image hcont).bddAbove

/-- Unbiased, bounded-variance stochastic first-order oracle `Fhat` for `F` under `D`.
Includes `Integrable` on the squared deviation so the variance integral cannot degenerate. -/
@[expose]
def IsStochasticFirstOrderOracle {Ξ : Type*} [MeasurableSpace Ξ] [MeasurableSpace E]
    (Fhat : E → Ξ → E) (F : E → E) (D : Measure Ξ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ StronglyMeasurable (Function.uncurry Fhat) ∧
    (∀ θ : E, Integrable (fun ξ ↦ ‖Fhat θ ξ - F θ‖ ^ 2) D) ∧
    (∀ θ : E, ∫ ξ, Fhat θ ξ ∂D = F θ) ∧
    ∀ θ : E, ∫ ξ, ‖Fhat θ ξ - F θ‖ ^ 2 ∂D ≤ σ ^ 2

/-- Definitional characterization of `IsStochasticFirstOrderOracle`. -/
theorem isStochasticFirstOrderOracle_def {Ξ : Type*} [MeasurableSpace Ξ] [MeasurableSpace E]
    (Fhat : E → Ξ → E) (F : E → E) (D : Measure Ξ) (σ : ℝ) :
    IsStochasticFirstOrderOracle Fhat F D σ =
      (0 ≤ σ ∧ StronglyMeasurable (Function.uncurry Fhat) ∧
        (∀ θ : E, Integrable (fun ξ ↦ ‖Fhat θ ξ - F θ‖ ^ 2) D) ∧
        (∀ θ : E, ∫ ξ, Fhat θ ξ ∂D = F θ) ∧
        ∀ θ : E, ∫ ξ, ‖Fhat θ ξ - F θ‖ ^ 2 ∂D ≤ σ ^ 2) := rfl

@[simp]
theorem isStochasticFirstOrderOracle_iff {Ξ : Type*} [MeasurableSpace Ξ] [MeasurableSpace E]
    {Fhat : E → Ξ → E} {F : E → E} {D : Measure Ξ} {σ : ℝ} :
    IsStochasticFirstOrderOracle Fhat F D σ ↔
      0 ≤ σ ∧ StronglyMeasurable (Function.uncurry Fhat) ∧
        (∀ θ : E, Integrable (fun ξ ↦ ‖Fhat θ ξ - F θ‖ ^ 2) D) ∧
        (∀ θ : E, ∫ ξ, Fhat θ ξ ∂D = F θ) ∧
        ∀ θ : E, ∫ ξ, ‖Fhat θ ξ - F θ‖ ^ 2 ∂D ≤ σ ^ 2 := Iff.rfl

end OperatorClassesNorm

section OperatorClassesInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Monotonicity of `F : E → E` on `E`, defined via `GameTheory.IsMonotoneOperatorOn`. -/
@[expose]
def IsMonotoneOp (F : E → E) : Prop :=
  GameTheory.IsMonotoneOperatorOn Set.univ F

/-- Definitional characterization of `IsMonotoneOp`. -/
theorem isMonotoneOp_def (F : E → E) :
    IsMonotoneOp F = GameTheory.IsMonotoneOperatorOn Set.univ F := rfl

@[simp]
theorem isMonotoneOp_iff {F : E → E} :
    IsMonotoneOp F ↔ ∀ x y : E, 0 ≤ ⟪F x - F y, x - y⟫_ℝ := by
  simp [IsMonotoneOp, GameTheory.isMonotoneOperatorOn_iff]

/-- `μ`-cocoercivity of `F : E → E` (`μ > 0`), defined via `MonotoneOperator.IsCocoerciveOn`. -/
@[expose]
def IsCocoerciveOp (μ : ℝ) (F : E → E) : Prop :=
  0 < μ ∧ MonotoneOperator.IsCocoerciveOn Set.univ μ F

/-- Definitional characterization of `IsCocoerciveOp`. -/
theorem isCocoerciveOp_def (μ : ℝ) (F : E → E) :
    IsCocoerciveOp μ F = (0 < μ ∧ MonotoneOperator.IsCocoerciveOn Set.univ μ F) := rfl

@[simp]
theorem isCocoerciveOp_iff {μ : ℝ} {F : E → E} :
    IsCocoerciveOp μ F ↔ 0 < μ ∧ ∀ x y : E, μ * ‖F x - F y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ := by
  simp [IsCocoerciveOp, MonotoneOperator.isCocoerciveOn_iff]

/-- `ρ`-cohypomonotonicity of `F : E → E` (`ρ ≥ 0`), defined via
`MonotoneOperator.IsSetCohypomonotone`. -/
@[expose]
def IsCohypomonotoneOp (ρ : ℝ) (F : E → E) : Prop :=
  0 ≤ ρ ∧ MonotoneOperator.IsSetCohypomonotone ρ (MonotoneOperator.ofFun F)

/-- Definitional characterization of `IsCohypomonotoneOp`. -/
theorem isCohypomonotoneOp_def (ρ : ℝ) (F : E → E) :
    IsCohypomonotoneOp ρ F =
      (0 ≤ ρ ∧ MonotoneOperator.IsSetCohypomonotone ρ (MonotoneOperator.ofFun F)) := rfl

@[simp]
theorem isCohypomonotoneOp_iff {ρ : ℝ} {F : E → E} :
    IsCohypomonotoneOp ρ F ↔
      0 ≤ ρ ∧ ∀ x y : E, -ρ * ‖F x - F y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ := by
  simp only [IsCohypomonotoneOp, MonotoneOperator.isSetCohypomonotone_iff,
    MonotoneOperator.mem_ofFun_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h x y ↦ h rfl rfl, fun h x y u v hu hv ↦ by subst hu; subst hv; exact h x y⟩

end OperatorClassesInner

section Constants

/-- Constant `K₀ = L₀ (2^{α² / (1 - α)} + 1)` in the global `α`-symmetric Lipschitz bound. -/
@[expose]
def prop1K0 (L₀ α : ℝ) : ℝ :=
  L₀ * (2 ^ (α ^ 2 / (1 - α)) + 1)

/-- Definitional expansion of `prop1K0`. -/
theorem prop1K0_def (L₀ α : ℝ) :
    prop1K0 L₀ α = L₀ * (2 ^ (α ^ 2 / (1 - α)) + 1) := rfl

/-- Constant `K₁ = L₁ * 2^{α² / (1 - α)}` in the global `α`-symmetric Lipschitz bound. -/
@[expose]
def prop1K1 (L₁ α : ℝ) : ℝ :=
  L₁ * 2 ^ (α ^ 2 / (1 - α))

/-- Definitional expansion of `prop1K1`. -/
theorem prop1K1_def (L₁ α : ℝ) :
    prop1K1 L₁ α = L₁ * 2 ^ (α ^ 2 / (1 - α)) := rfl

/-- Constant `K₂` in the global `α`-symmetric generalized Lipschitz bound. -/
@[expose]
def prop1K2 (L₁ α : ℝ) : ℝ :=
  L₁ ^ (1 / (1 - α)) * 2 ^ (α ^ 2 / (1 - α)) * (3 : ℝ) ^ α * (1 - α) ^ (α / (1 - α))

/-- Definitional expansion of `prop1K2`. -/
theorem prop1K2_def (L₁ α : ℝ) :
    prop1K2 L₁ α =
      L₁ ^ (1 / (1 - α)) * 2 ^ (α ^ 2 / (1 - α)) * (3 : ℝ) ^ α *
        (1 - α) ^ (α / (1 - α)) := rfl

/-- Aggregate adaptive coefficient `C_α = K₁ + 2^{α / (1 - α)} K₂`. -/
@[expose]
def alphaC (L₁ α : ℝ) : ℝ :=
  prop1K1 L₁ α + 2 ^ (α / (1 - α)) * prop1K2 L₁ α

/-- Definitional expansion of `alphaC`. -/
theorem alphaC_def (L₁ α : ℝ) :
    alphaC L₁ α = prop1K1 L₁ α + 2 ^ (α / (1 - α)) * prop1K2 L₁ α := rfl

/-- Adaptive step size `η(θ) = ν / (K₀ + C_α ‖F θ‖^α)` for `α`-symmetric Lipschitz maps. -/
@[expose]
def alphaStepSize {E : Type*} [NormedAddCommGroup E] (L₀ L₁ α ν : ℝ) (F : E → E)
    (θ : E) : ℝ :=
  ν / (prop1K0 L₀ α + alphaC L₁ α * ‖F θ‖ ^ α)

/-- Definitional expansion of `alphaStepSize`. -/
theorem alphaStepSize_def {E : Type*} [NormedAddCommGroup E] (L₀ L₁ α ν : ℝ) (F : E → E)
    (θ : E) :
    alphaStepSize L₀ L₁ α ν F θ = ν / (prop1K0 L₀ α + alphaC L₁ α * ‖F θ‖ ^ α) := rfl

/-- Rate denominator `C_{RA} = η² (1 - 2 L² η²)` for cocoercive RAMPAGE. -/
@[expose]
def rampageCocoerciveConst (L η : ℝ) : ℝ :=
  η ^ 2 * (1 - 2 * L ^ 2 * η ^ 2)

/-- Definitional expansion of `rampageCocoerciveConst`. -/
theorem rampageCocoerciveConst_def (L η : ℝ) :
    rampageCocoerciveConst L η = η ^ 2 * (1 - 2 * L ^ 2 * η ^ 2) := rfl

/-- Rate multiplier `C_{RA}^{ρ,η}` for cohypomonotone RAMPAGE. -/
@[expose]
def rampageCohypoConst (L ρ η : ℝ) : ℝ :=
  1 / 2 - 2 * ρ / η - 4 / 3 * L ^ 2 * (η ^ 2 + 2 * η * ρ + 2 * (η + 2 * ρ) ^ 2)

/-- Definitional expansion of `rampageCohypoConst`. -/
theorem rampageCohypoConst_def (L ρ η : ℝ) :
    rampageCohypoConst L ρ η =
      1 / 2 - 2 * ρ / η - 4 / 3 * L ^ 2 * (η ^ 2 + 2 * η * ρ + 2 * (η + 2 * ρ) ^ 2) := rfl

/-- Specialization of `rampageCohypoConst` at `ρ = 0`: `1 / 2 - 4 * L ^ 2 * η ^ 2`. -/
@[simp] theorem rampageCohypoConst_zero (L η : ℝ) :
    rampageCohypoConst L 0 η = 1 / 2 - 4 * L ^ 2 * η ^ 2 := by
  rw [rampageCohypoConst_def]; ring

/-- Rate denominator `C_{RA+} = η² (1 - 3 η² L²)` for cocoercive RAMPAGE+. -/
@[expose]
def rampagePlusCocoerciveConst (L η : ℝ) : ℝ :=
  η ^ 2 * (1 - 3 * η ^ 2 * L ^ 2)

/-- Definitional expansion of `rampagePlusCocoerciveConst`. -/
theorem rampagePlusCocoerciveConst_def (L η : ℝ) :
    rampagePlusCocoerciveConst L η = η ^ 2 * (1 - 3 * η ^ 2 * L ^ 2) := rfl

/-- Rate multiplier `C_{RA+}^{ρ,η}` for cohypomonotone RAMPAGE+. -/
@[expose]
def rampagePlusCohypoConst (L ρ η : ℝ) : ℝ :=
  3 / 4 - 2 * ρ / η - 16 * L ^ 2 * (ρ + η / 2) ^ 2 - 4 * L ^ 2 * η * (ρ + η / 2)

/-- Definitional expansion of `rampagePlusCohypoConst`. -/
theorem rampagePlusCohypoConst_def (L ρ η : ℝ) :
    rampagePlusCohypoConst L ρ η =
      3 / 4 - 2 * ρ / η - 16 * L ^ 2 * (ρ + η / 2) ^ 2 - 4 * L ^ 2 * η * (ρ + η / 2) := rfl

/-- Rate denominator `C_{SS} = 1 - 4 η² L²` for symmetrically scaled VI methods. -/
@[expose]
def ssConst (L η : ℝ) : ℝ :=
  1 - 4 * η ^ 2 * L ^ 2

/-- Definitional expansion of `ssConst`. -/
theorem ssConst_def (L η : ℝ) :
    ssConst L η = 1 - 4 * η ^ 2 * L ^ 2 := rfl

end Constants

section Algorithms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extragradient update operator `F_{EG}(θ) = F(θ - η F(θ))`. -/
@[expose]
def egField (F : E → E) (η : ℝ) (θ : E) : E :=
  F (θ - η • F θ)

@[simp]
theorem egField_apply (F : E → E) (η : ℝ) (θ : E) :
    egField F η θ = F (θ - η • F θ) := rfl

/-- Extragradient step `θ - η F(θ - η F(θ))`. -/
@[expose]
def egStep (F : E → E) (η : ℝ) (θ : E) : E :=
  θ - η • egField F η θ

@[simp]
theorem egStep_apply (F : E → E) (η : ℝ) (θ : E) :
    egStep F η θ = θ - η • F (θ - η • F θ) := rfl

/-- RAMPAGE intermediate exploration point `y = θ - 2 η u F(θ)`. -/
@[expose]
def rampageMid (F : E → E) (η u : ℝ) (θ : E) : E :=
  θ - (2 * η * u) • F θ

@[simp]
theorem rampageMid_apply (F : E → E) (η u : ℝ) (θ : E) :
    rampageMid F η u θ = θ - (2 * η * u) • F θ := rfl

/-- RAMPAGE update operator `F_{RAMPAGE} = F(θ - 2 η u F(θ))`. -/
@[expose]
def rampageField (F : E → E) (η u : ℝ) (θ : E) : E :=
  F (rampageMid F η u θ)

@[simp]
theorem rampageField_apply (F : E → E) (η u : ℝ) (θ : E) :
    rampageField F η u θ = F (θ - (2 * η * u) • F θ) := rfl

/-- Single RAMPAGE step `θ - η F(θ - 2 η u F(θ))`. -/
@[expose]
def rampageStep (F : E → E) (η u : ℝ) (θ : E) : E :=
  θ - η • rampageField F η u θ

@[simp]
theorem rampageStep_apply (F : E → E) (η u : ℝ) (θ : E) :
    rampageStep F η u θ = θ - η • F (θ - (2 * η * u) • F θ) := rfl

/-- RAMPAGE iterate sequence `{θ_t}` with state-dependent step size `ηFun`. -/
@[expose]
def rampageSeq (F : E → E) (ηFun : E → ℝ) (u : ℕ → ℝ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | t + 1 =>
    let θ := rampageSeq F ηFun u θ₀ t
    rampageStep F (ηFun θ) (u t) θ

@[simp]
theorem rampageSeq_zero (F : E → E) (ηFun : E → ℝ) (u : ℕ → ℝ) (θ₀ : E) :
    rampageSeq F ηFun u θ₀ 0 = θ₀ := rfl

@[simp]
theorem rampageSeq_succ (F : E → E) (ηFun : E → ℝ) (u : ℕ → ℝ) (θ₀ : E) (t : ℕ) :
    rampageSeq F ηFun u θ₀ (t + 1) =
      rampageStep F (ηFun (rampageSeq F ηFun u θ₀ t)) (u t) (rampageSeq F ηFun u θ₀ t) := rfl

/-- Antithetic RAMPAGE+ intermediate point `ỹ = θ - 2 η (1 - u) F(θ)`. -/
@[expose]
def rampagePlusAntiMid (F : E → E) (η u : ℝ) (θ : E) : E :=
  rampageMid F η (1 - u) θ

@[simp]
theorem rampagePlusAntiMid_apply (F : E → E) (η u : ℝ) (θ : E) :
    rampagePlusAntiMid F η u θ = θ - (2 * η * (1 - u)) • F θ := rfl

/-- Antithetic RAMPAGE+ averaged operator `(F(y) + F(ỹ)) / 2`. -/
@[expose]
def rampagePlusField (F : E → E) (η u : ℝ) (θ : E) : E :=
  (1 / 2 : ℝ) • (F (rampageMid F η u θ) + F (rampagePlusAntiMid F η u θ))

@[simp]
theorem rampagePlusField_apply (F : E → E) (η u : ℝ) (θ : E) :
    rampagePlusField F η u θ =
      (1 / 2 : ℝ) • (F (rampageMid F η u θ) + F (rampagePlusAntiMid F η u θ)) := rfl

/-- Single RAMPAGE+ step `θ - η F̄`. -/
@[expose]
def rampagePlusStep (F : E → E) (η u : ℝ) (θ : E) : E :=
  θ - η • rampagePlusField F η u θ

@[simp]
theorem rampagePlusStep_apply (F : E → E) (η u : ℝ) (θ : E) :
    rampagePlusStep F η u θ = θ - η • rampagePlusField F η u θ := rfl

/-- RAMPAGE+ iterate sequence `{θ_t}` with state-dependent step size `ηFun`. -/
@[expose]
def rampagePlusSeq (F : E → E) (ηFun : E → ℝ) (u : ℕ → ℝ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | t + 1 =>
    let θ := rampagePlusSeq F ηFun u θ₀ t
    rampagePlusStep F (ηFun θ) (u t) θ

@[simp]
theorem rampagePlusSeq_zero (F : E → E) (ηFun : E → ℝ) (u : ℕ → ℝ) (θ₀ : E) :
    rampagePlusSeq F ηFun u θ₀ 0 = θ₀ := rfl

@[simp]
theorem rampagePlusSeq_succ (F : E → E) (ηFun : E → ℝ) (u : ℕ → ℝ) (θ₀ : E) (t : ℕ) :
    rampagePlusSeq F ηFun u θ₀ (t + 1) =
      rampagePlusStep F (ηFun (rampagePlusSeq F ηFun u θ₀ t)) (u t)
        (rampagePlusSeq F ηFun u θ₀ t) := rfl

/-- SFO RAMPAGE intermediate point `y = θ - 2 η u Fhat(θ, ξ)`. -/
@[expose]
def sfoRampageMid {Ξ : Type*} (Fhat : E → Ξ → E) (η u : ℝ) (ξ : Ξ) (θ : E) : E :=
  θ - (2 * η * u) • Fhat θ ξ

@[simp]
theorem sfoRampageMid_apply {Ξ : Type*} (Fhat : E → Ξ → E) (η u : ℝ) (ξ : Ξ) (θ : E) :
    sfoRampageMid Fhat η u ξ θ = θ - (2 * η * u) • Fhat θ ξ := rfl

/-- SFO RAMPAGE step `θ - η Fhat(y, ζ)`. -/
@[expose]
def sfoRampageStep {Ξ : Type*} (Fhat : E → Ξ → E) (η u : ℝ) (ξ ζ : Ξ) (θ : E) : E :=
  θ - η • Fhat (sfoRampageMid Fhat η u ξ θ) ζ

@[simp]
theorem sfoRampageStep_apply {Ξ : Type*} (Fhat : E → Ξ → E) (η u : ℝ) (ξ ζ : Ξ) (θ : E) :
    sfoRampageStep Fhat η u ξ ζ θ = θ - η • Fhat (sfoRampageMid Fhat η u ξ θ) ζ := rfl

/-- SFO RAMPAGE iterate sequence `{θ_t}`. -/
@[expose]
def sfoRampageSeq {Ξ : Type*} (Fhat : E → Ξ → E) (η : ℝ) (u : ℕ → ℝ) (ξ ζ : ℕ → Ξ)
    (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | t + 1 => sfoRampageStep Fhat η (u t) (ξ t) (ζ t)
      (sfoRampageSeq Fhat η u ξ ζ θ₀ t)

@[simp]
theorem sfoRampageSeq_zero {Ξ : Type*} (Fhat : E → Ξ → E) (η : ℝ) (u : ℕ → ℝ) (ξ ζ : ℕ → Ξ)
    (θ₀ : E) :
    sfoRampageSeq Fhat η u ξ ζ θ₀ 0 = θ₀ := rfl

@[simp]
theorem sfoRampageSeq_succ {Ξ : Type*} (Fhat : E → Ξ → E) (η : ℝ) (u : ℕ → ℝ) (ξ ζ : ℕ → Ξ)
    (θ₀ : E) (t : ℕ) :
    sfoRampageSeq Fhat η u ξ ζ θ₀ (t + 1) =
      sfoRampageStep Fhat η (u t) (ξ t) (ζ t) (sfoRampageSeq Fhat η u ξ ζ θ₀ t) := rfl

/-- SFO RAMPAGE+ antithetic intermediate point `ỹ = θ - 2 η (1 - u) Fhat(θ, ξ)`. -/
@[expose]
def sfoRampagePlusAntiMid {Ξ : Type*} (Fhat : E → Ξ → E) (η u : ℝ) (ξ : Ξ) (θ : E) : E :=
  sfoRampageMid Fhat η (1 - u) ξ θ

@[simp]
theorem sfoRampagePlusAntiMid_apply {Ξ : Type*} (Fhat : E → Ξ → E) (η u : ℝ) (ξ : Ξ)
    (θ : E) :
    sfoRampagePlusAntiMid Fhat η u ξ θ = sfoRampageMid Fhat η (1 - u) ξ θ := rfl

/-- SFO RAMPAGE+ step `θ - (η / 2) (Fhat(y, ζ) + Fhat(ỹ, ζ̃))`. -/
@[expose]
def sfoRampagePlusStep {Ξ : Type*} (Fhat : E → Ξ → E) (η u : ℝ) (ξ ζ ζTilde : Ξ)
    (θ : E) : E :=
  θ - (η / 2) •
    (Fhat (sfoRampageMid Fhat η u ξ θ) ζ +
      Fhat (sfoRampagePlusAntiMid Fhat η u ξ θ) ζTilde)

@[simp]
theorem sfoRampagePlusStep_apply {Ξ : Type*} (Fhat : E → Ξ → E) (η u : ℝ) (ξ ζ ζTilde : Ξ)
    (θ : E) :
    sfoRampagePlusStep Fhat η u ξ ζ ζTilde θ =
      θ - (η / 2) •
        (Fhat (sfoRampageMid Fhat η u ξ θ) ζ +
          Fhat (sfoRampagePlusAntiMid Fhat η u ξ θ) ζTilde) := rfl

/-- SFO RAMPAGE+ iterate sequence `{θ_t}`. -/
@[expose]
def sfoRampagePlusSeq {Ξ : Type*} (Fhat : E → Ξ → E) (η : ℝ) (u : ℕ → ℝ)
    (ξ ζ ζTilde : ℕ → Ξ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | t + 1 => sfoRampagePlusStep Fhat η (u t) (ξ t) (ζ t) (ζTilde t)
      (sfoRampagePlusSeq Fhat η u ξ ζ ζTilde θ₀ t)

@[simp]
theorem sfoRampagePlusSeq_zero {Ξ : Type*} (Fhat : E → Ξ → E) (η : ℝ) (u : ℕ → ℝ)
    (ξ ζ ζTilde : ℕ → Ξ) (θ₀ : E) :
    sfoRampagePlusSeq Fhat η u ξ ζ ζTilde θ₀ 0 = θ₀ := rfl

@[simp]
theorem sfoRampagePlusSeq_succ {Ξ : Type*} (Fhat : E → Ξ → E) (η : ℝ) (u : ℕ → ℝ)
    (ξ ζ ζTilde : ℕ → Ξ) (θ₀ : E) (t : ℕ) :
    sfoRampagePlusSeq Fhat η u ξ ζ ζTilde θ₀ (t + 1) =
      sfoRampagePlusStep Fhat η (u t) (ξ t) (ζ t) (ζTilde t)
        (sfoRampagePlusSeq Fhat η u ξ ζ ζTilde θ₀ t) := rfl

/-- Scaled continuous line integral `∫₀¹ F(θ - c η s F θ) ds` along the exploration segment. -/
@[expose]
def scaledLineIntegral (F : E → E) (c η : ℝ) (θ : E) : E :=
  ∫ s in (0 : ℝ)..1, F (θ - (c * η * s) • F θ)

/-- Definitional expansion of `scaledLineIntegral`. -/
theorem scaledLineIntegral_def (F : E → E) (c η : ℝ) (θ : E) :
    scaledLineIntegral F c η θ = ∫ s in (0 : ℝ)..1, F (θ - (c * η * s) • F θ) := rfl

/-- For `c = 2`, `scaledLineIntegral F 2 η θ` equals the `uniformMeasure 0 1` expectation
of `rampageField F η u θ`. -/
theorem scaledLineIntegral_two_eq_uniform_integral (F : E → E) (η : ℝ) (θ : E) :
    scaledLineIntegral F 2 η θ =
      ∫ u, rampageField F η u θ ∂TauCeti.Probability.uniformMeasure 0 1 := by
  rw [scaledLineIntegral_def, TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp [rampageField_apply]

end Algorithms

section AlgorithmsVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- SS-RAMPAGE intermediate projected point `y = Π_X(θ - 2 η u F(θ))`. -/
@[expose]
def ssRampageMid (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    (F : E → E) (η u : ℝ) (θ : E) : E :=
  GameTheory.hilbertProjection X hne hcomp hconv (θ - (2 * η * u) • F θ)

@[simp]
theorem ssRampageMid_apply (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η u : ℝ) (θ : E) :
    ssRampageMid X hne hcomp hconv F η u θ =
      GameTheory.hilbertProjection X hne hcomp hconv (θ - (2 * η * u) • F θ) := rfl

/-- Single SS-RAMPAGE step `Π_X(θ - 2 η u F(y))`. -/
@[expose]
def ssRampageStep (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    (F : E → E) (η u : ℝ) (θ : E) : E :=
  GameTheory.hilbertProjection X hne hcomp hconv
    (θ - (2 * η * u) • F (ssRampageMid X hne hcomp hconv F η u θ))

@[simp]
theorem ssRampageStep_apply (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η u : ℝ) (θ : E) :
    ssRampageStep X hne hcomp hconv F η u θ =
      GameTheory.hilbertProjection X hne hcomp hconv
        (θ - (2 * η * u) • F (ssRampageMid X hne hcomp hconv F η u θ)) := rfl

/-- SS-RAMPAGE iterate sequence `{θ_t}`. -/
@[expose]
def ssRampageSeq (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    (F : E → E) (η : ℝ) (u : ℕ → ℝ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | t + 1 => ssRampageStep X hne hcomp hconv F η (u t)
      (ssRampageSeq X hne hcomp hconv F η u θ₀ t)

@[simp]
theorem ssRampageSeq_zero (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η : ℝ) (u : ℕ → ℝ) (θ₀ : E) :
    ssRampageSeq X hne hcomp hconv F η u θ₀ 0 = θ₀ := rfl

@[simp]
theorem ssRampageSeq_succ (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η : ℝ) (u : ℕ → ℝ) (θ₀ : E) (t : ℕ) :
    ssRampageSeq X hne hcomp hconv F η u θ₀ (t + 1) =
      ssRampageStep X hne hcomp hconv F η (u t)
        (ssRampageSeq X hne hcomp hconv F η u θ₀ t) := rfl

/-- Antithetic SS-RAMPAGE+ intermediate projected point `ỹ = Π_X(θ - 2 η (1 - u) F(θ))`. -/
@[expose]
def ssRampagePlusAntiMid (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η u : ℝ) (θ : E) : E :=
  ssRampageMid X hne hcomp hconv F η (1 - u) θ

@[simp]
theorem ssRampagePlusAntiMid_apply (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η u : ℝ) (θ : E) :
    ssRampagePlusAntiMid X hne hcomp hconv F η u θ =
      ssRampageMid X hne hcomp hconv F η (1 - u) θ := rfl

/-- Single SS-RAMPAGE+ step `Π_X(θ - η u F(y) - η (1 - u) F(ỹ))`. -/
@[expose]
def ssRampagePlusStep (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η u : ℝ) (θ : E) : E :=
  GameTheory.hilbertProjection X hne hcomp hconv
    (θ - (η * u) • F (ssRampageMid X hne hcomp hconv F η u θ) -
      (η * (1 - u)) • F (ssRampagePlusAntiMid X hne hcomp hconv F η u θ))

@[simp]
theorem ssRampagePlusStep_apply (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η u : ℝ) (θ : E) :
    ssRampagePlusStep X hne hcomp hconv F η u θ =
      GameTheory.hilbertProjection X hne hcomp hconv
        (θ - (η * u) • F (ssRampageMid X hne hcomp hconv F η u θ) -
          (η * (1 - u)) • F (ssRampagePlusAntiMid X hne hcomp hconv F η u θ)) := rfl

/-- SS-RAMPAGE+ iterate sequence `{θ_t}`. -/
@[expose]
def ssRampagePlusSeq (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
    (F : E → E) (η : ℝ) (u : ℕ → ℝ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | t + 1 => ssRampagePlusStep X hne hcomp hconv F η (u t)
      (ssRampagePlusSeq X hne hcomp hconv F η u θ₀ t)

@[simp]
theorem ssRampagePlusSeq_zero (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η : ℝ) (u : ℕ → ℝ) (θ₀ : E) :
    ssRampagePlusSeq X hne hcomp hconv F η u θ₀ 0 = θ₀ := rfl

@[simp]
theorem ssRampagePlusSeq_succ (X : Set E) (hne : X.Nonempty) (hcomp : IsComplete X)
    (hconv : Convex ℝ X) (F : E → E) (η : ℝ) (u : ℕ → ℝ) (θ₀ : E) (t : ℕ) :
    ssRampagePlusSeq X hne hcomp hconv F η u θ₀ (t + 1) =
      ssRampagePlusStep X hne hcomp hconv F η (u t)
        (ssRampagePlusSeq X hne hcomp hconv F η u θ₀ t) := rfl

/-- Restricted VI gap `Gap_B(θ) = sup_{v ∈ B} ⟪F θ, θ - v⟫`. -/
@[expose]
def restrictedGap (F : E → E) (B : Set E) (θ : E) : ℝ :=
  sSup ((fun v ↦ ⟪F θ, θ - v⟫_ℝ) '' B)

/-- Definitional expansion of `restrictedGap`. -/
theorem restrictedGap_def (F : E → E) (B : Set E) (θ : E) :
    restrictedGap F B θ = sSup ((fun v ↦ ⟪F θ, θ - v⟫_ℝ) '' B) := rfl

end AlgorithmsVI

section ProbabilityConditioning

/-- Any random variable with law `TauCeti.Probability.uniformMeasure 0 1` lies a.s. in `[0, 1]`. -/
theorem ae_mem_Icc_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, U ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hIoc : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1, x ∈ Set.Ioc (0 : ℝ) 1 :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hmem : ∀ᵐ x ∂P.map U, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hU.map_eq]
    exact hIoc.mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx
  exact ae_of_ae_map hU.aemeasurable hmem

/-- For an independent family `u : ℕ → Ω → ℝ`, the finite prefix `(u 0, ..., u (t-1))` is
independent of `u t`. -/
theorem indepFun_finPrefix_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P) (hmeas : ∀ i : ℕ, Measurable (u i)) (t : ℕ) :
    (fun ω (i : Fin t) ↦ u i.1 ω) ⟂ᵢ[P] u t := by
  have hdisj : Disjoint (Finset.range t) {t} := by simp
  have hfin := hindep.indepFun_finset (Finset.range t) {t} hdisj hmeas
  let φ : (↥(Finset.range t) → ℝ) → (Fin t → ℝ) :=
    fun f i ↦ f ⟨i.1, Finset.mem_range.mpr i.2⟩
  let ψ : (↥({t} : Finset ℕ) → ℝ) → ℝ :=
    fun g ↦ g ⟨t, Finset.mem_singleton_self t⟩
  have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hψ : Measurable ψ := measurable_pi_apply _
  exact hfin.comp hφ hψ

/-- Prefix Fubini / conditioning step for a uniform `[0, 1]` i.i.d. sequence and a continuous
observable `Φ : (Fin t → ℝ) × ℝ → ℝ` on `[0, 1]^t × [0, 1]`. -/
theorem integral_comp_finPrefix_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i : ℕ, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (t : ℕ) {Φ : (Fin t → ℝ) × ℝ → ℝ} (hΦ : Continuous Φ) :
    Integrable (fun ω ↦ Φ (fun i : Fin t ↦ u i.1 ω, u t ω)) P ∧
      Integrable (fun ω ↦ ∫ s in (0 : ℝ)..1, Φ (fun i : Fin t ↦ u i.1 ω, s)) P ∧
      ∫ ω, Φ (fun i : Fin t ↦ u i.1 ω, u t ω) ∂P =
        ∫ ω, (∫ s in (0 : ℝ)..1, Φ (fun i : Fin t ↦ u i.1 ω, s)) ∂P := by
  let v : ℕ → Ω → ℝ := fun i ↦ (hlaw i).aemeasurable.mk (u i)
  have hv_meas : ∀ i : ℕ, Measurable (v i) := fun i ↦ (hlaw i).aemeasurable.measurable_mk
  have hae_eq : ∀ i : ℕ, u i =ᵐ[P] v i := fun i ↦ (hlaw i).aemeasurable.ae_eq_mk
  have hv_law : ∀ i : ℕ, HasLaw (v i) (TauCeti.Probability.uniformMeasure 0 1) P :=
    fun i ↦ (hlaw i).congr (hae_eq i).symm
  have hv_indep : iIndepFun v P := (iIndepFun_congr hae_eq).mp hindep
  have hv_mem : ∀ i : ℕ, ∀ᵐ ω ∂P, v i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ ae_mem_Icc_of_hasLaw_uniformMeasure (hv_law i)
  let X : Ω → (Fin t → ℝ) := fun ω i ↦ v i.1 ω
  have hX_meas : Measurable X := measurable_pi_iff.mpr fun i ↦ hv_meas i.1
  have hXY_indep : X ⟂ᵢ[P] v t := indepFun_finPrefix_of_iIndepFun hv_indep hv_meas t
  have hX_mem : ∀ᵐ ω ∂P, X ω ∈ Set.pi Set.univ fun _ : Fin t ↦ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    have hsub : {ω | X ω ∉ Set.pi Set.univ fun _ : Fin t ↦ Set.Icc (0 : ℝ) 1} ⊆
        ⋃ i : Fin t, {ω | v i.1 ω ∉ Set.Icc (0 : ℝ) 1} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, not_forall, Set.mem_iUnion] at hω ⊢
      exact hω
    have hzero : P (⋃ i : Fin t, {ω | v i.1 ω ∉ Set.Icc (0 : ℝ) 1}) = 0 :=
      measure_iUnion_null fun i ↦ ae_iff.mp (hv_mem i.1)
    exact measure_mono_null hsub hzero
  let K : Set ((Fin t → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ : Fin t ↦ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  obtain ⟨M, hM_bound⟩ := hK_comp.bddAbove_image hΦ.norm.continuousOn
  let M' : ℝ := max M 0
  have hΦ_bound : ∀ p ∈ K, ‖Φ p‖ ≤ M' := fun p hp ↦
    (hM_bound ⟨p, hp, rfl⟩).trans (le_max_left M 0)
  have hXY_mem : ∀ᵐ ω ∂P, (X ω, v t ω) ∈ K := hX_mem.and (hv_mem t)
  have hPhi_ae : (fun ω ↦ Φ (fun i : Fin t ↦ u i.1 ω, u t ω)) =ᵐ[P]
      (fun ω ↦ Φ (X ω, v t ω)) := by
    have hfin_eq : ∀ᵐ ω ∂P, (fun i : Fin t ↦ u i.1 ω) = X ω :=
      (ae_all_iff.mpr fun i : Fin t ↦ hae_eq i.1).mono fun ω hω ↦ funext hω
    filter_upwards [hfin_eq, hae_eq t] with ω hω1 hω2
    rw [hω1, hω2]
  have hint_prod : Integrable (fun ω ↦ Φ (X ω, v t ω)) P := by
    refine Integrable.of_bound
      ((hΦ.measurable.comp (hX_meas.prodMk (hv_meas t))).aestronglyMeasurable) M' ?_
    exact hXY_mem.mono fun ω hω ↦ hΦ_bound (X ω, v t ω) hω
  have hint_u : Integrable (fun ω ↦ Φ (fun i : Fin t ↦ u i.1 ω, u t ω)) P :=
    hint_prod.congr hPhi_ae.symm
  have hG_cont : Continuous (fun x : Fin t → ℝ ↦ ∫ s in (0 : ℝ)..1, Φ (x, s)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x s ↦ Φ (x, s)) (hΦ.comp (continuous_fst.prodMk continuous_snd)) 0 1
  have hG_bound : ∀ x ∈ Set.pi Set.univ (fun _ : Fin t ↦ Set.Icc (0 : ℝ) 1),
      ‖∫ s in (0 : ℝ)..1, Φ (x, s)‖ ≤ M' := by
    intro x hx
    have hnb : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖Φ (x, s)‖ ≤ M' := fun s hs ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact hΦ_bound (x, s) ⟨hx, Set.Ioc_subset_Icc_self hs⟩
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const hnb
  have hint_G : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..1, Φ (X ω, s)) P := by
    refine Integrable.of_bound ((hG_cont.measurable.comp hX_meas).aestronglyMeasurable) M' ?_
    exact hX_mem.mono fun ω hω ↦ hG_bound (X ω) hω
  have hG_ae : (fun ω ↦ ∫ s in (0 : ℝ)..1, Φ (fun i : Fin t ↦ u i.1 ω, s)) =ᵐ[P]
      (fun ω ↦ ∫ s in (0 : ℝ)..1, Φ (X ω, s)) := by
    have hfin_eq : ∀ᵐ ω ∂P, (fun i : Fin t ↦ u i.1 ω) = X ω :=
      (ae_all_iff.mpr fun i : Fin t ↦ hae_eq i.1).mono fun ω hω ↦ funext hω
    exact hfin_eq.mono fun ω hω ↦ by dsimp only; rw [hω]
  have hint_Gu : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..1, Φ (fun i : Fin t ↦ u i.1 ω, s)) P :=
    hint_G.congr hG_ae.symm
  have hmap : P.map (fun ω ↦ (X ω, v t ω)) = (P.map X).prod (P.map (v t)) :=
    hXY_indep.map_prod_eq_prod_map_map hX_meas.aemeasurable (hv_meas t).aemeasurable
  have hint_prod_map : Integrable Φ ((P.map X).prod (P.map (v t))) := by
    rw [← hmap]
    exact (integrable_map_measure hΦ.aestronglyMeasurable
      (hX_meas.prodMk (hv_meas t)).aemeasurable).mpr hint_prod
  have h_eq : ∫ ω, Φ (X ω, v t ω) ∂P = ∫ ω, (∫ s in (0 : ℝ)..1, Φ (X ω, s)) ∂P := by
    calc ∫ ω, Φ (X ω, v t ω) ∂P
        = ∫ p, Φ p ∂(P.map (fun ω ↦ (X ω, v t ω))) :=
          (integral_map (hX_meas.prodMk (hv_meas t)).aemeasurable
            hΦ.aestronglyMeasurable).symm
      _ = ∫ p, Φ p ∂((P.map X).prod (P.map (v t))) := by rw [hmap]
      _ = ∫ x, (∫ s, Φ (x, s) ∂(P.map (v t))) ∂(P.map X) :=
          integral_prod Φ hint_prod_map
      _ = ∫ x, (∫ s in (0 : ℝ)..1, Φ (x, s)) ∂(P.map X) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [(hv_law t).map_eq, TauCeti.Probability.integral_uniformMeasure zero_le_one]
          simp
      _ = ∫ ω, (∫ s in (0 : ℝ)..1, Φ (X ω, s)) ∂P :=
          integral_map hX_meas.aemeasurable hG_cont.aestronglyMeasurable
  refine ⟨hint_u, hint_Gu, ?_⟩
  rw [integral_congr_ae hPhi_ae, h_eq, integral_congr_ae hG_ae.symm]

end ProbabilityConditioning

end Papers.arxiv_2603_22155
