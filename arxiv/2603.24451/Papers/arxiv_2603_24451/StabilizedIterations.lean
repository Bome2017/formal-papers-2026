module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Driscoll, Sigal Gottlieb, Zachary J.
   Grant, César Herrera, Tej Sai Kakumanu, Michael H. Sawicki, Monica Stephens, "Stable
   corrections for perturbed diagonally implicit Runge--Kutta methods", arXiv:2603.24451,
   https://arxiv.org/abs/2603.24451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2603_24451.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Mixed-Precision Stage Reconstruction, Stabilized Corrections, and Broyden Secant Updates

High-precision post-solve stage reconstruction for mixed-precision linear solves, explicit
fixed-point stage corrections and their stiffness instability, implicit stabilized stage corrections
and their order-gain condition, effective stage-perturbation $O(\varepsilon \Delta t^k)$ decay for
contractive systems, and Bad/Good Broyden rank-one secant updates under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_24451.mpStageRhs`, `Papers.arxiv_2603_24451.mpStageReconstruct`,
  `Papers.arxiv_2603_24451.mpStageReconstruct_sub_exact`,
  `Papers.arxiv_2603_24451.norm_mpStageReconstruct_sub_exact_le`: post-solve stage reconstruction
  damping low-precision linear-solve errors by `|α * dt| * ‖df_yk‖`.
- `Papers.arxiv_2603_24451.IsExplicitCorrectedDIRK`,
  `Papers.arxiv_2603_24451.explicitCorrectionStep`,
  `Papers.arxiv_2603_24451.norm_iterate_explicitCorrectionStep_sub_le`,
  `Papers.arxiv_2603_24451.tendsto_norm_iterate_explicitCorrectionStep_atTop`: explicit DIRK
  corrections, contraction bound, and stiffness blowup witness for `α * dt * L > 1`.
- `Papers.arxiv_2603_24451.IsStabilizedStep`, `Papers.arxiv_2603_24451.stageResidual`,
  `Papers.arxiv_2603_24451.stabilizedStep`, `Papers.arxiv_2603_24451.isStabilizedStep_iff_eq`,
  `Papers.arxiv_2603_24451.hasFDerivAt_stabilizedStep`,
  `Papers.arxiv_2603_24451.stabilizedStep_sub_fixedPoint_secant`,
  `Papers.arxiv_2603_24451.norm_stabilizedStep_sub_le_of_cond`: stabilized stage operators,
  Fréchet derivative, secant error identities, and `α * dt` order-gain contraction.
- `Papers.arxiv_2603_24451.IsStabilizedCorrectedDIRK`,
  `Papers.arxiv_2603_24451.correctedPerturbation`,
  `Papers.arxiv_2603_24451.isStabilizedCorrectedDIRK_iff_sub_correctedPerturbation`,
  `Papers.arxiv_2603_24451.norm_correctedPerturbation_succ_le`: stabilized-corrected DIRK stages
  and `O(ε_i dt^{k+1})` effective perturbation decay.
- `Papers.arxiv_2603_24451.stageEqFunc`, `Papers.arxiv_2603_24451.broydenIncrement`,
  `Papers.arxiv_2603_24451.broydenUpdate`, `Papers.arxiv_2603_24451.badBroydenUpdate`,
  `Papers.arxiv_2603_24451.norm_broydenIncrement_self_le`,
  `Papers.arxiv_2603_24451.matrixBroydenUpdate`,
  `Papers.arxiv_2603_24451.goodBroydenMatrixUpdate`: inner-product and matrix Bad/Good Broyden
  rank-one secant updates and minimum-operator-norm optimality.

## Source correspondence

- `main.tex` (`arXiv:2603.24451`, Sections 3.2, 4.1, and 5):
  - `main.tex:1049-1083`: `mpStageRhs`, `mpStageReconstruct`, `mpStageReconstruct_eq_linearized`,
    `mpStageReconstruct_sub_exact`, `norm_mpStageReconstruct_sub_exact_le`.
  - `\label{MPDIRKexpC}` (`main.tex:1215-1267`): `IsExplicitCorrectedDIRK`,
    `explicitCorrectionStep`, `norm_iterate_explicitCorrectionStep_sub_le`,
    `tendsto_norm_iterate_explicitCorrectionStep_atTop`.
  - `\label{CorrStab1}`, `\label{CorCondition}` (`main.tex:1269-1336`, `1451-1480`):
    `IsStabilizedStep`, `stageResidual`, `stabilizedStep`, `isStabilizedStep_iff_eq`,
    `hasFDerivAt_stabilizedStep`, `stabilizedStep_sub_fixedPoint_secant`,
    `norm_stabilizedStep_sub_le_of_cond`, `norm_stabilizedSeq_sub_le_of_cond`.
  - `\label{MPDIRKimpC}`, `\label{MPDIRKimpC2}` (`main.tex:1363-1391`): `IsStabilizedCorrectedDIRK`,
    `correctedPerturbation`, `isStabilizedCorrectedDIRK_iff_sub_correctedPerturbation`,
    `norm_stabilizedDIRK_zero_sub_le`, `norm_stabilizedDIRK_iter_sub_le`,
    `norm_correctedPerturbation_succ_le`.
  - `\label{sec:phi}` (`main.tex:1498-1643`): `stageEqFunc`, `broydenSecantDiff`, `broydenDefect`,
    `broydenIncrement`, `broydenUpdate`, `badBroydenUpdate`, `norm_broydenIncrement_self_le`,
    `matrixBroydenUpdate`, `badBroydenMatrixUpdate`, `goodBroydenMatrixUpdate`.

## Formalization Notes

None in this module (in `main.tex:1381-1383`, display `\label{MPDIRKimpC2}` swaps the dummy stage
indices `i` and `j` on `f`, formalized here with consistent stage indices matching
`\label{MPDIRKimpC}` and `main.tex:1387-1389`).
-/

public section

namespace Papers.arxiv_2603_24451

open scoped Matrix

/-! ### Mixed-Precision Stage Reconstruction Damping -/

section MixedPrecisionReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- High-precision stage right-hand side `y_e = yExp + (α * dt) • f_yk - (α * dt) • df_yk y_k`. -/
def mpStageRhs (yExp f_yk y_k : E) (df_yk : E →L[ℝ] E) (α dt : ℝ) : E :=
  yExp + (α * dt) • f_yk - (α * dt) • df_yk y_k

@[simp, grind =] lemma mpStageRhs_apply (yExp f_yk y_k : E) (df_yk : E →L[ℝ] E) (α dt : ℝ) :
    mpStageRhs yExp f_yk y_k df_yk α dt = yExp + (α * dt) • f_yk - (α * dt) • df_yk y_k := by rfl

/-- High-precision post-solve reconstruction `y_{[k+1]} = y_e + (α * dt) • df_yk yTilde`. -/
def mpStageReconstruct (y_e yTilde : E) (df_yk : E →L[ℝ] E) (α dt : ℝ) : E :=
  y_e + (α * dt) • df_yk yTilde

@[simp, grind =] lemma mpStageReconstruct_apply (y_e yTilde : E) (df_yk : E →L[ℝ] E) (α dt : ℝ) :
    mpStageReconstruct y_e yTilde df_yk α dt = y_e + (α * dt) • df_yk yTilde := by rfl

/-- Reconstructing from `mpStageRhs` evaluates the affine linearization at `yTilde`. -/
theorem mpStageReconstruct_eq_linearized (yExp f_yk y_k yTilde : E) (df_yk : E →L[ℝ] E) (α dt : ℝ) :
    mpStageReconstruct (mpStageRhs yExp f_yk y_k df_yk α dt) yTilde df_yk α dt =
      yExp + (α * dt) • (f_yk + df_yk (yTilde - y_k)) := by
  rw [mpStageReconstruct_apply, mpStageRhs_apply, map_sub, smul_add, smul_sub]; abel

/-- Exact error identity: if `(I - (α * dt) • df_yk) yExact = y_e`, then the high-precision
reconstructed stage differs from `yExact` by `(α * dt) • df_yk (yTilde - yExact)`. -/
theorem mpStageReconstruct_sub_exact {y_e yTilde yExact : E} {df_yk : E →L[ℝ] E} {α dt : ℝ}
    (hexact : (ContinuousLinearMap.id ℝ E - (α * dt) • df_yk) yExact = y_e) :
    mpStageReconstruct y_e yTilde df_yk α dt - yExact = (α * dt) • df_yk (yTilde - yExact) := by
  have hye : y_e = yExact - (α * dt) • df_yk yExact := by
    rw [← hexact, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
  rw [mpStageReconstruct_apply, hye, map_sub, smul_sub]; abel

/-- Norm damping bound `‖y_{[k+1]} - yExact‖ ≤ |α * dt| * ‖df_yk‖ * ‖yTilde - yExact‖`. -/
theorem norm_mpStageReconstruct_sub_exact_le {y_e yTilde yExact : E} {df_yk : E →L[ℝ] E} {α dt : ℝ}
    (hexact : (ContinuousLinearMap.id ℝ E - (α * dt) • df_yk) yExact = y_e) :
    ‖mpStageReconstruct y_e yTilde df_yk α dt - yExact‖ ≤
      |α * dt| * ‖df_yk‖ * ‖yTilde - yExact‖ := by
  rw [mpStageReconstruct_sub_exact hexact, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (df_yk.le_opNorm (yTilde - yExact)) (abs_nonneg _)

end MixedPrecisionReconstruction

/-! ### Explicit Correction Scheme, Fixed-Point Contraction, and Stiffness Instability -/

section ExplicitCorrections

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stage hierarchy for an `s`-stage DIRK method with `m` explicit correction sweeps (`m + 1`
sub-iterates per stage, with `Fin.last m` feeding subsequent stages and the step output). -/
def IsExplicitCorrectedDIRK (T : ButcherTableau s) (m : ℕ) (f fApprox : E → E) (dt : ℝ) (y_n : E)
    (yIter : Fin s → Fin (m + 1) → E) : Prop :=
  (∀ i : Fin s, yIter i 0 = y_n +
    dt • ((∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
      T.matrix i i • fApprox (yIter i 0))) ∧
  (∀ (i : Fin s) (k : Fin m), yIter i k.succ = y_n +
    dt • ((∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
      T.matrix i i • f (yIter i k.castSucc)))

@[simp, grind =] lemma isExplicitCorrectedDIRK_iff {T : ButcherTableau s} {m : ℕ}
    {f fApprox : E → E} {dt : ℝ} {y_n : E} {yIter : Fin s → Fin (m + 1) → E} :
    IsExplicitCorrectedDIRK T m f fApprox dt y_n yIter ↔
      (∀ i : Fin s, yIter i 0 = y_n +
        dt • ((∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
          T.matrix i i • fApprox (yIter i 0))) ∧
      (∀ (i : Fin s) (k : Fin m), yIter i k.succ = y_n +
        dt • ((∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
          T.matrix i i • f (yIter i k.castSucc))) := by rfl

/-- With `m = 0` corrections, `IsExplicitCorrectedDIRK` coincides with `IsMPDIRKStageSolution`. -/
theorem isExplicitCorrectedDIRK_zero_iff {T : ButcherTableau s} {f fApprox : E → E} {dt : ℝ}
    {y_n : E} {yIter : Fin s → Fin 1 → E} :
    IsExplicitCorrectedDIRK T 0 f fApprox dt y_n yIter ↔
      IsMPDIRKStageSolution T f fApprox dt y_n (fun i ↦ yIter i 0) := by
  rw [isExplicitCorrectedDIRK_iff, isMPDIRKStageSolution_iff]
  exact and_iff_left fun _ k ↦ Fin.elim0 k

/-- Single-stage explicit Picard correction map `w ↦ yExp + (α * dt) • f w`. -/
def explicitCorrectionStep (f : E → E) (yExp : E) (α dt : ℝ) (w : E) : E := yExp + (α * dt) • f w

/-- Definitional equality unfolding `explicitCorrectionStep`. -/
lemma explicitCorrectionStep_def (f : E → E) (yExp : E) (α dt : ℝ) :
    explicitCorrectionStep f yExp α dt = fun w ↦ yExp + (α * dt) • f w := by rfl

@[simp, grind =] lemma explicitCorrectionStep_apply (f : E → E) (yExp : E) (α dt : ℝ) (w : E) :
    explicitCorrectionStep f yExp α dt w = yExp + (α * dt) • f w := by rfl

/-- Each explicit sweep in `IsExplicitCorrectedDIRK` applies `explicitCorrectionStep`. -/
theorem IsExplicitCorrectedDIRK.succ_eq_explicitCorrectionStep {T : ButcherTableau s} {m : ℕ}
    {f fApprox : E → E} {dt : ℝ} {y_n : E} {yIter : Fin s → Fin (m + 1) → E}
    (hy : IsExplicitCorrectedDIRK T m f fApprox dt y_n yIter) (i : Fin s) (k : Fin m) :
    yIter i k.succ = explicitCorrectionStep f
      (y_n + dt • ∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m)))
      (T.matrix i i) dt (yIter i k.castSucc) := by
  rw [hy.2 i k, explicitCorrectionStep_apply, smul_add, smul_smul, mul_comm dt (T.matrix i i),
    add_assoc]

/-- Exact error identity `explicitCorrectionStep f yExp α dt w - y = (α * dt) • (f w - f y)`
around an exact stage fixed point `y = yExp + (α * dt) • f y`. -/
theorem explicitCorrectionStep_sub_fixedPoint {f : E → E} {yExp y : E} {α dt : ℝ}
    (hy : y = yExp + (α * dt) • f y) (w : E) :
    explicitCorrectionStep f yExp α dt w - y = (α * dt) • (f w - f y) := by
  rw [explicitCorrectionStep_apply, eq_sub_of_add_eq hy.symm, smul_sub]; abel

/-- Single-step Lipschitz error bound for `explicitCorrectionStep`. -/
theorem norm_explicitCorrectionStep_sub_le {f : E → E} {yExp y : E} {α dt L : ℝ}
    (hy : y = yExp + (α * dt) • f y) (hα : 0 ≤ α) (hdt : 0 ≤ dt)
    (hlip : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (w : E) :
    ‖explicitCorrectionStep f yExp α dt w - y‖ ≤ (α * dt * L) * ‖w - y‖ := by
  rw [explicitCorrectionStep_sub_fixedPoint hy, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hα hdt), mul_assoc (α * dt)]
  exact mul_le_mul_of_nonneg_left (hlip w y) (mul_nonneg hα hdt)

private lemma iterate_explicitCorrectionStep_fixedPoint {f : E → E} {yExp y : E} {α dt : ℝ}
    (hy : y = yExp + (α * dt) • f y) (k : ℕ) : (explicitCorrectionStep f yExp α dt)^[k] y = y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, explicitCorrectionStep_apply]; exact hy.symm

/-- Iterated Lipschitz error bound
`‖(explicitCorrectionStep f yExp α dt)^[k] y₀ - y‖ ≤ (α * dt * L) ^ k * ‖y₀ - y‖`. -/
theorem norm_iterate_explicitCorrectionStep_sub_le {f : E → E} {yExp y : E} {α dt L : ℝ}
    (hy : y = yExp + (α * dt) • f y) (hα : 0 ≤ α) (hdt : 0 ≤ dt)
    (hlip : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (y₀ : E) (k : ℕ) :
    ‖(explicitCorrectionStep f yExp α dt)^[k] y₀ - y‖ ≤ (α * dt * L) ^ k * ‖y₀ - y‖ := by
  by_cases h0 : y₀ = y
  · subst h0; rw [iterate_explicitCorrectionStep_fixedPoint hy, sub_self, norm_zero, mul_zero]
  · have hL : 0 ≤ L := nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) (hlip y₀ y))
      (norm_pos_iff.mpr (sub_ne_zero.mpr h0))
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact le_trans (norm_explicitCorrectionStep_sub_le hy hα hdt hlip _)
        (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma iterate_explicitCorrectionStep_neg_smul (L α dt : ℝ) (y₀ : E) (k : ℕ) :
    (explicitCorrectionStep (fun y : E ↦ -L • y) 0 α dt)^[k] y₀ = (-(α * dt * L)) ^ k • y₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, explicitCorrectionStep_apply, zero_add, smul_smul,
      smul_smul, pow_succ']; congr 1; ring

/-- Exact norm amplification `‖y_{[k]}‖ = (α * dt * L)^k * ‖y₀‖` for `f(y) = -L • y`. -/
theorem norm_iterate_explicitCorrectionStep_neg_smul {L α dt : ℝ} (hα : 0 ≤ α) (hdt : 0 ≤ dt)
    (hL : 0 ≤ L) (y₀ : E) (k : ℕ) :
    ‖(explicitCorrectionStep (fun y : E ↦ -L • y) 0 α dt)^[k] y₀‖ = (α * dt * L) ^ k * ‖y₀‖ := by
  rw [iterate_explicitCorrectionStep_neg_smul, norm_smul, norm_pow, norm_neg,
    Real.norm_of_nonneg (by positivity)]

/-- Stiffness instability witness: for the linear dissipative vector field `f(y) = -L • y` (`L > 0`,
contractive on any real inner product space via `isContractive_neg_smul_id`), whenever
`1 < α * dt * L` and `y₀ ≠ 0`, the explicit correction iterates diverge in norm to `+∞`. -/
theorem tendsto_norm_iterate_explicitCorrectionStep_atTop {L α dt : ℝ} (hα : 0 ≤ α) (hdt : 0 ≤ dt)
    (hL : 0 < L) (hstiff : 1 < α * dt * L) {y₀ : E} (hy₀ : y₀ ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ ‖(explicitCorrectionStep (fun y : E ↦ -L • y) 0 α dt)^[k] y₀‖)
      Filter.atTop Filter.atTop := by
  simp_rw [norm_iterate_explicitCorrectionStep_neg_smul hα hdt hL.le y₀]
  exact (tendsto_pow_atTop_atTop_of_one_lt hstiff).atTop_mul_const (norm_pos_iff.mpr hy₀)

end ExplicitCorrections

/-! ### Stabilized Correction Iteration, Fixed-Point Map, and Order-Gain Condition -/

section StabilizedCorrections

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Implicitly stabilized stage correction relation
`yNext = yExp + (α * dt) • f yPrev + (μ * dt) • J (yNext - yPrev)`. -/
def IsStabilizedStep (f : E → E) (J : E →L[ℝ] E) (yExp : E) (α μ dt : ℝ) (yPrev yNext : E) : Prop :=
  yNext = yExp + (α * dt) • f yPrev + (μ * dt) • J (yNext - yPrev)

@[simp, grind =] lemma isStabilizedStep_iff {f : E → E} {J : E →L[ℝ] E} {yExp : E} {α μ dt : ℝ}
    {yPrev yNext : E} :
    IsStabilizedStep f J yExp α μ dt yPrev yNext ↔
      yNext = yExp + (α * dt) • f yPrev + (μ * dt) • J (yNext - yPrev) := by rfl

/-- Explicit stage residual `r(w) = yExp + (α * dt) • f w - w`. -/
def stageResidual (f : E → E) (yExp : E) (α dt : ℝ) (w : E) : E := yExp + (α * dt) • f w - w

@[simp, grind =] lemma stageResidual_apply (f : E → E) (yExp : E) (α dt : ℝ) (w : E) :
    stageResidual f yExp α dt w = yExp + (α * dt) • f w - w := by rfl

/-- `stageResidual` equals `explicitCorrectionStep f yExp α dt w - w`. -/
theorem stageResidual_eq_explicitCorrectionStep_sub (f : E → E) (yExp : E) (α dt : ℝ) (w : E) :
    stageResidual f yExp α dt w = explicitCorrectionStep f yExp α dt w - w := by
  rw [stageResidual_apply, explicitCorrectionStep_apply]

/-- Resolved stabilized correction step `w ↦ w + Φ (yExp + (α * dt) • f w - w)`. -/
def stabilizedStep (f : E → E) (Φ : E →L[ℝ] E) (yExp : E) (α dt : ℝ) (w : E) : E :=
  w + Φ (yExp + (α * dt) • f w - w)

@[simp, grind =] lemma stabilizedStep_apply (f : E → E) (Φ : E →L[ℝ] E) (yExp : E) (α dt : ℝ)
    (w : E) : stabilizedStep f Φ yExp α dt w = w + Φ (yExp + (α * dt) • f w - w) := by rfl

/-- Residual-update representation `stabilizedStep f Φ yExp α dt w = w + Φ (stageResidual ...)`. -/
theorem stabilizedStep_eq_add_stageResidual (f : E → E) (Φ : E →L[ℝ] E) (yExp : E) (α dt : ℝ)
    (w : E) : stabilizedStep f Φ yExp α dt w = w + Φ (stageResidual f yExp α dt w) := by
  rw [stabilizedStep_apply, stageResidual_apply]

/-- At `μ = 0` (`Φ = ContinuousLinearEquiv.refl ℝ E`), `stabilizedStep` recovers
`explicitCorrectionStep`. -/
theorem stabilizedStep_refl_eq_explicitCorrectionStep (f : E → E) (yExp : E) (α dt : ℝ) (w : E) :
    stabilizedStep f (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap yExp α dt w =
      explicitCorrectionStep f yExp α dt w := by
  rw [stabilizedStep_apply, explicitCorrectionStep_apply, ContinuousLinearEquiv.coe_refl,
    ContinuousLinearMap.id_apply, add_sub_cancel]

/-- Equivalence `IsStabilizedStep f J yExp α μ dt w yNext ↔ yNext = stabilizedStep ...` when
`Φ = (I - (μ * dt) • J)⁻¹`. -/
theorem isStabilizedStep_iff_eq {f : E → E} {J : E →L[ℝ] E} {Φ : E ≃L[ℝ] E} {yExp : E} {α μ dt : ℝ}
    (hΦ : (Φ.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - (μ * dt) • J) (w yNext : E) :
    IsStabilizedStep f J yExp α μ dt w yNext ↔
      yNext = stabilizedStep f Φ.toContinuousLinearMap yExp α dt w := by
  have hsymm : ∀ v : E, Φ.symm v = v - (μ * dt) • J v := fun v ↦ by
    change (Φ.symm : E →L[ℝ] E) v = _; rw [hΦ, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
  rw [isStabilizedStep_iff, stabilizedStep_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub := Φ.symm_apply_eq.mp
      (show Φ.symm (yNext - w) = yExp + (α * dt) • f w - w by rw [hsymm]; nth_rw 1 [h]; abel)
    change yNext = w + Φ (yExp + (α * dt) • f w - w); rw [← hsub]; abel
  · have hdiff := Φ.symm_apply_eq.mpr
      (show yNext - w = Φ (yExp + (α * dt) • f w - w) by rw [h]; abel)
    rw [hsymm] at hdiff
    calc
      yNext = w + ((yNext - w) - (μ * dt) • J (yNext - w)) + (μ * dt) • J (yNext - w) := by abel
      _ = yExp + (α * dt) • f w + (μ * dt) • J (yNext - w) := by rw [hdiff]; abel

/-- For `μ = α`, `stabilizedStep f Φ yExp α dt w = Φ (yExp + (α * dt) • f w - (α * dt) • J w)`. -/
theorem stabilizedStep_eq_apply_sub {f : E → E} {J : E →L[ℝ] E} {Φ : E ≃L[ℝ] E} {yExp : E}
    {α dt : ℝ} (hΦ : (Φ.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - (α * dt) • J) (w : E) :
    stabilizedStep f Φ.toContinuousLinearMap yExp α dt w =
      Φ (yExp + (α * dt) • f w - (α * dt) • J w) := by
  have hw : w = Φ (w - (α * dt) • J w) := by
    have h1 : Φ.symm w = w - (α * dt) • J w := by
      change (Φ.symm : E →L[ℝ] E) w = _
      rw [hΦ, sub_apply, ContinuousLinearMap.id_apply, smul_apply]
    rw [← h1, Φ.apply_symm_apply]
  rw [stabilizedStep_apply]; nth_rw 1 [hw]
  change Φ (w - (α * dt) • J w) + Φ (yExp + (α * dt) • f w - w) =
    Φ (yExp + (α * dt) • f w - (α * dt) • J w)
  rw [← map_add]; congr 1; abel

/-- Fréchet derivative `G'(w) = (α * dt) • (Φ ∘L (f'(w) - J))` of `stabilizedStep` when `μ = α`. -/
theorem hasFDerivAt_stabilizedStep {f : E → E} {f'w J : E →L[ℝ] E} {Φ : E ≃L[ℝ] E} {yExp w : E}
    {α dt : ℝ} (hΦ : (Φ.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - (α * dt) • J)
    (hf : HasFDerivAt f f'w w) :
    HasFDerivAt (stabilizedStep f Φ.toContinuousLinearMap yExp α dt)
      ((α * dt) • (Φ.toContinuousLinearMap.comp (f'w - J))) w := by
  have hfun : stabilizedStep f Φ.toContinuousLinearMap yExp α dt =
      fun z ↦ Φ.toContinuousLinearMap (yExp + (α * dt) • (f z - J z)) := by
    ext z; rw [stabilizedStep_eq_apply_sub hΦ z, smul_sub, add_sub_assoc]; rfl
  have hinner : HasFDerivAt (fun z ↦ yExp + (α * dt) • (f z - J z)) ((α * dt) • (f'w - J)) w := by
    have h1 := (hasFDerivAt_const yExp w).add ((hf.sub J.hasFDerivAt).const_smul (α * dt))
    rw [zero_add] at h1; exact h1
  have hcomp := (Φ.toContinuousLinearMap.hasFDerivAt (x := yExp + (α * dt) • (f w - J w))).comp
    w hinner
  have hlin : Φ.toContinuousLinearMap.comp ((α * dt) • (f'w - J)) =
      (α * dt) • (Φ.toContinuousLinearMap.comp (f'w - J)) := by ext v; simp
  rw [hfun]; rw [hlin] at hcomp; exact hcomp

/-- First secant-operator error identity: if `y = yExp + (α * dt) • f y` and
`Q_k (w - y) = f w - f y`, then
`stabilizedStep f Φ yExp α dt w - y = (w - y) - Φ ((I - (α * dt) • Q_k) (w - y))`. -/
theorem stabilizedStep_sub_fixedPoint_id_sub {f : E → E} {Q_k : E →L[ℝ] E} {Φ : E ≃L[ℝ] E}
    {yExp y w : E} {α dt : ℝ} (hy : y = yExp + (α * dt) • f y) (hQ : Q_k (w - y) = f w - f y) :
    stabilizedStep f Φ.toContinuousLinearMap yExp α dt w - y =
      (w - y) - Φ ((ContinuousLinearMap.id ℝ E - (α * dt) • Q_k) (w - y)) := by
  have harg : yExp + (α * dt) • f w - w =
      -((ContinuousLinearMap.id ℝ E - (α * dt) • Q_k) (w - y)) := by
    rw [sub_apply, ContinuousLinearMap.id_apply, smul_apply, hQ, smul_sub, eq_sub_of_add_eq hy.symm]
    abel
  rw [stabilizedStep_apply, harg, map_neg]
  change w + -Φ ((ContinuousLinearMap.id ℝ E - (α * dt) • Q_k) (w - y)) - y = _; abel

/-- Factored secant-operator error identity when `μ = α`:
`stabilizedStep f Φ yExp α dt w - y = (α * dt) • Φ ((Q_k - J) (w - y))`. -/
theorem stabilizedStep_sub_fixedPoint_secant {f : E → E} {J Q_k : E →L[ℝ] E} {Φ : E ≃L[ℝ] E}
    {yExp y w : E} {α dt : ℝ}
    (hΦ : (Φ.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - (α * dt) • J)
    (hy : y = yExp + (α * dt) • f y) (hQ : Q_k (w - y) = f w - f y) :
    stabilizedStep f Φ.toContinuousLinearMap yExp α dt w - y =
      (α * dt) • Φ ((Q_k - J) (w - y)) := by
  rw [stabilizedStep_sub_fixedPoint_id_sub hy hQ]
  have hwy : w - y = Φ ((ContinuousLinearMap.id ℝ E - (α * dt) • J) (w - y)) := by
    have h1 : Φ.symm (w - y) = (ContinuousLinearMap.id ℝ E - (α * dt) • J) (w - y) := by
      change (Φ.symm : E →L[ℝ] E) (w - y) = _; rw [hΦ]
    rw [← h1, Φ.apply_symm_apply]
  nth_rw 1 [hwy]; rw [← map_sub, ← map_smul]; congr 1
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, smul_sub]; abel

/-- Single-step `α * dt` order-gain contraction under `‖Φ ((Q_k - J) (w - y))‖ ≤ ‖w - y‖`. -/
theorem norm_stabilizedStep_sub_le_of_cond {f : E → E} {J Q_k : E →L[ℝ] E} {Φ : E ≃L[ℝ] E}
    {yExp y w : E} {α dt : ℝ} (hα : 0 ≤ α) (hdt : 0 ≤ dt)
    (hΦ : (Φ.symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - (α * dt) • J)
    (hy : y = yExp + (α * dt) • f y) (hQ : Q_k (w - y) = f w - f y)
    (hcond : ‖Φ ((Q_k - J) (w - y))‖ ≤ ‖w - y‖) :
    ‖stabilizedStep f Φ.toContinuousLinearMap yExp α dt w - y‖ ≤ (α * dt) * ‖w - y‖ := by
  rw [stabilizedStep_sub_fixedPoint_secant hΦ hy hQ, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hα hdt)]
  exact mul_le_mul_of_nonneg_left hcond (mul_nonneg hα hdt)

/-- Multi-iterate `(α * dt)^k` error bound along a stabilized correction sequence `ySeq`. -/
theorem norm_stabilizedSeq_sub_le_of_cond {f : E → E} {J Q : ℕ → E →L[ℝ] E} {Φ : ℕ → E ≃L[ℝ] E}
    {yExp y : E} {α dt : ℝ} {ySeq : ℕ → E} {k : ℕ} (hα : 0 ≤ α) (hdt : 0 ≤ dt)
    (hy : y = yExp + (α * dt) • f y)
    (hstep : ∀ j < k,
      ySeq (j + 1) = stabilizedStep f (Φ j).toContinuousLinearMap yExp α dt (ySeq j))
    (hΦ : ∀ j < k, ((Φ j).symm : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E - (α * dt) • J j)
    (hQ : ∀ j < k, Q j (ySeq j - y) = f (ySeq j) - f y)
    (hcond : ∀ j < k, ‖Φ j ((Q j - J j) (ySeq j - y))‖ ≤ ‖ySeq j - y‖) :
    ‖ySeq k - y‖ ≤ (α * dt) ^ k * ‖ySeq 0 - y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hΦ j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hQ j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hcond j (Nat.lt_succ_of_lt hj))
    have hk := Nat.lt_succ_self k
    rw [hstep k hk, pow_succ', mul_assoc]
    exact le_trans (norm_stabilizedStep_sub_le_of_cond hα hdt (hΦ k hk) hy (hQ k hk) (hcond k hk))
      (mul_le_mul_of_nonneg_left hprev (mul_nonneg hα hdt))

/-- Stage hierarchy for an `s`-stage DIRK method augmented with `m` implicitly stabilized
correction sweeps with operators `J i k : E →L[ℝ] E`. -/
def IsStabilizedCorrectedDIRK (T : ButcherTableau s) (m : ℕ) (f fApprox : E → E)
    (J : Fin s → Fin m → E →L[ℝ] E) (dt : ℝ) (y_n : E) (yIter : Fin s → Fin (m + 1) → E) : Prop :=
  (∀ i : Fin s, yIter i 0 = y_n +
    dt • ((∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
      T.matrix i i • fApprox (yIter i 0))) ∧
  (∀ (i : Fin s) (k : Fin m), yIter i k.succ = y_n +
    dt • (∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
      (T.matrix i i * dt) • f (yIter i k.castSucc) +
      (T.matrix i i * dt) • J i k (yIter i k.succ - yIter i k.castSucc))

@[simp, grind =] lemma isStabilizedCorrectedDIRK_iff {T : ButcherTableau s} {m : ℕ}
    {f fApprox : E → E} {J : Fin s → Fin m → E →L[ℝ] E} {dt : ℝ} {y_n : E}
    {yIter : Fin s → Fin (m + 1) → E} :
    IsStabilizedCorrectedDIRK T m f fApprox J dt y_n yIter ↔
      (∀ i : Fin s, yIter i 0 = y_n +
        dt • ((∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
          T.matrix i i • fApprox (yIter i 0))) ∧
      (∀ (i : Fin s) (k : Fin m), yIter i k.succ = y_n +
        dt • (∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
          (T.matrix i i * dt) • f (yIter i k.castSucc) +
          (T.matrix i i * dt) • J i k (yIter i k.succ - yIter i k.castSucc)) := by rfl

/-- When `J = 0`, `IsStabilizedCorrectedDIRK` reduces to `IsExplicitCorrectedDIRK`. -/
theorem isStabilizedCorrectedDIRK_zero_iff {T : ButcherTableau s} {m : ℕ} {f fApprox : E → E}
    {dt : ℝ} {y_n : E} {yIter : Fin s → Fin (m + 1) → E} :
    IsStabilizedCorrectedDIRK T m f fApprox 0 dt y_n yIter ↔
      IsExplicitCorrectedDIRK T m f fApprox dt y_n yIter := by
  rw [isStabilizedCorrectedDIRK_iff, isExplicitCorrectedDIRK_iff]
  refine and_congr_right' (forall_congr' fun i ↦ forall_congr' fun k ↦ ?_)
  simp [smul_add, smul_smul, mul_comm, add_assoc]

/-- Each positive sub-iterate in `IsStabilizedCorrectedDIRK` satisfies `IsStabilizedStep`. -/
theorem IsStabilizedCorrectedDIRK.isStabilizedStep {T : ButcherTableau s} {m : ℕ}
    {f fApprox : E → E} {J : Fin s → Fin m → E →L[ℝ] E} {dt : ℝ} {y_n : E}
    {yIter : Fin s → Fin (m + 1) → E}
    (hy : IsStabilizedCorrectedDIRK T m f fApprox J dt y_n yIter) (i : Fin s) (k : Fin m) :
    IsStabilizedStep f (J i k)
      (y_n + dt • ∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m)))
      (T.matrix i i) (T.matrix i i) dt (yIter i k.castSucc) (yIter i k.succ) := by
  rw [isStabilizedStep_iff]; exact hy.2 i k

/-- Effective stage perturbation `h^{(i)}_{[k]}` across the stabilized correction hierarchy. -/
def correctedPerturbation (f fApprox : E → E) {m : ℕ} (J : Fin s → Fin m → E →L[ℝ] E)
    (yIter : Fin s → Fin (m + 1) → E) (i : Fin s) (k : Fin (m + 1)) : E :=
  Fin.cases (perturbation f fApprox (yIter i 0))
    (fun r : Fin m ↦
      f (yIter i r.succ) - (f (yIter i r.castSucc) + J i r (yIter i r.succ - yIter i r.castSucc))) k

@[simp, grind =] lemma correctedPerturbation_zero (f fApprox : E → E) {m : ℕ}
    (J : Fin s → Fin m → E →L[ℝ] E) (yIter : Fin s → Fin (m + 1) → E) (i : Fin s) :
    correctedPerturbation f fApprox J yIter i 0 = perturbation f fApprox (yIter i 0) := by rfl

@[simp, grind =] lemma correctedPerturbation_succ (f fApprox : E → E) {m : ℕ}
    (J : Fin s → Fin m → E →L[ℝ] E) (yIter : Fin s → Fin (m + 1) → E) (i : Fin s) (r : Fin m) :
    correctedPerturbation f fApprox J yIter i r.succ = f (yIter i r.succ) -
      (f (yIter i r.castSucc) + J i r (yIter i r.succ - yIter i r.castSucc)) := by rfl

/-- Exact equivalence between `IsStabilizedCorrectedDIRK` and the perturbed implicit stage
equations with defect `correctedPerturbation`. -/
theorem isStabilizedCorrectedDIRK_iff_sub_correctedPerturbation {T : ButcherTableau s} {m : ℕ}
    {f fApprox : E → E} {J : Fin s → Fin m → E →L[ℝ] E} {dt : ℝ} {y_n : E}
    {yIter : Fin s → Fin (m + 1) → E} :
    IsStabilizedCorrectedDIRK T m f fApprox J dt y_n yIter ↔
      ∀ (i : Fin s) (k : Fin (m + 1)), yIter i k =
        y_n + dt • (∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
          (dt * T.matrix i i) • f (yIter i k) -
          (dt * T.matrix i i) • correctedPerturbation f fApprox J yIter i k := by
  rw [isStabilizedCorrectedDIRK_iff]; simp_rw [Fin.forall_fin_succ]; rw [forall_and]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ forall_congr' fun r ↦ ?_)
  · rw [correctedPerturbation_zero, perturbation_apply, smul_add, smul_smul, smul_sub]
    constructor <;> (intro h; nth_rw 1 [h]; abel)
  · rw [correctedPerturbation_succ, smul_sub, smul_add, mul_comm dt (T.matrix i i)]
    constructor <;> (intro h; nth_rw 1 [h]; abel)

/-- Perturbation-form stage identity for any solution of `IsStabilizedCorrectedDIRK`. -/
theorem IsStabilizedCorrectedDIRK.stage_eq_sub_correctedPerturbation {T : ButcherTableau s} {m : ℕ}
    {f fApprox : E → E} {J : Fin s → Fin m → E →L[ℝ] E} {dt : ℝ} {y_n : E}
    {yIter : Fin s → Fin (m + 1) → E}
    (hy : IsStabilizedCorrectedDIRK T m f fApprox J dt y_n yIter) (i : Fin s) (k : Fin (m + 1)) :
    yIter i k = y_n + dt • (∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
      (dt * T.matrix i i) • f (yIter i k) -
      (dt * T.matrix i i) • correctedPerturbation f fApprox J yIter i k := by
  exact isStabilizedCorrectedDIRK_iff_sub_correctedPerturbation.mp hy i k

/-- Initial stage accuracy `‖yIter i 0 - yStar‖ ≤ a_{ii} * dt * ε_i` for contractive `f`. -/
theorem norm_stabilizedDIRK_zero_sub_le {T : ButcherTableau s} {m : ℕ} {f fApprox : H → H}
    {J : Fin s → Fin m → H →L[ℝ] H} {dt ε_i : ℝ} {y_n yStar : H}
    {yIter : Fin s → Fin (m + 1) → H} {i : Fin s}
    (hy : IsStabilizedCorrectedDIRK T m f fApprox J dt y_n yIter) (hcontr : IsContractive f)
    (hdt : 0 ≤ dt) (hdiag : 0 ≤ T.matrix i i)
    (hyStar : yStar = (y_n + dt • ∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
      (T.matrix i i * dt) • f yStar) (hpert : ‖perturbation f fApprox (yIter i 0)‖ ≤ ε_i) :
    ‖yIter i 0 - yStar‖ ≤ T.matrix i i * dt * ε_i := by
  have h0 := hy.stage_eq_sub_correctedPerturbation i 0
  rw [correctedPerturbation_zero, mul_comm dt (T.matrix i i)] at h0
  have hdiff : (yIter i 0 - yStar) - (T.matrix i i * dt) • (f (yIter i 0) - f yStar) =
      -((T.matrix i i * dt) • perturbation f fApprox (yIter i 0)) := by
    rw [smul_sub]; nth_rw 1 [h0]; nth_rw 1 [hyStar]; abel
  have hmono := prop1_norm_sub_le_of_isContractive hcontr (mul_nonneg hdiag hdt) yStar (yIter i 0)
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg hdiag hdt)] at hmono
  exact le_trans hmono (mul_le_mul_of_nonneg_left hpert (mul_nonneg hdiag hdt))

/-- Sub-iterate stage convergence `‖yIter i k - yStar‖ ≤ (a_{ii} * dt)^{k + 1} * ε_i` across all
`k : Fin (m + 1)` under the secant damping condition along stage `i`. -/
theorem norm_stabilizedDIRK_iter_sub_le {T : ButcherTableau s} {m : ℕ} {f fApprox : H → H}
    {J : Fin s → Fin m → H →L[ℝ] H} {Φ : Fin m → H ≃L[ℝ] H} {Q : Fin m → H →L[ℝ] H}
    {dt ε_i : ℝ} {y_n yStar : H} {yIter : Fin s → Fin (m + 1) → H} {i : Fin s}
    (hy : IsStabilizedCorrectedDIRK T m f fApprox J dt y_n yIter) (hcontr : IsContractive f)
    (hdt : 0 ≤ dt) (hdiag : 0 ≤ T.matrix i i)
    (hyStar : yStar = (y_n + dt • ∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
      (T.matrix i i * dt) • f yStar) (hpert : ‖perturbation f fApprox (yIter i 0)‖ ≤ ε_i)
    (hΦ : ∀ r : Fin m,
      ((Φ r).symm : H →L[ℝ] H) = ContinuousLinearMap.id ℝ H - (T.matrix i i * dt) • J i r)
    (hQ : ∀ r : Fin m, Q r (yIter i r.castSucc - yStar) = f (yIter i r.castSucc) - f yStar)
    (hcond : ∀ r : Fin m,
      ‖Φ r ((Q r - J i r) (yIter i r.castSucc - yStar))‖ ≤ ‖yIter i r.castSucc - yStar‖)
    (k : Fin (m + 1)) : ‖yIter i k - yStar‖ ≤ (T.matrix i i * dt) ^ (k.1 + 1) * ε_i := by
  refine Fin.induction ?_ (fun r ih ↦ ?_) k
  · simpa using norm_stabilizedDIRK_zero_sub_le hy hcontr hdt hdiag hyStar hpert
  · have hstep := (isStabilizedStep_iff_eq (hΦ r) (yIter i r.castSucc) (yIter i r.succ)).mp
      (hy.isStabilizedStep i r)
    have hone := norm_stabilizedStep_sub_le_of_cond hdiag hdt (hΦ r) hyStar (hQ r) (hcond r)
    rw [← hstep] at hone; rw [show (r.succ : Fin (m + 1)).1 + 1 = (r.castSucc.1 + 1) + 1 by
      simp [Fin.val_succ], pow_succ', mul_assoc]
    exact le_trans hone (mul_le_mul_of_nonneg_left ih (mul_nonneg hdiag hdt))

/-- Effective perturbation decay `‖correctedPerturbation f fApprox J yIter i r.succ‖ ≤
(L + ‖J i r‖) * (1 + a_{ii} * dt) * (a_{ii} * dt)^{r + 1} * ε_i` (`O(ε_i dt^{r+1})`). -/
theorem norm_correctedPerturbation_succ_le {T : ButcherTableau s} {m : ℕ} {f fApprox : H → H}
    {J : Fin s → Fin m → H →L[ℝ] H} {Φ : Fin m → H ≃L[ℝ] H} {Q : Fin m → H →L[ℝ] H}
    {L dt ε_i : ℝ} {y_n yStar : H} {yIter : Fin s → Fin (m + 1) → H} {i : Fin s}
    (hy : IsStabilizedCorrectedDIRK T m f fApprox J dt y_n yIter) (hcontr : IsContractive f)
    (hL : 0 ≤ L) (hlip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) (hdt : 0 ≤ dt)
    (hdiag : 0 ≤ T.matrix i i)
    (hyStar : yStar = (y_n + dt • ∑ j ∈ Finset.Iio i, T.matrix i j • f (yIter j (Fin.last m))) +
      (T.matrix i i * dt) • f yStar) (hpert : ‖perturbation f fApprox (yIter i 0)‖ ≤ ε_i)
    (hΦ : ∀ r : Fin m,
      ((Φ r).symm : H →L[ℝ] H) = ContinuousLinearMap.id ℝ H - (T.matrix i i * dt) • J i r)
    (hQ : ∀ r : Fin m, Q r (yIter i r.castSucc - yStar) = f (yIter i r.castSucc) - f yStar)
    (hcond : ∀ r : Fin m,
      ‖Φ r ((Q r - J i r) (yIter i r.castSucc - yStar))‖ ≤ ‖yIter i r.castSucc - yStar‖)
    (r : Fin m) : ‖correctedPerturbation f fApprox J yIter i r.succ‖ ≤
      (L + ‖J i r‖) * (1 + T.matrix i i * dt) * (T.matrix i i * dt) ^ (r.1 + 1) * ε_i := by
  have hpert_eq : correctedPerturbation f fApprox J yIter i r.succ =
      (f (yIter i r.succ) - f (yIter i r.castSucc)) - J i r (yIter i r.succ - yIter i r.castSucc) :=
    by rw [correctedPerturbation_succ]; abel
  have hnorm1 : ‖correctedPerturbation f fApprox J yIter i r.succ‖ ≤
      (L + ‖J i r‖) * ‖yIter i r.succ - yIter i r.castSucc‖ := by
    rw [hpert_eq]; refine le_trans (norm_sub_le _ _) ?_
    have := add_le_add (hlip (yIter i r.succ) (yIter i r.castSucc))
      ((J i r).le_opNorm (yIter i r.succ - yIter i r.castSucc))
    linarith
  have hstep := (isStabilizedStep_iff_eq (hΦ r) (yIter i r.castSucc) (yIter i r.succ)).mp
    (hy.isStabilizedStep i r)
  have hone := norm_stabilizedStep_sub_le_of_cond hdiag hdt (hΦ r) hyStar (hQ r) (hcond r)
  rw [← hstep] at hone
  have hinc : ‖yIter i r.succ - yIter i r.castSucc‖ ≤
      (1 + T.matrix i i * dt) * ‖yIter i r.castSucc - yStar‖ := by
    have hsplit : yIter i r.succ - yIter i r.castSucc =
        (yIter i r.succ - yStar) - (yIter i r.castSucc - yStar) := by abel
    rw [hsplit]; refine le_trans (norm_sub_le _ _) ?_; linarith
  have hiter := norm_stabilizedDIRK_iter_sub_le hy hcontr hdt hdiag hyStar hpert hΦ hQ hcond
    r.castSucc
  have hLJ : 0 ≤ L + ‖J i r‖ := add_nonneg hL (norm_nonneg _)
  have h1 : ‖correctedPerturbation f fApprox J yIter i r.succ‖ ≤
      (L + ‖J i r‖) * (1 + T.matrix i i * dt) * ‖yIter i r.castSucc - yStar‖ := by
    simpa [mul_assoc] using le_trans hnorm1 (mul_le_mul_of_nonneg_left hinc hLJ)
  simpa [mul_assoc] using le_trans h1
    (mul_le_mul_of_nonneg_left hiter (mul_nonneg hLJ (by positivity)))

end StabilizedCorrections

/-! ### Static Stabilizations and Dynamic Broyden Secant Updates -/

section BroydenUpdates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : ℕ}

/-- Nonlinear implicit stage equation map `F(y) = y - yExp - (α * dt) • f y`. -/
def stageEqFunc (f : E → E) (yExp : E) (α dt : ℝ) (y : E) : E := y - yExp - (α * dt) • f y

@[simp, grind =] lemma stageEqFunc_apply (f : E → E) (yExp : E) (α dt : ℝ) (y : E) :
    stageEqFunc f yExp α dt y = y - yExp - (α * dt) • f y := by rfl

/-- `stageEqFunc` is `-stageResidual`. -/
theorem stageEqFunc_eq_neg_stageResidual (f : E → E) (yExp : E) (α dt : ℝ) (y : E) :
    stageEqFunc f yExp α dt y = -stageResidual f yExp α dt y := by
  rw [stageEqFunc_apply, stageResidual_apply]; abel

/-- Quasi-Newton step identity `y - Φ (F y) = stabilizedStep f Φ yExp α dt y`. -/
theorem sub_apply_stageEqFunc_eq_stabilizedStep (f : E → E) (Φ : E →L[ℝ] E) (yExp : E) (α dt : ℝ)
    (y : E) : y - Φ (stageEqFunc f yExp α dt y) = stabilizedStep f Φ yExp α dt y := by
  rw [stageEqFunc_eq_neg_stageResidual, map_neg, sub_neg_eq_add,
    stabilizedStep_eq_add_stageResidual]

/-- Secant residual difference `R_k = (y_k - yPrev) - (α * dt) • (f y_k - f yPrev)`. -/
def broydenSecantDiff (f : E → E) (α dt : ℝ) (yPrev y_k : E) : E :=
  (y_k - yPrev) - (α * dt) • (f y_k - f yPrev)

@[simp, grind =] lemma broydenSecantDiff_apply (f : E → E) (α dt : ℝ) (yPrev y_k : E) :
    broydenSecantDiff f α dt yPrev y_k = (y_k - yPrev) - (α * dt) • (f y_k - f yPrev) := by rfl

/-- Exact cancellation of `yExp` in `F(y_k) - F(yPrev) = broydenSecantDiff f α dt yPrev y_k`. -/
theorem stageEqFunc_sub_stageEqFunc (f : E → E) (yExp : E) (α dt : ℝ) (yPrev y_k : E) :
    stageEqFunc f yExp α dt y_k - stageEqFunc f yExp α dt yPrev =
      broydenSecantDiff f α dt yPrev y_k := by
  rw [stageEqFunc_apply, stageEqFunc_apply, broydenSecantDiff_apply, smul_sub]; abel

/-- Secant defect vector `Υ_k = (y_k - yPrev) - ΦPrev R_k`. -/
def broydenDefect (ΦPrev : E →L[ℝ] E) (yPrev y_k R_k : E) : E := (y_k - yPrev) - ΦPrev R_k

@[simp, grind =] lemma broydenDefect_apply (ΦPrev : E →L[ℝ] E) (yPrev y_k R_k : E) :
    broydenDefect ΦPrev yPrev y_k R_k = (y_k - yPrev) - ΦPrev R_k := by rfl

/-- Rank-one Broyden operator increment `ΔΦ_k = ⟪ρ, R⟫⁻¹ • (v ↦ ⟪ρ, v⟫ • Υ)` on `H`. -/
noncomputable def broydenIncrement (Υ ρ R : H) : H →L[ℝ] H :=
  (@inner ℝ H _ ρ R)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ ρ) Υ

/-- Definitional equality unfolding `broydenIncrement`. -/
lemma broydenIncrement_def (Υ ρ R : H) : broydenIncrement Υ ρ R =
    (@inner ℝ H _ ρ R)⁻¹ • ContinuousLinearMap.smulRight (innerSL ℝ ρ) Υ := by rfl

/-- Rank-one Broyden operator update `Φ_k = ΦPrev + broydenIncrement Υ ρ R` on `H`. -/
noncomputable def broydenUpdate (ΦPrev : H →L[ℝ] H) (Υ ρ R : H) : H →L[ℝ] H :=
  ΦPrev + broydenIncrement Υ ρ R

@[simp, grind =] lemma broydenUpdate_apply (ΦPrev : H →L[ℝ] H) (Υ ρ R v : H) :
    broydenUpdate ΦPrev Υ ρ R v = ΦPrev v + broydenIncrement Υ ρ R v := by rfl

/-- Whenever `⟪ρ, R_k⟫_ℝ ≠ 0`, `broydenIncrement Υ_k ρ R_k` maps `R_k` to `Υ_k`. -/
theorem broydenIncrement_self (Υ_k : H) {ρ R_k : H} (hρR : @inner ℝ H _ ρ R_k ≠ 0) :
    broydenIncrement Υ_k ρ R_k R_k = Υ_k := by
  rw [broydenIncrement_def, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul, inv_mul_cancel₀ hρR, one_smul]

/-- Exact secant equation `Φ_k (F(y_k) - F(yPrev)) = y_k - yPrev` whenever `⟪ρ, R_k⟫_ℝ ≠ 0`. -/
theorem broydenUpdate_secant (f : H → H) (ΦPrev : H →L[ℝ] H) (yExp yPrev y_k ρ : H) (α dt : ℝ)
    (hρR : @inner ℝ H _ ρ (broydenSecantDiff f α dt yPrev y_k) ≠ 0) :
    broydenUpdate ΦPrev (broydenDefect ΦPrev yPrev y_k (broydenSecantDiff f α dt yPrev y_k))
      ρ (broydenSecantDiff f α dt yPrev y_k)
      (stageEqFunc f yExp α dt y_k - stageEqFunc f yExp α dt yPrev) = y_k - yPrev := by
  rw [stageEqFunc_sub_stageEqFunc, broydenUpdate_apply, broydenIncrement_self _ hρR,
    broydenDefect_apply]; abel

/-- Bad Broyden rank-one operator update choosing `ρ = R_k`. -/
noncomputable def badBroydenUpdate (ΦPrev : H →L[ℝ] H) (Υ R : H) : H →L[ℝ] H :=
  broydenUpdate ΦPrev Υ R R

@[simp, grind =] lemma badBroydenUpdate_apply (ΦPrev : H →L[ℝ] H) (Υ R v : H) :
    badBroydenUpdate ΦPrev Υ R v = ΦPrev v + broydenIncrement Υ R R v := by rfl

/-- Exact secant equation for `badBroydenUpdate` whenever `R_k ≠ 0`. -/
theorem badBroydenUpdate_secant (f : H → H) (ΦPrev : H →L[ℝ] H) (yExp yPrev y_k : H) (α dt : ℝ)
    (hR : broydenSecantDiff f α dt yPrev y_k ≠ 0) :
    badBroydenUpdate ΦPrev (broydenDefect ΦPrev yPrev y_k (broydenSecantDiff f α dt yPrev y_k))
      (broydenSecantDiff f α dt yPrev y_k)
      (stageEqFunc f yExp α dt y_k - stageEqFunc f yExp α dt yPrev) = y_k - yPrev := by
  simpa [badBroydenUpdate_apply, broydenUpdate_apply] using
    broydenUpdate_secant f ΦPrev yExp yPrev y_k _ α dt (inner_self_ne_zero.mpr hR)

private lemma norm_broydenIncrement_self_mul (Υ_k : H) {R_k : H} (hR : R_k ≠ 0) :
    ‖broydenIncrement Υ_k R_k R_k‖ * ‖R_k‖ = ‖Υ_k‖ := by
  have hn : ‖R_k‖ ≠ 0 := norm_ne_zero_iff.mpr hR
  rw [broydenIncrement_def, norm_smul, ContinuousLinearMap.norm_smulRight_apply,
    innerSL_apply_norm, real_inner_self_eq_norm_sq, norm_inv, Real.norm_of_nonneg (sq_nonneg _)]
  field_simp [hn]

/-- Minimum-operator-norm optimality of Bad Broyden among secant increments `ΔΦ R_k = Υ_k`. -/
theorem norm_broydenIncrement_self_le {Υ_k R_k : H} (hR : R_k ≠ 0) {ΔΦ : H →L[ℝ] H}
    (hsec : ΔΦ R_k = Υ_k) : ‖broydenIncrement Υ_k R_k R_k‖ ≤ ‖ΔΦ‖ := by
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hR)
  rw [norm_broydenIncrement_self_mul Υ_k hR, ← hsec]; exact ΔΦ.le_opNorm R_k

private lemma vecMulVec_mulVec_real (u v w : Fin d → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (dotProduct v w) • u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite-dimensional rank-one Broyden matrix update on `Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def matrixBroydenUpdate (ΦPrev : Matrix (Fin d) (Fin d) ℝ) (Υ ρ R : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := ΦPrev + (dotProduct ρ R)⁻¹ • Matrix.vecMulVec Υ ρ

@[simp, grind =] lemma matrixBroydenUpdate_apply (ΦPrev : Matrix (Fin d) (Fin d) ℝ)
    (Υ ρ R : Fin d → ℝ) (i j : Fin d) :
    matrixBroydenUpdate ΦPrev Υ ρ R i j = ΦPrev i j + (dotProduct ρ R)⁻¹ * (Υ i * ρ j) := by rfl

/-- Finite-dimensional Bad Broyden matrix update (`ρ = R`). -/
noncomputable def badBroydenMatrixUpdate (ΦPrev : Matrix (Fin d) (Fin d) ℝ) (Υ R : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := matrixBroydenUpdate ΦPrev Υ R R

/-- Finite-dimensional Good Broyden matrix update (`ρ = Υ ᵥ* ΦPrev`). -/
noncomputable def goodBroydenMatrixUpdate (ΦPrev : Matrix (Fin d) (Fin d) ℝ) (Υ R : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := matrixBroydenUpdate ΦPrev Υ (Matrix.vecMul Υ ΦPrev) R

/-- Transpose-vector form `goodBroydenMatrixUpdate ΦPrev Υ R = ... (ΦPrevᵀ *ᵥ Υ) R`. -/
theorem goodBroydenMatrixUpdate_eq_mulVec_transpose (ΦPrev : Matrix (Fin d) (Fin d) ℝ)
    (Υ R : Fin d → ℝ) :
    goodBroydenMatrixUpdate ΦPrev Υ R = matrixBroydenUpdate ΦPrev Υ (ΦPrevᵀ *ᵥ Υ) R := by
  rw [goodBroydenMatrixUpdate, Matrix.mulVec_transpose]

/-- Exact matrix secant identity for `matrixBroydenUpdate` whenever `dotProduct ρ R ≠ 0`. -/
theorem matrixBroydenUpdate_secant (ΦPrev : Matrix (Fin d) (Fin d) ℝ) (yPrev y_k ρ R : Fin d → ℝ)
    (hρR : dotProduct ρ R ≠ 0) :
    matrixBroydenUpdate ΦPrev ((y_k - yPrev) - ΦPrev *ᵥ R) ρ R *ᵥ R = y_k - yPrev := by
  rw [matrixBroydenUpdate, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_real,
    smul_smul, inv_mul_cancel₀ hρR, one_smul]; abel

/-- Exact matrix secant identity for `badBroydenMatrixUpdate` whenever `R ≠ 0`. -/
theorem badBroydenMatrixUpdate_secant (ΦPrev : Matrix (Fin d) (Fin d) ℝ) (yPrev y_k R : Fin d → ℝ)
    (hR : R ≠ 0) :
    badBroydenMatrixUpdate ΦPrev ((y_k - yPrev) - ΦPrev *ᵥ R) R *ᵥ R = y_k - yPrev := by
  exact matrixBroydenUpdate_secant ΦPrev yPrev y_k R R (dotProduct_self_eq_zero.not.mpr hR)

/-- Exact matrix secant identity for `goodBroydenMatrixUpdate` under non-vanishing denominator. -/
theorem goodBroydenMatrixUpdate_secant (ΦPrev : Matrix (Fin d) (Fin d) ℝ) (yPrev y_k R : Fin d → ℝ)
    (hρR : dotProduct (Matrix.vecMul ((y_k - yPrev) - ΦPrev *ᵥ R) ΦPrev) R ≠ 0) :
    goodBroydenMatrixUpdate ΦPrev ((y_k - yPrev) - ΦPrev *ᵥ R) R *ᵥ R = y_k - yPrev := by
  exact matrixBroydenUpdate_secant ΦPrev yPrev y_k _ R hρR

end BroydenUpdates

end Papers.arxiv_2603_24451

end
