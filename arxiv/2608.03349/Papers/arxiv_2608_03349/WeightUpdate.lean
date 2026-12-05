module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bertolazzi, Alberto De Marchi,
   Davide Stocco, "Dynamic Proximal Point Method for Unconstrained Minimization",
   arXiv:2608.03349, https://arxiv.org/abs/2608.03349v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

/-!
# Dynamic Proximal Weight Update Rules

This module formalizes the outer regularization weight update mechanism of Bertolazzi,
De Marchi, and Stocco ("Dynamic Proximal Point Method for Unconstrained Minimization",
arXiv:2608.03349v1, Sections 3.4, 3.5, and Table 1).

## Main declarations

- `meritVariation` and `residualReductionRatio`: normalized merit change and stationarity
  residual reduction ratio, together with sign, monotonicity, and bound lemmas.
- `clipCx` and `fastDecreaseExp`: box clipping onto `[cxmin, cxmax]` and the repetition-damped
  exponent `nEll / (nuRep + nEll)` governing fast decrease of the proximal weight.
- `InnerSolveOutcome`, `WeightUpdateParams`, `WeightUpdateParams.WellFormed`, `weightFactor`,
  and `updateCx`: multiplicative weight update rules across converged, limited-progress,
  interrupted, and failed inner solves, with positivity, invariant-interval, and directional
  monotonicity theorems.
- `table1WeightParams` and `table1WeightParams_wellFormed`: concrete parameter configuration from
  the benchmark table, paired with representative threshold choices for the non-tabulated
  failure-branch constants (`thetaMildInc`, `thetaSevInc`, `rhoBig`), proved well-formed under
  standard Lean axioms.

## Source correspondence

- `meritVariation`: normalized merit variation indicator in Section 3.4.
- `residualReductionRatio`: stationarity residual reduction ratio in Section 3.4.
- `clipCx`, `fastDecreaseExp`, `weightFactor`, `updateCx`: multiplicative update and clipping
  rules after successful, limited-progress, interrupted, and failed inner solves in
  Sections 3.4 and 3.5.
- `table1WeightParams`: benchmark configuration table for `cxmin`, `cxmax`, `nuRep`, `thetaFast`,
  `thetaSlow`, `thetaInc`, and `tauRho`, completed with representative well-formed choices for
  `thetaMildInc`, `thetaSevInc`, and `rhoBig` appearing in Section 3.5.

## Formalization Notes

None within the scope of this module.
-/

@[expose] public section

namespace Papers.arxiv_2608_03349

section VariationIndicators

/-- Normalized variation of the proximal merit function between `mOld` and `mNew`,
defined as `(mNew - mOld) / max 1 (max |mNew| |mOld|)`. -/
noncomputable def meritVariation (mNew mOld : ℝ) : ℝ :=
  (mNew - mOld) / max 1 (max |mNew| |mOld|)

/-- Unfolds `meritVariation mNew mOld` to `(mNew - mOld) / max 1 (max |mNew| |mOld|)`. -/
theorem meritVariation_def (mNew mOld : ℝ) :
    meritVariation mNew mOld = (mNew - mOld) / max 1 (max |mNew| |mOld|) :=
  rfl

/-- The denominator `max 1 (max |mNew| |mOld|)` in `meritVariation` is strictly positive. -/
theorem meritVariation_denom_pos (mNew mOld : ℝ) :
    0 < max 1 (max |mNew| |mOld|) :=
  lt_of_lt_of_le zero_lt_one (le_max_left 1 (max |mNew| |mOld|))

/-- The normalized merit variation is negative if and only if the merit strictly decreased. -/
theorem meritVariation_lt_zero_iff (mNew mOld : ℝ) :
    meritVariation mNew mOld < 0 ↔ mNew < mOld := by
  rw [meritVariation_def, div_neg_iff]
  have hd : 0 < max 1 (max |mNew| |mOld|) := meritVariation_denom_pos mNew mOld
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · exact absurd hd hneg.not_gt
    · exact sub_lt_zero.mp hneg
  · intro hm
    exact Or.inr ⟨sub_lt_zero.mpr hm, hd⟩

/-- The normalized merit variation is nonnegative if and only if the merit did not decrease. -/
theorem meritVariation_nonneg_iff (mNew mOld : ℝ) :
    0 ≤ meritVariation mNew mOld ↔ mOld ≤ mNew := by
  have hd : 0 < max 1 (max |mNew| |mOld|) := meritVariation_denom_pos mNew mOld
  rw [meritVariation_def, le_div_iff₀ hd, zero_mul, sub_nonneg]

/-- The normalized merit variation is always bounded in absolute value by `2`. -/
theorem abs_meritVariation_le_two (mNew mOld : ℝ) :
    |meritVariation mNew mOld| ≤ 2 := by
  let d : ℝ := max 1 (max |mNew| |mOld|)
  have hd : 0 < d := meritVariation_denom_pos mNew mOld
  have hmNew : |mNew| ≤ d :=
    le_trans (le_max_left |mNew| |mOld|) (le_max_right 1 (max |mNew| |mOld|))
  have hmOld : |mOld| ≤ d :=
    le_trans (le_max_right |mNew| |mOld|) (le_max_right 1 (max |mNew| |mOld|))
  have hnum : |mNew - mOld| ≤ 2 * d := by
    calc
      |mNew - mOld| ≤ |mNew| + |mOld| := abs_sub mNew mOld
      _ ≤ d + d := add_le_add hmNew hmOld
      _ = 2 * d := (two_mul d).symm
  rw [meritVariation_def, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  exact hnum

/-- Stationarity residual reduction ratio `rNew / rOld`. -/
noncomputable def residualReductionRatio (rNew rOld : ℝ) : ℝ :=
  rNew / rOld

/-- Unfolds `residualReductionRatio rNew rOld` to `rNew / rOld`. -/
theorem residualReductionRatio_def (rNew rOld : ℝ) :
    residualReductionRatio rNew rOld = rNew / rOld :=
  rfl

/-- For a strictly positive previous residual `rOld`, the reduction ratio is `< 1` if and only
if the new residual `rNew` is strictly smaller than `rOld`. -/
theorem residualReductionRatio_lt_one_iff {rNew rOld : ℝ} (hrOld : 0 < rOld) :
    residualReductionRatio rNew rOld < 1 ↔ rNew < rOld := by
  rw [residualReductionRatio_def, div_lt_one hrOld]

/-- The residual reduction ratio is nonnegative whenever both residual norms are nonnegative. -/
theorem residualReductionRatio_nonneg {rNew rOld : ℝ} (hrNew : 0 ≤ rNew) (hrOld : 0 ≤ rOld) :
    0 ≤ residualReductionRatio rNew rOld :=
  div_nonneg hrNew hrOld

end VariationIndicators

section ClippingAndExponent

/-- Clip a candidate scalar regularization weight `cxCand` onto `[cxmin, cxmax]`. -/
noncomputable def clipCx (cxmin cxmax cxCand : ℝ) : ℝ :=
  max cxmin (min cxmax cxCand)

/-- Unfolds `clipCx cxmin cxmax cxCand` to `max cxmin (min cxmax cxCand)`. -/
theorem clipCx_def (cxmin cxmax cxCand : ℝ) :
    clipCx cxmin cxmax cxCand = max cxmin (min cxmax cxCand) :=
  rfl

/-- The clipped weight is always bounded below by `cxmin`. -/
theorem le_clipCx (cxmin cxmax cxCand : ℝ) :
    cxmin ≤ clipCx cxmin cxmax cxCand :=
  le_max_left cxmin (min cxmax cxCand)

/-- When `cxmin ≤ cxmax`, the clipped weight is bounded above by `cxmax`. -/
theorem clipCx_le_cxmax {cxmin cxmax : ℝ} (hle : cxmin ≤ cxmax) (cxCand : ℝ) :
    clipCx cxmin cxmax cxCand ≤ cxmax :=
  max_le hle (min_le_left cxmax cxCand)

/-- When `cxmin ≤ cxmax`, `clipCx cxmin cxmax cxCand` lies in `[cxmin, cxmax]`. -/
theorem clipCx_mem_Icc {cxmin cxmax : ℝ} (hle : cxmin ≤ cxmax) (cxCand : ℝ) :
    cxmin ≤ clipCx cxmin cxmax cxCand ∧ clipCx cxmin cxmax cxCand ≤ cxmax :=
  ⟨le_clipCx cxmin cxmax cxCand, clipCx_le_cxmax hle cxCand⟩

/-- When `0 < cxmin ≤ cxmax`, the clipped weight is strictly positive. -/
theorem clipCx_pos {cxmin cxmax : ℝ} (hcmin : 0 < cxmin) (hle : cxmin ≤ cxmax) (cxCand : ℝ) :
    0 < clipCx cxmin cxmax cxCand :=
  lt_of_lt_of_le hcmin (clipCx_mem_Icc hle cxCand).1

/-- Clipping leaves any weight already in `[cxmin, cxmax]` unchanged. -/
theorem clipCx_eq_self {cxmin cxmax cx : ℝ} (hmin : cxmin ≤ cx) (hmax : cx ≤ cxmax) :
    clipCx cxmin cxmax cx = cx := by
  rw [clipCx_def, min_eq_right hmax, max_eq_right hmin]

/-- Clipping is monotone in the candidate weight `cxCand`. -/
theorem clipCx_mono (cxmin cxmax : ℝ) : Monotone (clipCx cxmin cxmax) := by
  intro a b hab
  exact max_le_max_left cxmin (min_le_min_left cxmax hab)

/-- Repetition-damped exponent `nEll / (nuRep + nEll)` governing fast weight decrease after
`nEll` consecutive strictly converged inner solves. -/
noncomputable def fastDecreaseExp (nEll : ℕ) (nuRep : ℝ) : ℝ :=
  (nEll : ℝ) / (nuRep + (nEll : ℝ))

/-- Unfolds `fastDecreaseExp nEll nuRep` to `(nEll : ℝ) / (nuRep + (nEll : ℝ))`. -/
theorem fastDecreaseExp_def (nEll : ℕ) (nuRep : ℝ) :
    fastDecreaseExp nEll nuRep = (nEll : ℝ) / (nuRep + (nEll : ℝ)) :=
  rfl

/-- At zero consecutive successful steps, the fast-decrease exponent equals `0`. -/
@[simp]
theorem fastDecreaseExp_zero (nuRep : ℝ) : fastDecreaseExp 0 nuRep = 0 := by
  simp [fastDecreaseExp_def]

/-- For `0 < nuRep`, the fast-decrease exponent is nonnegative. -/
theorem fastDecreaseExp_nonneg (nEll : ℕ) {nuRep : ℝ} (hnu : 0 < nuRep) :
    0 ≤ fastDecreaseExp nEll nuRep := by
  rw [fastDecreaseExp_def]
  exact div_nonneg (Nat.cast_nonneg nEll) (add_pos_of_pos_of_nonneg hnu (Nat.cast_nonneg nEll)).le

/-- For `0 < nuRep`, the fast-decrease exponent is strictly less than `1`. -/
theorem fastDecreaseExp_lt_one (nEll : ℕ) {nuRep : ℝ} (hnu : 0 < nuRep) :
    fastDecreaseExp nEll nuRep < 1 := by
  have hden : 0 < nuRep + (nEll : ℝ) := add_pos_of_pos_of_nonneg hnu (Nat.cast_nonneg nEll)
  rw [fastDecreaseExp_def, div_lt_one hden]
  linarith

/-- For `0 < nuRep`, the fast-decrease exponent is monotone in the repetition count `nEll`. -/
theorem fastDecreaseExp_mono {nuRep : ℝ} (hnu : 0 < nuRep) {m n : ℕ} (hmn : m ≤ n) :
    fastDecreaseExp m nuRep ≤ fastDecreaseExp n nuRep := by
  have hm_den : 0 < nuRep + (m : ℝ) := add_pos_of_pos_of_nonneg hnu (Nat.cast_nonneg m)
  have hn_den : 0 < nuRep + (n : ℝ) := add_pos_of_pos_of_nonneg hnu (Nat.cast_nonneg n)
  rw [fastDecreaseExp_def, fastDecreaseExp_def, div_le_div_iff₀ hm_den hn_den]
  have hmn_cast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  nlinarith

/-- For `0 < thetaFast < 1` and `0 < nuRep`, the fast-decrease factor lies strictly above
`thetaFast` and is at most `1`. -/
theorem thetaFast_rpow_bounds {thetaFast nuRep : ℝ} (htPos : 0 < thetaFast)
    (htLt : thetaFast < 1) (hnu : 0 < nuRep) (nEll : ℕ) :
    thetaFast < thetaFast ^ fastDecreaseExp nEll nuRep ∧
      thetaFast ^ fastDecreaseExp nEll nuRep ≤ 1 := by
  have hexpNonneg : 0 ≤ fastDecreaseExp nEll nuRep := fastDecreaseExp_nonneg nEll hnu
  have hexpLtOne : fastDecreaseExp nEll nuRep < 1 := fastDecreaseExp_lt_one nEll hnu
  constructor
  · calc
      thetaFast = thetaFast ^ (1 : ℝ) := (Real.rpow_one thetaFast).symm
      _ < thetaFast ^ fastDecreaseExp nEll nuRep :=
        Real.rpow_lt_rpow_of_exponent_gt htPos htLt hexpLtOne
  · calc
      thetaFast ^ fastDecreaseExp nEll nuRep ≤ thetaFast ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge htPos htLt.le hexpNonneg
      _ = 1 := Real.rpow_zero thetaFast

/-- When at least one strict convergence step has occurred (`0 < nEll`), the fast-decrease
factor is strictly less than `1`. -/
theorem thetaFast_rpow_lt_one {thetaFast nuRep : ℝ} (htPos : 0 < thetaFast)
    (htLt : thetaFast < 1) (hnu : 0 < nuRep) {nEll : ℕ} (hnPos : 0 < nEll) :
    thetaFast ^ fastDecreaseExp nEll nuRep < 1 := by
  have hden : 0 < nuRep + (nEll : ℝ) := add_pos_of_pos_of_nonneg hnu (Nat.cast_nonneg nEll)
  have hnum : (0 : ℝ) < (nEll : ℝ) := Nat.cast_pos.mpr hnPos
  have hexpPos : 0 < fastDecreaseExp nEll nuRep := div_pos hnum hden
  calc
    thetaFast ^ fastDecreaseExp nEll nuRep < thetaFast ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt htPos htLt hexpPos
    _ = 1 := Real.rpow_zero thetaFast

/-- Increasing the repetition count `nEll` decreases the fast-decrease factor toward
`thetaFast`. -/
theorem thetaFast_rpow_antitone {thetaFast nuRep : ℝ} (htPos : 0 < thetaFast)
    (htLt : thetaFast < 1) (hnu : 0 < nuRep) {m n : ℕ} (hmn : m ≤ n) :
    thetaFast ^ fastDecreaseExp n nuRep ≤ thetaFast ^ fastDecreaseExp m nuRep :=
  Real.rpow_le_rpow_of_exponent_ge htPos htLt.le (fastDecreaseExp_mono hnu hmn)

end ClippingAndExponent

section WeightUpdateRule

/-- Classification of an inner Newton solve outcome used by the outer weight-update rule. -/
inductive InnerSolveOutcome where
  /-- Termination satisfying the strict unscaled inner convergence criterion. -/
  | unscaledConv
  /-- Acceptable inner termination satisfying the scaled convergence criterion without the
  strict unscaled test. -/
  | scaledConv
  /-- Accepted iterate with limited progress (such as small steps or iteration limit after
  partial progress). -/
  | limitedProgress
  /-- Unsuccessful interruption before convergence without genuine numerical failure. -/
  | interrupted
  /-- Inner failure following a partial merit decrease and moderate residual reduction. -/
  | mildFailure
  /-- Inner numerical failure without sufficient merit decrease or residual reduction. -/
  | severeFailure
  deriving DecidableEq, Repr

/-- Algorithmic parameters governing the dynamic proximal weight update rule. -/
structure WeightUpdateParams where
  /-- Minimum admissible scalar regularization weight. -/
  cxmin : ℝ
  /-- Maximum admissible scalar regularization weight. -/
  cxmax : ℝ
  /-- Repetition damping offset in the fast-decrease exponent. -/
  nuRep : ℝ
  /-- Asymptotic fast-decrease multiplier after repeated strict inner convergence. -/
  thetaFast : ℝ
  /-- Conservative decrease multiplier for scaled convergence or productive limited progress. -/
  thetaSlow : ℝ
  /-- Mild increase multiplier used after failure with partial merit and residual progress. -/
  thetaMildInc : ℝ
  /-- Standard increase multiplier used when regularization appears too weak. -/
  thetaInc : ℝ
  /-- Aggressive increase multiplier used after severe inner failure. -/
  thetaSevInc : ℝ
  /-- Residual reduction threshold separating conservative decrease from stagnation in
  limited-progress steps. -/
  tauRho : ℝ
  /-- Large residual-ratio threshold separating mild from severe responses in interrupted and
  failed inner solves. -/
  rhoBig : ℝ

/-- Admissibility conditions on a `WeightUpdateParams` configuration. -/
def WeightUpdateParams.WellFormed (p : WeightUpdateParams) : Prop :=
  0 < p.cxmin ∧ p.cxmin ≤ p.cxmax ∧ 0 < p.nuRep ∧ 0 < p.thetaFast ∧ p.thetaFast < 1 ∧
    0 < p.thetaSlow ∧ p.thetaSlow < 1 ∧ 1 ≤ p.thetaMildInc ∧ 1 < p.thetaInc ∧
    p.thetaInc ≤ p.thetaSevInc ∧ 0 < p.tauRho ∧ 0 < p.rhoBig

/-- Characterizes `WeightUpdateParams.WellFormed` in terms of parameter inequalities. -/
theorem WeightUpdateParams.WellFormed_def (p : WeightUpdateParams) :
    p.WellFormed ↔
      0 < p.cxmin ∧ p.cxmin ≤ p.cxmax ∧ 0 < p.nuRep ∧ 0 < p.thetaFast ∧ p.thetaFast < 1 ∧
        0 < p.thetaSlow ∧ p.thetaSlow < 1 ∧ 1 ≤ p.thetaMildInc ∧ 1 < p.thetaInc ∧
        p.thetaInc ≤ p.thetaSevInc ∧ 0 < p.tauRho ∧ 0 < p.rhoBig :=
  Iff.rfl

namespace WeightUpdateParams.WellFormed

/-- For a well-formed parameter configuration `p`, the minimum weight `p.cxmin` is positive. -/
theorem cxmin_pos {p : WeightUpdateParams} (hp : p.WellFormed) : 0 < p.cxmin := hp.1

/-- For a well-formed parameter configuration `p`, `p.cxmin ≤ p.cxmax`. -/
theorem cxmin_le_cxmax {p : WeightUpdateParams} (hp : p.WellFormed) : p.cxmin ≤ p.cxmax :=
  hp.2.1

/-- For a well-formed parameter configuration `p`, `p.nuRep` is strictly positive. -/
theorem nuRep_pos {p : WeightUpdateParams} (hp : p.WellFormed) : 0 < p.nuRep := hp.2.2.1

/-- For a well-formed parameter configuration `p`, `p.thetaFast` is strictly positive. -/
theorem thetaFast_pos {p : WeightUpdateParams} (hp : p.WellFormed) : 0 < p.thetaFast :=
  hp.2.2.2.1

/-- For a well-formed parameter configuration `p`, `p.thetaFast < 1`. -/
theorem thetaFast_lt_one {p : WeightUpdateParams} (hp : p.WellFormed) : p.thetaFast < 1 :=
  hp.2.2.2.2.1

/-- For a well-formed parameter configuration `p`, `p.thetaSlow` is strictly positive. -/
theorem thetaSlow_pos {p : WeightUpdateParams} (hp : p.WellFormed) : 0 < p.thetaSlow :=
  hp.2.2.2.2.2.1

/-- For a well-formed parameter configuration `p`, `p.thetaSlow < 1`. -/
theorem thetaSlow_lt_one {p : WeightUpdateParams} (hp : p.WellFormed) : p.thetaSlow < 1 :=
  hp.2.2.2.2.2.2.1

/-- For a well-formed parameter configuration `p`, `1 ≤ p.thetaMildInc`. -/
theorem one_le_thetaMildInc {p : WeightUpdateParams} (hp : p.WellFormed) : 1 ≤ p.thetaMildInc :=
  hp.2.2.2.2.2.2.2.1

/-- For a well-formed parameter configuration `p`, `1 < p.thetaInc`. -/
theorem one_lt_thetaInc {p : WeightUpdateParams} (hp : p.WellFormed) : 1 < p.thetaInc :=
  hp.2.2.2.2.2.2.2.2.1

/-- For a well-formed parameter configuration `p`, `p.thetaInc ≤ p.thetaSevInc`. -/
theorem thetaInc_le_thetaSevInc {p : WeightUpdateParams} (hp : p.WellFormed) :
    p.thetaInc ≤ p.thetaSevInc :=
  hp.2.2.2.2.2.2.2.2.2.1

/-- For a well-formed parameter configuration `p`, `p.tauRho` is strictly positive. -/
theorem tauRho_pos {p : WeightUpdateParams} (hp : p.WellFormed) : 0 < p.tauRho :=
  hp.2.2.2.2.2.2.2.2.2.2.1

/-- For a well-formed parameter configuration `p`, `p.rhoBig` is strictly positive. -/
theorem rhoBig_pos {p : WeightUpdateParams} (hp : p.WellFormed) : 0 < p.rhoBig :=
  hp.2.2.2.2.2.2.2.2.2.2.2

end WeightUpdateParams.WellFormed

/-- Multiplicative factor `gamma_ell` applied to the regularization weight `cx`, determined
from the inner solver outcome, repetition count `nEll`, normalized merit variation `eta`, and
residual reduction ratio `rho`. -/
noncomputable def weightFactor (p : WeightUpdateParams) (outcome : InnerSolveOutcome)
    (nEll : ℕ) (eta rho : ℝ) : ℝ :=
  match outcome with
  | .unscaledConv => p.thetaFast ^ fastDecreaseExp nEll p.nuRep
  | .scaledConv => p.thetaSlow
  | .limitedProgress =>
      if eta < 0 ∧ rho < p.tauRho then p.thetaSlow
      else if 0 ≤ eta then p.thetaInc
      else 1
  | .interrupted =>
      if eta < 0 ∧ rho < p.rhoBig then p.thetaSlow
      else if eta < 0 then 1
      else p.thetaInc
  | .mildFailure =>
      if eta < 0 ∧ rho < p.rhoBig then p.thetaMildInc
      else p.thetaSevInc
  | .severeFailure => p.thetaSevInc

/-- On `InnerSolveOutcome.unscaledConv`, `weightFactor` returns the fast-decrease factor
`p.thetaFast ^ fastDecreaseExp nEll p.nuRep`. -/
@[simp]
theorem weightFactor_unscaledConv (p : WeightUpdateParams) (nEll : ℕ) (eta rho : ℝ) :
    weightFactor p .unscaledConv nEll eta rho = p.thetaFast ^ fastDecreaseExp nEll p.nuRep :=
  rfl

/-- On `InnerSolveOutcome.scaledConv`, `weightFactor` returns `p.thetaSlow`. -/
@[simp]
theorem weightFactor_scaledConv (p : WeightUpdateParams) (nEll : ℕ) (eta rho : ℝ) :
    weightFactor p .scaledConv nEll eta rho = p.thetaSlow :=
  rfl

/-- Unfolds `weightFactor` on `InnerSolveOutcome.limitedProgress` into its conditional branches. -/
theorem weightFactor_limitedProgress (p : WeightUpdateParams) (nEll : ℕ) (eta rho : ℝ) :
    weightFactor p .limitedProgress nEll eta rho =
      if eta < 0 ∧ rho < p.tauRho then p.thetaSlow else if 0 ≤ eta then p.thetaInc else 1 :=
  rfl

/-- On `InnerSolveOutcome.limitedProgress` with `eta < 0` and `rho < p.tauRho`, `weightFactor`
returns `p.thetaSlow`. -/
theorem weightFactor_limitedProgress_decrease (p : WeightUpdateParams) (nEll : ℕ) {eta rho : ℝ}
    (heta : eta < 0) (hrho : rho < p.tauRho) :
    weightFactor p .limitedProgress nEll eta rho = p.thetaSlow := by
  rw [weightFactor_limitedProgress]
  split_ifs with h <;> first | rfl | exact absurd ⟨heta, hrho⟩ h

/-- On `InnerSolveOutcome.limitedProgress` with `0 ≤ eta`, `weightFactor` returns
`p.thetaInc`. -/
theorem weightFactor_limitedProgress_increase (p : WeightUpdateParams) (nEll : ℕ) {eta rho : ℝ}
    (heta : 0 ≤ eta) :
    weightFactor p .limitedProgress nEll eta rho = p.thetaInc := by
  rw [weightFactor_limitedProgress]
  split_ifs with h1
  · exact absurd h1.1 (not_lt_of_ge heta)
  · rfl

/-- On `InnerSolveOutcome.limitedProgress` with `eta < 0` and `p.tauRho ≤ rho`, `weightFactor`
returns `1`. -/
theorem weightFactor_limitedProgress_keep (p : WeightUpdateParams) (nEll : ℕ) {eta rho : ℝ}
    (heta : eta < 0) (hrho : p.tauRho ≤ rho) :
    weightFactor p .limitedProgress nEll eta rho = 1 := by
  rw [weightFactor_limitedProgress]
  split_ifs with h1 h2
  · exact absurd h1.2 (not_lt_of_ge hrho)
  · exact absurd h2 (not_le_of_gt heta)
  · rfl

/-- Unfolds `weightFactor` on `InnerSolveOutcome.interrupted` into its conditional branches. -/
theorem weightFactor_interrupted (p : WeightUpdateParams) (nEll : ℕ) (eta rho : ℝ) :
    weightFactor p .interrupted nEll eta rho =
      if eta < 0 ∧ rho < p.rhoBig then p.thetaSlow else if eta < 0 then 1 else p.thetaInc :=
  rfl

/-- On `InnerSolveOutcome.interrupted` with `eta < 0` and `rho < p.rhoBig`, `weightFactor`
returns `p.thetaSlow`. -/
theorem weightFactor_interrupted_decrease (p : WeightUpdateParams) (nEll : ℕ) {eta rho : ℝ}
    (heta : eta < 0) (hrho : rho < p.rhoBig) :
    weightFactor p .interrupted nEll eta rho = p.thetaSlow := by
  rw [weightFactor_interrupted]
  split_ifs with h <;> first | rfl | exact absurd ⟨heta, hrho⟩ h

/-- On `InnerSolveOutcome.interrupted` with `eta < 0` and `p.rhoBig ≤ rho`, `weightFactor`
returns `1`. -/
theorem weightFactor_interrupted_keep (p : WeightUpdateParams) (nEll : ℕ) {eta rho : ℝ}
    (heta : eta < 0) (hrho : p.rhoBig ≤ rho) :
    weightFactor p .interrupted nEll eta rho = 1 := by
  rw [weightFactor_interrupted]
  split_ifs with h1
  · exact absurd h1.2 (not_lt_of_ge hrho)
  · rfl

/-- On `InnerSolveOutcome.interrupted` with `0 ≤ eta`, `weightFactor` returns `p.thetaInc`. -/
theorem weightFactor_interrupted_increase (p : WeightUpdateParams) (nEll : ℕ) {eta rho : ℝ}
    (heta : 0 ≤ eta) :
    weightFactor p .interrupted nEll eta rho = p.thetaInc := by
  rw [weightFactor_interrupted]
  split_ifs with h1 h2
  · exact absurd h1.1 (not_lt_of_ge heta)
  · exact absurd h2 (not_lt_of_ge heta)
  · rfl

/-- Unfolds `weightFactor` on `InnerSolveOutcome.mildFailure` into its conditional branches. -/
theorem weightFactor_mildFailure (p : WeightUpdateParams) (nEll : ℕ) (eta rho : ℝ) :
    weightFactor p .mildFailure nEll eta rho =
      if eta < 0 ∧ rho < p.rhoBig then p.thetaMildInc else p.thetaSevInc :=
  rfl

/-- On `InnerSolveOutcome.mildFailure` with `eta < 0` and `rho < p.rhoBig`, `weightFactor`
returns `p.thetaMildInc`. -/
theorem weightFactor_mildFailure_mild (p : WeightUpdateParams) (nEll : ℕ) {eta rho : ℝ}
    (heta : eta < 0) (hrho : rho < p.rhoBig) :
    weightFactor p .mildFailure nEll eta rho = p.thetaMildInc := by
  rw [weightFactor_mildFailure]
  split_ifs with h
  · rfl
  · exact absurd ⟨heta, hrho⟩ h

/-- On `InnerSolveOutcome.mildFailure` with `0 ≤ eta ∨ p.rhoBig ≤ rho`, `weightFactor`
returns `p.thetaSevInc`. -/
theorem weightFactor_mildFailure_severe (p : WeightUpdateParams) (nEll : ℕ) {eta rho : ℝ}
    (hsev : 0 ≤ eta ∨ p.rhoBig ≤ rho) :
    weightFactor p .mildFailure nEll eta rho = p.thetaSevInc := by
  rw [weightFactor_mildFailure]
  split_ifs with h
  · rcases hsev with heta | hrho
    · exact absurd h.1 (not_lt_of_ge heta)
    · exact absurd h.2 (not_lt_of_ge hrho)
  · rfl

/-- On `InnerSolveOutcome.severeFailure`, `weightFactor` returns `p.thetaSevInc`. -/
@[simp]
theorem weightFactor_severeFailure (p : WeightUpdateParams) (nEll : ℕ) (eta rho : ℝ) :
    weightFactor p .severeFailure nEll eta rho = p.thetaSevInc :=
  rfl

/-- Updated scalar regularization weight obtained by scaling `cx` by `weightFactor` and clipping
the candidate onto `[p.cxmin, p.cxmax]`. -/
noncomputable def updateCx (p : WeightUpdateParams) (outcome : InnerSolveOutcome)
    (nEll : ℕ) (eta rho cx : ℝ) : ℝ :=
  clipCx p.cxmin p.cxmax (weightFactor p outcome nEll eta rho * cx)

/-- Unfolds `updateCx` to `clipCx p.cxmin p.cxmax (weightFactor p outcome nEll eta rho * cx)`. -/
theorem updateCx_def (p : WeightUpdateParams) (outcome : InnerSolveOutcome)
    (nEll : ℕ) (eta rho cx : ℝ) :
    updateCx p outcome nEll eta rho cx =
      clipCx p.cxmin p.cxmax (weightFactor p outcome nEll eta rho * cx) :=
  rfl

/-- Every well-formed configuration produces a strictly positive multiplicative weight factor. -/
theorem weightFactor_pos {p : WeightUpdateParams} (hp : p.WellFormed)
    (outcome : InnerSolveOutcome) (nEll : ℕ) (eta rho : ℝ) :
    0 < weightFactor p outcome nEll eta rho := by
  have hIncPos : 0 < p.thetaInc := lt_trans zero_lt_one hp.one_lt_thetaInc
  have hSevPos : 0 < p.thetaSevInc := lt_of_lt_of_le hIncPos hp.thetaInc_le_thetaSevInc
  have hMildPos : 0 < p.thetaMildInc := lt_of_lt_of_le zero_lt_one hp.one_le_thetaMildInc
  cases outcome with
  | unscaledConv =>
      rw [weightFactor_unscaledConv]
      exact Real.rpow_pos_of_pos hp.thetaFast_pos _
  | scaledConv =>
      exact hp.thetaSlow_pos
  | limitedProgress =>
      rw [weightFactor_limitedProgress]
      split_ifs
      · exact hp.thetaSlow_pos
      · exact hIncPos
      · exact zero_lt_one
  | interrupted =>
      rw [weightFactor_interrupted]
      split_ifs
      · exact hp.thetaSlow_pos
      · exact zero_lt_one
      · exact hIncPos
  | mildFailure =>
      rw [weightFactor_mildFailure]
      split_ifs
      · exact hMildPos
      · exact hSevPos
  | severeFailure =>
      exact hSevPos

/-- The updated regularization weight always lies inside `[p.cxmin, p.cxmax]`. -/
theorem updateCx_mem_Icc {p : WeightUpdateParams} (hp : p.WellFormed)
    (outcome : InnerSolveOutcome) (nEll : ℕ) (eta rho cx : ℝ) :
    p.cxmin ≤ updateCx p outcome nEll eta rho cx ∧
      updateCx p outcome nEll eta rho cx ≤ p.cxmax :=
  clipCx_mem_Icc hp.cxmin_le_cxmax _

/-- For a well-formed configuration, the updated regularization weight is strictly positive. -/
theorem updateCx_pos {p : WeightUpdateParams} (hp : p.WellFormed)
    (outcome : InnerSolveOutcome) (nEll : ℕ) (eta rho cx : ℝ) :
    0 < updateCx p outcome nEll eta rho cx :=
  clipCx_pos hp.cxmin_pos hp.cxmin_le_cxmax _

/-- Whenever `weightFactor ≤ 1` and `p.cxmin ≤ cx`, the updated weight is at most `cx`. -/
theorem updateCx_le_of_factor_le_one {p : WeightUpdateParams} (hp : p.WellFormed)
    {outcome : InnerSolveOutcome} {nEll : ℕ} {eta rho cx : ℝ} (hcx : p.cxmin ≤ cx)
    (hle : weightFactor p outcome nEll eta rho ≤ 1) :
    updateCx p outcome nEll eta rho cx ≤ cx := by
  have hcxNonneg : 0 ≤ cx := le_trans hp.cxmin_pos.le hcx
  have hmul : weightFactor p outcome nEll eta rho * cx ≤ cx := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hle hcxNonneg
  rw [updateCx_def, clipCx_def]
  exact max_le hcx (le_trans (min_le_right _ _) hmul)

/-- Whenever `1 ≤ weightFactor` and `cx ≤ p.cxmax`, the updated weight is at least `cx`. -/
theorem updateCx_ge_of_factor_ge_one {p : WeightUpdateParams} (hp : p.WellFormed)
    {outcome : InnerSolveOutcome} {nEll : ℕ} {eta rho cx : ℝ} (hcx : cx ≤ p.cxmax)
    (hge : 1 ≤ weightFactor p outcome nEll eta rho) :
    cx ≤ updateCx p outcome nEll eta rho cx := by
  rw [updateCx_def, clipCx_def]
  by_cases hmin : cx ≤ p.cxmin
  · exact le_trans hmin (le_max_left p.cxmin _)
  · have hcxPos : 0 < cx := lt_trans hp.cxmin_pos (lt_of_not_ge hmin)
    have hmul : cx ≤ weightFactor p outcome nEll eta rho * cx := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hge hcxPos.le
    exact le_trans (le_min hcx hmul) (le_max_right p.cxmin _)

/-- On strict inner convergence (`unscaledConv`), the updated weight does not exceed `cx`
whenever `p.cxmin ≤ cx`. -/
theorem updateCx_le_of_unscaledConv {p : WeightUpdateParams} (hp : p.WellFormed)
    (nEll : ℕ) (eta rho : ℝ) {cx : ℝ} (hcx : p.cxmin ≤ cx) :
    updateCx p .unscaledConv nEll eta rho cx ≤ cx := by
  refine updateCx_le_of_factor_le_one hp hcx ?_
  rw [weightFactor_unscaledConv]
  exact (thetaFast_rpow_bounds hp.thetaFast_pos hp.thetaFast_lt_one hp.nuRep_pos nEll).2

/-- On scaled inner convergence (`scaledConv`), the updated weight does not exceed `cx`
whenever `p.cxmin ≤ cx`. -/
theorem updateCx_le_of_scaledConv {p : WeightUpdateParams} (hp : p.WellFormed)
    (nEll : ℕ) (eta rho : ℝ) {cx : ℝ} (hcx : p.cxmin ≤ cx) :
    updateCx p .scaledConv nEll eta rho cx ≤ cx := by
  refine updateCx_le_of_factor_le_one hp hcx ?_
  rw [weightFactor_scaledConv]
  exact hp.thetaSlow_lt_one.le

/-- On severe failure (`severeFailure`), the updated weight is at least `cx` whenever
`cx ≤ p.cxmax`. -/
theorem updateCx_ge_of_severeFailure {p : WeightUpdateParams} (hp : p.WellFormed)
    (nEll : ℕ) (eta rho : ℝ) {cx : ℝ} (hcx : cx ≤ p.cxmax) :
    cx ≤ updateCx p .severeFailure nEll eta rho cx := by
  refine updateCx_ge_of_factor_ge_one hp hcx ?_
  rw [weightFactor_severeFailure]
  exact le_trans hp.one_lt_thetaInc.le hp.thetaInc_le_thetaSevInc

/-- On mild failure (`mildFailure`), the updated weight is at least `cx` whenever
`cx ≤ p.cxmax`. -/
theorem updateCx_ge_of_mildFailure {p : WeightUpdateParams} (hp : p.WellFormed)
    (nEll : ℕ) (eta rho : ℝ) {cx : ℝ} (hcx : cx ≤ p.cxmax) :
    cx ≤ updateCx p .mildFailure nEll eta rho cx := by
  refine updateCx_ge_of_factor_ge_one hp hcx ?_
  rw [weightFactor_mildFailure]
  split_ifs
  · exact hp.one_le_thetaMildInc
  · exact le_trans hp.one_lt_thetaInc.le hp.thetaInc_le_thetaSevInc

end WeightUpdateRule

section Table1Configuration

/-- Concrete weight-update parameter configuration using the values tabulated in the numerical
experiments (`cxmin = 10^-18`, `cxmax = 10^10`, `nuRep = 0.25`, `thetaFast = 0.5`,
`thetaSlow = 0.8`, `thetaInc = 1.5`, `tauRho = 0.1`), together with representative admissible
choices (`thetaMildInc = 1.25`, `thetaSevInc = 2.0`, `rhoBig = 1.0`) for the non-tabulated
failure-branch parameters. -/
noncomputable def table1WeightParams : WeightUpdateParams where
  cxmin := (1e-18 : ℝ)
  cxmax := (1e10 : ℝ)
  nuRep := 0.25
  thetaFast := 0.5
  thetaSlow := 0.8
  thetaMildInc := 1.25
  thetaInc := 1.5
  thetaSevInc := 2.0
  tauRho := 0.1
  rhoBig := 1.0

/-- The parameter configuration `table1WeightParams` satisfies all admissibility conditions in
`WeightUpdateParams.WellFormed`. -/
theorem table1WeightParams_wellFormed : table1WeightParams.WellFormed := by
  dsimp [WeightUpdateParams.WellFormed, table1WeightParams]
  norm_num

end Table1Configuration

end Papers.arxiv_2608_03349
