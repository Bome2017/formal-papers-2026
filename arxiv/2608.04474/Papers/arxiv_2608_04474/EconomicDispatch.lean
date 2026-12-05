module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ş. İlker Birbil, Wenhao Chi, "Local
   Violation Certification for Linear Predict-Then-Optimize Pipelines", arXiv:2608.04474 (v1),
   https://arxiv.org/abs/2608.04474. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04474.Defs
public import Papers.arxiv_2608_04474.DirectSampler
public import Papers.arxiv_2608_04474.LinearGeometry
public import Papers.arxiv_2608_04474.LocalRate
public import Papers.arxiv_2608_04474.Statistics

import PaperLib.Probability.GaussianTail.SzarekWerner
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Economic-Dispatch Application Pipeline and Violation Certificate (`arXiv:2608.04474v1`)

This module formalizes Section 6 (, equations ,
, , Table , Figure
) and the tight-headroom multi-region counterexample in Section 7 of Ş. İlker Birbil and Wenhao
Chi, *"Local Violation Certification for
Linear Predict-Then-Optimize Pipelines"* (`arXiv:2608.04474v1`), under standard Lean axioms.

## Main declarations

- **Dispatch parameters and equality-vs-inequality LP equivalence (`eq:dispatch-lp`,
  `tab:generators`)**: `dispatchCost`, `dispatchCap`, `dispatchEmissions`, `dispatchDemandFn`,
  `IsDispatchEqFeasible`, `IsDispatchEqOptimal`, `dispatchA`, `dispatchB`, `dispatchIntercept`,
  `dispatchb`, `lpPrimalFeasible_dispatch_iff`, `isDispatchEqOptimal_iff_lpPrimalOptimal`.
- **Deployed vertex, active basis, and derived affine piece (`eq:dispatch-a`)**: `dispatchX0`,
  `dispatchZ0`, `dispatchGamma`, `dispatchBasis`, `dispatchSigma`, `posDef_dispatchSigma`,
  `nondegenerateVertexOptimal_dispatch`, `activeConstraints_dispatch`,
  `isDispatchEqOptimal_dispatchZ0`, `dispatchB0`, `dispatchCard`, `dispatchC0`, `dispatchd0`,
  `dispatcha`, `dispatchb0`, `dispatch_affine_piece`, `dispatch_nontrivialFacets_card`,
  `dispatch_violationHalfspaceNormal`, `dispatch_violationHalfspaceOffset`.
- **Certified Mahalanobis geometry, small-perturbation bound, rate, and sampler TV bound
  (`eq:dispatch-cert`)**: `dispatch_inner_sigma_normal`,
  `dispatch_mahalanobisStdDev_mem_Ioo`, `dispatch_mahalanobisSignedDist_mem_Ioo`,
  `dispatch_minFacetMargin_mem_Ioo`, `dispatch_upperFacetMargin_mem_Ioo`,
  `dispatch_smallPerturbationCondition`, `dispatch_exit_prob_lt`, `dispatch_stdNormalCDF_mem_Ioo`,
  `dispatch_violationRate_approx`, `dispatch_violationRate_mem_Ioo`,
  `dispatch_directSampler_tvDist_le`.
- **Certified conditional moments, severity, and attribution (`cor:statistics`, `fig:dispatch`)**:
  `dispatch_invMillsRatio_mem_Ioo`, `dispatch_condMean_shift_mem_Ioo`,
  `dispatch_condMean_renewable_mem_Ioo`, `dispatch_expectedSeverity_mem_Ioo`,
  `dispatch_gradient_ratio`, `dispatch_gradient_load_mem_Ioo`.
- **Joint intended-domain non-vacuity, sign-convention counterexample, and multi-region
  overstatement**: `dispatch_joint_nonvacuity`, `dispatch_negSignedDist_sign_counterexample`,
  `tightDispatchCap`, `nondegenerateVertexOptimal_tightDispatch`, `tightDispatch_overstatement`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.04474v1`):
- Section 6.
- Section 7 (, tight-headroom G5 multi-region overstatement example).
- Section 5.4: genuine-carrier counterexample to the prose sign
  typo `-d^*_Σ(x₀)` vs `d^*_Σ(x₀)`.

## Formalization Notes

In `arXiv:2608.04474v1` Section 5.4 (`main.tex` line 548), the prose restatement writes
`(T - aᵀ x₀) / √(aᵀ Σ a) ≥ -d^*_Σ(x₀)` instead of `≥ d^*_Σ(x₀)` (while equation
 immediately below uses the correct threshold `d^*_Σ(x₀)`).
`dispatch_negSignedDist_sign_counterexample` exhibits this discrepancy on the deployed dispatch
operating point `dispatchX0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Gradient Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_04474

/-! ### 1. Economic-Dispatch Parameters and LP Formulation (`eq:dispatch-lp`, `tab:generators`) -/

section DispatchLP

/-- Marginal generation costs `c = (20, 25, 38, 45, 30)` ($/MWh) for generators
`(G1, G2, G3, G4, G5)` (`tab:generators`). -/
def dispatchCost : Fin 5 → ℝ := ![20, 25, 38, 45, 30]

lemma dispatchCost_def : dispatchCost = ![20, 25, 38, 45, 30] := by rfl

@[simp, grind =]
lemma dispatchCost_apply (i : Fin 5) : dispatchCost i = ![20, 25, 38, 45, 30] i := by rfl

/-- Generator capacities `z̄ = (200, 180, 150, 120, 260)` (MW) for `(G1, G2, G3, G4, G5)`
(`tab:generators`). -/
def dispatchCap : Fin 5 → ℝ := ![200, 180, 150, 120, 260]

lemma dispatchCap_def : dispatchCap = ![200, 180, 150, 120, 260] := by rfl

@[simp, grind =]
lemma dispatchCap_apply (i : Fin 5) : dispatchCap i = ![200, 180, 150, 120, 260] i := by rfl

/-- Per-unit emission factors `w = (0.95, 0.85, 0.35, 0.05, 0.55)` (tCO₂/MWh) for
`(G1, G2, G3, G4, G5)` (`tab:generators`). -/
def dispatchEmissions : Fin 5 → ℝ := ![19 / 20, 17 / 20, 7 / 20, 1 / 20, 11 / 20]

lemma dispatchEmissions_def :
    dispatchEmissions = ![19 / 20, 17 / 20, 7 / 20, 1 / 20, 11 / 20] := by rfl

@[simp, grind =]
lemma dispatchEmissions_apply (i : Fin 5) :
    dispatchEmissions i = ![19 / 20, 17 / 20, 7 / 20, 1 / 20, 11 / 20] i := by rfl

/-- Affine demand predictor `θ_D(x) = 120 x₀ - 40 x₁ + 400` (MW) (`eq:dispatch-lp`). -/
def dispatchDemandFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  120 * x.ofLp 0 - 40 * x.ofLp 1 + 400

lemma dispatchDemandFn_def (x : EuclideanSpace ℝ (Fin 2)) :
    dispatchDemandFn x = 120 * x.ofLp 0 - 40 * x.ofLp 1 + 400 := by rfl

/-- Equality-form feasibility for the economic-dispatch LP (`eq:dispatch-lp`):
`∑ i, z i = D` and `0 ≤ z i ≤ cap i` for all `i : Fin 5`. -/
def IsDispatchEqFeasible (cap : Fin 5 → ℝ) (D : ℝ) (z : Fin 5 → ℝ) : Prop :=
  (∑ i : Fin 5, z i = D) ∧ ∀ i : Fin 5, 0 ≤ z i ∧ z i ≤ cap i

lemma isDispatchEqFeasible_def (cap : Fin 5 → ℝ) (D : ℝ) (z : Fin 5 → ℝ) :
    IsDispatchEqFeasible cap D z =
      ((∑ i : Fin 5, z i = D) ∧ ∀ i : Fin 5, 0 ≤ z i ∧ z i ≤ cap i) := by rfl

@[simp, grind =]
lemma isDispatchEqFeasible_iff {cap : Fin 5 → ℝ} {D : ℝ} {z : Fin 5 → ℝ} :
    IsDispatchEqFeasible cap D z ↔
      (∑ i : Fin 5, z i = D) ∧ ∀ i : Fin 5, 0 ≤ z i ∧ z i ≤ cap i := by rfl

/-- Equality-form optimality for the economic-dispatch LP (`eq:dispatch-lp`). -/
def IsDispatchEqOptimal (cap : Fin 5 → ℝ) (D : ℝ) (z : Fin 5 → ℝ) : Prop :=
  IsDispatchEqFeasible cap D z ∧
    ∀ z', IsDispatchEqFeasible cap D z' → dispatchCost ⬝ᵥ z ≤ dispatchCost ⬝ᵥ z'

lemma isDispatchEqOptimal_def (cap : Fin 5 → ℝ) (D : ℝ) (z : Fin 5 → ℝ) :
    IsDispatchEqOptimal cap D z = (IsDispatchEqFeasible cap D z ∧
      ∀ z', IsDispatchEqFeasible cap D z' → dispatchCost ⬝ᵥ z ≤ dispatchCost ⬝ᵥ z') := by rfl

@[simp, grind =]
lemma isDispatchEqOptimal_iff {cap : Fin 5 → ℝ} {D : ℝ} {z : Fin 5 → ℝ} :
    IsDispatchEqOptimal cap D z ↔ IsDispatchEqFeasible cap D z ∧
      ∀ z', IsDispatchEqFeasible cap D z' → dispatchCost ⬝ᵥ z ≤ dispatchCost ⬝ᵥ z' := by rfl

/-- The `11 × 5` inequality constraint matrix `A` encoding `-∑ z_i ≤ -θ_D(x)` (row `0`),
`-z_i ≤ 0` (rows `1..5`), and `z_i ≤ cap_i` (rows `6..10`). -/
def dispatchA : Matrix (Fin 11) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then -1 else if i.val ≤ 5 then if i.val = j.val + 1 then -1 else 0
    else if i.val = j.val + 6 then 1 else 0

lemma dispatchA_def :
    dispatchA = Matrix.of fun i j ↦
      if i.val = 0 then -1 else if i.val ≤ 5 then if i.val = j.val + 1 then -1 else 0
      else if i.val = j.val + 6 then 1 else 0 := by rfl

@[simp, grind =]
lemma dispatchA_apply (i : Fin 11) (j : Fin 5) :
    dispatchA i j =
      if i.val = 0 then -1 else if i.val ≤ 5 then if i.val = j.val + 1 then -1 else 0
      else if i.val = j.val + 6 then 1 else 0 := by rfl

/-- The `11 × 2` predictor slope matrix `B` placing `(-120, 40)` in row `0` and zeros elsewhere. -/
def dispatchB : Matrix (Fin 11) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = 0 then if j.val = 0 then -120 else 40 else 0

lemma dispatchB_def :
    dispatchB = Matrix.of fun i j ↦
      if i.val = 0 then if j.val = 0 then -120 else 40 else 0 := by rfl

@[simp, grind =]
lemma dispatchB_apply (i : Fin 11) (j : Fin 2) :
    dispatchB i j = if i.val = 0 then if j.val = 0 then -120 else 40 else 0 := by rfl

/-- The `11`-vector predictor intercept `b(cap)` with `-400` in row `0`, `0` in rows `1..5`, and
`cap (i - 6)` in rows `6..10`. -/
def dispatchIntercept (cap : Fin 5 → ℝ) : Fin 11 → ℝ := fun i ↦
  if i.val = 0 then -400 else if i.val ≤ 5 then 0
  else if h : i.val - 6 < 5 then cap ⟨i.val - 6, h⟩ else 0

lemma dispatchIntercept_def (cap : Fin 5 → ℝ) :
    dispatchIntercept cap = fun i ↦
      if i.val = 0 then -400 else if i.val ≤ 5 then 0
      else if h : i.val - 6 < 5 then cap ⟨i.val - 6, h⟩ else 0 := by rfl

/-- Standard dispatch intercept vector `dispatchb = dispatchIntercept dispatchCap`. -/
def dispatchb : Fin 11 → ℝ := dispatchIntercept dispatchCap

lemma dispatchb_def : dispatchb = dispatchIntercept dispatchCap := by rfl

private lemma dispatchA_mulVec_apply (z : Fin 5 → ℝ) (i : Fin 11) :
    (dispatchA *ᵥ z) i =
      if i.val = 0 then -(∑ k : Fin 5, z k)
      else if h5 : i.val ≤ 5 then -z ⟨i.val - 1, by omega⟩ else z ⟨i.val - 6, by omega⟩ := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, dispatchA_apply]

private lemma affinePredictor_dispatch_apply (cap : Fin 5 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 11) :
    affinePredictor dispatchB (dispatchIntercept cap) x i =
      if i.val = 0 then -dispatchDemandFn x else if i.val ≤ 5 then 0
      else cap ⟨i.val - 6, by omega⟩ := by
  fin_cases i <;> simp [affinePredictor_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    dispatchB_apply, dispatchIntercept_def, dispatchDemandFn_def]; ring

/-- Characterization of inequality-LP feasibility for `(dispatchA, dispatchB,
dispatchIntercept cap)` at any forecast `x`: `dispatchDemandFn x ≤ ∑ i, z i` and
`0 ≤ z i ≤ cap i`. -/
lemma lpPrimalFeasible_dispatch_iff (cap : Fin 5 → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (z : Fin 5 → ℝ) :
    lpPrimalFeasible dispatchA (affinePredictor dispatchB (dispatchIntercept cap) x) z ↔
      dispatchDemandFn x ≤ ∑ i : Fin 5, z i ∧ ∀ i : Fin 5, 0 ≤ z i ∧ z i ≤ cap i := by
  rw [lpPrimalFeasible_iff]; constructor
  · intro h; refine ⟨?_, fun k ↦ ⟨?_, ?_⟩⟩
    · have h0 := h 0; rw [dispatchA_mulVec_apply, affinePredictor_dispatch_apply] at h0
      simp only [Fin.val_zero, ↓reduceIte] at h0; linarith
    · have hk := h ⟨k.val + 1, by omega⟩
      rw [dispatchA_mulVec_apply, affinePredictor_dispatch_apply] at hk
      have hne0 : ¬ (k.val + 1 = 0) := by omega
      have hle5 : k.val + 1 ≤ 5 := by omega
      simp only [hne0, hle5, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hk
      linarith
    · have hk := h ⟨k.val + 6, by omega⟩
      rw [dispatchA_mulVec_apply, affinePredictor_dispatch_apply] at hk
      have hne0 : ¬ (k.val + 6 = 0) := by omega
      have hle5 : ¬ (k.val + 6 ≤ 5) := by omega
      simp only [hne0, hle5, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] at hk
      exact hk
  · rintro ⟨hD, hbox⟩ i; rw [dispatchA_mulVec_apply, affinePredictor_dispatch_apply]
    split_ifs with h0 h5
    · linarith
    · linarith [(hbox ⟨i.val - 1, by omega⟩).1]
    · exact (hbox ⟨i.val - 6, by omega⟩).2

private lemma dispatchCost_pos (i : Fin 5) : 0 < dispatchCost i := by
  fin_cases i <;> norm_num [dispatchCost_apply]

private lemma exists_eqFeasible_le {cap : Fin 5 → ℝ} {D : ℝ} (hD : 0 ≤ D) {z : Fin 5 → ℝ}
    (hsum : D ≤ ∑ i : Fin 5, z i) (hbox : ∀ i, 0 ≤ z i ∧ z i ≤ cap i) :
    ∃ z' : Fin 5 → ℝ, IsDispatchEqFeasible cap D z' ∧ ∀ i, z' i ≤ z i := by
  by_cases hS0 : ∑ i : Fin 5, z i = 0
  · refine ⟨z, ⟨le_antisymm (by linarith) hsum, hbox⟩, fun _ ↦ le_rfl⟩
  · have hS_pos : 0 < ∑ i : Fin 5, z i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ (hbox i).1) (Ne.symm hS0)
    let r : ℝ := D / ∑ i : Fin 5, z i
    have hr0 : 0 ≤ r := div_nonneg hD hS_pos.le
    have hr1 : r ≤ 1 := (div_le_one hS_pos).mpr hsum
    refine ⟨fun i ↦ r * z i, ⟨?_, fun i ↦ ⟨mul_nonneg hr0 (hbox i).1, ?_⟩⟩, fun i ↦ ?_⟩
    · rw [← Finset.mul_sum]; exact div_mul_cancel₀ D hS_pos.ne'
    · exact (mul_le_of_le_one_left (hbox i).1 hr1).trans (hbox i).2
    · exact mul_le_of_le_one_left (hbox i).1 hr1

/-- **Equivalence of equality-form and inequality-form economic-dispatch LPs (`eq:dispatch-lp`)**:
whenever `0 ≤ dispatchDemandFn x`, the equality-form dispatch LP (`∑ i, z i = θ_D(x)`,
`0 ≤ z ≤ cap`) and its `11`-row inequality representation `(dispatchA, dispatchB,
dispatchIntercept cap)` have the exact same optimal solutions. -/
theorem isDispatchEqOptimal_iff_lpPrimalOptimal {cap : Fin 5 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hD : 0 ≤ dispatchDemandFn x) (z : Fin 5 → ℝ) :
    IsDispatchEqOptimal cap (dispatchDemandFn x) z ↔
      lpPrimalOptimal dispatchA (affinePredictor dispatchB (dispatchIntercept cap) x)
        dispatchCost z := by
  rw [isDispatchEqOptimal_iff, lpPrimalOptimal_iff]; constructor
  · rintro ⟨⟨heq, hbox⟩, hmin⟩
    refine ⟨(lpPrimalFeasible_dispatch_iff cap x z).mpr ⟨heq.ge, hbox⟩, fun z' hz' ↦ ?_⟩
    obtain ⟨hsum', hbox'⟩ := (lpPrimalFeasible_dispatch_iff cap x z').mp hz'
    obtain ⟨z'', hz''_eq, hz''_le⟩ := exists_eqFeasible_le hD hsum' hbox'
    exact (hmin z'' hz''_eq).trans <|
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hz''_le i) (dispatchCost_pos i).le
  · rintro ⟨hfeas, hmin⟩
    obtain ⟨hsum, hbox⟩ := (lpPrimalFeasible_dispatch_iff cap x z).mp hfeas
    have heq : ∑ i : Fin 5, z i = dispatchDemandFn x := by
      by_contra hne
      have hlt : dispatchDemandFn x < ∑ i : Fin 5, z i := lt_of_le_of_ne hsum (Ne.symm hne)
      obtain ⟨z', hz'_eq, hz'_le⟩ := exists_eqFeasible_le hD hsum hbox
      have hcost_ge : dispatchCost ⬝ᵥ z ≤ dispatchCost ⬝ᵥ z' :=
        hmin z' ((lpPrimalFeasible_dispatch_iff cap x z').mpr ⟨hz'_eq.1.ge, hz'_eq.2⟩)
      have hex : ∃ k : Fin 5, z' k < z k := by
        by_contra hall; push Not at hall
        linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hall i, hz'_eq.1]
      obtain ⟨k, hk⟩ := hex
      have hstrict : dispatchCost ⬝ᵥ z' < dispatchCost ⬝ᵥ z :=
        Finset.sum_lt_sum (fun i _ ↦
            mul_le_mul_of_nonneg_left (hz'_le i) (dispatchCost_pos i).le)
          ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left hk (dispatchCost_pos k)⟩
      linarith
    exact ⟨⟨heq, hbox⟩, fun z' hz' ↦
      hmin z' ((lpPrimalFeasible_dispatch_iff cap x z').mpr ⟨hz'.1.ge, hz'.2⟩)⟩

end DispatchLP

/-! ### 2. Deployed Operating Point, Active Basis, and Derived Affine Piece (`eq:dispatch-a`) -/

section DeployedVertex

/-- Deployed forecast input `x₀ = (1, 1 / 2)` (load index `1.0`, renewable index `0.5`). -/
def dispatchX0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]

lemma dispatchX0_def : dispatchX0 = WithLp.toLp 2 ![1, 1 / 2] := by rfl

@[simp, grind =]
lemma dispatchX0_ofLp : dispatchX0.ofLp = ![1, 1 / 2] := by rfl

/-- Merit-order deployed dispatch `z₀ = (200, 180, 0, 0, 120)` (MW) at `x₀`. -/
def dispatchZ0 : Fin 5 → ℝ := ![200, 180, 0, 0, 120]

lemma dispatchZ0_def : dispatchZ0 = ![200, 180, 0, 0, 120] := by rfl

@[simp, grind =]
lemma dispatchZ0_apply (i : Fin 5) : dispatchZ0 i = ![200, 180, 0, 0, 120] i := by rfl

/-- Regulatory emissions cap `γ = 428.5 = 857 / 2` tCO₂. -/
def dispatchGamma : ℝ := 857 / 2

lemma dispatchGamma_def : dispatchGamma = 857 / 2 := by rfl

/-- Forecast covariance matrix `Σ = [[0.025, 0.008], [0.008, 0.02]]`. -/
def dispatchSigma : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1 / 40 | 0, 1 => 1 / 125 | 1, 0 => 1 / 125 | _, _ => 1 / 50

lemma dispatchSigma_def :
    dispatchSigma = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => 1 / 40 | 0, 1 => 1 / 125 | 1, 0 => 1 / 125 | _, _ => 1 / 50 := by rfl

@[simp, grind =]
lemma dispatchSigma_apply (i j : Fin 2) :
    dispatchSigma i j = match i.val, j.val with
      | 0, 0 => 1 / 40 | 0, 1 => 1 / 125 | 1, 0 => 1 / 125 | _, _ => 1 / 50 := by rfl

/-- Active constraint basis `B₀ = {0, 3, 4, 6, 7}` at `(dispatchX0, dispatchZ0)`. -/
def dispatchBasis : Finset (Fin 11) := {0, 3, 4, 6, 7}

lemma dispatchBasis_def : dispatchBasis = {0, 3, 4, 6, 7} := by rfl

lemma dispatchBasis_card : dispatchBasis.card = 5 := by rw [dispatchBasis_def]; decide

lemma dispatchDemandFn_dispatchX0 : dispatchDemandFn dispatchX0 = 500 := by
  norm_num [dispatchDemandFn_def, dispatchX0_ofLp]

lemma dispatchEmissions_dot_dispatchZ0 : dispatchEmissions ⬝ᵥ dispatchZ0 = 409 := by
  norm_num [dotProduct, Fin.sum_univ_five, dispatchEmissions_apply, dispatchZ0_apply]

lemma dispatch_emissions_margin : dispatchGamma - dispatchEmissions ⬝ᵥ dispatchZ0 = 39 / 2 := by
  rw [dispatchGamma_def, dispatchEmissions_dot_dispatchZ0]; norm_num

/-- The forecast covariance matrix `dispatchSigma` is strictly positive definite. -/
theorem posDef_dispatchSigma : dispatchSigma.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨?_, fun u hu ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, dispatchSigma_apply]
  · have hquad : star u ⬝ᵥ (dispatchSigma *ᵥ u) =
        (1 / 40 : ℝ) * (u 0 + (8 / 25 : ℝ) * u 1) ^ 2 + (109 / 6250 : ℝ) * (u 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, dispatchSigma_apply]; ring
    rw [hquad]
    have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hu (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · by_cases h1' : u 1 = 0
      · rw [h1']; nlinarith [sq_pos_of_ne_zero h0]
      · nlinarith [sq_pos_of_ne_zero h1', sq_nonneg (u 0 + (8 / 25 : ℝ) * u 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (u 0 + (8 / 25 : ℝ) * u 1)]

private theorem nondegenerateVertexOptimal_dispatch_of_cap {cap : Fin 5 → ℝ}
    (hcap0 : cap 0 = 200) (hcap1 : cap 1 = 180) (hcap2 : 0 < cap 2) (hcap3 : 0 < cap 3)
    (hcap4 : 120 < cap 4) :
    IsNondegenerateVertexOptimal dispatchA
      (affinePredictor dispatchB (dispatchIntercept cap) dispatchX0) dispatchCost dispatchZ0 ∧
      activeConstraints dispatchA
        (affinePredictor dispatchB (dispatchIntercept cap) dispatchX0) dispatchZ0 =
          dispatchBasis := by
  have hact_eq : activeConstraints dispatchA
      (affinePredictor dispatchB (dispatchIntercept cap) dispatchX0) dispatchZ0 =
        dispatchBasis := by
    ext i; rw [mem_activeConstraints_iff, dispatchBasis_def,
      dispatchA_mulVec_apply, affinePredictor_dispatch_apply]
    fin_cases i <;> simp [dispatchZ0_apply, Fin.sum_univ_five,
      dispatchDemandFn_dispatchX0, hcap0, hcap1, hcap2.ne, hcap3.ne, hcap4.ne]; norm_num
  have hfeas : lpPrimalFeasible dispatchA
      (affinePredictor dispatchB (dispatchIntercept cap) dispatchX0) dispatchZ0 := by
    rw [lpPrimalFeasible_dispatch_iff]
    refine ⟨by rw [dispatchDemandFn_dispatchX0]; norm_num [Fin.sum_univ_five, dispatchZ0_apply],
      fun i ↦ ?_⟩
    fin_cases i <;> simp [dispatchZ0_apply] <;> linarith
  have hcost_eq : ∀ z' : Fin 5 → ℝ,
      lpPrimalFeasible dispatchA
        (affinePredictor dispatchB (dispatchIntercept cap) dispatchX0) z' →
      dispatchCost ⬝ᵥ dispatchZ0 ≤ dispatchCost ⬝ᵥ z' ∧
        (dispatchCost ⬝ᵥ z' = dispatchCost ⬝ᵥ dispatchZ0 → z' = dispatchZ0) := by
    intro z' hz'
    obtain ⟨hsum', hbox'⟩ := (lpPrimalFeasible_dispatch_iff cap dispatchX0 z').mp hz'
    rw [dispatchDemandFn_dispatchX0] at hsum'
    have hdiff : dispatchCost ⬝ᵥ z' - dispatchCost ⬝ᵥ dispatchZ0 =
        30 * ((∑ i : Fin 5, z' i) - 500) + 10 * (200 - z' 0) + 5 * (180 - z' 1) +
          8 * z' 2 + 15 * z' 3 := by
      simp [dotProduct, Fin.sum_univ_five, dispatchCost_apply, dispatchZ0_apply]; ring
    have ht0 : 0 ≤ (∑ i : Fin 5, z' i) - 500 := sub_nonneg.mpr hsum'
    have ht1 : 0 ≤ 200 - z' 0 := by linarith [(hbox' 0).2, hcap0]
    have ht2 : 0 ≤ 180 - z' 1 := by linarith [(hbox' 1).2, hcap1]
    have ht3 : 0 ≤ z' 2 := (hbox' 2).1; have ht4 : 0 ≤ z' 3 := (hbox' 3).1
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have hz0 : z' 0 = 200 := by linarith
    have hz1 : z' 1 = 180 := by linarith
    have hz2 : z' 2 = 0 := by linarith
    have hz3 : z' 3 = 0 := by linarith
    have hsum_eq : ∑ i : Fin 5, z' i = 500 := by linarith
    rw [Fin.sum_univ_five, hz0, hz1, hz2, hz3] at hsum_eq
    have hz4 : z' 4 = 120 := by linarith
    ext i; fin_cases i <;> simp [dispatchZ0_apply, hz0, hz1, hz2, hz3, hz4]
  have hopt : lpPrimalOptimal dispatchA
      (affinePredictor dispatchB (dispatchIntercept cap) dispatchX0) dispatchCost dispatchZ0 :=
    lpPrimalOptimal_iff.mpr ⟨hfeas, fun z' hz' ↦ (hcost_eq z' hz').1⟩
  have huniq : ∀ z', lpPrimalOptimal dispatchA
      (affinePredictor dispatchB (dispatchIntercept cap) dispatchX0) dispatchCost z' →
      z' = dispatchZ0 :=
    fun z' hz' ↦ (hcost_eq z' hz'.1).2 (le_antisymm (hz'.2 dispatchZ0 hfeas) (hopt.2 z' hz'.1))
  have hext : dispatchZ0 ∈ Set.extremePoints ℝ
      (dispatchA.matrixPolyhedron
        (affinePredictor dispatchB (dispatchIntercept cap) dispatchX0)) := by
    have hpoly :
        dispatchA.matrixPolyhedron
          (affinePredictor dispatchB (dispatchIntercept cap) dispatchX0) =
        dispatchA.halfspacePolyhedron
          (affinePredictor dispatchB (dispatchIntercept cap) dispatchX0) := by ext z; simp
    rw [hpoly, Matrix.mem_extremePoints_halfspacePolyhedron_iff]
    refine ⟨by simpa [Matrix.mem_halfspacePolyhedron_iff] using lpPrimalFeasible_iff.mp hfeas,
      fun w hw ↦ ?_⟩
    have hmem (i : Fin 11) (hi : i ∈ dispatchBasis) : (dispatchA *ᵥ w) i = 0 :=
      hw i (mem_activeConstraints_iff.mp (hact_eq.symm ▸ hi))
    have hw0 := hmem 0 (by rw [dispatchBasis_def]; decide)
    have hw3 := hmem 3 (by rw [dispatchBasis_def]; decide)
    have hw4 := hmem 4 (by rw [dispatchBasis_def]; decide)
    have hw6 := hmem 6 (by rw [dispatchBasis_def]; decide)
    have hw7 := hmem 7 (by rw [dispatchBasis_def]; decide)
    simp only [dispatchA_mulVec_apply, Fin.val_zero, ↓reduceIte, Fin.sum_univ_five] at hw0
    simp only [dispatchA_mulVec_apply] at hw3 hw4 hw6 hw7; norm_num at hw3 hw4 hw6 hw7
    ext i; fin_cases i <;> simp <;> linarith
  have hcard_le : (Finset.univ.filter fun i : Fin 11 ↦
      (dispatchA *ᵥ dispatchZ0) i =
        affinePredictor dispatchB (dispatchIntercept cap) dispatchX0 i).card ≤ 5 := by
    rw [← activeConstraints_def, hact_eq, dispatchBasis_card]
  exact ⟨⟨hopt, huniq, hext, hcard_le⟩, hact_eq⟩

private lemma dispatchCap_spec :
    dispatchCap 0 = 200 ∧ dispatchCap 1 = 180 ∧ 0 < dispatchCap 2 ∧
      0 < dispatchCap 3 ∧ 120 < dispatchCap 4 := by
  refine ⟨by norm_num [dispatchCap_apply], by norm_num [dispatchCap_apply],
    by norm_num [dispatchCap_apply], by norm_num [dispatchCap_apply],
    by norm_num [dispatchCap_apply]⟩

/-- **Non-degenerate vertex optimality at the deployed economic-dispatch point**: `dispatchZ0` is
the unique non-degenerate vertex optimal solution at `dispatchX0`. -/
theorem nondegenerateVertexOptimal_dispatch :
    IsNondegenerateVertexOptimal dispatchA
      (affinePredictor dispatchB dispatchb dispatchX0) dispatchCost dispatchZ0 := by
  rw [dispatchb_def]; have h := dispatchCap_spec
  exact (nondegenerateVertexOptimal_dispatch_of_cap h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).1

/-- The active constraint set at `(dispatchX0, dispatchZ0)` is `{0, 3, 4, 6, 7}`. -/
lemma activeConstraints_dispatch :
    activeConstraints dispatchA (affinePredictor dispatchB dispatchb dispatchX0) dispatchZ0 =
      dispatchBasis := by
  rw [dispatchb_def]; have h := dispatchCap_spec
  exact (nondegenerateVertexOptimal_dispatch_of_cap h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).2

/-- At the deployed forecast `dispatchX0`, `dispatchZ0` is the unique optimal solution of the
equality-form economic-dispatch LP (`eq:dispatch-lp`). -/
theorem isDispatchEqOptimal_dispatchZ0 :
    IsDispatchEqOptimal dispatchCap (dispatchDemandFn dispatchX0) dispatchZ0 ∧
      ∀ z', IsDispatchEqOptimal dispatchCap (dispatchDemandFn dispatchX0) z' → z' = dispatchZ0 := by
  have hD : 0 ≤ dispatchDemandFn dispatchX0 := by rw [dispatchDemandFn_dispatchX0]; norm_num
  have hiff := isDispatchEqOptimal_iff_lpPrimalOptimal (cap := dispatchCap) hD
  have hnd := nondegenerateVertexOptimal_dispatch; rw [dispatchb_def] at hnd
  exact ⟨(hiff dispatchZ0).mpr hnd.1, fun z' hz' ↦ hnd.2.1 z' ((hiff z').mp hz')⟩

private lemma basicSolution_dispatch_of_cap {cap : Fin 5 → ℝ}
    (hcap0 : cap 0 = 200) (hcap1 : cap 1 = 180) (hcap2 : 0 < cap 2) (hcap3 : 0 < cap 3)
    (hcap4 : 120 < cap 4) (x : EuclideanSpace ℝ (Fin 2)) :
    let h := (nondegenerateVertexOptimal_dispatch_of_cap hcap0 hcap1 hcap2 hcap3 hcap4).1
    basicSolution dispatchA (affinePredictor dispatchB (dispatchIntercept cap) x)
        (activeConstraints dispatchA
          (affinePredictor dispatchB (dispatchIntercept cap) dispatchX0) dispatchZ0)
        h.activeConstraints_card_eq =
      ![200, 180, 0, 0, dispatchDemandFn x - 380] := by
  intro h
  have hact_eq := (nondegenerateVertexOptimal_dispatch_of_cap hcap0 hcap1 hcap2 hcap3 hcap4).2
  refine (eq_basicSolution_of_active h.isUnit_basisMatrix fun i hi ↦ ?_).symm
  rw [hact_eq, dispatchBasis_def] at hi; rw [dispatchA_mulVec_apply, affinePredictor_dispatch_apply]
  fin_cases i <;> simp [Fin.sum_univ_five, hcap0, hcap1] at hi ⊢; ring

/-- Active constraint basis `B₀` at `(dispatchX0, dispatchZ0)`. -/
def dispatchB0 : Finset (Fin 11) :=
  activeConstraints dispatchA (affinePredictor dispatchB dispatchb dispatchX0) dispatchZ0

lemma dispatchB0_def :
    dispatchB0 =
      activeConstraints dispatchA (affinePredictor dispatchB dispatchb dispatchX0) dispatchZ0 := by
  rfl

/-- Cardinality witness `dispatchB0.card = 5` from `nondegenerateVertexOptimal_dispatch`. -/
lemma dispatchCard : dispatchB0.card = 5 :=
  nondegenerateVertexOptimal_dispatch.activeConstraints_card_eq

/-- Derived affine slope matrix `C₀` on the deployed optimal-basis region. -/
def dispatchC0 : Matrix (Fin 5) (Fin 2) ℝ :=
  affineCoeffMatrix dispatchA dispatchB dispatchB0 dispatchCard

lemma dispatchC0_def :
    dispatchC0 = affineCoeffMatrix dispatchA dispatchB dispatchB0 dispatchCard := by rfl

/-- Derived affine offset vector `d₀` on the deployed optimal-basis region. -/
def dispatchd0 : Fin 5 → ℝ :=
  affineOffsetVec dispatchA dispatchb dispatchB0 dispatchCard

lemma dispatchd0_def :
    dispatchd0 = affineOffsetVec dispatchA dispatchb dispatchB0 dispatchCard := by rfl

/-- Derived violation half-space normal `a = C₀ᵀ *ᵥ w` (`eq:dispatch-a`). -/
def dispatcha : EuclideanSpace ℝ (Fin 2) :=
  violationHalfspaceNormal dispatchC0 dispatchEmissions

lemma dispatcha_def :
    dispatcha = violationHalfspaceNormal dispatchC0 dispatchEmissions := by rfl

/-- Derived violation half-space offset `b₀ = γ - w ⬝ᵥ d₀`. -/
def dispatchb0 : ℝ :=
  violationHalfspaceOffset dispatchEmissions dispatchd0 dispatchGamma

lemma dispatchb0_def :
    dispatchb0 = violationHalfspaceOffset dispatchEmissions dispatchd0 dispatchGamma := by rfl

/-- **Derived local affine piece (`sec:dispatch`, `eq:dispatch-a`)**: on `basisRegion`, the optimal
dispatch is `C₀ x + d₀ = (200, 180, 0, 0, θ_D(x) - 380)`. -/
theorem dispatch_affine_piece (x : EuclideanSpace ℝ (Fin 2)) :
    dispatchC0 *ᵥ x.ofLp + dispatchd0 = ![200, 180, 0, 0, dispatchDemandFn x - 380] := by
  rw [dispatchC0_def, dispatchd0_def, ← basicSolution_affinePredictor_eq]
  have h := dispatchCap_spec
  exact basicSolution_dispatch_of_cap h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 x

/-- Explicit formula for the derived affine offset vector `d₀ = (200, 180, 0, 0, 20)`. -/
lemma dispatch_affineOffsetVec : dispatchd0 = ![200, 180, 0, 0, 20] := by
  have h0 := dispatch_affine_piece (0 : EuclideanSpace ℝ (Fin 2))
  rw [show (0 : EuclideanSpace ℝ (Fin 2)).ofLp = 0 from rfl, Matrix.mulVec_zero, zero_add] at h0
  rw [h0]; ext i; fin_cases i <;> simp [dispatchDemandFn_def]; norm_num

private lemma euclid2_eq_of_inner {u v : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪u, x⟫ = ⟪v, x⟫) : u = v := by
  have h0 := h (WithLp.toLp 2 ![1, 0])
  have h1 := h (WithLp.toLp 2 ![0, 1])
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  ext k; fin_cases k
  · change u.ofLp 0 = v.ofLp 0; linarith
  · change u.ofLp 1 = v.ofLp 1; linarith

/-- Explicit formula for the violation half-space normal (`eq:dispatch-a`):
`a = (wᵀ C₀)ᵀ = 0.55 Bᵀ = (66, -22)ᵀ`. -/
theorem dispatch_violationHalfspaceNormal : dispatcha = WithLp.toLp 2 ![66, -22] := by
  refine euclid2_eq_of_inner fun x ↦ ?_
  have hm := linear_violation_margin_eq_inner_sub dispatchC0 dispatchd0 dispatchEmissions
    dispatchGamma x
  rw [dispatch_affine_piece x, violationHalfspaceOffset_def, dispatch_affineOffsetVec,
    ← dispatcha_def] at hm
  simp only [dotProduct, Fin.sum_univ_five, dispatchEmissions_apply, dispatchDemandFn_def,
    dispatchGamma_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hm
  have hrhs : ⟪WithLp.toLp 2 ![(66 : ℝ), -22], x⟫ = 66 * x.ofLp 0 - 22 * x.ofLp 1 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  rw [hrhs]; linarith

lemma dispatch_violationHalfspaceNormal_ne_zero : dispatcha ≠ 0 := by
  rw [dispatch_violationHalfspaceNormal]
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h; norm_num at h0

/-- Explicit formula for the violation half-space offset `b₀ = γ - w ⬝ᵥ d₀ = 149 / 2` (`74.5`). -/
theorem dispatch_violationHalfspaceOffset : dispatchb0 = 149 / 2 := by
  rw [dispatchb0_def, violationHalfspaceOffset_def, dispatch_affineOffsetVec, dispatchGamma_def]
  norm_num [dotProduct, Fin.sum_univ_five, dispatchEmissions_apply]

private lemma dispatch_facet_values {cap : Fin 5 → ℝ}
    (hcap0 : cap 0 = 200) (hcap1 : cap 1 = 180) (hcap2 : 0 < cap 2) (hcap3 : 0 < cap 3)
    (hcap4 : 120 < cap 4)
    (j : nonbasicIdx (activeConstraints dispatchA
      (affinePredictor dispatchB (dispatchIntercept cap) dispatchX0) dispatchZ0)) :
    let h := (nondegenerateVertexOptimal_dispatch_of_cap hcap0 hcap1 hcap2 hcap3 hcap4).1
    let n := facetNormal dispatchA dispatchB _ h.activeConstraints_card_eq j
    let o := facetOffset dispatchA (dispatchIntercept cap) _ h.activeConstraints_card_eq j
    (j.1 = 5 → n = WithLp.toLp 2 ![-120, 40] ∧ o = 20) ∧
    (j.1 = 10 → n = WithLp.toLp 2 ![120, -40] ∧ o = cap 4 - 20) ∧
    (j.1 ≠ 5 → j.1 ≠ 10 → n = 0) := by
  intro h n o
  have hact_eq := (nondegenerateVertexOptimal_dispatch_of_cap hcap0 hcap1 hcap2 hcap3 hcap4).2
  have hnotB : j.1 ∉ dispatchBasis := hact_eq ▸ j.2
  have heval : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪n, x⟫ - o =
      (dispatchA *ᵥ ![200, 180, 0, 0, dispatchDemandFn x - 380]) j.1 -
        affinePredictor dispatchB (dispatchIntercept cap) x j.1 := fun x ↦ by
    dsimp only [n, o]
    rw [inner_facetNormal_sub_facetOffset, nonbasicConstraintMatrix_mulVec_apply,
      basicSolution_dispatch_of_cap hcap0 hcap1 hcap2 hcap3 hcap4 x]; rfl
  refine ⟨fun hj5 ↦ ?_, fun hj10 ↦ ?_, fun hne5 hne10 ↦ ?_⟩
  · have hlin : ∀ x : EuclideanSpace ℝ (Fin 2),
        ⟪n, x⟫ - o = ⟪WithLp.toLp 2 ![-120, 40], x⟫ - 20 := fun x ↦ by
      rw [heval x, hj5, dispatchA_mulVec_apply, affinePredictor_dispatch_apply]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        dispatchDemandFn_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num; ring
    have ho : o = 20 := by have h0 := hlin 0; simp at h0; linarith
    exact ⟨euclid2_eq_of_inner fun x ↦ by have hx := hlin x; linarith, ho⟩
  · have hlin : ∀ x : EuclideanSpace ℝ (Fin 2),
        ⟪n, x⟫ - o = ⟪WithLp.toLp 2 ![120, -40], x⟫ - (cap 4 - 20) := fun x ↦ by
      rw [heval x, hj10, dispatchA_mulVec_apply, affinePredictor_dispatch_apply]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        dispatchDemandFn_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num; ring
    have ho : o = cap 4 - 20 := by have h0 := hlin 0; simp at h0; linarith
    exact ⟨euclid2_eq_of_inner fun x ↦ by have hx := hlin x; linarith, ho⟩
  · refine euclid2_eq_of_inner fun x ↦ ?_
    have hdiff : (⟪n, x⟫ - o) - (⟪n, 0⟫ - o) = 0 := by
      rw [heval x, heval 0]
      rcases j with ⟨jv, hjv⟩; dsimp only at hnotB hne5 hne10 ⊢
      rw [dispatchBasis_def] at hnotB
      rw [dispatchA_mulVec_apply, dispatchA_mulVec_apply,
        affinePredictor_dispatch_apply, affinePredictor_dispatch_apply]
      fin_cases jv <;> simp at hnotB hne5 hne10 ⊢
    simp only [inner_zero_right, inner_zero_left] at hdiff ⊢; linarith

private lemma dispatch_facet_values_std (j : nonbasicIdx dispatchB0) :
    let n := facetNormal dispatchA dispatchB dispatchB0 dispatchCard j
    let o := facetOffset dispatchA dispatchb dispatchB0 dispatchCard j
    (j.1 = 5 → n = WithLp.toLp 2 ![-120, 40] ∧ o = 20) ∧
    (j.1 = 10 → n = WithLp.toLp 2 ![120, -40] ∧ o = 240) ∧
    (j.1 ≠ 5 → j.1 ≠ 10 → n = 0) := by
  dsimp only; rcases j with ⟨jv, hjv⟩
  have hcap := dispatchCap_spec
  have hjv' : jv ∉ activeConstraints dispatchA
      (affinePredictor dispatchB (dispatchIntercept dispatchCap) dispatchX0) dispatchZ0 := by
    rwa [← dispatchb_def, ← dispatchB0_def]
  have h := dispatch_facet_values hcap.1 hcap.2.1 hcap.2.2.1 hcap.2.2.2.1 hcap.2.2.2.2 ⟨jv, hjv'⟩
  dsimp only at h
  rw [show dispatchCap 4 - 20 = 240 by norm_num [dispatchCap_apply]] at h
  have hn : facetNormal dispatchA dispatchB dispatchB0 dispatchCard ⟨jv, hjv⟩ =
      facetNormal dispatchA dispatchB _
        (nondegenerateVertexOptimal_dispatch_of_cap hcap.1 hcap.2.1 hcap.2.2.1
          hcap.2.2.2.1 hcap.2.2.2.2).1.activeConstraints_card_eq ⟨jv, hjv'⟩ := by congr 1
  have ho : facetOffset dispatchA dispatchb dispatchB0 dispatchCard ⟨jv, hjv⟩ =
      facetOffset dispatchA (dispatchIntercept dispatchCap) _
        (nondegenerateVertexOptimal_dispatch_of_cap hcap.1 hcap.2.1 hcap.2.2.1
          hcap.2.2.2.1 hcap.2.2.2.2).1.activeConstraints_card_eq ⟨jv, hjv'⟩ := by congr 1
  rw [hn, ho]; exact h

private lemma notMem_dispatchB0_five : (5 : Fin 11) ∉ dispatchB0 := by
  rw [dispatchB0_def, activeConstraints_dispatch, dispatchBasis_def]; decide

private lemma notMem_dispatchB0_ten : (10 : Fin 11) ∉ dispatchB0 := by
  rw [dispatchB0_def, activeConstraints_dispatch, dispatchBasis_def]; decide

/-- **Active-basis facet characterization (`sec:dispatch`, `J = 2`)**: the basis region of the
deployed economic-dispatch vertex is bounded by exactly `J = 2` non-trivial facets (the lower
`z_{G5} ≥ 0` and upper `z_{G5} ≤ 260` capacity limits of the marginal unit G5). -/
theorem dispatch_nontrivialFacets_card :
    (nontrivialFacets dispatchA dispatchB dispatchB0 dispatchCard).card = 2 := by
  let j5 : nonbasicIdx dispatchB0 := ⟨5, notMem_dispatchB0_five⟩
  let j10 : nonbasicIdx dispatchB0 := ⟨10, notMem_dispatchB0_ten⟩
  have hset : nontrivialFacets dispatchA dispatchB dispatchB0 dispatchCard = {j5, j10} := by
    ext j; rw [mem_nontrivialFacets_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne
      by_cases h5 : j.1 = 5
      · exact Or.inl (Subtype.ext h5)
      · by_cases h10 : j.1 = 10
        · exact Or.inr (Subtype.ext h10)
        · exact False.elim (hne ((dispatch_facet_values_std j).2.2 h5 h10))
    · rintro (rfl | rfl)
      · rw [((dispatch_facet_values_std j5).1 rfl).1]; intro h0
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0; norm_num at this
      · rw [((dispatch_facet_values_std j10).2.1 rfl).1]; intro h0
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0; norm_num at this
  rw [hset, Finset.card_pair]
  intro h; have := congrArg Subtype.val h; simp [j5, j10] at this

lemma dispatch_nontrivialFacets_nonempty :
    (nontrivialFacets dispatchA dispatchB dispatchB0 dispatchCard).Nonempty :=
  Finset.card_pos.mp (by rw [dispatch_nontrivialFacets_card]; norm_num)

end DeployedVertex

/-! ### 3. Exact Quadratic Forms, Tight Tail Bounds, and Certified Rate (`eq:dispatch-cert`) -/

section CertifiedRate

/-- Laplace 6th continued-fraction lower bound on Mills' ratio:
`(x^5 + 14 x^3 + 33 x) / (x^6 + 15 x^4 + 45 x^2 + 15) < millsRatio x` for every `x : ℝ`. -/
private lemma cf6_lt_millsRatio (x : ℝ) :
    (x ^ 5 + 14 * x ^ 3 + 33 * x) / (x ^ 6 + 15 * x ^ 4 + 45 * x ^ 2 + 15) < millsRatio x := by
  let P : ℝ → ℝ := fun t ↦ t ^ 5 + 14 * t ^ 3 + 33 * t
  let Q : ℝ → ℝ := fun t ↦ t ^ 6 + 15 * t ^ 4 + 45 * t ^ 2 + 15
  let F : ℝ → ℝ := fun t ↦ (P t / Q t) * gaussianPDFReal 0 1 t - gaussianQ t
  have hQ_pos : ∀ t : ℝ, 0 < Q t := fun t ↦ by dsimp only [Q]; positivity
  have hderiv : ∀ t : ℝ, HasDerivAt F (((720 : ℝ) / Q t ^ 2) * gaussianPDFReal 0 1 t) t := by
    intro t
    have hP : HasDerivAt P (5 * t ^ 4 + 42 * t ^ 2 + 33) t := by
      have h5 := hasDerivAt_pow 5 t
      have h3 := (hasDerivAt_pow 3 t).const_mul (14 : ℝ)
      have h1 := (hasDerivAt_id t).const_mul (33 : ℝ)
      exact ((h5.fun_add h3).fun_add h1).congr_deriv (by norm_num; ring)
    have hQ : HasDerivAt Q (6 * t ^ 5 + 60 * t ^ 3 + 90 * t) t := by
      have h6 := hasDerivAt_pow 6 t
      have h4 := (hasDerivAt_pow 4 t).const_mul (15 : ℝ)
      have h2 := (hasDerivAt_pow 2 t).const_mul (45 : ℝ)
      exact (((h6.fun_add h4).fun_add h2).fun_add (hasDerivAt_const t (15 : ℝ))).congr_deriv
        (by norm_num; ring)
    have hφ : HasDerivAt (gaussianPDFReal 0 1) (-t * gaussianPDFReal 0 1 t) t :=
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).congr_deriv (by simp)
    refine (((hP.fun_div hQ (hQ_pos t).ne').fun_mul hφ).fun_sub
      (hasDerivAt_gaussianQ t)).congr_deriv ?_
    have hQn : Q t ≠ 0 := (hQ_pos t).ne'
    field_simp [hQn]; dsimp only [P, Q]; ring
  have hmono : StrictMono F := strictMono_of_deriv_pos fun t ↦ by
    rw [(hderiv t).deriv]
    exact mul_pos (div_pos (by norm_num) (sq_pos_of_pos (hQ_pos t)))
      (gaussianPDFReal_pos 0 1 t one_ne_zero)
  have hlim : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ (P t / Q t) * gaussianPDFReal 0 1 t) Filter.atTop
        (nhds 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_inv_atTop_zero.comp Filter.tendsto_id)
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have hPt_nn : 0 ≤ P t := by dsimp only [P]; positivity
      have hPQ : P t / Q t ≤ 1 := (div_le_one (hQ_pos t)).mpr <| by
        dsimp only [P, Q]
        nlinarith [sq_nonneg (t - 1), pow_nonneg (by linarith : 0 ≤ t) 4,
          pow_nonneg (by linarith : 0 ≤ t) 3, sq_nonneg (t ^ 2 - 1),
          mul_nonneg (by linarith : 0 ≤ t - 1) (pow_nonneg (by linarith : 0 ≤ t) 4),
          mul_nonneg (by linarith : 0 ≤ t - 1) (sq_nonneg t)]
      have hφ_pos : 0 < gaussianPDFReal 0 1 t := gaussianPDFReal_pos 0 1 t one_ne_zero
      have hφ_le : gaussianPDFReal 0 1 t ≤ t⁻¹ := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        have hsp : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.pi_gt_three]
        have hexp_le : Real.exp (-(t ^ 2 / 2)) ≤ t⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by linarith)
            (by nlinarith [sq_nonneg (t - 1), Real.add_one_le_exp (t ^ 2 / 2)])
        have hmul := mul_le_mul (inv_le_one_of_one_le₀ hsp) hexp_le (Real.exp_pos _).le zero_le_one
        simpa [one_mul, show -(t ^ 2 / 2) = -t ^ 2 / 2 by ring] using hmul
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hPt_nn (hQ_pos t).le) hφ_pos.le)]
      exact (mul_le_mul_of_nonneg_right hPQ hφ_pos.le).trans (by simpa using hφ_le)
    simpa [F] using h1.sub tendsto_gaussianQ_atTop
  have hlt : F x < 0 := (hmono (lt_add_one x)).trans_le
    (ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨x + 1, fun _ hy ↦ hmono.monotone hy⟩))
  have hφ : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  dsimp only [F] at hlt; rw [millsRatio_def, lt_div_iff₀ hφ]; linarith

/-- Exact quadratic form `aᵀ Σ a = 23837 / 250` (`95.348`) for the dispatch violation normal. -/
theorem dispatch_inner_sigma_normal :
    ⟪dispatcha, dispatchSigma.toEuclideanLin dispatcha⟫ = 23837 / 250 := by
  rw [dispatch_violationHalfspaceNormal]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, dispatchSigma_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num

/-- Certified Mahalanobis standard deviation `s = √(23837 / 250) ∈ (9.7646, 9.7647)`. -/
lemma dispatch_mahalanobisStdDev_mem_Ioo :
    mahalanobisStdDev dispatchSigma dispatcha ∈ Set.Ioo (97646 / 10000 : ℝ) (97647 / 10000) := by
  rw [mahalanobisStdDev_def, dispatch_inner_sigma_normal]
  exact ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
    by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Certified Mahalanobis signed distance `d^*_Σ(x₀) ∈ (1.996, 1.998)` (`≈ 1.9970`, matching the
paper's rounded `2.00` in `eq:dispatch-cert`). -/
theorem dispatch_mahalanobisSignedDist_mem_Ioo :
    mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0 ∈
      Set.Ioo (1996 / 1000 : ℝ) (1998 / 1000) := by
  have hnum : dispatchb0 - ⟪dispatcha, dispatchX0⟫ = 39 / 2 := by
    rw [dispatch_violationHalfspaceOffset, dispatch_violationHalfspaceNormal]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      dispatchX0_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  have hs := dispatch_mahalanobisStdDev_mem_Ioo
  rw [mahalanobisSignedDist_def, hnum]
  exact ⟨(lt_div_iff₀ (by linarith [hs.1])).mpr (by linarith [hs.2]),
    (div_lt_iff₀ (by linarith [hs.1])).mpr (by linarith [hs.1])⟩

private lemma inner_sigma_demand_grad :
    ⟪WithLp.toLp 2 ![(120 : ℝ), -40],
      dispatchSigma.toEuclideanLin (WithLp.toLp 2 ![(120 : ℝ), -40])⟫ = 1576 / 5 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, dispatchSigma_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num

private lemma inner_sigma_neg_demand_grad :
    ⟪WithLp.toLp 2 ![(-120 : ℝ), 40],
      dispatchSigma.toEuclideanLin (WithLp.toLp 2 ![(-120 : ℝ), 40])⟫ = 1576 / 5 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, dispatchSigma_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num

private lemma sqrt_demand_var_bounds :
    (1775 / 100 : ℝ) < Real.sqrt (1576 / 5) ∧ Real.sqrt (1576 / 5 : ℝ) < 1776 / 100 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma dispatch_facet_margin_vals :
    mahalanobisMargin dispatchSigma dispatchX0
        (facetNormal dispatchA dispatchB dispatchB0 dispatchCard ⟨5, notMem_dispatchB0_five⟩)
        (facetOffset dispatchA dispatchb dispatchB0 dispatchCard ⟨5, notMem_dispatchB0_five⟩) =
      120 / Real.sqrt (1576 / 5) ∧
    mahalanobisMargin dispatchSigma dispatchX0
        (facetNormal dispatchA dispatchB dispatchB0 dispatchCard ⟨10, notMem_dispatchB0_ten⟩)
        (facetOffset dispatchA dispatchb dispatchB0 dispatchCard ⟨10, notMem_dispatchB0_ten⟩) =
      140 / Real.sqrt (1576 / 5) := by
  constructor
  · rw [mahalanobisMargin_def, ((dispatch_facet_values_std ⟨5, notMem_dispatchB0_five⟩).1 rfl).1,
      ((dispatch_facet_values_std ⟨5, notMem_dispatchB0_five⟩).1 rfl).2, mahalanobisStdDev_def,
      inner_sigma_neg_demand_grad]
    congr 1; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      dispatchX0_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  · rw [mahalanobisMargin_def,
      ((dispatch_facet_values_std ⟨10, notMem_dispatchB0_ten⟩).2.1 rfl).1,
      ((dispatch_facet_values_std ⟨10, notMem_dispatchB0_ten⟩).2.1 rfl).2, mahalanobisStdDev_def,
      inner_sigma_demand_grad]
    congr 1; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      dispatchX0_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num

/-- Certified minimum Mahalanobis facet margin `ρ_min(x₀) ∈ (6.75, 6.77)` (`≈ 6.759`, matching the
paper's rounded `6.8` in `sec:dispatch`). -/
theorem dispatch_minFacetMargin_mem_Ioo :
    minFacetMargin dispatchSigma dispatchX0 dispatchA dispatchB dispatchb dispatchB0 dispatchCard
      dispatch_nontrivialFacets_nonempty ∈ Set.Ioo (675 / 100 : ℝ) (677 / 100) := by
  obtain ⟨hρ5, hρ10⟩ := dispatch_facet_margin_vals
  let j5 : nonbasicIdx dispatchB0 := ⟨5, notMem_dispatchB0_five⟩
  let j10 : nonbasicIdx dispatchB0 := ⟨10, notMem_dispatchB0_ten⟩
  have hsqrt_pos : 0 < Real.sqrt (1576 / 5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have ⟨hsqrt_lo, hsqrt_hi⟩ := sqrt_demand_var_bounds
  have hmin_eq : minFacetMargin dispatchSigma dispatchX0 dispatchA dispatchB dispatchb dispatchB0
      dispatchCard dispatch_nontrivialFacets_nonempty = 120 / Real.sqrt (1576 / 5) := by
    refine le_antisymm ?_ ?_
    · have hj5_mem : j5 ∈ nontrivialFacets dispatchA dispatchB dispatchB0 dispatchCard := by
        rw [mem_nontrivialFacets_iff, ((dispatch_facet_values_std j5).1 rfl).1]; intro h0
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0; norm_num at this
      exact (minFacetMargin_le _ _ _ _ _ _ _ _ hj5_mem).trans_eq hρ5
    · rw [minFacetMargin_def]
      refine Finset.le_inf' _ _ fun j hj ↦ ?_
      by_cases hj5 : j.1 = 5
      · rw [show j = j5 from Subtype.ext hj5, hρ5]
      · by_cases hj10 : j.1 = 10
        · rw [show j = j10 from Subtype.ext hj10, hρ10]
          exact div_le_div_of_nonneg_right (by norm_num) hsqrt_pos.le
        · exact False.elim (mem_nontrivialFacets_iff.mp hj
            ((dispatch_facet_values_std j).2.2 hj5 hj10))
  rw [hmin_eq]
  exact ⟨(lt_div_iff₀ hsqrt_pos).mpr (by linarith), (div_lt_iff₀ hsqrt_pos).mpr (by linarith)⟩

/-- Certified upper-capacity Mahalanobis facet margin for G5:
`ρ₁(x₀) ∈ (7.88, 7.89)` (`≈ 7.886`). -/
theorem dispatch_upperFacetMargin_mem_Ioo :
    ∀ h10 : (10 : Fin 11) ∉ dispatchB0,
      mahalanobisMargin dispatchSigma dispatchX0
        (facetNormal dispatchA dispatchB dispatchB0 dispatchCard ⟨10, h10⟩)
        (facetOffset dispatchA dispatchb dispatchB0 dispatchCard ⟨10, h10⟩) ∈
        Set.Ioo (788 / 100 : ℝ) (789 / 100) := by
  intro h10
  rw [show mahalanobisMargin dispatchSigma dispatchX0 _ _ = 140 / Real.sqrt (1576 / 5) from
    dispatch_facet_margin_vals.2]
  have hsqrt_pos : 0 < Real.sqrt (1576 / 5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have ⟨hsqrt_lo, hsqrt_hi⟩ := sqrt_demand_var_bounds
  exact ⟨(lt_div_iff₀ hsqrt_pos).mpr (by linarith), (div_lt_iff₀ hsqrt_pos).mpr (by linarith)⟩

private lemma log_two_div_ten_neg_eight_lt : Real.log ((2 : ℝ) / (10 : ℝ) ^ (-8 : ℤ)) < 20 := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : ((27 / 10 : ℝ) ^ 20) < Real.exp 20 := by
    calc (27 / 10 : ℝ) ^ 20 < Real.exp 1 ^ 20 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      _ = Real.exp (20 * 1) := (Real.exp_nat_mul 1 20).symm
      _ = Real.exp 20 := by norm_num
  exact lt_trans (by norm_num) hpow

/-- **Small-perturbation condition (`ass:small-sigma`) holds comfortably at `ε₀ = 10⁻⁸`**:
every non-trivial facet lies more than `√(2 log (2 / 10⁻⁸))` standard deviations from `x₀`. -/
theorem dispatch_smallPerturbationCondition :
    SmallPerturbationCondition dispatchSigma dispatchX0 dispatchA dispatchB dispatchb dispatchB0
      dispatchCard ((10 : ℝ) ^ (-8 : ℤ)) := by
  rw [smallPerturbationCondition_iff_le_minFacetMargin dispatch_nontrivialFacets_nonempty,
    dispatch_nontrivialFacets_card]
  have hρ := dispatch_minFacetMargin_mem_Ioo.1; have hlog := log_two_div_ten_neg_eight_lt
  have hrad : Real.sqrt (2 * Real.log ((2 : ℕ) / (10 : ℝ) ^ (-8 : ℤ))) < 675 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num at hlog ⊢; linarith
  exact (hrad.trans hρ).le

/-- **Certified exit probability bound (`sec:dispatch`)**: the probability of leaving the optimal
basis region under `N(x₀, Σ)` is strictly less than `10⁻⁹`. -/
theorem dispatch_exit_prob_lt :
    (localInputDist dispatchX0 dispatchSigma).real
      (basisRegion dispatchA dispatchB dispatchb dispatchB0 dispatchCard)ᶜ <
      (10 : ℝ) ^ (-9 : ℤ) := by
  have hle :
      (localInputDist dispatchX0 dispatchSigma).real
        (basisRegion dispatchA dispatchB dispatchb dispatchB0 dispatchCard)ᶜ ≤
      (nontrivialFacets dispatchA dispatchB dispatchB0 dispatchCard).card *
        (1 / 2 * Real.exp (-minFacetMargin dispatchSigma dispatchX0 dispatchA dispatchB dispatchb
          dispatchB0 dispatchCard dispatch_nontrivialFacets_nonempty ^ 2 / 2)) :=
    localInputDist_compl_basisRegion_le_half_mul_exp
      nondegenerateVertexOptimal_dispatch posDef_dispatchSigma dispatch_nontrivialFacets_nonempty
  rw [dispatch_nontrivialFacets_card] at hle
  have hρ := dispatch_minFacetMargin_mem_Ioo.1
  have hsq : (45 / 2 : ℝ) <
      minFacetMargin dispatchSigma dispatchX0 dispatchA dispatchB dispatchb dispatchB0
        dispatchCard dispatch_nontrivialFacets_nonempty ^ 2 / 2 := by nlinarith
  have hexp_lb : (10 : ℝ) ^ (9 : ℕ) < Real.exp (45 / 2 : ℝ) := by
    have hhalf : (13 / 8 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact h
    have h45 : (13 / 8 : ℝ) ^ 45 ≤ Real.exp (45 / 2 : ℝ) := by
      calc (13 / 8 : ℝ) ^ 45 ≤ Real.exp (1 / 2 : ℝ) ^ 45 := pow_le_pow_left₀ (by norm_num) hhalf 45
        _ = Real.exp (45 * (1 / 2 : ℝ)) := (Real.exp_nat_mul (1 / 2 : ℝ) 45).symm
        _ = Real.exp (45 / 2 : ℝ) := by norm_num
    exact lt_of_lt_of_le (by norm_num) h45
  have hexp_ub : Real.exp (-(minFacetMargin dispatchSigma dispatchX0 dispatchA dispatchB dispatchb
      dispatchB0 dispatchCard dispatch_nontrivialFacets_nonempty ^ 2) / 2) <
      (10 : ℝ) ^ (-9 : ℤ) := by
    rw [show -(minFacetMargin _ _ _ _ _ _ _ _ ^ 2) / 2 =
        -(minFacetMargin _ _ _ _ _ _ _ _ ^ 2 / 2) by ring, Real.exp_neg,
      show (10 : ℝ) ^ (-9 : ℤ) = ((10 : ℝ) ^ (9 : ℕ))⁻¹ by norm_num]
    exact inv_strictAnti₀ (by positivity) (hexp_lb.trans (Real.exp_lt_exp.mpr hsq))
  exact lt_of_le_of_lt hle (by simpa using hexp_ub)

private lemma sqrt_two_pi_bounds :
    (25066 / 10000 : ℝ) < Real.sqrt (2 * Real.pi) ∧
      Real.sqrt (2 * Real.pi) < (25067 / 10000 : ℝ) :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_d6],
    by rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d6]⟩

private lemma exp_neg_sq_half_add_lt {k : ℕ} (hk : k ≠ 0) {x t : ℝ} (ht1 : t < 1)
    (hx : -(x ^ 2 / 2) = -(k : ℝ) + t) :
    Real.exp (-(x ^ 2 / 2)) < (3678794412 / 10 ^ 10 : ℝ) ^ k * (1 - t)⁻¹ := by
  have hexp_t : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [show t = -(-t) by ring, Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-t)])
  have hgt1 : Real.exp (-1 : ℝ) < (3678794412 / 10 ^ 10 : ℝ) := by linarith [Real.exp_neg_one_lt_d9]
  have hexpk : Real.exp (-(k : ℝ)) < (3678794412 / 10 ^ 10 : ℝ) ^ k := by
    calc Real.exp (-(k : ℝ)) = Real.exp ((k : ℕ) * (-1 : ℝ)) := by congr 1; ring
      _ = Real.exp (-1 : ℝ) ^ k := Real.exp_nat_mul (-1 : ℝ) k
      _ < (3678794412 / 10 ^ 10 : ℝ) ^ k := pow_lt_pow_left₀ hgt1 (Real.exp_pos _).le hk
  rw [hx, Real.exp_add]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hexpk hexp_t (Real.exp_pos _).le (by positivity)

private lemma gaussianPDFReal_two_gt : (5398 / 100000 : ℝ) < gaussianPDFReal 0 1 2 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hlt1 : (36787944116 / 10 ^ 11 : ℝ) < Real.exp (-1 : ℝ) := by
    linarith [Real.exp_neg_one_gt_d9]
  have hexp2 : (36787944116 / 10 ^ 11 : ℝ) ^ 2 < Real.exp (-2 : ℝ) := by
    calc (36787944116 / 10 ^ 11 : ℝ) ^ 2 < Real.exp (-1 : ℝ) ^ 2 :=
          pow_lt_pow_left₀ hlt1 (by norm_num) two_ne_zero
      _ = Real.exp (2 * (-1 : ℝ)) := (Real.exp_nat_mul (-1 : ℝ) 2).symm
      _ = Real.exp (-2 : ℝ) := by norm_num
  have hinv : (25067 / 10000 : ℝ)⁻¹ < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) sqrt_two_pi_bounds.2
  have hmul := mul_lt_mul'' hinv hexp2 (by norm_num) (by norm_num)
  rw [show -((2 : ℝ) ^ 2 / 2) = -2 by norm_num]; exact lt_trans (by norm_num) hmul

private lemma gaussianPDFReal_lo_lt : gaussianPDFReal 0 1 (499 / 250 : ℝ) < 5443 / 100000 := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hexp_arg := exp_neg_sq_half_add_lt (k := 2) two_ne_zero (x := 499 / 250) (t := 999 / 125000)
    (by norm_num) (by norm_num)
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ < (25066 / 10000 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) sqrt_two_pi_bounds.1
  exact (mul_lt_mul'' hinv hexp_arg (by positivity) (Real.exp_pos _).le).trans (by norm_num)

private lemma cf6_two_gt : (210 / 499 : ℝ) < millsRatio 2 := by
  have h := cf6_lt_millsRatio 2; norm_num at h; exact h

/-- **Certified closed-form violation rate (`eq:dispatch-cert`)**:
`Φ(-d^*_Σ(x₀)) ∈ (0.0227, 0.0232)` (`≈ 0.0229`, matching the paper's `0.023`). -/
theorem dispatch_stdNormalCDF_mem_Ioo :
    stdNormalCDF (-mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) ∈
      Set.Ioo (227 / 10000 : ℝ) (232 / 10000) := by
  have hα := dispatch_mahalanobisSignedDist_mem_Ioo
  rw [stdNormalCDF_neg_eq_gaussianQ]
  refine ⟨?_, ?_⟩
  · have hq_gt : gaussianQ 2 < gaussianQ (mahalanobisSignedDist dispatchSigma dispatchX0
        dispatcha dispatchb0) := strictAnti_gaussianQ (by linarith [hα.2])
    have hq2 : (210 / 499 : ℝ) * (5398 / 100000 : ℝ) < gaussianQ 2 := by
      rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
      exact mul_lt_mul'' cf6_two_gt gaussianPDFReal_two_gt (by norm_num) (by norm_num)
    exact (by norm_num : (227 / 10000 : ℝ) < (210 / 499) * (5398 / 100000)).trans (hq2.trans hq_gt)
  · have hq_lt : gaussianQ (mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) <
        gaussianQ (499 / 250 : ℝ) := strictAnti_gaussianQ (by linarith [hα.1])
    have hsw := gaussianQ_lt_szarekWerner (by norm_num : (-1 : ℝ) < 499 / 250)
    have hrad : (346 / 100 : ℝ) < Real.sqrt ((499 / 250 : ℝ) ^ 2 + 8) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hdiv : 4 * gaussianPDFReal 0 1 (499 / 250 : ℝ) /
        (3 * (499 / 250 : ℝ) + Real.sqrt ((499 / 250 : ℝ) ^ 2 + 8)) <
        4 * (5443 / 100000 : ℝ) / (9448 / 1000 : ℝ) := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      have hpos : 0 < 4 * gaussianPDFReal 0 1 (499 / 250 : ℝ) :=
        mul_pos (by norm_num) (gaussianPDFReal_pos 0 1 _ one_ne_zero)
      have hpdf := gaussianPDFReal_lo_lt; nlinarith
    exact hq_lt.trans (hsw.trans (hdiv.trans (by norm_num)))

/-- **Certified approximation of the true economic-dispatch local violation rate (`prop:local-rate`,
`eq:dispatch-cert`)**: `|ν_local - Φ(-d^*_Σ(x₀))| ≤ 10⁻⁸`. -/
theorem dispatch_violationRate_approx :
    |violationRate (localInputDist dispatchX0 dispatchSigma)
          (linearViolationSet dispatchEmissions dispatchGamma
            (lpOptimalSol dispatchA dispatchCost ∘ affinePredictor dispatchB dispatchb)) -
        stdNormalCDF (-mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0)| ≤
      (10 : ℝ) ^ (-8 : ℤ) :=
  local_violation_rate_approx nondegenerateVertexOptimal_dispatch posDef_dispatchSigma
    ⟨by norm_num, by norm_num⟩ dispatch_smallPerturbationCondition
    dispatchEmissions dispatchGamma dispatch_violationHalfspaceNormal_ne_zero

/-- **Certified bracket on the true economic-dispatch local violation rate**:
`ν_local ∈ (0.0226, 0.0233)` (matching the `2.3%` compliance risk reported in `sec:dispatch`). -/
theorem dispatch_violationRate_mem_Ioo :
    violationRate (localInputDist dispatchX0 dispatchSigma)
      (linearViolationSet dispatchEmissions dispatchGamma
        (lpOptimalSol dispatchA dispatchCost ∘ affinePredictor dispatchB dispatchb)) ∈
      Set.Ioo (226 / 10000 : ℝ) (233 / 10000) := by
  have happ := dispatch_violationRate_approx; have hcdf := dispatch_stdNormalCDF_mem_Ioo
  rw [abs_sub_le_iff] at happ
  rw [show (10 : ℝ) ^ (-8 : ℤ) = 1 / 100000000 by norm_num] at happ
  exact ⟨by linarith [hcdf.1, happ.2], by linarith [hcdf.2, happ.1]⟩

/-- **Certified direct-sampler total-variation bound (`prop:local-sampler`, `sec:dispatch`)**:
for any measurable LP optimal selector `z` optimal on `basisRegion`, `tvDist` between
`directSamplerLaw` and the true conditional violation law `violationDistribution` is at most
`2 * 10⁻⁸ / (1 - 10⁻⁸)`. -/
theorem dispatch_directSampler_tvDist_le {z : EuclideanSpace ℝ (Fin 2) → Fin 5 → ℝ}
    (hz : ∀ x ∈ basisRegion dispatchA dispatchB dispatchb dispatchB0 dispatchCard,
      lpPrimalOptimal dispatchA (affinePredictor dispatchB dispatchb x) dispatchCost (z x))
    (hS : MeasurableSet (linearViolationSet dispatchEmissions dispatchGamma z)) :
    tvDist (directSamplerLaw dispatchX0 dispatchSigma dispatcha dispatchb0)
        (violationDistribution (localInputDist dispatchX0 dispatchSigma)
          (linearViolationSet dispatchEmissions dispatchGamma z)) ≤
      2 * (10 : ℝ) ^ (-8 : ℤ) / (1 - (10 : ℝ) ^ (-8 : ℤ)) := by
  have hgap :
      2 * Real.log (((nontrivialFacets dispatchA dispatchB dispatchB0 dispatchCard).card : ℝ) /
        (10 : ℝ) ^ (-8 : ℤ)) ≤
      minFacetMargin dispatchSigma dispatchX0 dispatchA dispatchB dispatchb dispatchB0 dispatchCard
          dispatch_nontrivialFacets_nonempty ^ 2 -
        mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0 ^ 2 := by
    rw [dispatch_nontrivialFacets_card]
    have hlog := log_two_div_ten_neg_eight_lt; have hρ := dispatch_minFacetMargin_mem_Ioo
    have hα := dispatch_mahalanobisSignedDist_mem_Ioo
    norm_num at hlog ⊢; nlinarith [hρ.1, hα.1, hα.2]
  exact (directSamplerLaw_tvDist_le_of_sq_margin_gap nondegenerateVertexOptimal_dispatch
    posDef_dispatchSigma dispatch_nontrivialFacets_nonempty dispatchEmissions dispatchGamma
    dispatch_violationHalfspaceNormal_ne_zero ⟨by norm_num, by norm_num⟩ hgap hz hS).2

end CertifiedRate

/-! ### 4. Certified Conditional Moments, Severity, and Attribution (`cor:statistics`) -/

section CertifiedAudit

/-- Certified bracket on the inverse Mills ratio `λ(d^*_Σ(x₀)) ∈ (2.360, 2.377)`. -/
theorem dispatch_invMillsRatio_mem_Ioo :
    invMillsRatio (mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) ∈
      Set.Ioo (1180 / 500 : ℝ) (499 / 210) := by
  have hα := dispatch_mahalanobisSignedDist_mem_Ioo
  rw [invMillsRatio_eq_inv_millsRatio]
  refine ⟨?_, ?_⟩
  · have hm_lt : millsRatio (mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) <
        millsRatio (499 / 250 : ℝ) := strictAnti_millsRatio (by linarith [hα.1])
    have hsw := millsRatio_lt_szarekWerner (by norm_num : (-1 : ℝ) < 499 / 250)
    have hrad : (346 / 100 : ℝ) < Real.sqrt ((499 / 250 : ℝ) ^ 2 + 8) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hm_ub : millsRatio (mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) <
        (1180 / 500 : ℝ)⁻¹ :=
      hm_lt.trans (hsw.trans ((div_lt_iff₀ (by linarith)).mpr (by linarith)))
    have hinv := inv_strictAnti₀ (millsRatio_pos _) hm_ub
    rwa [inv_inv] at hinv
  · have hm_gt : millsRatio 2 <
        millsRatio (mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) :=
      strictAnti_millsRatio (by linarith [hα.2])
    rw [show (499 / 210 : ℝ) = (210 / 499 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) (cf6_two_gt.trans hm_gt)

private lemma dispatchSigma_mulVec_normal :
    dispatchSigma.toEuclideanLin (WithLp.toLp 2 ![(66 : ℝ), -22]) =
      WithLp.toLp 2 ![737 / 500, 11 / 125] := by
  ext i; fin_cases i <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      dispatchSigma_apply] <;> norm_num

/-- **Certified typical violating forecast shifts (`sec:dispatch`, `eq:cond-mean`)**:
conditioned on a violation, the load shift is in `(0.35, 0.37)` (paper: `+0.36`) and the renewable
shift is in `(0.020, 0.023)` (paper: `+0.02`, giving renewable mean `∈ (0.520, 0.523)`). -/
theorem dispatch_condMean_shift_mem_Ioo :
    let μ := ∫ x, x ∂(localInputDist dispatchX0 dispatchSigma)[|{x | dispatchb0 ≤ ⟪dispatcha, x⟫}]
    (μ - dispatchX0).ofLp 0 ∈ Set.Ioo (35 / 100 : ℝ) (37 / 100) ∧
      (μ - dispatchX0).ofLp 1 ∈ Set.Ioo (20 / 1000 : ℝ) (23 / 1000) := by
  intro μ
  have hmean := integral_id_condHalfspace dispatchX0 posDef_dispatchSigma
    dispatch_violationHalfspaceNormal_ne_zero dispatchb0
  have hsub : μ - dispatchX0 =
      (invMillsRatio (mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) /
        mahalanobisStdDev dispatchSigma dispatcha) • dispatchSigma.toEuclideanLin dispatcha := by
    dsimp only [μ]; rw [hmean, add_sub_cancel_left]
  have hSa : dispatchSigma.toEuclideanLin dispatcha = WithLp.toLp 2 ![737 / 500, 11 / 125] := by
    rw [dispatch_violationHalfspaceNormal, dispatchSigma_mulVec_normal]
  have hlam := dispatch_invMillsRatio_mem_Ioo; have hs := dispatch_mahalanobisStdDev_mem_Ioo
  have hs_pos : 0 < mahalanobisStdDev dispatchSigma dispatcha := by linarith [hs.1]
  have hrat_lo : (1180 / 500 : ℝ) / (97647 / 10000) <
      invMillsRatio (mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) /
        mahalanobisStdDev dispatchSigma dispatcha :=
    (div_lt_div_iff₀ (by norm_num) hs_pos).mpr (by nlinarith [hlam.1, hs.2])
  have hrat_hi :
      invMillsRatio (mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) /
          mahalanobisStdDev dispatchSigma dispatcha < (499 / 210 : ℝ) / (97646 / 10000) :=
    (div_lt_div_iff₀ hs_pos (by norm_num)).mpr (by nlinarith [hlam.2, hs.1])
  rw [hsub, hSa]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> linarith

/-- Certified renewable-feature conditional expectation `𝔼[X_(2) | viol] ∈ (0.520, 0.523)`
(matching `0.52` in `sec:dispatch`). -/
theorem dispatch_condMean_renewable_mem_Ioo :
    (∫ x, x ∂(localInputDist dispatchX0 dispatchSigma)[|{x | dispatchb0 ≤ ⟪dispatcha, x⟫}]).ofLp 1 ∈
      Set.Ioo (520 / 1000 : ℝ) (523 / 1000) := by
  have hsh := dispatch_condMean_shift_mem_Ioo.2
  have hsub : ∀ v : EuclideanSpace ℝ (Fin 2), (v - dispatchX0).ofLp 1 = v.ofLp 1 - 1 / 2 := by
    intro v; change v.ofLp 1 - dispatchX0.ofLp 1 = _; simp [dispatchX0_ofLp]
  rw [hsub] at hsh; exact ⟨by linarith [hsh.1], by linarith [hsh.2]⟩

/-- **Certified expected violation severity (`sec:dispatch`, `eq:severity`)**:
`𝔼[w ⬝ᵥ (C₀ X + d₀) - γ | viol] ∈ (3.5, 3.8)` tCO₂ (matching `3.6` tCO₂ in `sec:dispatch`). -/
theorem dispatch_expectedSeverity_mem_Ioo :
    ∫ x, (dispatchEmissions ⬝ᵥ (dispatchC0 *ᵥ x.ofLp + dispatchd0) - dispatchGamma)
        ∂(localInputDist dispatchX0 dispatchSigma)[|{x | dispatchb0 ≤ ⟪dispatcha, x⟫}] ∈
      Set.Ioo (35 / 10 : ℝ) (38 / 10) := by
  rw [dispatcha_def, dispatchb0_def,
    integral_linear_severity_condHalfspace dispatchC0 dispatchd0 dispatchEmissions dispatchGamma
      dispatchX0 posDef_dispatchSigma dispatch_violationHalfspaceNormal_ne_zero]
  have hs := dispatch_mahalanobisStdDev_mem_Ioo; have hα := dispatch_mahalanobisSignedDist_mem_Ioo
  have hlam := dispatch_invMillsRatio_mem_Ioo
  have hdiff_lo : (1180 / 500 : ℝ) - 1998 / 1000 <
      invMillsRatio (mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) -
        mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0 := by
    linarith [hlam.1, hα.2]
  have hdiff_hi :
      invMillsRatio (mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) -
          mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0 <
        (499 / 210 : ℝ) - 1996 / 1000 := by
    linarith [hlam.2, hα.1]
  rw [← dispatcha_def, ← dispatchb0_def]
  exact ⟨by nlinarith [hs.1, hdiff_lo], by nlinarith [hs.2, hdiff_hi]⟩

/-- **Exact feature-attribution ratio (`sec:dispatch`, `eq:sensitivity`)**: the load-feature rate
sensitivity is exactly `-3` times the renewable-feature sensitivity (`|∂ν/∂x₀| = 3 |∂ν/∂x₁|`). -/
theorem dispatch_gradient_ratio :
    (∇ (localRateClosedForm dispatchSigma dispatcha dispatchb0) dispatchX0).ofLp 0 =
      -3 * (∇ (localRateClosedForm dispatchSigma dispatcha dispatchb0) dispatchX0).ofLp 1 := by
  rw [gradient_localRateClosedForm, dispatch_violationHalfspaceNormal]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; ring

/-- Certified load-feature sensitivity magnitude `∂ν/∂x₀ ∈ (0.36, 0.38)` (matching `fig:dispatch`
panel (c)). -/
theorem dispatch_gradient_load_mem_Ioo :
    (∇ (localRateClosedForm dispatchSigma dispatcha dispatchb0) dispatchX0).ofLp 0 ∈
      Set.Ioo (36 / 100 : ℝ) (38 / 100) := by
  rw [gradient_localRateClosedForm]
  have hα := dispatch_mahalanobisSignedDist_mem_Ioo; have hs := dispatch_mahalanobisStdDev_mem_Ioo
  have hφ_gt : (5398 / 100000 : ℝ) < gaussianPDFReal 0 1
      (mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) := by
    refine gaussianPDFReal_two_gt.trans ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [hα.1, hα.2])) (by positivity)
  have hφ_lt :
      gaussianPDFReal 0 1
          (mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0) <
        5443 / 100000 := by
    refine lt_trans ?_ gaussianPDFReal_lo_lt
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [hα.1, hα.2])) (by positivity)
  have hs_pos : 0 < mahalanobisStdDev dispatchSigma dispatcha := by linarith [hs.1]
  have ha0 : dispatcha.ofLp 0 = 66 := by rw [dispatch_violationHalfspaceNormal]; simp
  simp only [PiLp.smul_apply, smul_eq_mul, ha0]
  exact ⟨by rw [div_mul_eq_mul_div, lt_div_iff₀ hs_pos]; nlinarith [hs.2, hφ_gt],
    by rw [div_mul_eq_mul_div, div_lt_iff₀ hs_pos]; nlinarith [hs.1, hφ_lt]⟩

end CertifiedAudit

/-! ### 5. Non-Vacuity, Sign-Typo Counterexample, and Multi-Region Overstatement -/

section NonvacuityAndMultiRegion

/-- **Joint intended-domain non-vacuity witness**: the 5-generator economic-dispatch pipeline
simultaneously satisfies every hypothesis of the local geometry, local violation rate, direct
sampler, and closed-form statistics theorems (`IsNondegenerateVertexOptimal`, `PosDef`, `a ≠ 0`,
`nontrivialFacets.Nonempty` with `card = 2`, `SmallPerturbationCondition` at `ε₀ = 10⁻⁸`,
`0 < ν_local < 1 / 2`, and `d^*_Σ < ρ_min`). -/
theorem dispatch_joint_nonvacuity :
    IsNondegenerateVertexOptimal dispatchA
        (affinePredictor dispatchB dispatchb dispatchX0) dispatchCost dispatchZ0 ∧
      dispatchSigma.PosDef ∧
      dispatcha ≠ 0 ∧
      (nontrivialFacets dispatchA dispatchB dispatchB0 dispatchCard).card = 2 ∧
      SmallPerturbationCondition dispatchSigma dispatchX0 dispatchA dispatchB dispatchb
        dispatchB0 dispatchCard ((10 : ℝ) ^ (-8 : ℤ)) ∧
      0 < violationRate (localInputDist dispatchX0 dispatchSigma)
        (linearViolationSet dispatchEmissions dispatchGamma
          (lpOptimalSol dispatchA dispatchCost ∘ affinePredictor dispatchB dispatchb)) ∧
      violationRate (localInputDist dispatchX0 dispatchSigma)
        (linearViolationSet dispatchEmissions dispatchGamma
          (lpOptimalSol dispatchA dispatchCost ∘ affinePredictor dispatchB dispatchb)) < 1 / 2 ∧
      mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0 <
        minFacetMargin dispatchSigma dispatchX0 dispatchA dispatchB dispatchb dispatchB0
          dispatchCard dispatch_nontrivialFacets_nonempty := by
  have hν := dispatch_violationRate_mem_Ioo
  have hα := dispatch_mahalanobisSignedDist_mem_Ioo
  have hρ := dispatch_minFacetMargin_mem_Ioo
  exact ⟨nondegenerateVertexOptimal_dispatch, posDef_dispatchSigma,
    dispatch_violationHalfspaceNormal_ne_zero, dispatch_nontrivialFacets_card,
    dispatch_smallPerturbationCondition, by linarith [hν.1], by linarith [hν.2],
    by linarith [hα.2, hρ.1]⟩

/-- **Genuine-carrier counterexample to the Section 5.4 prose sign typo (`main.tex` line 548)**:
on the deployed 5-generator economic-dispatch pipeline (satisfying
`nondegenerateVertexOptimal_dispatch`, `posDef_dispatchSigma`, and
`dispatch_smallPerturbationCondition`), at `x = dispatchX0` we have
`-d^*_Σ(x₀) ≤ (⟪a, x₀⟫ - ⟪a, x₀⟫) / √(aᵀ Σ a)` (since `-d^*_Σ(x₀) < 0`), whereas `¬ (b₀ ≤ ⟪a, x₀⟫)`
(since `55 < 74.5`), showing that the equivalence `(T - aᵀ x₀)/s ≥ -d^*_Σ(x₀) ↔ T ≥ b₀` fails and
must instead use `+d^*_Σ(x₀)` as in `mahalanobisSignedDist_le_iff`. -/
theorem dispatch_negSignedDist_sign_counterexample :
    -mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0 ≤
        (⟪dispatcha, dispatchX0⟫ - ⟪dispatcha, dispatchX0⟫) /
          mahalanobisStdDev dispatchSigma dispatcha ∧
      ¬ (dispatchb0 ≤ ⟪dispatcha, dispatchX0⟫) := by
  have hα := dispatch_mahalanobisSignedDist_mem_Ioo
  have hinner : ⟪dispatcha, dispatchX0⟫ = 55 := by
    rw [dispatch_violationHalfspaceNormal]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      dispatchX0_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  refine ⟨?_, ?_⟩
  · rw [sub_self, zero_div]; linarith [hα.1]
  · rw [hinner, dispatch_violationHalfspaceOffset]; norm_num

/-- Tight-headroom capacity vector reducing G5's capacity from `260` MW to `142.5 = 285 / 2` MW
while keeping `z₀ = (200, 180, 0, 0, 120)` strictly interior to its active basis
(`sec:discussion`, multi-region overstatement example). -/
def tightDispatchCap : Fin 5 → ℝ := ![200, 180, 150, 120, 285 / 2]

lemma tightDispatchCap_def : tightDispatchCap = ![200, 180, 150, 120, 285 / 2] := by rfl

@[simp, grind =]
lemma tightDispatchCap_apply (i : Fin 5) :
    tightDispatchCap i = ![200, 180, 150, 120, 285 / 2] i := by rfl

private lemma tightDispatchCap_spec :
    tightDispatchCap 0 = 200 ∧ tightDispatchCap 1 = 180 ∧ 0 < tightDispatchCap 2 ∧
      0 < tightDispatchCap 3 ∧ 120 < tightDispatchCap 4 := by
  refine ⟨by norm_num [tightDispatchCap_apply], by norm_num [tightDispatchCap_apply],
    by norm_num [tightDispatchCap_apply], by norm_num [tightDispatchCap_apply],
    by norm_num [tightDispatchCap_apply]⟩

/-- Under `tightDispatchCap`, `dispatchZ0` remains the unique non-degenerate vertex optimal
solution at `dispatchX0`. -/
theorem nondegenerateVertexOptimal_tightDispatch :
    IsNondegenerateVertexOptimal dispatchA
      (affinePredictor dispatchB (dispatchIntercept tightDispatchCap) dispatchX0)
      dispatchCost dispatchZ0 :=
  (nondegenerateVertexOptimal_dispatch_of_cap tightDispatchCap_spec.1 tightDispatchCap_spec.2.1
    tightDispatchCap_spec.2.2.1 tightDispatchCap_spec.2.2.2.1 tightDispatchCap_spec.2.2.2.2).1

private lemma tightDispatch_emissions_lt_gamma_of_demand_lt {x : EuclideanSpace ℝ (Fin 2)}
    (hD_lt : dispatchDemandFn x < 3800 / 7) {z : Fin 5 → ℝ}
    (hz : lpPrimalOptimal dispatchA
      (affinePredictor dispatchB (dispatchIntercept tightDispatchCap) x) dispatchCost z) :
    dispatchEmissions ⬝ᵥ z < dispatchGamma := by
  obtain ⟨hsum, hbox⟩ := (lpPrimalFeasible_dispatch_iff tightDispatchCap x z).mp hz.1
  by_cases hD0 : dispatchDemandFn x ≤ 0
  · have h0_feas : lpPrimalFeasible dispatchA
        (affinePredictor dispatchB (dispatchIntercept tightDispatchCap) x) 0 := by
      rw [lpPrimalFeasible_dispatch_iff]
      refine ⟨by simpa using hD0, fun i ↦ ⟨le_rfl, ?_⟩⟩
      fin_cases i <;> norm_num [tightDispatchCap_apply]
    have hcost0 : dispatchCost ⬝ᵥ z ≤ 0 := by simpa using hz.2 0 h0_feas
    have hz0 : ∀ i : Fin 5, z i = 0 := fun i ↦ by
      by_contra hne
      have hsum_pos : 0 < dispatchCost ⬝ᵥ z :=
        Finset.sum_pos' (fun j _ ↦ mul_nonneg (dispatchCost_pos j).le (hbox j).1)
          ⟨i, Finset.mem_univ i,
            mul_pos (dispatchCost_pos i) (lt_of_le_of_ne (hbox i).1 (Ne.symm hne))⟩
      linarith
    have he0 : dispatchEmissions ⬝ᵥ z = 0 := by simp [dotProduct, hz0]
    rw [he0, dispatchGamma_def]; norm_num
  · push Not at hD0
    have heq : ∑ i : Fin 5, z i = dispatchDemandFn x :=
      ((isDispatchEqOptimal_iff_lpPrimalOptimal hD0.le z).mpr hz).1.1
    have hident : dispatchEmissions ⬝ᵥ z =
        (7 / 20 : ℝ) * (∑ i : Fin 5, z i) + (3 / 5 : ℝ) * z 0 + (1 / 2 : ℝ) * z 1 +
          (1 / 5 : ℝ) * z 4 - (3 / 10 : ℝ) * z 3 := by
      simp [dotProduct, Fin.sum_univ_five, dispatchEmissions_apply]; ring
    have hz0 : z 0 ≤ 200 := by simpa [tightDispatchCap_apply] using (hbox 0).2
    have hz1 : z 1 ≤ 180 := by simpa [tightDispatchCap_apply] using (hbox 1).2
    have hz3 : 0 ≤ z 3 := (hbox 3).1
    have hz4 : z 4 ≤ 285 / 2 := by simpa [tightDispatchCap_apply] using (hbox 4).2
    rw [hident, heq, dispatchGamma_def]; linarith

private lemma tightDispatch_exists_optimal {x : EuclideanSpace ℝ (Fin 2)}
    (hD_lt : dispatchDemandFn x < 3800 / 7) :
    ∃ z, lpPrimalOptimal dispatchA
      (affinePredictor dispatchB (dispatchIntercept tightDispatchCap) x) dispatchCost z := by
  let S : Set (Fin 5 → ℝ) :=
    {z | lpPrimalFeasible dispatchA
      (affinePredictor dispatchB (dispatchIntercept tightDispatchCap) x) z}
  have hS_ne : S.Nonempty := by
    refine ⟨tightDispatchCap, (lpPrimalFeasible_dispatch_iff tightDispatchCap x _).mpr ⟨?_, ?_⟩⟩
    · simp only [Fin.sum_univ_five, tightDispatchCap_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; linarith
    · intro i; fin_cases i <;> norm_num [tightDispatchCap_apply]
  have hS_closed : IsClosed S := by
    have heq : S = {z | dispatchDemandFn x ≤ ∑ i : Fin 5, z i} ∩
        ⋂ i : Fin 5, {z | 0 ≤ z i} ∩ {z | z i ≤ tightDispatchCap i} := by
      ext z; simp only [S, mem_ofPred_eq, lpPrimalFeasible_dispatch_iff, mem_inter_iff, mem_iInter]
    rw [heq]
    have hsum_cont : Continuous fun z : Fin 5 → ℝ ↦ ∑ i : Fin 5, z i := by fun_prop
    exact (isClosed_le continuous_const hsum_cont).inter <| isClosed_iInter fun i ↦
      (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun i ↦ isCompact_Icc).of_isClosed_subset hS_closed
      fun z hz i _ ↦ ((lpPrimalFeasible_dispatch_iff tightDispatchCap x z).mp hz).2 i
  have hcont : Continuous fun z : Fin 5 → ℝ ↦ dispatchCost ⬝ᵥ z := by
    change Continuous fun z : Fin 5 → ℝ ↦ ∑ i : Fin 5, dispatchCost i * z i; fun_prop
  obtain ⟨z_min, hz_mem, hz_min⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
  exact ⟨z_min, lpPrimalOptimal_iff.mpr ⟨hz_mem, fun z' hz' ↦ hz_min hz'⟩⟩

private lemma gaussianQ_tightDispatch_lt :
    gaussianQ ((300 / 7 : ℝ) / Real.sqrt (1576 / 5)) < 85 / 10000 := by
  have ⟨_, hsqrt_hi⟩ := sqrt_demand_var_bounds
  have hq1 : gaussianQ ((300 / 7 : ℝ) / Real.sqrt (1576 / 5)) < gaussianQ (241 / 100 : ℝ) :=
    strictAnti_gaussianQ ((lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr (by linarith))
  have hsw := gaussianQ_lt_szarekWerner (by norm_num : (-1 : ℝ) < 241 / 100)
  have hpdf_lt : gaussianPDFReal 0 1 (241 / 100 : ℝ) < 22 / 1000 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp_arg := exp_neg_sq_half_add_lt (k := 3) (by norm_num) (x := 241 / 100)
      (t := 1919 / 20000) (by norm_num) (by norm_num)
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ < (25066 / 10000 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) sqrt_two_pi_bounds.1
    exact (mul_lt_mul'' hinv hexp_arg (by positivity) (Real.exp_pos _).le).trans (by norm_num)
  have hrad : (371 / 100 : ℝ) < Real.sqrt ((241 / 100 : ℝ) ^ 2 + 8) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hdiv : 4 * gaussianPDFReal 0 1 (241 / 100 : ℝ) /
      (3 * (241 / 100 : ℝ) + Real.sqrt ((241 / 100 : ℝ) ^ 2 + 8)) <
      4 * (22 / 1000 : ℝ) / (3 * (241 / 100 : ℝ) + 371 / 100) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    have hpos : 0 < 4 * gaussianPDFReal 0 1 (241 / 100 : ℝ) :=
      mul_pos (by norm_num) (gaussianPDFReal_pos 0 1 _ one_ne_zero)
    nlinarith
  exact hq1.trans (hsw.trans (hdiv.trans (by norm_num)))

/-- **Multi-region overstatement counterexample (`sec:discussion`)**: when G5's headroom is
tightened to `142.5` MW (`tightDispatchCap`), the active-basis affine piece and single-region
closed form remain identical (`Φ(-d^*_Σ) > 0.0227`), while `ρ_min < d^*_Σ` (G5 hits its cap before
emissions reach `γ`, switching to cleaner G3) and the true violation rate drops below `0.0085` —
a more than twofold (nearly threefold) overstatement by the single-region certificate. -/
theorem tightDispatch_overstatement :
    let B₀ := activeConstraints dispatchA
      (affinePredictor dispatchB (dispatchIntercept tightDispatchCap) dispatchX0) dispatchZ0
    let hcard := nondegenerateVertexOptimal_tightDispatch.activeConstraints_card_eq
    let a := violationHalfspaceNormal (affineCoeffMatrix dispatchA dispatchB B₀ hcard)
      dispatchEmissions
    let b₀ := violationHalfspaceOffset dispatchEmissions
      (affineOffsetVec dispatchA (dispatchIntercept tightDispatchCap) B₀ hcard) dispatchGamma
    let ν_true := violationRate (localInputDist dispatchX0 dispatchSigma)
      (linearViolationSet dispatchEmissions dispatchGamma
        (lpOptimalSol dispatchA dispatchCost ∘
          affinePredictor dispatchB (dispatchIntercept tightDispatchCap)))
    let ν_single := stdNormalCDF (-mahalanobisSignedDist dispatchSigma dispatchX0 a b₀)
    (∃ hne : (nontrivialFacets dispatchA dispatchB B₀ hcard).Nonempty,
      minFacetMargin dispatchSigma dispatchX0 dispatchA dispatchB
        (dispatchIntercept tightDispatchCap) B₀ hcard hne <
          mahalanobisSignedDist dispatchSigma dispatchX0 a b₀) ∧
      ν_true < 85 / 10000 ∧ (227 / 10000 : ℝ) < ν_single ∧ 2 * ν_true < ν_single := by
  intro B₀ hcard a b₀ ν_true ν_single
  have htc := tightDispatchCap_spec
  have hact_eq := (nondegenerateVertexOptimal_dispatch_of_cap htc.1 htc.2.1 htc.2.2.1
    htc.2.2.2.1 htc.2.2.2.2).2
  have hfv := dispatch_facet_values htc.1 htc.2.1 htc.2.2.1 htc.2.2.2.1 htc.2.2.2.2
  have haff_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      affineCoeffMatrix dispatchA dispatchB B₀ hcard *ᵥ x.ofLp +
        affineOffsetVec dispatchA (dispatchIntercept tightDispatchCap) B₀ hcard =
          ![200, 180, 0, 0, dispatchDemandFn x - 380] := fun x ↦ by
    rw [← basicSolution_affinePredictor_eq]
    exact basicSolution_dispatch_of_cap htc.1 htc.2.1 htc.2.2.1 htc.2.2.2.1 htc.2.2.2.2 x
  have hd0_eq : affineOffsetVec dispatchA (dispatchIntercept tightDispatchCap) B₀ hcard =
      ![200, 180, 0, 0, 20] := by
    have h0 := haff_eq 0
    rw [show (0 : EuclideanSpace ℝ (Fin 2)).ofLp = 0 from rfl, Matrix.mulVec_zero, zero_add] at h0
    rw [h0]; ext i; fin_cases i <;> simp [dispatchDemandFn_def]; norm_num
  have ha_eq : a = WithLp.toLp 2 ![66, -22] := by
    refine euclid2_eq_of_inner fun x ↦ ?_
    have hm := linear_violation_margin_eq_inner_sub (affineCoeffMatrix dispatchA dispatchB B₀ hcard)
      (affineOffsetVec dispatchA (dispatchIntercept tightDispatchCap) B₀ hcard)
      dispatchEmissions dispatchGamma x
    rw [haff_eq x, violationHalfspaceOffset_def, hd0_eq] at hm
    simp only [dotProduct, Fin.sum_univ_five, dispatchEmissions_apply, dispatchDemandFn_def,
      dispatchGamma_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hm
    have hrhs : ⟪WithLp.toLp 2 ![(66 : ℝ), -22], x⟫ = 66 * x.ofLp 0 - 22 * x.ofLp 1 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    rw [hrhs]; change _ = ⟪a, x⟫ - _ at hm; linarith
  have hb0_eq : b₀ = 149 / 2 := by
    dsimp only [b₀]; rw [violationHalfspaceOffset_def, hd0_eq, dispatchGamma_def]
    norm_num [dotProduct, Fin.sum_univ_five, dispatchEmissions_apply]
  have hα_eq : mahalanobisSignedDist dispatchSigma dispatchX0 a b₀ =
      mahalanobisSignedDist dispatchSigma dispatchX0 dispatcha dispatchb0 := by
    rw [ha_eq, hb0_eq, dispatch_violationHalfspaceNormal, dispatch_violationHalfspaceOffset]
  have hν_single_gt : (227 / 10000 : ℝ) < ν_single := by
    dsimp only [ν_single]; rw [hα_eq]; exact dispatch_stdNormalCDF_mem_Ioo.1
  have h10_not : (10 : Fin 11) ∉ B₀ := by dsimp only [B₀]; rw [hact_eq, dispatchBasis_def]; decide
  let j10 : nonbasicIdx B₀ := ⟨10, h10_not⟩
  have hj10_mem : j10 ∈ nontrivialFacets dispatchA dispatchB B₀ hcard := by
    rw [mem_nontrivialFacets_iff, ((hfv j10).2.1 rfl).1]; intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0; norm_num at this
  have hne : (nontrivialFacets dispatchA dispatchB B₀ hcard).Nonempty := ⟨j10, hj10_mem⟩
  have hρ_lt : minFacetMargin dispatchSigma dispatchX0 dispatchA dispatchB
      (dispatchIntercept tightDispatchCap) B₀ hcard hne <
      mahalanobisSignedDist dispatchSigma dispatchX0 a b₀ := by
    have hρ10 : mahalanobisMargin dispatchSigma dispatchX0
        (facetNormal dispatchA dispatchB B₀ hcard j10)
        (facetOffset dispatchA (dispatchIntercept tightDispatchCap) B₀ hcard j10) =
        (45 / 2 : ℝ) / Real.sqrt (1576 / 5) := by
      rw [mahalanobisMargin_def, ((hfv j10).2.1 rfl).1, ((hfv j10).2.1 rfl).2,
        mahalanobisStdDev_def, inner_sigma_demand_grad]
      congr 1; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        dispatchX0_ofLp, tightDispatchCap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.cons_val_fin_one]; norm_num
    have ⟨hsqrt_lo, _⟩ := sqrt_demand_var_bounds
    have h10_lt : (45 / 2 : ℝ) / Real.sqrt (1576 / 5) < 1996 / 1000 :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have hα_lo : (1996 / 1000 : ℝ) < mahalanobisSignedDist dispatchSigma dispatchX0 a b₀ := by
      rw [hα_eq]; exact dispatch_mahalanobisSignedDist_mem_Ioo.1
    exact ((minFacetMargin_le _ _ _ _ _ _ _ _ hj10_mem).trans_eq hρ10).trans_lt (h10_lt.trans hα_lo)
  have hsub : linearViolationSet dispatchEmissions dispatchGamma
      (lpOptimalSol dispatchA dispatchCost ∘
        affinePredictor dispatchB (dispatchIntercept tightDispatchCap)) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | (1000 / 7 : ℝ) ≤ ⟪WithLp.toLp 2 ![(120 : ℝ), -40], x⟫} := by
    intro x hx; rw [mem_linearViolationSet_iff, Function.comp_apply] at hx; rw [Set.mem_ofPred_eq]
    have hinner_D : ⟪WithLp.toLp 2 ![(120 : ℝ), -40], x⟫ = dispatchDemandFn x - 400 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        dispatchDemandFn_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hinner_D]; by_contra hlt; push Not at hlt
    have hD_lt : dispatchDemandFn x < 3800 / 7 := by linarith
    have hlt_gam := tightDispatch_emissions_lt_gamma_of_demand_lt hD_lt
      (lpOptimalSol_spec (tightDispatch_exists_optimal hD_lt))
    linarith
  have hν_le_Q : ν_true ≤ gaussianQ ((300 / 7 : ℝ) / Real.sqrt (1576 / 5)) := by
    dsimp only [ν_true]; rw [violationRate_eq_measureReal]
    have hmono := measureReal_mono (μ := localInputDist dispatchX0 dispatchSigma) hsub
    have hn_ne : WithLp.toLp 2 ![(120 : ℝ), -40] ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
      intro h0; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0; norm_num at this
    rw [localInputDist_real_halfspace_ge_eq_gaussianQ
      dispatchX0 posDef_dispatchSigma hn_ne] at hmono
    refine hmono.trans_eq ?_; congr 1
    rw [mahalanobisSignedDist_def, mahalanobisStdDev_def, inner_sigma_demand_grad]; congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      dispatchX0_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  exact ⟨⟨hne, hρ_lt⟩, hν_le_Q.trans_lt gaussianQ_tightDispatch_lt, hν_single_gt,
    by linarith [hν_le_Q.trans_lt gaussianQ_tightDispatch_lt]⟩

end NonvacuityAndMultiRegion

end Papers.arxiv_2608_04474
