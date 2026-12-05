module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Nguyen Hoang Pham,
   Boris Mordukhovich, Son Hoang Truong, Ngoc Anh Tran, and Quyen Phuong Le, "Hidden Convexity in
   Multi-Retailer Cold-Chain Allocation: A Cholesky-Spectral Second-Order Cone Programming
   Approach", arXiv:2610.36350 (v2), https://arxiv.org/abs/2610.36350.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2610_36350.VariationalEquilibrium

import Mathlib.Analysis.Matrix.Order

/-!
# Calibrated Vietnam and United States Dairy Regimes

This module formalizes the calibrated dairy-supply-chain regimes (`\label{ssec:risk}`,
`\label{ssec:calib}`, `\label{app:calib}`, `\label{tab:calib-vn}`, `\label{tab:calib-us}`) of
`arXiv:2610.36350v2` (`research_v2.tex`), using standard Lean
axioms:

1. **Arrhenius dairy thermal-risk ordering and cross-market ratios (`\label{ssec:risk}`)**:
   `dairyQ10`, `sigmaVN`, `sigmaUS`, `arrheniusLoading_dairy_order`, `loading_vn_div_us_eq`, and
   `loading_vn_sq_div_us_sq_eq`.
2. **Joint intended-domain inhabitation on Vietnam and United States calibrations
   (`\label{tab:calib-vn}`, `\label{tab:calib-us}`)**: `calibratedAgentVN`,
   `calibratedMultiAgentVN`, `calibratedMultiAgentVN_joint_witness`, `calibratedAgentUS`,
   `calibratedMultiAgentUS`, and `calibratedMultiAgentUS_joint_witness`.

## Main declarations

- `Papers.«arxiv-2610.36350».dairyQ10`, `Papers.«arxiv-2610.36350».sigmaVN`,
  `Papers.«arxiv-2610.36350».sigmaUS`, `Papers.«arxiv-2610.36350».arrheniusLoading_dairy_order`,
  `Papers.«arxiv-2610.36350».loading_vn_div_us_eq`,
  `Papers.«arxiv-2610.36350».loading_vn_sq_div_us_sq_eq`.
- `Papers.«arxiv-2610.36350».calibratedAgentVN`,
  `Papers.«arxiv-2610.36350».calibratedMultiAgentVN`,
  `Papers.«arxiv-2610.36350».calibratedMultiAgentVN_joint_witness`.
- `Papers.«arxiv-2610.36350».calibratedAgentUS`,
  `Papers.«arxiv-2610.36350».calibratedMultiAgentUS`,
  `Papers.«arxiv-2610.36350».calibratedMultiAgentUS_joint_witness`.

## Source correspondence

- `\label{ssec:risk}`, `\label{ssec:calib}`, `\label{app:calib}`: `dairyQ10`, `sigmaVN`, `sigmaUS`,
  `arrheniusLoading_dairy_order`, `loading_vn_div_us_eq`, `loading_vn_sq_div_us_sq_eq`.
- `\label{tab:calib-vn}`: `calibratedAgentVN`, `calibratedMultiAgentVN`,
  `calibratedMultiAgentVN_joint_witness`.
- `\label{tab:calib-us}`: `calibratedAgentUS`, `calibratedMultiAgentUS`,
  `calibratedMultiAgentUS_joint_witness`.
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2610_36350

noncomputable section

section CalibratedRegimes

/-- Standard dairy Arrhenius coefficients `Q₁₀ = ![3.0, 2.5, 2.0]` for HTST (`0`), ESL (`1`),
and UHT (`2`) (`\label{ssec:risk}`, `\label{app:calib}`). -/
def dairyQ10 : Fin 3 → ℝ := ![3.0, 2.5, 2.0]

/-- Vietnam terminal-lane thermal noise std `σ_VN = 1.0` (`\label{tab:calib-vn}`). -/
def sigmaVN : ℝ := 1.0

/-- United States terminal-lane thermal noise std `σ_US = 0.3` (`\label{tab:calib-us}`). -/
def sigmaUS : ℝ := 0.3

/-- Strict subgroup thermal-risk loading order `0 < b_UHT < b_ESL < b_HTST` on any positive
noise regime `σ > 0` (`\label{ssec:risk}`). -/
theorem arrheniusLoading_dairy_order {σ : ℝ} (hσ : 0 < σ) :
    0 < arrheniusLoading dairyQ10 σ 2 ∧
      arrheniusLoading dairyQ10 σ 2 < arrheniusLoading dairyQ10 σ 1 ∧
      arrheniusLoading dairyQ10 σ 1 < arrheniusLoading dairyQ10 σ 0 := by
  refine ⟨arrheniusLoading_pos (by simp [dairyQ10]; norm_num) hσ,
    arrheniusLoading_lt_arrheniusLoading (by simp [dairyQ10]; norm_num)
      (by simp [dairyQ10]; norm_num) hσ,
    arrheniusLoading_lt_arrheniusLoading (by simp [dairyQ10]; norm_num)
      (by simp [dairyQ10]; norm_num) hσ⟩

/-- Exact loading ratio `b_{k,VN} / b_{k,US} = 10 / 3` (`≈ 3.33×`, `\label{ssec:risk}`) for
every dairy subgroup `k ∈ {HTST, ESL, UHT}`. -/
theorem loading_vn_div_us_eq (k : Fin 3) :
    arrheniusLoading dairyQ10 sigmaVN k / arrheniusLoading dairyQ10 sigmaUS k = 10 / 3 := by
  have hq : 1 < dairyQ10 k := by fin_cases k <;> simp [dairyQ10] <;> norm_num
  have hlog : Real.log (dairyQ10 k) ≠ 0 := (Real.log_pos hq).ne'
  simp only [arrheniusLoading_apply, sigmaVN, sigmaUS]
  field_simp [hlog]
  norm_num

/-- Exact squared risk-spectrum ratio `b_{k,VN}² / b_{k,US}² = 100 / 9` (`≈ 11.1×`,
`\label{ssec:risk}`) for every dairy subgroup `k ∈ {HTST, ESL, UHT}`. -/
theorem loading_vn_sq_div_us_sq_eq (k : Fin 3) :
    (arrheniusLoading dairyQ10 sigmaVN k) ^ 2 / (arrheniusLoading dairyQ10 sigmaUS k) ^ 2 =
      100 / 9 := by
  rw [← div_pow, loading_vn_div_us_eq k]
  norm_num

/-- Calibrated 3-subgroup (`HTST, ESL, UHT`) single-retailer parameters on the Vietnam regime
(`σ_VN = 1.0`, positive idiosyncratic variances `![0.01, 0.01, 0.01]`, heterogeneous positive
definite storage/spoilage cost `diag(0.04, 0.02, 0.005)`, positive denominator floor `γ = 1`,
and nonempty compact polyhedral box `[0, 10]³`). -/
def calibratedAgentVN : AgentParams 3 where
  sigma := oneFactorRiskMatrix (arrheniusLoading dairyQ10 sigmaVN) ![0.01, 0.01, 0.01]
  costMat := Matrix.diagonal ![0.04, 0.02, 0.005]
  numLin := WithLp.toLp 2 ![1.30, 1.50, 1.75]
  numConst := 0.5
  denLin := WithLp.toLp 2 ![0.76, 0.76, 0.76]
  denConst := 1.0
  feasible := polyhedralBox ![10, 10, 10]

/-- Calibrated 5-retailer Vietnam multi-agent cold-chain model (`n = 5, d = 3, R = 1.2 × 10⁶`,
`\label{tab:calib-vn}`). -/
def calibratedMultiAgentVN : MultiAgentModel 5 3 where
  agents := fun _ ↦ calibratedAgentVN
  riskBudget := 1.2e6

/-- Calibrated 3-subgroup (`HTST, ESL, UHT`) single-retailer parameters on the United States
regime (`σ_US = 0.3`, positive idiosyncratic variances `![0.01, 0.01, 0.01]`, heterogeneous
positive definite storage/spoilage cost `diag(0.06, 0.03, 0.01)`, farm-gate linear cost
`0.45`, positive denominator floor `γ = 1`, and nonempty compact polyhedral box `[0, 10]³`). -/
def calibratedAgentUS : AgentParams 3 where
  sigma := oneFactorRiskMatrix (arrheniusLoading dairyQ10 sigmaUS) ![0.01, 0.01, 0.01]
  costMat := Matrix.diagonal ![0.06, 0.03, 0.01]
  numLin := WithLp.toLp 2 ![1.15, 1.35, 1.60]
  numConst := 0.4
  denLin := WithLp.toLp 2 ![0.45, 0.45, 0.45]
  denConst := 1.0
  feasible := polyhedralBox ![10, 10, 10]

/-- Calibrated 5-retailer United States multi-agent cold-chain model
(`n = 5, d = 3, R = 4.5 × 10⁵`, `\label{tab:calib-us}`). -/
def calibratedMultiAgentUS : MultiAgentModel 5 3 where
  agents := fun _ ↦ calibratedAgentUS
  riskBudget := 4.5e5

/-- **Joint Intended-Domain Non-Vacuity Theorem (Vietnam calibration, `\label{tab:calib-vn}`)**:
the calibrated 5-retailer, 3-subgroup Vietnam dairy model `calibratedMultiAgentVN` simultaneously
satisfies:
1. `\label{ass:reg}` (`IsRegular`) and strict positive definiteness `Σ_i, H_i ∈ 𝕊₊₊³` for every
   retailer `i`;
2. genuine non-commutativity `Σ_i * H_i ≠ H_i * Σ_i` (`\label{rem:noncommut}`);
3. nonempty, compact, convex `jointFeasibleSet`;
4. strictly positive cost denominators `D_i(x_i) ≥ 1 > 0` across `jointFeasibleSet`; and
5. existence of a variational equilibrium `x⋆ ∈ jointFeasibleSet` (`\label{prop:ve-exists}`). -/
theorem calibratedMultiAgentVN_joint_witness :
    (∀ i : Fin 5, (calibratedMultiAgentVN.agents i).IsRegular ∧
      (calibratedMultiAgentVN.agents i).sigma.PosDef ∧
      (calibratedMultiAgentVN.agents i).costMat.PosDef ∧
      (calibratedMultiAgentVN.agents i).sigma * (calibratedMultiAgentVN.agents i).costMat ≠
        (calibratedMultiAgentVN.agents i).costMat * (calibratedMultiAgentVN.agents i).sigma) ∧
    calibratedMultiAgentVN.jointFeasibleSet.Nonempty ∧
    IsCompact calibratedMultiAgentVN.jointFeasibleSet ∧
    Convex ℝ calibratedMultiAgentVN.jointFeasibleSet ∧
    (∀ i : Fin 5, ∀ x ∈ calibratedMultiAgentVN.jointFeasibleSet,
      1 ≤ (calibratedMultiAgentVN.agents i).costDenominator (x.ofLp i)) ∧
    (∃ xStar, calibratedMultiAgentVN.IsVariationalEquilibrium xStar) := by
  have hSig_pd : calibratedAgentVN.sigma.PosDef :=
    oneFactorRiskMatrix_posDef _ fun j ↦ by fin_cases j <;> norm_num
  have hH_pd : calibratedAgentVN.costMat.PosDef := by
    rw [calibratedAgentVN, Matrix.posDef_diagonal_iff]
    intro j; fin_cases j <;> norm_num
  have hreg : calibratedAgentVN.IsRegular :=
    ⟨hH_pd, arrheniusLoading dairyQ10 sigmaVN, ![0.01, 0.01, 0.01],
      fun j ↦ by fin_cases j <;> norm_num, rfl⟩
  have hnoncomm : calibratedAgentVN.sigma * calibratedAgentVN.costMat ≠
      calibratedAgentVN.costMat * calibratedAgentVN.sigma := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp only [calibratedAgentVN, oneFactorRiskMatrix_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_three] at h01
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, mul_zero, add_zero, zero_add,
      show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide] at h01
    have hb0 : 0 < arrheniusLoading dairyQ10 sigmaVN 0 :=
      arrheniusLoading_pos (by simp [dairyQ10]; norm_num) (by simp [sigmaVN]; norm_num)
    have hb1 : 0 < arrheniusLoading dairyQ10 sigmaVN 1 :=
      arrheniusLoading_pos (by simp [dairyQ10]; norm_num) (by simp [sigmaVN]; norm_num)
    have hprod : 0 < arrheniusLoading dairyQ10 sigmaVN 0 *
        arrheniusLoading dairyQ10 sigmaVN 1 := mul_pos hb0 hb1
    linarith
  have hX_conv : Convex ℝ calibratedAgentVN.feasible := convex_polyhedralBox _
  have h0_box : (0 : EuclideanSpace ℝ (Fin 3)) ∈ polyhedralBox ![10, 10, 10] :=
    mem_polyhedralBox_iff.mpr ⟨fun _ ↦ le_rfl, fun j ↦ by fin_cases j <;> simp⟩
  have h0_mem :
      (0 : MultiAgentModel.JointSpace 5 3) ∈ calibratedMultiAgentVN.jointFeasibleSet := by
    refine ⟨fun _ ↦ h0_box, ?_⟩
    simp [MultiAgentModel.sharedRiskConstraint_apply, MultiAgentModel.aggregateRisk_apply,
      calibratedMultiAgentVN]
    norm_num
  have hne : calibratedMultiAgentVN.jointFeasibleSet.Nonempty := ⟨0, h0_mem⟩
  have hcomp : IsCompact calibratedMultiAgentVN.jointFeasibleSet :=
    calibratedMultiAgentVN.isCompact_jointFeasibleSet fun _ ↦ isCompact_polyhedralBox _
  have hconv : Convex ℝ calibratedMultiAgentVN.jointFeasibleSet :=
    calibratedMultiAgentVN.convex_jointFeasibleSet (fun _ ↦ hX_conv) fun _ ↦ hSig_pd.posSemidef
  have hden_ge : ∀ i : Fin 5, ∀ x ∈ calibratedMultiAgentVN.jointFeasibleSet,
      1 ≤ (calibratedMultiAgentVN.agents i).costDenominator (x.ofLp i) := by
    intro i x hx
    have hfeas_i : x.ofLp i ∈ polyhedralBox ![10, 10, 10] := hx.1 i
    have hc : ∀ j : Fin 3, 0 ≤ calibratedAgentVN.denLin.ofLp j := fun j ↦ by
      fin_cases j <;> simp [calibratedAgentVN] <;> norm_num
    have hge := calibratedAgentVN.denConst_le_costDenominator_of_nonneg hH_pd.posSemidef hc
      (mem_polyhedralBox_iff.mp hfeas_i).1
    change (1 : ℝ) ≤ calibratedAgentVN.costDenominator (x.ofLp i)
    have hconst : calibratedAgentVN.denConst = 1 := by simp [calibratedAgentVN]; norm_num
    rwa [hconst] at hge
  have hve := calibratedMultiAgentVN.exists_variationalEquilibrium hne hcomp hconv
    fun i x hx ↦ (lt_of_lt_of_le zero_lt_one (hden_ge i x hx)).ne'
  exact ⟨fun _ ↦ ⟨hreg, hSig_pd, hH_pd, hnoncomm⟩, hne, hcomp, hconv, hden_ge, hve⟩

/-- **Joint Intended-Domain Non-Vacuity Theorem (United States calibration,
`\label{tab:calib-us}`)**:
the calibrated 5-retailer, 3-subgroup United States dairy model `calibratedMultiAgentUS`
simultaneously satisfies regularity (`IsRegular`), positive definiteness, genuine
non-commutativity `Σ_i * H_i ≠ H_i * Σ_i`, nonempty compact convex `jointFeasibleSet`, strictly
positive denominators `D_i(x_i) ≥ 1 > 0`, and existence of a variational equilibrium. -/
theorem calibratedMultiAgentUS_joint_witness :
    (∀ i : Fin 5, (calibratedMultiAgentUS.agents i).IsRegular ∧
      (calibratedMultiAgentUS.agents i).sigma.PosDef ∧
      (calibratedMultiAgentUS.agents i).costMat.PosDef ∧
      (calibratedMultiAgentUS.agents i).sigma * (calibratedMultiAgentUS.agents i).costMat ≠
        (calibratedMultiAgentUS.agents i).costMat * (calibratedMultiAgentUS.agents i).sigma) ∧
    calibratedMultiAgentUS.jointFeasibleSet.Nonempty ∧
    IsCompact calibratedMultiAgentUS.jointFeasibleSet ∧
    Convex ℝ calibratedMultiAgentUS.jointFeasibleSet ∧
    (∀ i : Fin 5, ∀ x ∈ calibratedMultiAgentUS.jointFeasibleSet,
      1 ≤ (calibratedMultiAgentUS.agents i).costDenominator (x.ofLp i)) ∧
    (∃ xStar, calibratedMultiAgentUS.IsVariationalEquilibrium xStar) := by
  have hSig_pd : calibratedAgentUS.sigma.PosDef :=
    oneFactorRiskMatrix_posDef _ fun j ↦ by fin_cases j <;> norm_num
  have hH_pd : calibratedAgentUS.costMat.PosDef := by
    rw [calibratedAgentUS, Matrix.posDef_diagonal_iff]
    intro j; fin_cases j <;> norm_num
  have hreg : calibratedAgentUS.IsRegular :=
    ⟨hH_pd, arrheniusLoading dairyQ10 sigmaUS, ![0.01, 0.01, 0.01],
      fun j ↦ by fin_cases j <;> norm_num, rfl⟩
  have hnoncomm : calibratedAgentUS.sigma * calibratedAgentUS.costMat ≠
      calibratedAgentUS.costMat * calibratedAgentUS.sigma := by
    intro heq
    have h01 := congrFun (congrFun heq 0) 1
    simp only [calibratedAgentUS, oneFactorRiskMatrix_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_three] at h01
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, mul_zero, add_zero, zero_add,
      show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide] at h01
    have hb0 : 0 < arrheniusLoading dairyQ10 sigmaUS 0 :=
      arrheniusLoading_pos (by simp [dairyQ10]; norm_num) (by simp [sigmaUS]; norm_num)
    have hb1 : 0 < arrheniusLoading dairyQ10 sigmaUS 1 :=
      arrheniusLoading_pos (by simp [dairyQ10]; norm_num) (by simp [sigmaUS]; norm_num)
    have hprod : 0 < arrheniusLoading dairyQ10 sigmaUS 0 *
        arrheniusLoading dairyQ10 sigmaUS 1 := mul_pos hb0 hb1
    linarith
  have hX_conv : Convex ℝ calibratedAgentUS.feasible := convex_polyhedralBox _
  have h0_box : (0 : EuclideanSpace ℝ (Fin 3)) ∈ polyhedralBox ![10, 10, 10] :=
    mem_polyhedralBox_iff.mpr ⟨fun _ ↦ le_rfl, fun j ↦ by fin_cases j <;> simp⟩
  have h0_mem :
      (0 : MultiAgentModel.JointSpace 5 3) ∈ calibratedMultiAgentUS.jointFeasibleSet := by
    refine ⟨fun _ ↦ h0_box, ?_⟩
    simp [MultiAgentModel.sharedRiskConstraint_apply, MultiAgentModel.aggregateRisk_apply,
      calibratedMultiAgentUS]
    norm_num
  have hne : calibratedMultiAgentUS.jointFeasibleSet.Nonempty := ⟨0, h0_mem⟩
  have hcomp : IsCompact calibratedMultiAgentUS.jointFeasibleSet :=
    calibratedMultiAgentUS.isCompact_jointFeasibleSet fun _ ↦ isCompact_polyhedralBox _
  have hconv : Convex ℝ calibratedMultiAgentUS.jointFeasibleSet :=
    calibratedMultiAgentUS.convex_jointFeasibleSet (fun _ ↦ hX_conv) fun _ ↦ hSig_pd.posSemidef
  have hden_ge : ∀ i : Fin 5, ∀ x ∈ calibratedMultiAgentUS.jointFeasibleSet,
      1 ≤ (calibratedMultiAgentUS.agents i).costDenominator (x.ofLp i) := by
    intro i x hx
    have hfeas_i : x.ofLp i ∈ polyhedralBox ![10, 10, 10] := hx.1 i
    have hc : ∀ j : Fin 3, 0 ≤ calibratedAgentUS.denLin.ofLp j := fun j ↦ by
      fin_cases j <;> simp [calibratedAgentUS] <;> norm_num
    have hge := calibratedAgentUS.denConst_le_costDenominator_of_nonneg hH_pd.posSemidef hc
      (mem_polyhedralBox_iff.mp hfeas_i).1
    change (1 : ℝ) ≤ calibratedAgentUS.costDenominator (x.ofLp i)
    have hconst : calibratedAgentUS.denConst = 1 := by simp [calibratedAgentUS]; norm_num
    rwa [hconst] at hge
  have hve := calibratedMultiAgentUS.exists_variationalEquilibrium hne hcomp hconv
    fun i x hx ↦ (lt_of_lt_of_le zero_lt_one (hden_ge i x hx)).ne'
  exact ⟨fun _ ↦ ⟨hreg, hSig_pd, hH_pd, hnoncomm⟩, hne, hcomp, hconv, hden_ge, hve⟩

end CalibratedRegimes

end

end Papers.arxiv_2610_36350
