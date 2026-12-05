module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amey Bhangale, Yezhou Zhang, "A
   4.509-Approximation Algorithm for Generalized Min Sum Set Cover", arXiv:2605.10031,
   https://arxiv.org/abs/2605.10031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10031.Defs
public import Papers.arxiv_2605_10031.HoeffdingBound
public import Papers.arxiv_2605_10031.TailBound
public import Papers.arxiv_2605_10031.ConvexOpt
public import Papers.arxiv_2605_10031.IntegralBound
public import Papers.arxiv_2605_10031.GMSSCAnalysis
public import Papers.arxiv_2605_10031.MLSCAnalysis

import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

This module constructs concrete, non-degenerate instances of `GMSSCInstance`, `IsMLSC`,
`IsNormalizedLP`, and the paper's analytic and probabilistic theorems to witness joint
satisfiability of all hypotheses on intended-domain objects (4-vertex, multi-hyperedge instances
with mixed cover requirements `k_e ∈ {1, 2, 3}`, non-trivial compact convex sets, and
`β = 2.043`).
-/

public section

namespace Papers.arxiv_2605_10031

open MeasureTheory
open scoped BigOperators

/-- A concrete 4-vertex, 3-hyperedge GMSSC instance with mixed cover requirements
`k_0 = 2 < 3 = |e_0|`, `k_1 = 3 = |e_1|`, and `k_2 = 1 < 2 = |e_2|`. -/
@[expose]
def sampleGMSSCInstance : GMSSCInstance (Fin 4) (Fin 3) where
  edge := ![{0, 1, 2}, {1, 2, 3}, {0, 3}]
  req := ![2, 3, 1]
  req_pos := by intro e; fin_cases e <;> decide
  req_le_card := by intro e; fin_cases e <;> decide

/-- `sampleGMSSCInstance` is genuinely generalized (not an MLSC instance). -/
theorem sampleGMSSCInstance_not_isMLSC : ¬ sampleGMSSCInstance.IsMLSC := by
  intro h
  have h0 := h 0
  simp [sampleGMSSCInstance] at h0

/-- Joint-hypothesis witness for **Theorem 1.1 (`thm_main`)** on `sampleGMSSCInstance`. -/
theorem witness_thm_main :
    (∃ x u, IsNormalizedLP sampleGMSSCInstance x u ∧
      lpTotalCost (V := Fin 4) u ≤ (sampleGMSSCInstance.optCoverTime : ℝ) ∧
      ∫ ω : RoundingSpace (Fin 4),
          (sampleGMSSCInstance.totalCoverTime
            (kernelAlphaPointRounding (zV (gmsscKernel betaGMSSC) x) ω) : ℝ)
            ∂(roundingMeasure (Fin 4)) ≤
        (4509 / 1000) * (sampleGMSSCInstance.optCoverTime : ℝ)) ∧
    (∃ σ : Schedule (Fin 4),
      (sampleGMSSCInstance.totalCoverTime σ : ℝ) ≤
        (4509 / 1000) * (sampleGMSSCInstance.optCoverTime : ℝ)) := by
  have ⟨⟨x, u, hLP, hopt, _, hbd⟩, hσ⟩ := thm_main sampleGMSSCInstance
  exact ⟨⟨x, u, hLP, hopt, hbd⟩, hσ⟩

/-- Joint-hypothesis witness for **Lemma 2.3 (`lemma_E_cov_tau_and_c_z`)** and
**Lemma 2.7 (`lemma_E_cov_sigma_and_E_cov_tau`)** on an explicit normalized LP solution of
`sampleGMSSCInstance`. -/
theorem witness_gmssc_lemmas :
    ∃ x u, IsNormalizedLP sampleGMSSCInstance x u ∧
      (∀ e : Fin 3,
        sampleGMSSCInstance.roundedEdgeCost (gmsscKernel betaGMSSC) x u e ≤
          Real.exp (1 / betaGMSSC) * (1 + Real.exp (-1) / (betaGMSSC - 1)) *
            lpEdgeCost (V := Fin 4) u e) ∧
      (∀ e : Fin 3,
        ∫ ω : RoundingSpace (Fin 4),
            (sampleGMSSCInstance.coverTime
              (kernelAlphaPointRounding (zV (gmsscKernel betaGMSSC) x) ω) e : ℝ)
              ∂(roundingMeasure (Fin 4)) ≤
          betaGMSSC * sampleGMSSCInstance.roundedEdgeCost (gmsscKernel betaGMSSC) x u e) := by
  let σ₀ : Schedule (Fin 4) := Equiv.refl (Fin 4)
  have hLP := (isNormalizedLP_integral sampleGMSSCInstance σ₀).1
  refine ⟨integralX σ₀, integralU sampleGMSSCInstance σ₀, hLP, ?_, ?_⟩
  · intro e
    exact lemma_E_cov_tau_and_c_z hLP one_lt_betaGMSSC exp_one_le_ratio_betaGMSSC e
  · intro e
    exact (lemma_E_cov_sigma_and_E_cov_tau hLP betaGMSSC_pos e).1

/-- A concrete 4-vertex, 2-hyperedge MLSC instance (`k_e = |e| = 3` for both hyperedges). -/
@[expose]
def sampleMLSCInstance : GMSSCInstance (Fin 4) (Fin 2) where
  edge := ![{0, 1, 2}, {1, 2, 3}]
  req := ![3, 3]
  req_pos := by intro e; fin_cases e <;> decide
  req_le_card := by intro e; fin_cases e <;> decide

/-- `sampleMLSCInstance` satisfies the Min Latency Set Cover condition `IsMLSC`. -/
theorem sampleMLSCInstance_isMLSC : sampleMLSCInstance.IsMLSC := by
  intro e; fin_cases e <;> decide

/-- Joint-hypothesis witness for **Theorem 1.2 (`thm_main2`)** on `sampleMLSCInstance`. -/
theorem witness_thm_main2 :
    (∃ x u, IsNormalizedLP sampleMLSCInstance x u ∧
      lpTotalCost (V := Fin 4) u ≤ (sampleMLSCInstance.optCoverTime : ℝ) ∧
      ∫ ω : RoundingSpace (Fin 4),
          (sampleMLSCInstance.totalCoverTime
            (kernelAlphaPointRounding (zV (mlscKernel 2) x) ω) : ℝ)
            ∂(roundingMeasure (Fin 4)) ≤
        2 * (sampleMLSCInstance.optCoverTime : ℝ)) ∧
    (∃ σ : Schedule (Fin 4),
      (sampleMLSCInstance.totalCoverTime σ : ℝ) ≤
        2 * (sampleMLSCInstance.optCoverTime : ℝ)) := by
  have ⟨⟨x, u, hLP, hopt, _, hbd⟩, hσ⟩ :=
    thm_main2 sampleMLSCInstance sampleMLSCInstance_isMLSC
  exact ⟨⟨x, u, hLP, hopt, hbd⟩, hσ⟩

/-- Joint-hypothesis witness for **Claim (`claim_max_integral`)** with `i = 2`,
`a = 1/4`, `b = 1/2`, `Δ = 1/3`, and `β = betaGMSSC`. -/
theorem witness_claim_max_integral :
    (∫ x in Set.Ioc (1 + (1 / 4 : ℝ)) (1 + (1 / 2 : ℝ)),
        tailBoundSmooth 2 (x + (1 / 4 + 1 / 3) / (2 : ℝ)) * Real.exp (x / betaGMSSC)) +
      (∫ x in Set.Ioi (1 + (1 / 2 : ℝ)),
        tailBoundSmooth 1 (x + 1 / 2 + (1 / 4 + 1 / 3) / ((2 - 1 : ℕ) : ℝ)) *
          Real.exp (x / betaGMSSC)) ≤
      ∫ x in Set.Ioi (1 + (1 / 4 : ℝ)),
        tailBoundSmooth 1 (x + 1 / 4 + (1 / 3) / (2 : ℝ)) * Real.exp (x / betaGMSSC) :=
  claim_max_integral (i := 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    one_lt_betaGMSSC exp_one_le_ratio_betaGMSSC

end Papers.arxiv_2605_10031
