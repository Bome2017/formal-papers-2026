module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Linghu, Yangshuai Wang,
   "Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
   arXiv:2607.13382, https://arxiv.org/abs/2607.13382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_13382/README.md.
-/

public import PaperLib.Probability.Concentration.MatrixChernoff
public import Papers.arxiv_2607_13382.FinitePoolSampling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Empirical Residual-Gram Unbiasedness and Matrix Chernoff Concentration

Formalizes unbiasedness of the empirical whitened residual Gram, finite-candidate target mismatch
decompositions and quadrature specializations, and population and finite-candidate Matrix Chernoff
concentration bounds of Linghu and Wang (2026) under standard Lean axioms.

## Main declarations

- Unbiasedness: `lem_unb_scalar`, `lem_unb_system`, `lem_unb_finitePool`,
  `lem_unb_finitePool_system`.
- Finite-candidate target & quadrature specialization:
  `finitePool_candidate_decomposition`, `systemFinitePool_candidate_decomposition`,
  `l2_opNorm_systemFinitePool_summand_le`, `finitePool_same_quadrature_unbiased_and_norm`,
  `finitePool_system_same_quadrature_unbiased_and_norm`.
- Matrix Chernoff rate & concentration:
  `sq_div_three_le_chernoffUpperRate`, `one_le_of_sample_complexity`, `thm_sc_scalar_tails`,
  `thm_sc_system_tails`, `thm_sc_scalar`, `thm_sc_system`, `thm_sc_finitePool_scalar`,
  `thm_sc_finitePool_system`.

## Source correspondence

Section 4.1 (`\label{sec:analysis}`, lines 529–642) of Jiale Linghu and Yangshuai Wang,
"Residual-Christoffel Sampling for Random Feature Collocation of Linear PDEs",
arXiv:2607.13382 (2026-07-15, CC0 1.0), `body.tex`:
`\label{lem:unb}`, `\label{rem:finite-candidate}` (`\eqref{eq:candidate-mismatch-bound}`), and
`\label{thm:sc}` (`\eqref{eq:sample-complexity-bound}`–`\eqref{eq:gram-concentration-bound}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13382

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Unbiasedness of the Empirical Whitened Gram -/

section Unbiasedness

open scoped Matrix.Norms.L2Operator

variable {d s M P r N : ℕ}

/-- Scalar empirical whitened Gram unbiasedness:
`E[empiricalWhitenedGram ...] = I_r` under `christoffelSampleMeasure`. -/
theorem lem_unb_scalar {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_residualGram hψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    ∫ pts, empiricalWhitenedGram (residualGram ψ μ) r ψ pts
        (fun i ↦ christoffelWeight (residualGram ψ μ) r ψ N (pts i))
      ∂(christoffelSampleMeasure (residualGram ψ μ) r ψ μ N) =
      (1 : Matrix (Fin r) (Fin r) ℝ) :=
  integral_empiricalWhitenedGram_christoffelSampleMeasure hψ hN hr1 hrM hpos

/-- System empirical whitened Gram unbiasedness:
`E[systemEmpiricalWhitenedGram ...] = I_r` under `systemChristoffelSampleMeasure`. -/
theorem lem_unb_system {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) (hN : 1 ≤ N)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (hpos : 0 < eigenval0 (posSemidef_systemGram hΨ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    ∫ pts, systemEmpiricalWhitenedGram (systemGram Ψ μ) r Ψ pts
        (fun i ↦ systemChristoffelWeight (systemGram Ψ μ) r Ψ N (pts i))
      ∂(systemChristoffelSampleMeasure (systemGram Ψ μ) r Ψ μ N) =
      (1 : Matrix (Fin r) (Fin r) ℝ) :=
  integral_systemEmpiricalWhitenedGram_systemChristoffelSampleMeasure hΨ hN hr1 hrM hpos

/-- Scalar finite-candidate conditional unbiasedness:
`E[empiricalWhitenedGram ... | C_P] = H_P`. -/
theorem lem_unb_finitePool (G : Matrix (Fin M) (Fin M) ℝ) (ϖ : Fin P → ℝ)
    (z : Fin P → EuclideanSpace ℝ (Fin d)) (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (hϖ : ∀ q, 0 ≤ ϖ q) (hN : 1 ≤ N)
    (hSP : 0 < candidateScoreSum ϖ z (residualChristoffel G r ψ)) :
    ∫ idx, empiricalWhitenedGram G r ψ (fun i ↦ z (idx i))
        (fun i ↦ finitePoolWeight ϖ z (residualChristoffel G r ψ) N (idx i))
      ∂(finitePoolSampleMeasure ϖ z (residualChristoffel G r ψ) hϖ
        (fun q ↦ residualChristoffel_nonneg G r ψ (z q)) hSP N) = candidateGram ϖ z G r ψ :=
  integral_empiricalWhitenedGram_finitePoolSampleMeasure G ϖ z hϖ hN ψ hSP

/-- System finite-candidate conditional unbiasedness:
`E[systemEmpiricalWhitenedGram ... | C_P] = H_{P,sys}`. -/
theorem lem_unb_finitePool_system (G : Matrix (Fin M) (Fin M) ℝ) (ϖ : Fin P → ℝ)
    (z : Fin P → EuclideanSpace ℝ (Fin d))
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (hϖ : ∀ q, 0 ≤ ϖ q) (hN : 1 ≤ N)
    (hSP : 0 < candidateScoreSum ϖ z (systemChristoffel G r Ψ)) :
    ∫ idx, systemEmpiricalWhitenedGram G r Ψ (fun i ↦ z (idx i))
        (fun i ↦ finitePoolWeight ϖ z (systemChristoffel G r Ψ) N (idx i))
      ∂(finitePoolSampleMeasure ϖ z (systemChristoffel G r Ψ) hϖ
        (fun q ↦ systemChristoffel_nonneg G r Ψ (z q)) hSP N) =
      systemCandidateGram ϖ z G r Ψ :=
  integral_systemEmpiricalWhitenedGram_finitePoolSampleMeasure G ϖ z hϖ hN Ψ hSP

end Unbiasedness

/-! ### 2. Finite-Candidate Target Decomposition and Quadrature Specialization -/

section FiniteCandidateRemark

open scoped Matrix.Norms.L2Operator

variable {d s M Q P N r : ℕ}

/-- Scalar sampling and candidate-target mismatch decomposition:
`‖Ĝ^⊥ - I_r‖ ≤ ‖Ĝ^⊥ - H_P‖ + ‖H_P - I_r‖`. -/
theorem finitePool_candidate_decomposition (G : Matrix (Fin M) (Fin M) ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ)
    (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d)) :
    ‖empiricalWhitenedGram G r ψ pts ω - 1‖ ≤
      ‖empiricalWhitenedGram G r ψ pts ω - candidateGram ϖ z G r ψ‖ +
        ‖candidateGram ϖ z G r ψ - 1‖ :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- System sampling and candidate-target mismatch decomposition:
`‖Ĝ_sys^⊥ - I_r‖ ≤ ‖Ĝ_sys^⊥ - H_{P,sys}‖ + ‖H_{P,sys} - I_r‖`. -/
theorem systemFinitePool_candidate_decomposition (G : Matrix (Fin M) (Fin M) ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (ω : Fin N → ℝ)
    (ϖ : Fin P → ℝ) (z : Fin P → EuclideanSpace ℝ (Fin d)) :
    ‖systemEmpiricalWhitenedGram G r Ψ pts ω - 1‖ ≤
      ‖systemEmpiricalWhitenedGram G r Ψ pts ω - systemCandidateGram ϖ z G r Ψ‖ +
        ‖systemCandidateGram ϖ z G r Ψ - 1‖ :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Spectral-norm bound `‖ω(q) T_r^⊤ Ψ(z_q)^⊤ Ψ(z_q) T_r‖ ≤ S_P / N` for system
finite-candidate rows. -/
theorem l2_opNorm_systemFinitePool_summand_le (G : Matrix (Fin M) (Fin M) ℝ) (r : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ) {ϖ : Fin P → ℝ}
    (hϖ : ∀ t, 0 ≤ ϖ t) (z : Fin P → EuclideanSpace ℝ (Fin d)) (N : ℕ) (q : Fin P) :
    ‖finitePoolWeight ϖ z (systemChristoffel G r Ψ) N q •
        ((whiteningMatrix G r)ᵀ * (Ψ (z q))ᵀ * Ψ (z q) * whiteningMatrix G r)‖ ≤
      candidateScoreSum ϖ z (systemChristoffel G r Ψ) / (N : ℝ) := by
  have hK : ∀ t, 0 ≤ systemChristoffel G r Ψ (z t) :=
    fun t ↦ systemChristoffel_nonneg G r Ψ (z t)
  refine (l2_opNorm_systemGramContribution_le G r Ψ (z q)
    (finitePoolWeight_nonneg hϖ z hK N q)).trans ?_
  rw [finitePoolWeight_def]
  split_ifs with hKq
  · rw [zero_mul]; exact div_nonneg (candidateScoreSum_nonneg hϖ hK) (Nat.cast_nonneg N)
  · by_cases hN0 : (N : ℝ) = 0
    · simp [hN0]
    · exact (show candidateScoreSum ϖ z (systemChristoffel G r Ψ) /
        ((N : ℝ) * systemChristoffel G r Ψ (z q)) * systemChristoffel G r Ψ (z q) =
        candidateScoreSum ϖ z (systemChristoffel G r Ψ) / (N : ℝ) by field_simp [hN0, hKq]).le

/-- When the reference quadrature `(xQ, wQ)` forming `G_Q` also serves as the finite candidate
set `(ϖ, z)` (scalar case), `H_P = I_r`, `S_P = r`, every row contribution has spectral norm at
most `r / N`, and `E[Ĝ^⊥] = I_r`. -/
theorem finitePool_same_quadrature_unbiased_and_norm
    (xQ : Fin Q → EuclideanSpace ℝ (Fin d)) {wQ : Fin Q → ℝ} (hwQ : ∀ q, 0 ≤ wQ q)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (hpos : 0 < eigenval0 (posSemidef_quadratureGram xQ hwQ ψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    let G := quadratureGram xQ wQ ψ
    candidateGram wQ xQ G r ψ = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
      candidateScoreSum wQ xQ (residualChristoffel G r ψ) = (r : ℝ) ∧
      0 < candidateScoreSum wQ xQ (residualChristoffel G r ψ) ∧
      (∀ N q, ‖finitePoolWeight wQ xQ (residualChristoffel G r ψ) N q •
          Matrix.vecMulVec (whitenedResidual G r ψ (xQ q))
            (whitenedResidual G r ψ (xQ q))‖ ≤ (r : ℝ) / (N : ℝ)) ∧
      (∀ N, 1 ≤ N → ∀ hSP : 0 < candidateScoreSum wQ xQ (residualChristoffel G r ψ),
        ∫ idx, empiricalWhitenedGram G r ψ (fun i ↦ xQ (idx i))
            (fun i ↦ finitePoolWeight wQ xQ (residualChristoffel G r ψ) N (idx i))
          ∂(finitePoolSampleMeasure wQ xQ (residualChristoffel G r ψ) hwQ
            (fun q ↦ residualChristoffel_nonneg G r ψ (xQ q)) hSP N) =
          (1 : Matrix (Fin r) (Fin r) ℝ)) := by
  intro G
  obtain ⟨hHP, hSP_eq⟩ := candidateGram_quadrature_eq_one xQ hwQ hr1 hrM ψ hpos
  refine ⟨hHP, hSP_eq, hSP_eq ▸ Nat.cast_pos.mpr hr1, fun N q ↦ ?_, fun N hN hSP ↦ ?_⟩
  · simpa [G, hSP_eq] using l2_opNorm_finitePool_summand_le G r ψ hwQ xQ N q
  · rw [lem_unb_finitePool G wQ xQ ψ hwQ hN hSP, hHP]

/-- When the reference quadrature `(xQ, wQ)` forming `G_Q` also serves as the finite candidate
set `(ϖ, z)` (system case), `H_{P,sys} = I_r`, `S_{P,sys} = r`, every block contribution has
spectral norm at most `r / N`, and `E[Ĝ_sys^⊥] = I_r`. -/
theorem finitePool_system_same_quadrature_unbiased_and_norm
    (xQ : Fin Q → EuclideanSpace ℝ (Fin d)) {wQ : Fin Q → ℝ} (hwQ : ∀ q, 0 ≤ wQ q)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (hpos : 0 < eigenval0 (posSemidef_systemQuadratureGram xQ hwQ Ψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩) :
    let G := systemQuadratureGram xQ wQ Ψ
    systemCandidateGram wQ xQ G r Ψ = (1 : Matrix (Fin r) (Fin r) ℝ) ∧
      candidateScoreSum wQ xQ (systemChristoffel G r Ψ) = (r : ℝ) ∧
      0 < candidateScoreSum wQ xQ (systemChristoffel G r Ψ) ∧
      (∀ N q, ‖finitePoolWeight wQ xQ (systemChristoffel G r Ψ) N q •
          ((whiteningMatrix G r)ᵀ * (Ψ (xQ q))ᵀ * Ψ (xQ q) * whiteningMatrix G r)‖ ≤
          (r : ℝ) / (N : ℝ)) ∧
      (∀ N, 1 ≤ N → ∀ hSP : 0 < candidateScoreSum wQ xQ (systemChristoffel G r Ψ),
        ∫ idx, systemEmpiricalWhitenedGram G r Ψ (fun i ↦ xQ (idx i))
            (fun i ↦ finitePoolWeight wQ xQ (systemChristoffel G r Ψ) N (idx i))
          ∂(finitePoolSampleMeasure wQ xQ (systemChristoffel G r Ψ) hwQ
            (fun q ↦ systemChristoffel_nonneg G r Ψ (xQ q)) hSP N) =
          (1 : Matrix (Fin r) (Fin r) ℝ)) := by
  intro G
  obtain ⟨hHP, hSP_eq⟩ := systemCandidateGram_quadrature_eq_one xQ hwQ hr1 hrM Ψ hpos
  refine ⟨hHP, hSP_eq, hSP_eq ▸ Nat.cast_pos.mpr hr1, fun N q ↦ ?_, fun N hN hSP ↦ ?_⟩
  · simpa [G, hSP_eq] using l2_opNorm_systemFinitePool_summand_le G r Ψ hwQ xQ N q
  · rw [lem_unb_finitePool_system G wQ xQ Ψ hwQ hN hSP, hHP]

end FiniteCandidateRemark

/-! ### 3. Population and Finite-Pool Matrix Chernoff Concentration -/

section SampleComplexityConcentration

open scoped Matrix.Norms.L2Operator

/-- Bernstein quadratic lower bound on `Matrix.chernoffUpperRate` for `ε ∈ [0, 1]`:
`ε ^ 2 / 3 ≤ Matrix.chernoffUpperRate ε`. -/
theorem sq_div_three_le_chernoffUpperRate {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ^ 2 / 3 ≤ Matrix.chernoffUpperRate ε := by
  rw [Matrix.chernoffUpperRate_eq_bennettRate]
  refine le_trans ?_ (ProbabilityTheory.bernstein_rate_le_bennettRate hε0)
  exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by linarith)

/-- The sample-complexity hypothesis `(3 / ε ^ 2) * r * log (2 * r / δ) ≤ N` with
`1 ≤ r`, `ε ∈ (0, 1)`, and `δ ∈ (0, 1)` automatically implies `1 ≤ N`. -/
theorem one_le_of_sample_complexity {r N : ℕ} {ε δ : ℝ}
    (hr1 : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : (3 / ε ^ 2) * (r : ℝ) * Real.log (2 * (r : ℝ) / δ) ≤ (N : ℝ)) : 1 ≤ N := by
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have harg : (2 : ℝ) < 2 * (r : ℝ) / δ := by rw [lt_div_iff₀ hδ0]; nlinarith
  have hlog : (69 / 100 : ℝ) < Real.log (2 * (r : ℝ) / δ) :=
    lt_trans (by linarith [Real.log_two_gt_d9]) (Real.log_lt_log (by norm_num) harg)
  have h3eps : (3 : ℝ) < 3 / ε ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hε0)]; nlinarith [sq_pos_of_pos hε0]
  have h1 : (3 : ℝ) ≤ (3 / ε ^ 2) * (r : ℝ) := by nlinarith
  have h2 : (2 : ℝ) < ((3 / ε ^ 2) * (r : ℝ)) * Real.log (2 * (r : ℝ) / δ) := by nlinarith
  have hN_gt : (1 : ℝ) < (N : ℝ) := by linarith
  by_contra! hN0
  have hN_eq : N = 0 := by omega
  subst hN_eq; norm_num at hN_gt

private lemma exp_tail_bound_of_sample_complexity {r N : ℕ} {ε δ : ℝ}
    (hr1 : 1 ≤ r) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hN : (3 / ε ^ 2) * (r : ℝ) * Real.log (2 * (r : ℝ) / δ) ≤ (N : ℝ)) :
    2 * (r : ℝ) * Real.exp (-(N : ℝ) * Matrix.chernoffUpperRate ε / (r : ℝ)) ≤ δ := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have h2rδ : 0 < 2 * (r : ℝ) / δ := div_pos (by linarith) hδ0
  have hlog_le : Real.log (2 * (r : ℝ) / δ) ≤ (N : ℝ) * (ε ^ 2 / 3) / (r : ℝ) := by
    rw [le_div_iff₀ hrpos]
    have hmul : (3 / ε ^ 2) * (r : ℝ) * Real.log (2 * (r : ℝ) / δ) * (ε ^ 2 / 3) ≤
        (N : ℝ) * (ε ^ 2 / 3) := mul_le_mul_of_nonneg_right hN (by positivity)
    have hrew : (3 / ε ^ 2) * (r : ℝ) * Real.log (2 * (r : ℝ) / δ) * (ε ^ 2 / 3) =
        Real.log (2 * (r : ℝ) / δ) * (r : ℝ) := by field_simp [hε0.ne']
    linarith
  have hlog_le' : Real.log (2 * (r : ℝ) / δ) ≤ (N : ℝ) * Matrix.chernoffUpperRate ε / (r : ℝ) :=
    hlog_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sq_div_three_le_chernoffUpperRate hε0.le hε1.le) (Nat.cast_nonneg N)) hrpos.le)
  have hexp_le :
      Real.exp (-(N : ℝ) * Matrix.chernoffUpperRate ε / (r : ℝ)) ≤ δ / (2 * (r : ℝ)) := by
    rw [← inv_div (2 * (r : ℝ)) δ, ← Real.exp_log h2rδ, ← Real.exp_neg, Real.exp_le_exp]
    linarith [hlog_le', show -(N : ℝ) * Matrix.chernoffUpperRate ε / (r : ℝ) =
      -((N : ℝ) * Matrix.chernoffUpperRate ε / (r : ℝ)) by ring]
  calc
    2 * (r : ℝ) * Real.exp (-(N : ℝ) * Matrix.chernoffUpperRate ε / (r : ℝ)) ≤
        2 * (r : ℝ) * (δ / (2 * (r : ℝ))) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = δ := by field_simp [hrpos.ne']

private lemma matrix_chernoff_concentration_of_pi {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {r N : ℕ} (hr1 : 1 ≤ r) (hN1 : 1 ≤ N)
    {F : α → Matrix (Fin r) (Fin r) ℝ} (hFm : AEMeasurable F ν)
    (hFpsd : ∀ x, (F x).PosSemidef) (hFbdd : ∀ x, ‖F x‖ ≤ (r : ℝ) / (N : ℝ))
    (hFmean : ∫ x, F x ∂ν = ((N : ℝ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℝ))
    (Ghat : (Fin N → α) → Matrix (Fin r) (Fin r) ℝ)
    (hGhat : ∀ pts, Ghat pts = ∑ i : Fin N, F (pts i))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Measure.pi fun _ : Fin N ↦ ν).real {pts | 1 + ε ≤ (Ghat pts).lambdaMax} ≤
        (r : ℝ) * Real.exp (-ε ^ 2 / (3 * ((r : ℝ) / (N : ℝ)))) ∧
      (Measure.pi fun _ : Fin N ↦ ν).real {pts | (Ghat pts).lambdaMin ≤ 1 - ε} ≤
        (r : ℝ) * Real.exp (-ε ^ 2 / (2 * ((r : ℝ) / (N : ℝ)))) ∧
      1 - 2 * (r : ℝ) * Real.exp (-(N : ℝ) * Matrix.chernoffUpperRate ε / (r : ℝ)) ≤
        (Measure.pi fun _ : Fin N ↦ ν).real
          {pts | ‖Ghat pts - 1‖ ≤ ε ∧ (1 - ε) • 1 ≤ Ghat pts ∧ Ghat pts ≤ (1 + ε) • 1} := by
  let P : Measure (Fin N → α) := Measure.pi fun _ : Fin N ↦ ν
  have : Nonempty (Fin r) := ⟨⟨0, hr1⟩⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hLpos : 0 < (r : ℝ) / (N : ℝ) := div_pos hrpos hNpos
  let Y : Fin N → (Fin N → α) → Matrix (Fin r) (Fin r) ℝ := fun i pts ↦ F (pts i)
  have hY_ind : iIndepFun Y P := iIndepFun_pi (fun _ : Fin N ↦ hFm)
  have hY_meas : ∀ i : Fin N, AEMeasurable (Y i) P := fun i ↦ hFm.comp_quasiMeasurePreserving
    (measurePreserving_eval (fun _ : Fin N ↦ ν) i).quasiMeasurePreserving
  have hY_psd : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ pts ∂P, (Y i pts).PosSemidef :=
    fun i _ ↦ ae_of_all _ fun pts ↦ hFpsd (pts i)
  have hY_bdd : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ pts ∂P, ‖Y i pts‖ ≤ (r : ℝ) / (N : ℝ) :=
    fun i _ ↦ ae_of_all _ fun pts ↦ hFbdd (pts i)
  have hY_mean (i : Fin N) : ∫ pts, Y i pts ∂P = ((N : ℝ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ ν) i
    rw [show (fun pts ↦ Y i pts) = fun pts ↦ F (pts i) from rfl, ← integral_map
      (measurable_pi_apply i).aemeasurable (hmp.map_eq.symm ▸ hFm.aestronglyMeasurable),
      hmp.map_eq, hFmean]
  have hsum_mean : ∑ i ∈ (Finset.univ : Finset (Fin N)), ∫ pts, Y i pts ∂P = 1 := by
    simp [hY_mean, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hNpos.ne']
  have hlam_max : (∑ i ∈ (Finset.univ : Finset (Fin N)), ∫ pts, Y i pts ∂P).lambdaMax ≤ 1 := by
    rw [hsum_mean, Matrix.lambdaMax_one]
  have hlam_min : 1 ≤ (∑ i ∈ (Finset.univ : Finset (Fin N)), ∫ pts, Y i pts ∂P).lambdaMin := by
    rw [hsum_mean, Matrix.lambdaMin_one]
  have hup_s : P.real {pts | 1 + ε ≤ (Ghat pts).lambdaMax} ≤
      (r : ℝ) * Real.exp (-(1 / ((r : ℝ) / (N : ℝ))) * Matrix.chernoffUpperRate ε) := by
    simpa only [Y, mul_one, Fintype.card_fin, ← hGhat] using
      Matrix.matrix_chernoff_lambdaMax_ge hY_ind hY_meas hY_psd hLpos hY_bdd hlam_max hε0.le
  have hup : P.real {pts | 1 + ε ≤ (Ghat pts).lambdaMax} ≤
      (r : ℝ) * Real.exp (-ε ^ 2 / (3 * ((r : ℝ) / (N : ℝ)))) := by
    refine hup_s.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hrpos.le)
    have hrate := sq_div_three_le_chernoffUpperRate hε0.le hε1.le
    have hpos_inv : 0 ≤ 1 / ((r : ℝ) / (N : ℝ)) := by positivity
    exact (show -(1 / ((r : ℝ) / (N : ℝ))) * Matrix.chernoffUpperRate ε ≤
      -(1 / ((r : ℝ) / (N : ℝ))) * (ε ^ 2 / 3) by nlinarith).trans_eq (by field_simp [hLpos.ne'])
  have hlo_s : P.real {pts | (Ghat pts).lambdaMin ≤ 1 - ε} ≤
      (r : ℝ) * Real.exp (-(1 / ((r : ℝ) / (N : ℝ))) * Matrix.chernoffLowerRate ε) := by
    simpa only [Y, mul_one, Fintype.card_fin, ← hGhat] using
      Matrix.matrix_chernoff_lambdaMin_le hY_ind hY_meas hY_psd hLpos hY_bdd hlam_min hε0.le hε1
  have hlo : P.real {pts | (Ghat pts).lambdaMin ≤ 1 - ε} ≤
      (r : ℝ) * Real.exp (-ε ^ 2 / (2 * ((r : ℝ) / (N : ℝ)))) := by
    refine hlo_s.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hrpos.le)
    have hrate := ProbabilityTheory.sq_div_two_le_bennettRate_neg hε0.le hε1
    rw [← Matrix.chernoffLowerRate_eq_bennettRate_neg] at hrate
    have hpos_inv : 0 ≤ 1 / ((r : ℝ) / (N : ℝ)) := by positivity
    exact (show -(1 / ((r : ℝ) / (N : ℝ))) * Matrix.chernoffLowerRate ε ≤
      -(1 / ((r : ℝ) / (N : ℝ))) * (ε ^ 2 / 2) by nlinarith).trans_eq (by field_simp [hLpos.ne'])
  let X : Fin N → (Fin N → α) → Matrix (Fin r) (Fin r) ℝ := fun i pts ↦ (N : ℝ) • F (pts i)
  have hX_ind : iIndepFun X P := iIndepFun_pi (fun _ : Fin N ↦ hFm.const_smul (N : ℝ))
  have hX_meas : ∀ i : Fin N, AEMeasurable (X i) P := fun i ↦ (hY_meas i).const_smul (N : ℝ)
  have hX_psd : ∀ i : Fin N, ∀ᵐ pts ∂P, (X i pts).PosSemidef := fun i ↦
    ae_of_all _ fun pts ↦ (hFpsd (pts i)).smul hNpos.le
  have hX_bdd : ∀ i : Fin N, ∀ᵐ pts ∂P, ‖X i pts‖ ≤ (r : ℝ) := fun i ↦
    ae_of_all _ fun pts ↦ by
      rw [show X i pts = (N : ℝ) • F (pts i) from rfl, norm_smul, Real.norm_of_nonneg hNpos.le]
      exact (mul_le_mul_of_nonneg_left (hFbdd (pts i)) hNpos.le).trans_eq
        (by field_simp [hNpos.ne'])
  have hX_mean : ∀ i : Fin N, ∫ pts, X i pts ∂P = 1 := fun i ↦ by
    change ∫ pts, (N : ℝ) • Y i pts ∂P = 1
    rw [integral_smul, hY_mean i, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]
  have hloew := Matrix.matrix_chernoff_loewner_avg hN1 hX_ind hX_meas hX_psd hrpos hX_bdd hX_mean
    hε0 hε1
  have havg_eq (pts : Fin N → α) : (N : ℝ)⁻¹ • ∑ i : Fin N, X i pts = Ghat pts := by
    rw [hGhat]
    simp only [X, Finset.smul_sum, smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
  have hset_eq :
      {pts | (1 - ε) • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ (N : ℝ)⁻¹ • ∑ i : Fin N, X i pts ∧
          (N : ℝ)⁻¹ • ∑ i : Fin N, X i pts ≤ (1 + ε) • (1 : Matrix (Fin r) (Fin r) ℝ)} =
        {pts | ‖Ghat pts - 1‖ ≤ ε ∧ (1 - ε) • 1 ≤ Ghat pts ∧ Ghat pts ≤ (1 + ε) • 1} := by
    ext pts; simp only [Set.mem_ofPred_eq, havg_eq]
    have hsymm : (Ghat pts).IsSymm := by
      have hpsd : (Ghat pts).PosSemidef := by
        rw [hGhat]; exact Matrix.posSemidef_sum _ fun i _ ↦ hFpsd (pts i)
      simpa only [Matrix.IsSymm, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hpsd.isHermitian
    exact ⟨fun h ↦ ⟨(hsymm.norm_sub_one_le_iff_loewner ε).mpr h, h⟩, fun h ↦ h.2⟩
  rw [hset_eq, Fintype.card_fin] at hloew
  exact ⟨hup, hlo, hloew⟩

/-- Individual upper and lower Matrix Chernoff eigenvalue tail bounds for the scalar population
empirical whitened Gram. -/
theorem thm_sc_scalar_tails {d M r N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_residualGram hψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩)
    (hN1 : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let G := residualGram ψ μ
    let P := christoffelSampleMeasure G r ψ μ N
    let Ghat :=
      fun pts ↦ empiricalWhitenedGram G r ψ pts (fun i ↦ christoffelWeight G r ψ N (pts i))
    P.real {pts | 1 + ε ≤ (Ghat pts).lambdaMax} ≤
        (r : ℝ) * Real.exp (-ε ^ 2 / (3 * ((r : ℝ) / (N : ℝ)))) ∧
      P.real {pts | (Ghat pts).lambdaMin ≤ 1 - ε} ≤
        (r : ℝ) * Real.exp (-ε ^ 2 / (2 * ((r : ℝ) / (N : ℝ)))) := by
  intro G P Ghat
  have := isProbabilityMeasure_christoffelMeasure hψ hr1 hrM hpos
  have hres := matrix_chernoff_concentration_of_pi hr1 hN1
    (integrable_christoffelWeight_smul_vecMulVec G r hψ N).aestronglyMeasurable.aemeasurable
    (fun x ↦ (Matrix.posSemidef_vecMulVec_self_star _).smul (christoffelWeight_nonneg G r ψ N x))
    (l2_opNorm_christoffelContribution_le G r ψ N)
    (integral_christoffelWeight_smul_vecMulVec hψ hN1 hr1 hrM hpos)
    Ghat (fun pts ↦ empiricalWhitenedGram_def G r ψ pts _) hε0 hε1
  rw [← christoffelSampleMeasure_def] at hres
  exact ⟨hres.1, hres.2.1⟩

/-- Individual upper and lower Matrix Chernoff eigenvalue tail bounds for the system population
empirical whitened Gram. -/
theorem thm_sc_system_tails {d s M r N : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_systemGram hΨ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩)
    (hN1 : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let G := systemGram Ψ μ
    let P := systemChristoffelSampleMeasure G r Ψ μ N
    let Ghat := fun pts ↦
      systemEmpiricalWhitenedGram G r Ψ pts (fun i ↦ systemChristoffelWeight G r Ψ N (pts i))
    P.real {pts | 1 + ε ≤ (Ghat pts).lambdaMax} ≤
        (r : ℝ) * Real.exp (-ε ^ 2 / (3 * ((r : ℝ) / (N : ℝ)))) ∧
      P.real {pts | (Ghat pts).lambdaMin ≤ 1 - ε} ≤
        (r : ℝ) * Real.exp (-ε ^ 2 / (2 * ((r : ℝ) / (N : ℝ)))) := by
  intro G P Ghat
  have := isProbabilityMeasure_systemChristoffelMeasure hΨ hr1 hrM hpos
  have hres := matrix_chernoff_concentration_of_pi hr1 hN1
    (integrable_systemChristoffelWeight_smul_contribution
      G r hΨ N).aestronglyMeasurable.aemeasurable
    (fun x ↦ posSemidef_systemGramContribution G r Ψ x (systemChristoffelWeight_nonneg G r Ψ N x))
    (l2_opNorm_systemChristoffelContribution_le G r Ψ N)
    (integral_systemChristoffelWeight_smul_contribution hΨ hN1 hr1 hrM hpos)
    Ghat (fun pts ↦ systemEmpiricalWhitenedGram_def G r Ψ pts _) hε0 hε1
  rw [← systemChristoffelSampleMeasure_def] at hres
  exact ⟨hres.1, hres.2.1⟩

/-- Scalar population residual-Gram concentration: under
`N ≥ (3 / ε ^ 2) * r * log (2 * r / δ)`, with `christoffelSampleMeasure`-probability at least
`1 - δ`, `‖Ĝ^⊥ - I_r‖ ≤ ε` and `(1 - ε) • I_r ≤ Ĝ^⊥ ≤ (1 + ε) • I_r`. -/
theorem thm_sc_scalar {d M r N : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hψ : ∀ m : Fin M, MemLp (fun x ↦ ψ x m) 2 μ) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_residualGram hψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : (3 / ε ^ 2) * (r : ℝ) * Real.log (2 * (r : ℝ) / δ) ≤ (N : ℝ)) :
    (christoffelSampleMeasure (residualGram ψ μ) r ψ μ N).real
      {pts | ‖empiricalWhitenedGram (residualGram ψ μ) r ψ pts
          (fun i ↦ christoffelWeight (residualGram ψ μ) r ψ N (pts i)) - 1‖ ≤ ε ∧
        (1 - ε) • 1 ≤ empiricalWhitenedGram (residualGram ψ μ) r ψ pts
          (fun i ↦ christoffelWeight (residualGram ψ μ) r ψ N (pts i)) ∧
        empiricalWhitenedGram (residualGram ψ μ) r ψ pts
          (fun i ↦ christoffelWeight (residualGram ψ μ) r ψ N (pts i)) ≤ (1 + ε) • 1} ≥
      1 - δ := by
  have hN1 := one_le_of_sample_complexity hr1 hε0 hε1 hδ0 hδ1 hN
  have := isProbabilityMeasure_christoffelMeasure hψ hr1 hrM hpos
  let G := residualGram ψ μ
  let Ghat : (Fin N → EuclideanSpace ℝ (Fin d)) → Matrix (Fin r) (Fin r) ℝ :=
    fun pts ↦ empiricalWhitenedGram G r ψ pts (fun i ↦ christoffelWeight G r ψ N (pts i))
  have hres := (matrix_chernoff_concentration_of_pi hr1 hN1
    (integrable_christoffelWeight_smul_vecMulVec G r hψ N).aestronglyMeasurable.aemeasurable
    (fun x ↦ (Matrix.posSemidef_vecMulVec_self_star _).smul (christoffelWeight_nonneg G r ψ N x))
    (l2_opNorm_christoffelContribution_le G r ψ N)
    (integral_christoffelWeight_smul_vecMulVec hψ hN1 hr1 hrM hpos)
    Ghat (fun pts ↦ empiricalWhitenedGram_def G r ψ pts _) hε0 hε1).2.2
  rw [← christoffelSampleMeasure_def] at hres
  exact (sub_le_sub_left (exp_tail_bound_of_sample_complexity hr1 hε0 hε1 hδ0 hN) 1).trans hres

/-- System population residual-Gram concentration: under
`N ≥ (3 / ε ^ 2) * r * log (2 * r / δ)`, with `systemChristoffelSampleMeasure`-probability at least
`1 - δ`, `‖Ĝ_sys^⊥ - I_r‖ ≤ ε` and `(1 - ε) • I_r ≤ Ĝ_sys^⊥ ≤ (1 + ε) • I_r`. -/
theorem thm_sc_system {d s M r N : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hΨ : ∀ (a : Fin s) (m : Fin M), MemLp (fun x ↦ Ψ x a m) 2 μ) (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hpos : 0 < eigenval0 (posSemidef_systemGram hΨ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : (3 / ε ^ 2) * (r : ℝ) * Real.log (2 * (r : ℝ) / δ) ≤ (N : ℝ)) :
    (systemChristoffelSampleMeasure (systemGram Ψ μ) r Ψ μ N).real
      {pts | ‖systemEmpiricalWhitenedGram (systemGram Ψ μ) r Ψ pts
          (fun i ↦ systemChristoffelWeight (systemGram Ψ μ) r Ψ N (pts i)) - 1‖ ≤ ε ∧
        (1 - ε) • 1 ≤ systemEmpiricalWhitenedGram (systemGram Ψ μ) r Ψ pts
          (fun i ↦ systemChristoffelWeight (systemGram Ψ μ) r Ψ N (pts i)) ∧
        systemEmpiricalWhitenedGram (systemGram Ψ μ) r Ψ pts
          (fun i ↦ systemChristoffelWeight (systemGram Ψ μ) r Ψ N (pts i)) ≤ (1 + ε) • 1} ≥
      1 - δ := by
  have hN1 := one_le_of_sample_complexity hr1 hε0 hε1 hδ0 hδ1 hN
  have := isProbabilityMeasure_systemChristoffelMeasure hΨ hr1 hrM hpos
  let G := systemGram Ψ μ
  let Ghat : (Fin N → EuclideanSpace ℝ (Fin d)) → Matrix (Fin r) (Fin r) ℝ :=
    fun pts ↦
      systemEmpiricalWhitenedGram G r Ψ pts (fun i ↦ systemChristoffelWeight G r Ψ N (pts i))
  have hres := (matrix_chernoff_concentration_of_pi hr1 hN1
    (integrable_systemChristoffelWeight_smul_contribution
      G r hΨ N).aestronglyMeasurable.aemeasurable
    (fun x ↦ posSemidef_systemGramContribution G r Ψ x (systemChristoffelWeight_nonneg G r Ψ N x))
    (l2_opNorm_systemChristoffelContribution_le G r Ψ N)
    (integral_systemChristoffelWeight_smul_contribution hΨ hN1 hr1 hrM hpos)
    Ghat (fun pts ↦ systemEmpiricalWhitenedGram_def G r Ψ pts _) hε0 hε1).2.2
  rw [← systemChristoffelSampleMeasure_def] at hres
  exact (sub_le_sub_left (exp_tail_bound_of_sample_complexity hr1 hε0 hε1 hδ0 hN) 1).trans hres

private lemma integral_finitePool_single_of_quadrature {d Q r N : ℕ}
    (wQ : Fin Q → ℝ) (xQ : Fin Q → EuclideanSpace ℝ (Fin d))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hwQ : ∀ q, 0 ≤ wQ q)
    (hK : ∀ q, 0 ≤ K (xQ q)) (hSP : 0 < candidateScoreSum wQ xQ K) (hN1 : 1 ≤ N)
    (Mmat : Fin Q → Matrix (Fin r) (Fin r) ℝ) (hzero : ∀ q, K (xQ q) = 0 → Mmat q = 0)
    (hsum1 : ∑ q : Fin Q, wQ q • Mmat q = (1 : Matrix (Fin r) (Fin r) ℝ)) :
    ∫ q : Fin Q, finitePoolWeight wQ xQ K N q • Mmat q
      ∂(finitePoolPMF wQ xQ K hwQ hK hSP).toMeasure =
      ((N : ℝ)⁻¹) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [PMF.integral_eq_sum]
  have hterm (q : Fin Q) :
      ((finitePoolPMF wQ xQ K hwQ hK hSP q).toReal) • (finitePoolWeight wQ xQ K N q • Mmat q) =
        ((N : ℝ)⁻¹) • (wQ q • Mmat q) := by
    rw [finitePoolPMF_toReal]
    by_cases hKq : K (xQ q) = 0
    · simp only [hKq, hzero q hKq, mul_zero, zero_div, smul_zero]
    · simp only [finitePoolWeight_of_pos wQ xQ K N ((hK q).lt_of_ne' hKq), smul_smul]
      congr 1; field_simp [hSP.ne', hN0, hKq]
  rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← Finset.smul_sum, hsum1]

/-- Scalar conditional finite-candidate concentration: when `(xQ, wQ)` is also used to build
`G_Q = quadratureGram xQ wQ ψ`, `H_P = I_r` and `S_P = r`, yielding the same
`N ≥ (3 / ε ^ 2) * r * log (2 * r / δ)` concentration bound. -/
theorem thm_sc_finitePool_scalar {d M Q r N : ℕ}
    (xQ : Fin Q → EuclideanSpace ℝ (Fin d)) {wQ : Fin Q → ℝ} (hwQ : ∀ q, 0 ≤ wQ q)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (ψ : EuclideanSpace ℝ (Fin d) → Fin M → ℝ)
    (hpos : 0 < eigenval0 (posSemidef_quadratureGram xQ hwQ ψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : (3 / ε ^ 2) * (r : ℝ) * Real.log (2 * (r : ℝ) / δ) ≤ (N : ℝ)) :
    let G := quadratureGram xQ wQ ψ
    let hSP : 0 < candidateScoreSum wQ xQ (residualChristoffel G r ψ) := by
      rw [(candidateGram_quadrature_eq_one xQ hwQ hr1 hrM ψ hpos).2]
      exact Nat.cast_pos.mpr hr1
    (finitePoolSampleMeasure wQ xQ (residualChristoffel G r ψ) hwQ
      (fun q ↦ residualChristoffel_nonneg G r ψ (xQ q)) hSP N).real
      {idx | ‖empiricalWhitenedGram G r ψ (fun i ↦ xQ (idx i))
            (fun i ↦ finitePoolWeight wQ xQ (residualChristoffel G r ψ) N (idx i)) - 1‖ ≤ ε ∧
          (1 - ε) • 1 ≤ empiricalWhitenedGram G r ψ (fun i ↦ xQ (idx i))
            (fun i ↦ finitePoolWeight wQ xQ (residualChristoffel G r ψ) N (idx i)) ∧
          empiricalWhitenedGram G r ψ (fun i ↦ xQ (idx i))
            (fun i ↦ finitePoolWeight wQ xQ (residualChristoffel G r ψ) N (idx i)) ≤
            (1 + ε) • 1} ≥
      1 - δ := by
  intro G hSP
  have hN1 := one_le_of_sample_complexity hr1 hε0 hε1 hδ0 hδ1 hN
  have hquad := finitePool_same_quadrature_unbiased_and_norm xQ hwQ hr1 hrM ψ hpos
  dsimp only at hquad
  let K := residualChristoffel G r ψ
  let Mmat : Fin Q → Matrix (Fin r) (Fin r) ℝ := fun q ↦
    Matrix.vecMulVec (whitenedResidual G r ψ (xQ q)) (whitenedResidual G r ψ (xQ q))
  let F : Fin Q → Matrix (Fin r) (Fin r) ℝ := fun q ↦ finitePoolWeight wQ xQ K N q • Mmat q
  have hK : ∀ q, 0 ≤ K (xQ q) := fun q ↦ residualChristoffel_nonneg G r ψ (xQ q)
  have hFmean : ∫ q, F q ∂(finitePoolPMF wQ xQ K hwQ hK hSP).toMeasure = ((N : ℝ)⁻¹) • 1 :=
    integral_finitePool_single_of_quadrature wQ xQ K hwQ hK hSP hN1 Mmat
      (fun q hq ↦ by
        dsimp only [Mmat]
        rw [(residualChristoffel_eq_zero_iff G r ψ (xQ q)).mp hq, Matrix.vecMulVec_zero])
      (by simpa only [candidateGram_def, empiricalWhitenedGram_def, Mmat] using hquad.1)
  let Ghat : (Fin N → Fin Q) → Matrix (Fin r) (Fin r) ℝ := fun idx ↦
    empiricalWhitenedGram G r ψ (fun i ↦ xQ (idx i)) (fun i ↦ finitePoolWeight wQ xQ K N (idx i))
  have hres := (matrix_chernoff_concentration_of_pi hr1 hN1 (measurable_of_finite F).aemeasurable
    (fun q ↦ (Matrix.posSemidef_vecMulVec_self_star _).smul (finitePoolWeight_nonneg hwQ xQ hK N q))
    (hquad.2.2.2.1 N) hFmean Ghat (fun idx ↦ empiricalWhitenedGram_def G r ψ _ _) hε0 hε1).2.2
  rw [← finitePoolSampleMeasure_def] at hres
  exact (sub_le_sub_left (exp_tail_bound_of_sample_complexity hr1 hε0 hε1 hδ0 hN) 1).trans hres

/-- System conditional finite-candidate concentration: when `(xQ, wQ)` is also used to build
`G_Q = systemQuadratureGram xQ wQ Ψ`, `H_{P,sys} = I_r` and `S_{P,sys} = r`, yielding the same
`N ≥ (3 / ε ^ 2) * r * log (2 * r / δ)` concentration bound. -/
theorem thm_sc_finitePool_system {d s M Q r N : ℕ}
    (xQ : Fin Q → EuclideanSpace ℝ (Fin d)) {wQ : Fin Q → ℝ} (hwQ : ∀ q, 0 ≤ wQ q)
    (hr1 : 1 ≤ r) (hrM : r ≤ M) (Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin s) (Fin M) ℝ)
    (hpos : 0 < eigenval0 (posSemidef_systemQuadratureGram xQ hwQ Ψ)
      ⟨r - 1, lt_of_lt_of_le (Nat.sub_lt hr1 Nat.zero_lt_one) hrM⟩)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hN : (3 / ε ^ 2) * (r : ℝ) * Real.log (2 * (r : ℝ) / δ) ≤ (N : ℝ)) :
    let G := systemQuadratureGram xQ wQ Ψ
    let hSP : 0 < candidateScoreSum wQ xQ (systemChristoffel G r Ψ) := by
      rw [(systemCandidateGram_quadrature_eq_one xQ hwQ hr1 hrM Ψ hpos).2]
      exact Nat.cast_pos.mpr hr1
    (finitePoolSampleMeasure wQ xQ (systemChristoffel G r Ψ) hwQ
      (fun q ↦ systemChristoffel_nonneg G r Ψ (xQ q)) hSP N).real
      {idx | ‖systemEmpiricalWhitenedGram G r Ψ (fun i ↦ xQ (idx i))
            (fun i ↦ finitePoolWeight wQ xQ (systemChristoffel G r Ψ) N (idx i)) - 1‖ ≤ ε ∧
          (1 - ε) • 1 ≤ systemEmpiricalWhitenedGram G r Ψ (fun i ↦ xQ (idx i))
            (fun i ↦ finitePoolWeight wQ xQ (systemChristoffel G r Ψ) N (idx i)) ∧
          systemEmpiricalWhitenedGram G r Ψ (fun i ↦ xQ (idx i))
            (fun i ↦ finitePoolWeight wQ xQ (systemChristoffel G r Ψ) N (idx i)) ≤
            (1 + ε) • 1} ≥
      1 - δ := by
  intro G hSP
  have hN1 := one_le_of_sample_complexity hr1 hε0 hε1 hδ0 hδ1 hN
  have hquad := finitePool_system_same_quadrature_unbiased_and_norm xQ hwQ hr1 hrM Ψ hpos
  dsimp only at hquad
  let K := systemChristoffel G r Ψ
  let Mmat : Fin Q → Matrix (Fin r) (Fin r) ℝ := fun q ↦
    (whiteningMatrix G r)ᵀ * (Ψ (xQ q))ᵀ * Ψ (xQ q) * whiteningMatrix G r
  let F : Fin Q → Matrix (Fin r) (Fin r) ℝ := fun q ↦ finitePoolWeight wQ xQ K N q • Mmat q
  have hK : ∀ q, 0 ≤ K (xQ q) := fun q ↦ systemChristoffel_nonneg G r Ψ (xQ q)
  have hFmean : ∫ q, F q ∂(finitePoolPMF wQ xQ K hwQ hK hSP).toMeasure = ((N : ℝ)⁻¹) • 1 :=
    integral_finitePool_single_of_quadrature wQ xQ K hwQ hK hSP hN1 Mmat
      (fun q hq ↦ by
        rw [show Mmat q = (Ψ (xQ q) * whiteningMatrix G r)ᵀ * (Ψ (xQ q) * whiteningMatrix G r) by
            simp only [Mmat, Matrix.transpose_mul, Matrix.mul_assoc],
          (systemChristoffel_eq_zero_iff G r Ψ (xQ q)).mp hq,
          Matrix.transpose_zero, Matrix.zero_mul])
      (by simpa only [systemCandidateGram_def, systemEmpiricalWhitenedGram_def, Mmat] using hquad.1)
  let Ghat : (Fin N → Fin Q) → Matrix (Fin r) (Fin r) ℝ := fun idx ↦
    systemEmpiricalWhitenedGram G r Ψ (fun i ↦ xQ (idx i))
      (fun i ↦ finitePoolWeight wQ xQ K N (idx i))
  have hres := (matrix_chernoff_concentration_of_pi hr1 hN1 (measurable_of_finite F).aemeasurable
    (fun q ↦ posSemidef_systemGramContribution G r Ψ (xQ q) (finitePoolWeight_nonneg hwQ xQ hK N q))
    (hquad.2.2.2.1 N) hFmean Ghat (fun idx ↦ systemEmpiricalWhitenedGram_def G r Ψ _ _) hε0 hε1).2.2
  rw [← finitePoolSampleMeasure_def] at hres
  exact (sub_le_sub_left (exp_tail_bound_of_sample_complexity hr1 hε0 hε1 hδ0 hN) 1).trans hres

end SampleComplexityConcentration

end Papers.arxiv_2607_13382
