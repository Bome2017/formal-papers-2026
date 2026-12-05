module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Zhang, Wei Feng, Chao Dong, Ning Ge,
   Qihui Wu, "Mission Efficiency Optimization in Low-Altitude Economy: Adaptive Power Allocation
   for Coordinating Heterogeneous Aircraft Swarms", arXiv:2609.39776 (v1),
   https://arxiv.org/abs/2609.39776. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2609_39776.Convexity
public import Papers.arxiv_2609_39776.Subproblems

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Primal-Dual Steepest Descent Algorithm, Minimax Duality, and End-to-End LQR Optimality

Diagonal Hessian eigenvalue and operator-norm bounds, primal-dual step-length constants, weak and
strong minimax duality for problem (P2), end-to-end equivalence with problem (P1), Algorithm 1,
feasible-region invariance (Remark 1), certified stopping optimality, and a
concrete heterogeneous two-aircraft (`Fin 2`) witness from Section II and Section III of Jiarui
Zhang, Wei Feng, Chao Dong, Ning Ge, and Qihui Wu, *"Mission Efficiency Optimization in
Low-Altitude Economy: Adaptive Power Allocation for Coordinating Heterogeneous Aircraft Swarms"*
(`arXiv:2609.39776v1`), proved under standard Lean axioms.

## Main declarations

- **Diagonal Hessians and step-length constants (`\label{steplength1}`–`\label{steplength4}`)**:
  `Papers.arxiv_2609_39776.hessianWWDiag`, `Papers.arxiv_2609_39776.negHessianPPDiag`,
  `Papers.arxiv_2609_39776.hessianWPDiag`, `Papers.arxiv_2609_39776.rayleigh_hessianWWDiag`,
  `Papers.arxiv_2609_39776.rayleigh_negHessianPPDiag`,
  `Papers.arxiv_2609_39776.opNorm_sq_hessianWPDiag`, `Papers.arxiv_2609_39776.lambdaWP`,
  `Papers.arxiv_2609_39776.lambdaPW`, `Papers.arxiv_2609_39776.mixedNormBoundM`,
  `Papers.arxiv_2609_39776.tildeSigma`, `Papers.arxiv_2609_39776.pdsdStepLength`,
  `Papers.arxiv_2609_39776.lambdaWP_pos`, `Papers.arxiv_2609_39776.lambdaPW_pos`,
  `Papers.arxiv_2609_39776.mixedNormBoundM_pos`, `Papers.arxiv_2609_39776.tildeSigma_pos`,
  `Papers.arxiv_2609_39776.pdsdStepLength_mem_Ioc`.
- **Weak/strong duality, saddle solution of (P2), and equivalence with (P1)**:
  `Papers.arxiv_2609_39776.optimalValueP4_le_optimalValueP3`,
  `Papers.arxiv_2609_39776.hasDerivAt_subchannelRate_optimalAuxP4`,
  `Papers.arxiv_2609_39776.strictMonoOn_subchannelRate_optimalAuxP4`,
  `Papers.arxiv_2609_39776.strictConcaveOn_subchannelRate_optimalAuxP4`,
  `Papers.arxiv_2609_39776.convex_reducedFeasibleP2`,
  `Papers.arxiv_2609_39776.isCompact_reducedFeasibleP2`,
  `Papers.arxiv_2609_39776.existsUnique_optimalPowerP2`,
  `Papers.arxiv_2609_39776.optimalPowerP2`, `Papers.arxiv_2609_39776.optimalAuxP2`,
  `Papers.arxiv_2609_39776.optimalRateP2`, `Papers.arxiv_2609_39776.algorithmOutputLQR`,
  `Papers.arxiv_2609_39776.optimalP2_fixedPoint_and_zeroGap`,
  `Papers.arxiv_2609_39776.isSaddlePointOn_totalSubchannelRate_optimalP2`,
  `Papers.arxiv_2609_39776.isLeast_lqrCost_p1`,
  `Papers.arxiv_2609_39776.isEmpty_isFeasibleP1_of_rate_le`.
- **Algorithm 1, feasible-region invariance, and certified termination**:
  `Papers.arxiv_2609_39776.initW`, `Papers.arxiv_2609_39776.initP`,
  `Papers.arxiv_2609_39776.hatW`, `Papers.arxiv_2609_39776.hatP`,
  `Papers.arxiv_2609_39776.nextW`, `Papers.arxiv_2609_39776.nextP`,
  `Papers.arxiv_2609_39776.pdsdIter`, `Papers.arxiv_2609_39776.pdsdGap`,
  `Papers.arxiv_2609_39776.isFeasibleP2_initW_initP`,
  `Papers.arxiv_2609_39776.pdsdIter_feasible_invariant`,
  `Papers.arxiv_2609_39776.pdsdIter_primalDual_bracket`,
  `Papers.arxiv_2609_39776.pdsdIter_certified_delta_optimal`,
  `Papers.arxiv_2609_39776.pdsdIter_exact_optimal_of_gap_zero`.
- **Non-degenerate heterogeneous `Fin 2` witness**:
  `Papers.arxiv_2609_39776.nonvacuity_fin2_swarm_lti_witness`.

## Source correspondence

Read against `Manuscript.tex` (`arXiv:2609.39776v1`), lines
130–162 and lines 231–276 (`\label{steplength1}`–
`\label{steplength4}`, Algorithm 1 `\label{suanfa}`, and Remark 1).

## Formalization Notes

None in the step-length definitions, Algorithm 1, or Remark 1 once the repaired subproblem-(P3)
operator `optimalPowerP3` from `Papers.arxiv_2609_39776.Subproblems` is used; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_39776

open Filter Matrix Real Set
open scoped BigOperators Topology

section DiagonalHessiansAndStepLength

/-- Diagonal second-derivative block `∇²_{ww} R(w, p)` across the `K` orthogonal subchannels. -/
noncomputable def hessianWWDiag {K : Type*} [DecidableEq K] (C : SwarmDownlink K)
    (w p : K → ℝ) : Matrix K K ℝ :=
  Matrix.diagonal fun k ↦ subchannelRateHessWW C k (w k) (p k)
lemma hessianWWDiag_def {K : Type*} [DecidableEq K] (C : SwarmDownlink K) (w p : K → ℝ) :
    hessianWWDiag C w p = Matrix.diagonal fun k ↦ subchannelRateHessWW C k (w k) (p k) := by rfl
@[simp, grind =]
lemma hessianWWDiag_apply {K : Type*} [DecidableEq K] (C : SwarmDownlink K) (w p : K → ℝ)
    (i j : K) :
    hessianWWDiag C w p i j = if i = j then subchannelRateHessWW C i (w i) (p i) else 0 := by
  rw [hessianWWDiag_def, Matrix.diagonal_apply]

/-- Negated diagonal second-derivative block `-∇²_{pp} R(w, p)` across the `K` subchannels. -/
noncomputable def negHessianPPDiag {K : Type*} [DecidableEq K] (C : SwarmDownlink K)
    (w p : K → ℝ) : Matrix K K ℝ :=
  Matrix.diagonal fun k ↦ -subchannelRateHessPP C k (w k) (p k)
lemma negHessianPPDiag_def {K : Type*} [DecidableEq K] (C : SwarmDownlink K) (w p : K → ℝ) :
    negHessianPPDiag C w p = Matrix.diagonal fun k ↦ -subchannelRateHessPP C k (w k) (p k) := by
  rfl
@[simp, grind =]
lemma negHessianPPDiag_apply {K : Type*} [DecidableEq K] (C : SwarmDownlink K) (w p : K → ℝ)
    (i j : K) :
    negHessianPPDiag C w p i j = if i = j then -subchannelRateHessPP C i (w i) (p i) else 0 := by
  rw [negHessianPPDiag_def, Matrix.diagonal_apply]

/-- Diagonal mixed second-derivative block `∇²_{wp} R(w, p)` across the `K` subchannels. -/
noncomputable def hessianWPDiag {K : Type*} [DecidableEq K] (C : SwarmDownlink K)
    (w p : K → ℝ) : Matrix K K ℝ :=
  Matrix.diagonal fun k ↦ subchannelRateMixed C k (w k) (p k)
lemma hessianWPDiag_def {K : Type*} [DecidableEq K] (C : SwarmDownlink K) (w p : K → ℝ) :
    hessianWPDiag C w p = Matrix.diagonal fun k ↦ subchannelRateMixed C k (w k) (p k) := by rfl
@[simp, grind =]
lemma hessianWPDiag_apply {K : Type*} [DecidableEq K] (C : SwarmDownlink K) (w p : K → ℝ)
    (i j : K) :
    hessianWPDiag C w p i j = if i = j then subchannelRateMixed C i (w i) (p i) else 0 := by
  rw [hessianWPDiag_def, Matrix.diagonal_apply]

private lemma sum_mul_sq_pi_single_one {K : Type*} [Fintype K] [DecidableEq K]
    (d : K → ℝ) (k₀ : K) :
    ∑ k : K, d k * ((Pi.single k₀ (1 : ℝ) : K → ℝ) k) ^ 2 = d k₀ := by
  rw [Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))

private lemma sum_sq_pi_single_one {K : Type*} [Fintype K] [DecidableEq K] (k₀ : K) :
    ∑ k : K, ((Pi.single k₀ (1 : ℝ) : K → ℝ) k) ^ 2 = (1 : ℝ) := by
  simpa using sum_mul_sq_pi_single_one (fun _ ↦ (1 : ℝ)) k₀

private lemma rayleigh_diagonal_inf {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (d : K → ℝ) :
    (∀ v : K → ℝ, (Finset.univ.inf' Finset.univ_nonempty d) * ∑ k, (v k) ^ 2 ≤
        v ⬝ᵥ (Matrix.diagonal d *ᵥ v)) ∧
      ∃ k₀ : K,
        Pi.single k₀ (1 : ℝ) ⬝ᵥ (Matrix.diagonal d *ᵥ Pi.single k₀ (1 : ℝ)) =
          (Finset.univ.inf' Finset.univ_nonempty d) *
            ∑ k : K, ((Pi.single k₀ (1 : ℝ) : K → ℝ) k) ^ 2 ∧
          ∑ k : K, ((Pi.single k₀ (1 : ℝ) : K → ℝ) k) ^ 2 = 1 := by
  have hquad : ∀ v : K → ℝ, v ⬝ᵥ (Matrix.diagonal d *ᵥ v) = ∑ k, d k * (v k) ^ 2 := fun v ↦ by
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [hquad, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ k)) (sq_nonneg _)
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
    refine ⟨k₀, ?_, sum_sq_pi_single_one k₀⟩
    rw [hquad, sum_mul_sq_pi_single_one, sum_sq_pi_single_one, mul_one, hk₀]

/-- Quadratic-form identity for `hessianWWDiag`. -/
theorem dotProduct_hessianWWDiag_mulVec {K : Type*} [Fintype K] [DecidableEq K]
    (C : SwarmDownlink K) (w p v : K → ℝ) :
    v ⬝ᵥ (hessianWWDiag C w p *ᵥ v) = ∑ k, subchannelRateHessWW C k (w k) (p k) * (v k) ^ 2 := by
  rw [hessianWWDiag_def]; simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Tight Rayleigh-quotient characterization showing that the smallest eigenvalue of
`hessianWWDiag C w p` is `inf'_k subchannelRateHessWW C k (w k) (p k)`, attained on a standard
basis vector. -/
theorem rayleigh_hessianWWDiag {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (C : SwarmDownlink K) (w p : K → ℝ) :
    (∀ v : K → ℝ,
      (Finset.univ.inf' Finset.univ_nonempty fun k ↦ subchannelRateHessWW C k (w k) (p k)) *
        ∑ k, (v k) ^ 2 ≤ v ⬝ᵥ (hessianWWDiag C w p *ᵥ v)) ∧
      ∃ k₀ : K,
        Pi.single k₀ (1 : ℝ) ⬝ᵥ (hessianWWDiag C w p *ᵥ Pi.single k₀ (1 : ℝ)) =
          (Finset.univ.inf' Finset.univ_nonempty fun k ↦ subchannelRateHessWW C k (w k) (p k)) *
            ∑ k : K, ((Pi.single k₀ (1 : ℝ) : K → ℝ) k) ^ 2 ∧
          ∑ k : K, ((Pi.single k₀ (1 : ℝ) : K → ℝ) k) ^ 2 = 1 := by
  rw [hessianWWDiag_def]; exact rayleigh_diagonal_inf fun k ↦ subchannelRateHessWW C k (w k) (p k)

/-- Quadratic-form identity for `negHessianPPDiag`. -/
theorem dotProduct_negHessianPPDiag_mulVec {K : Type*} [Fintype K] [DecidableEq K]
    (C : SwarmDownlink K) (w p v : K → ℝ) :
    v ⬝ᵥ (negHessianPPDiag C w p *ᵥ v) =
      ∑ k, -subchannelRateHessPP C k (w k) (p k) * (v k) ^ 2 := by
  rw [negHessianPPDiag_def]; simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Tight Rayleigh-quotient characterization showing that the smallest eigenvalue of
`negHessianPPDiag C w p` is `inf'_k (-subchannelRateHessPP C k (w k) (p k))`, attained on a
standard basis vector. -/
theorem rayleigh_negHessianPPDiag {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (C : SwarmDownlink K) (w p : K → ℝ) :
    (∀ v : K → ℝ,
      (Finset.univ.inf' Finset.univ_nonempty fun k ↦ -subchannelRateHessPP C k (w k) (p k)) *
        ∑ k, (v k) ^ 2 ≤ v ⬝ᵥ (negHessianPPDiag C w p *ᵥ v)) ∧
      ∃ k₀ : K,
        Pi.single k₀ (1 : ℝ) ⬝ᵥ (negHessianPPDiag C w p *ᵥ Pi.single k₀ (1 : ℝ)) =
          (Finset.univ.inf' Finset.univ_nonempty fun k ↦ -subchannelRateHessPP C k (w k) (p k)) *
            ∑ k : K, ((Pi.single k₀ (1 : ℝ) : K → ℝ) k) ^ 2 ∧
          ∑ k : K, ((Pi.single k₀ (1 : ℝ) : K → ℝ) k) ^ 2 = 1 := by
  rw [negHessianPPDiag_def]
  exact rayleigh_diagonal_inf fun k ↦ -subchannelRateHessPP C k (w k) (p k)

/-- Squared Euclidean action identity for `hessianWPDiag`. -/
theorem sum_sq_hessianWPDiag_mulVec {K : Type*} [Fintype K] [DecidableEq K]
    (C : SwarmDownlink K) (w p v : K → ℝ) :
    ∑ k, (hessianWPDiag C w p *ᵥ v) k ^ 2 =
      ∑ k, (subchannelRateMixedAbs C k (w k) (p k)) ^ 2 * (v k) ^ 2 := by
  rw [hessianWPDiag_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_diagonal, mul_pow, ← sq_abs (subchannelRateMixed C k (w k) (p k)),
    abs_subchannelRateMixed]

/-- Tight Euclidean `L²` operator-norm characterization showing that the spectral/operator norm
of `hessianWPDiag C w p` equals `sup'_k subchannelRateMixedAbs C k (w k) (p k)`, attained on a
standard basis vector. -/
theorem opNorm_sq_hessianWPDiag {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (C : SwarmDownlink K) (w p : K → ℝ) :
    (∀ v : K → ℝ, ∑ k, (hessianWPDiag C w p *ᵥ v) k ^ 2 ≤
        (Finset.univ.sup' Finset.univ_nonempty fun k ↦ subchannelRateMixedAbs C k (w k) (p k)) ^ 2 *
          ∑ k, (v k) ^ 2) ∧
      ∃ k₀ : K,
        ∑ k, (hessianWPDiag C w p *ᵥ (Pi.single k₀ (1 : ℝ) : K → ℝ)) k ^ 2 =
          (Finset.univ.sup' Finset.univ_nonempty
              fun k ↦ subchannelRateMixedAbs C k (w k) (p k)) ^ 2 *
            ∑ k : K, ((Pi.single k₀ (1 : ℝ) : K → ℝ) k) ^ 2 ∧
          ∑ k : K, ((Pi.single k₀ (1 : ℝ) : K → ℝ) k) ^ 2 = 1 := by
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [sum_sq_hessianWPDiag_mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hnn : 0 ≤ subchannelRateMixedAbs C k (w k) (p k) := by
      rw [← abs_subchannelRateMixed]; exact abs_nonneg _
    exact pow_le_pow_left₀ hnn
      (Finset.le_sup' (fun j ↦ subchannelRateMixedAbs C j (w j) (p j)) (Finset.mem_univ k)) 2
  · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k ↦ subchannelRateMixedAbs C k (w k) (p k))
    refine ⟨k₀, ?_, sum_sq_pi_single_one k₀⟩
    rw [sum_sq_hessianWPDiag_mulVec, sum_mul_sq_pi_single_one, sum_sq_pi_single_one, mul_one, hk₀]

/-- Infimum smallest eigenvalue `λ_{w,p}` of `∇²_{ww} R(w, p)` over the feasible region of (P2). -/
noncomputable def lambdaWP {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) : ℝ :=
  sInf ((fun z : (K → ℝ) × (K → ℝ) ↦
    Finset.univ.inf' Finset.univ_nonempty fun k ↦ subchannelRateHessWW C k (z.1 k) (z.2 k)) ''
    {z | IsFeasibleP2 C z.1 z.2})
lemma lambdaWP_def {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    lambdaWP C = sInf ((fun z : (K → ℝ) × (K → ℝ) ↦
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ subchannelRateHessWW C k (z.1 k) (z.2 k)) ''
      {z | IsFeasibleP2 C z.1 z.2}) := by rfl

/-- Infimum smallest eigenvalue `λ_{p,w}` of `-∇²_{pp} R(w, p)` over the feasible region of (P2). -/
noncomputable def lambdaPW {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) : ℝ :=
  sInf ((fun z : (K → ℝ) × (K → ℝ) ↦
    Finset.univ.inf' Finset.univ_nonempty fun k ↦ -subchannelRateHessPP C k (z.1 k) (z.2 k)) ''
    {z | IsFeasibleP2 C z.1 z.2})
lemma lambdaPW_def {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    lambdaPW C = sInf ((fun z : (K → ℝ) × (K → ℝ) ↦
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ -subchannelRateHessPP C k (z.1 k) (z.2 k)) ''
      {z | IsFeasibleP2 C z.1 z.2}) := by rfl

/-- Supremum Euclidean operator norm `M_{w,p}` of `∇²_{wp} R(w, p)` over the feasible region of
(P2). -/
noncomputable def mixedNormBoundM {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) : ℝ :=
  sSup ((fun z : (K → ℝ) × (K → ℝ) ↦
    Finset.univ.sup' Finset.univ_nonempty fun k ↦ subchannelRateMixedAbs C k (z.1 k) (z.2 k)) ''
    {z | IsFeasibleP2 C z.1 z.2})
lemma mixedNormBoundM_def {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    mixedNormBoundM C = sSup ((fun z : (K → ℝ) × (K → ℝ) ↦
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ subchannelRateMixedAbs C k (z.1 k) (z.2 k)) ''
      {z | IsFeasibleP2 C z.1 z.2}) := by rfl

/-- Primal-dual coupling ratio `σ̃ = M_{w,p}^2 / (λ_{w,p} λ_{p,w})`. -/
noncomputable def tildeSigma {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) : ℝ :=
  (mixedNormBoundM C) ^ 2 / (lambdaWP C * lambdaPW C)
lemma tildeSigma_def {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    tildeSigma C = (mixedNormBoundM C) ^ 2 / (lambdaWP C * lambdaPW C) := by rfl

/-- Fixed primal-dual step length `min(1, 1 / (2 σ̃))`. -/
noncomputable def pdsdStepLength {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) : ℝ :=
  min 1 (1 / (2 * tildeSigma C))
lemma pdsdStepLength_def {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    pdsdStepLength C = min 1 (1 / (2 * tildeSigma C)) := by rfl

/-- Nonemptiness of the feasible region `{z | IsFeasibleP2 C z.1 z.2}` of problem (P2). -/
theorem nonempty_feasibleRegionP2 {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    {z : (K → ℝ) × (K → ℝ) | IsFeasibleP2 C z.1 z.2}.Nonempty := ⟨(0, 0), isFeasibleP2_zero_zero C⟩

private lemma strongConvex_le_inf_hessWW {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {w p : K → ℝ} (hfeas : IsFeasibleP2 C w p) :
    totalStrongConvexModulus C (auxUpperBound C) ≤
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ subchannelRateHessWW C k (w k) (p k) :=
  Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦
    (totalStrongConvexModulus_le C (auxUpperBound C) k).trans
      (le_subchannelRateHessWW C k (lemma1_aux_finite_bounds hfeas k).2
        (isFeasibleP2_power_bounds hfeas k).1)

/-- Lower-boundedness of the eigenvalue set defining `lambdaWP C`. -/
theorem bddBelow_lambdaWP_set {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    BddBelow ((fun z : (K → ℝ) × (K → ℝ) ↦
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ subchannelRateHessWW C k (z.1 k) (z.2 k)) ''
      {z | IsFeasibleP2 C z.1 z.2}) :=
  ⟨totalStrongConvexModulus C (auxUpperBound C), by
    rintro _ ⟨⟨w, p⟩, hfeas, rfl⟩; exact strongConvex_le_inf_hessWW C hfeas⟩

/-- Uniform positive lower bound `totalStrongConvexModulus C (auxUpperBound C) ≤ lambdaWP C`. -/
theorem totalStrongConvexModulus_le_lambdaWP {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) : totalStrongConvexModulus C (auxUpperBound C) ≤ lambdaWP C := by
  rw [lambdaWP_def]; refine le_csInf ((nonempty_feasibleRegionP2 C).image _) ?_
  rintro _ ⟨⟨w, p⟩, hfeas, rfl⟩; exact strongConvex_le_inf_hessWW C hfeas

/-- Strict positivity `0 < lambdaWP C`. -/
theorem lambdaWP_pos {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    0 < lambdaWP C :=
  (totalStrongConvexModulus_pos C (auxUpperBound C)).trans_le
    (totalStrongConvexModulus_le_lambdaWP C)

/-- Pointwise eigenvalue lower bound `lambdaWP C ≤ inf'_k ∂²R_k/∂w_k²(w_k, p_k)` on feasible
points. -/
theorem lambdaWP_le_of_isFeasibleP2 {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {w p : K → ℝ} (hfeas : IsFeasibleP2 C w p) :
    lambdaWP C ≤
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ subchannelRateHessWW C k (w k) (p k) := by
  rw [lambdaWP_def]; exact csInf_le (bddBelow_lambdaWP_set C) ⟨(w, p), hfeas, rfl⟩

private lemma strongConcave_le_inf_negHessPP {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {w p : K → ℝ} (hfeas : IsFeasibleP2 C w p) :
    totalStrongConcaveModulus C (auxUpperBound C) ≤
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ -subchannelRateHessPP C k (w k) (p k) :=
  Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦
    (totalStrongConcaveModulus_le C (auxUpperBound C) k).trans
      (le_neg_subchannelRateHessPP C k (lemma1_aux_finite_bounds hfeas k).2
        (isFeasibleP2_power_bounds hfeas k).1 (isFeasibleP2_power_bounds hfeas k).2)

/-- Lower-boundedness of the eigenvalue set defining `lambdaPW C`. -/
theorem bddBelow_lambdaPW_set {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    BddBelow ((fun z : (K → ℝ) × (K → ℝ) ↦
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ -subchannelRateHessPP C k (z.1 k) (z.2 k)) ''
      {z | IsFeasibleP2 C z.1 z.2}) :=
  ⟨totalStrongConcaveModulus C (auxUpperBound C), by
    rintro _ ⟨⟨w, p⟩, hfeas, rfl⟩; exact strongConcave_le_inf_negHessPP C hfeas⟩

/-- Uniform positive lower bound `totalStrongConcaveModulus C (auxUpperBound C) ≤ lambdaPW C`. -/
theorem totalStrongConcaveModulus_le_lambdaPW {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) : totalStrongConcaveModulus C (auxUpperBound C) ≤ lambdaPW C := by
  rw [lambdaPW_def]; refine le_csInf ((nonempty_feasibleRegionP2 C).image _) ?_
  rintro _ ⟨⟨w, p⟩, hfeas, rfl⟩; exact strongConcave_le_inf_negHessPP C hfeas

/-- Strict positivity `0 < lambdaPW C`. -/
theorem lambdaPW_pos {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    0 < lambdaPW C :=
  (totalStrongConcaveModulus_pos C (auxUpperBound C)).trans_le
    (totalStrongConcaveModulus_le_lambdaPW C)

/-- Pointwise eigenvalue lower bound `lambdaPW C ≤ inf'_k (-∂²R_k/∂p_k²(w_k, p_k))` on feasible
points. -/
theorem lambdaPW_le_of_isFeasibleP2 {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {w p : K → ℝ} (hfeas : IsFeasibleP2 C w p) :
    lambdaPW C ≤
      Finset.univ.inf' Finset.univ_nonempty fun k ↦ -subchannelRateHessPP C k (w k) (p k) := by
  rw [lambdaPW_def]; exact csInf_le (bddBelow_lambdaPW_set C) ⟨(w, p), hfeas, rfl⟩

private lemma sup_mixedAbs_le_sup_bound {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {w p : K → ℝ} (hfeas : IsFeasibleP2 C w p) :
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦ subchannelRateMixedAbs C k (w k) (p k)) ≤
      Finset.univ.sup' Finset.univ_nonempty (subchannelMixedBound C) := by
  have hf := isFeasibleP2_iff.mp hfeas
  exact Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
    (subchannelRateMixedAbs_le_bound C k (hf.2.2.2 k) (hf.2.2.1 k)).trans
      (Finset.le_sup' (subchannelMixedBound C) (Finset.mem_univ k))

/-- Upper-boundedness of the operator-norm set defining `mixedNormBoundM C`. -/
theorem bddAbove_mixedNormBoundM_set {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    BddAbove ((fun z : (K → ℝ) × (K → ℝ) ↦
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ subchannelRateMixedAbs C k (z.1 k) (z.2 k)) ''
      {z | IsFeasibleP2 C z.1 z.2}) :=
  ⟨Finset.univ.sup' Finset.univ_nonempty (subchannelMixedBound C), by
    rintro _ ⟨⟨w, p⟩, hfeas, rfl⟩; exact sup_mixedAbs_le_sup_bound C hfeas⟩

/-- Pointwise operator-norm upper bound `sup'_k |∂²R_k/(∂w_k ∂p_k)| ≤ mixedNormBoundM C` on
feasible points. -/
theorem le_mixedNormBoundM_of_isFeasibleP2 {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {w p : K → ℝ} (hfeas : IsFeasibleP2 C w p) :
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦ subchannelRateMixedAbs C k (w k) (p k)) ≤
      mixedNormBoundM C := by
  rw [mixedNormBoundM_def]; exact le_csSup (bddAbove_mixedNormBoundM_set C) ⟨(w, p), hfeas, rfl⟩

/-- Exact closed-form evaluation `mixedNormBoundM C = sup'_k subchannelMixedBound C k`, attained
at `(w, p) = (0, 0)`. -/
theorem mixedNormBoundM_eq_sup_bound {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    mixedNormBoundM C = Finset.univ.sup' Finset.univ_nonempty (subchannelMixedBound C) := by
  apply le_antisymm
  · rw [mixedNormBoundM_def]; refine csSup_le ((nonempty_feasibleRegionP2 C).image _) ?_
    rintro _ ⟨⟨w, p⟩, hfeas, rfl⟩; exact sup_mixedAbs_le_sup_bound C hfeas
  · have h0 := le_mixedNormBoundM_of_isFeasibleP2 C (isFeasibleP2_zero_zero C)
    have heq : (Finset.univ.sup' Finset.univ_nonempty
          fun k ↦ subchannelRateMixedAbs C k ((0 : K → ℝ) k) ((0 : K → ℝ) k)) =
        Finset.univ.sup' Finset.univ_nonempty (subchannelMixedBound C) :=
      Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ subchannelRateMixedAbs_zero_zero C k
    rwa [heq] at h0

/-- Strict positivity `0 < mixedNormBoundM C`. -/
theorem mixedNormBoundM_pos {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    0 < mixedNormBoundM C := by
  rw [mixedNormBoundM_eq_sup_bound]; obtain ⟨k₀⟩ := ‹Nonempty K›
  exact (subchannelMixedBound_pos C k₀).trans_le
    (Finset.le_sup' (subchannelMixedBound C) (Finset.mem_univ k₀))

/-- Strict positivity `0 < tildeSigma C`. -/
theorem tildeSigma_pos {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    0 < tildeSigma C := by
  rw [tildeSigma_def]
  exact div_pos (sq_pos_of_pos (mixedNormBoundM_pos C)) (mul_pos (lambdaWP_pos C) (lambdaPW_pos C))

/-- Strict positivity `0 < pdsdStepLength C`. -/
theorem pdsdStepLength_pos {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    0 < pdsdStepLength C := by
  rw [pdsdStepLength_def, lt_min_iff]
  exact ⟨one_pos, div_pos one_pos (mul_pos two_pos (tildeSigma_pos C))⟩

/-- Unit upper bound `pdsdStepLength C ≤ 1`. -/
theorem pdsdStepLength_le_one {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    pdsdStepLength C ≤ 1 := by rw [pdsdStepLength_def]; exact min_le_left _ _

/-- Membership `pdsdStepLength C ∈ Ioc 0 1` for the primal-dual step length. -/
theorem pdsdStepLength_mem_Ioc {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    pdsdStepLength C ∈ Ioc 0 1 := ⟨pdsdStepLength_pos C, pdsdStepLength_le_one C⟩

end DiagonalHessiansAndStepLength

section DualitySaddleAndEndToEnd

private lemma subchannelRate_optimalAuxP4_le_univ {K : Type*} (C : SwarmDownlink K)
    {p : K → ℝ} {k : K} (hp : 0 ≤ p k) (u : ℝ) :
    subchannelRate C k (optimalAuxP4 C p k) (p k) ≤ subchannelRate C k u (p k) := by
  by_cases hu : 0 ≤ u
  · exact isMinOn_subchannelRate_optimalAuxP4 C hp hu
  · push Not at hu
    refine (isMinOn_subchannelRate_optimalAuxP4 C hp (le_rfl : (0 : ℝ) ∈ Ici 0)).trans ?_
    change subchannelRate C k 0 (p k) ≤ subchannelRate C k u (p k)
    rw [subchannelRate_def, subchannelRate_def]
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg (mul_pos (C.hB_pos k) C.hT_pos).le (Real.log_pos one_lt_two).le)
    have hfrac_le : p k * (C.l k) ^ 2 / (Real.exp 0 * C.σSq) ≤
        p k * (C.l k) ^ 2 / (Real.exp u * C.σSq) :=
      div_le_div_of_nonneg_left (mul_nonneg hp (sq_nonneg _))
        (mul_pos (Real.exp_pos u) C.hσSq_pos)
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu.le) C.hσSq_pos.le)
    have hpos0 : 0 < 1 + p k * (C.l k) ^ 2 / (Real.exp 0 * C.σSq) :=
      add_pos_of_pos_of_nonneg one_pos
        (div_nonneg (mul_nonneg hp (sq_nonneg _)) (mul_pos (Real.exp_pos 0) C.hσSq_pos).le)
    have hrem : 0 + Real.exp (-0) - 1 ≤ u + Real.exp (-u) - 1 := by
      rw [neg_zero, Real.exp_zero]; linarith [Real.add_one_le_exp (-u)]
    exact add_le_add (Real.log_le_log hpos0 (add_le_add le_rfl hfrac_le)) hrem

/-- Weak minimax duality `g(p) ≤ f(w)`: for every power vector `p` with
`IsFeasibleP2 C (optimalAuxP4 C p) p` and every auxiliary vector `w` with zero-power feasibility
`∀ k, subchannelRate C k (w k) 0 ≤ C.E k`, `optimalValueP4 C p ≤ optimalValueP3 C w`. -/
theorem optimalValueP4_le_optimalValueP3 {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {p w : K → ℝ} (hp : IsFeasibleP2 C (optimalAuxP4 C p) p)
    (hw : ∀ k, subchannelRate C k (w k) 0 ≤ C.E k) :
    optimalValueP4 C p ≤ optimalValueP3 C w := by
  rcases isFeasibleP2_iff.mp hp with ⟨hoce_p, hsum_p, hp0, _⟩
  let q : K → ℝ := fun k ↦ min (p k) (powerUpperCap C w k)
  have hcap_nn : ∀ k, 0 ≤ powerUpperCap C w k := fun k ↦ (powerUpperCap_nonneg_iff C w k).mpr (hw k)
  have hq_mem : q ∈ feasibleSetP3 C w := by
    rw [mem_feasibleSetP3_iff_box]
    refine ⟨fun k ↦ ⟨le_min (hp0 k) (hcap_nn k), min_le_right _ _⟩, ?_⟩
    exact (Finset.sum_le_sum fun k _ ↦ min_le_left (p k) (powerUpperCap C w k)).trans hsum_p
  refine le_trans ?_ (totalSubchannelRate_le_optimalValueP3 C hq_mem)
  rw [optimalValueP4_apply, totalSubchannelRate_def, totalSubchannelRate_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hle : p k ≤ powerUpperCap C w k
  · rw [show q k = p k from min_eq_left hle]; exact subchannelRate_optimalAuxP4_le_univ C (hp0 k) _
  · push Not at hle
    rw [show q k = powerUpperCap C w k from min_eq_right hle.le, subchannelRate_powerUpperCap]
    exact hoce_p k

private lemma snr_discriminant_pos {K : Type*} (C : SwarmDownlink K) (k : K) {x : ℝ}
    (hx : -C.σSq / (4 * (C.l k) ^ 2) < x) : 0 < 1 + 4 * x * (C.l k) ^ 2 / C.σSq := by
  have h4l : 0 < 4 * (C.l k) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (C.hl_pos k))
  rw [neg_div, neg_lt_iff_pos_add] at hx
  have hmul := mul_lt_mul_of_pos_right hx (div_pos h4l C.hσSq_pos)
  have hsimp : (x + C.σSq / (4 * (C.l k) ^ 2)) * (4 * (C.l k) ^ 2 / C.σSq) =
      1 + 4 * x * (C.l k) ^ 2 / C.σSq := by field_simp [C.hσSq_pos.ne', (C.hl_pos k).ne']; ring
  simpa [hsimp] using hmul

private lemma neg_quarter_sigma_lt_of_nonneg {K : Type*} (C : SwarmDownlink K) (k : K)
    {x : ℝ} (hx : 0 ≤ x) : -C.σSq / (4 * (C.l k) ^ 2) < x := by
  rw [neg_div]
  exact (neg_lt_zero.mpr (div_pos C.hσSq_pos
    (mul_pos (by norm_num) (sq_pos_of_pos (C.hl_pos k))))).trans_le hx

private lemma reduced_aux_root_props {K : Type*} (C : SwarmDownlink K) (k : K) {x : ℝ}
    (hx : -C.σSq / (4 * (C.l k) ^ 2) < x) :
    let s : ℝ := Real.sqrt (1 + 4 * x * (C.l k) ^ 2 / C.σSq)
    let r : ℝ := (1 + s) / 2
    0 < s ∧ 0 < r ∧ Real.exp (optimalAuxP4 C (fun _ ↦ x) k) = r ∧
      r ^ 2 - r = x * (C.l k) ^ 2 / C.σSq ∧
      HasDerivAt (fun y : ℝ ↦ (1 + Real.sqrt (1 + 4 * y * (C.l k) ^ 2 / C.σSq)) / 2)
        (((C.l k) ^ 2 / C.σSq) / s) x := by
  have hdisc := snr_discriminant_pos C k hx
  let s : ℝ := Real.sqrt (1 + 4 * x * (C.l k) ^ 2 / C.σSq)
  let r : ℝ := (1 + s) / 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  have hexp : Real.exp (optimalAuxP4 C (fun _ ↦ x) k) = r := by
    rw [optimalAuxP4_apply]; exact Real.exp_log hr_pos
  have hr_sq : r ^ 2 - r = x * (C.l k) ^ 2 / C.σSq := by
    dsimp only [r]
    calc ((1 + s) / 2) ^ 2 - (1 + s) / 2 = (s ^ 2 - 1) / 4 := by ring
      _ = x * (C.l k) ^ 2 / C.σSq := by rw [Real.sq_sqrt hdisc.le]; ring
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 + 4 * y * (C.l k) ^ 2 / C.σSq)
      (4 * ((C.l k) ^ 2 / C.σSq)) x :=
    ((((hasDerivAt_id x).mul_const (4 * (C.l k) ^ 2 / C.σSq)).const_add 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [id]; ring)).congr_deriv (by ring)
  have hs_deriv : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + 4 * y * (C.l k) ^ 2 / C.σSq))
      (2 * ((C.l k) ^ 2 / C.σSq) / s) x :=
    ((Real.hasDerivAt_sqrt hdisc.ne').comp x hlin).congr_deriv
      (by dsimp only [s]; field_simp [hs_pos.ne']; ring)
  exact ⟨hs_pos, hr_pos, hexp, hr_sq,
    ((hs_deriv.const_add 1).div_const 2).congr_deriv (by dsimp only [s]; field_simp [hs_pos.ne'])⟩

private lemma subchannelRate_optimalAuxP4_closed_form {K : Type*} (C : SwarmDownlink K)
    (k : K) {x : ℝ} (hx : -C.σSq / (4 * (C.l k) ^ 2) < x) :
    subchannelRate C k (optimalAuxP4 C (fun _ ↦ x) k) x =
      (C.B k * C.T / Real.log 2) *
        (2 * Real.log ((1 + Real.sqrt (1 + 4 * x * (C.l k) ^ 2 / C.σSq)) / 2) +
          ((1 + Real.sqrt (1 + 4 * x * (C.l k) ^ 2 / C.σSq)) / 2)⁻¹ - 1) := by
  obtain ⟨_, hr_pos, hexp, hr_sq, _⟩ := reduced_aux_root_props C k hx
  let r : ℝ := (1 + Real.sqrt (1 + 4 * x * (C.l k) ^ 2 / C.σSq)) / 2
  change 0 < r at hr_pos; change Real.exp (optimalAuxP4 C (fun _ ↦ x) k) = r at hexp
  change r ^ 2 - r = x * (C.l k) ^ 2 / C.σSq at hr_sq
  have hexp_neg : Real.exp (-optimalAuxP4 C (fun _ ↦ x) k) = r⁻¹ := by rw [Real.exp_neg, hexp]
  have hinside : 1 + x * (C.l k) ^ 2 / (r * C.σSq) = r := by
    rw [mul_comm r C.σSq, ← div_div, ← hr_sq]; field_simp [hr_pos.ne']; ring
  rw [subchannelRate_def, hexp, hexp_neg, hinside, optimalAuxP4_apply]
  change (C.B k * C.T / Real.log 2) * (Real.log r + (Real.log r + r⁻¹ - 1)) =
    (C.B k * C.T / Real.log 2) * (2 * Real.log r + r⁻¹ - 1); ring

private lemma subchannelRateDerivP_optimalAuxP4_eq {K : Type*} (C : SwarmDownlink K)
    (k : K) {x : ℝ} (hx : -C.σSq / (4 * (C.l k) ^ 2) < x) :
    subchannelRateDerivP C k (optimalAuxP4 C (fun _ ↦ x) k) x =
      (C.B k * C.T / Real.log 2) * (((C.l k) ^ 2 / C.σSq) /
        ((1 + Real.sqrt (1 + 4 * x * (C.l k) ^ 2 / C.σSq)) / 2) ^ 2) := by
  obtain ⟨_, hr_pos, hexp, hr_sq, _⟩ := reduced_aux_root_props C k hx
  let r : ℝ := (1 + Real.sqrt (1 + 4 * x * (C.l k) ^ 2 / C.σSq)) / 2
  change 0 < r at hr_pos; change Real.exp (optimalAuxP4 C (fun _ ↦ x) k) = r at hexp
  change r ^ 2 - r = x * (C.l k) ^ 2 / C.σSq at hr_sq
  have hexp_neg : Real.exp (-optimalAuxP4 C (fun _ ↦ x) k) = r⁻¹ := by rw [Real.exp_neg, hexp]
  have hinside : 1 + x * ((C.l k) ^ 2 / C.σSq) * r⁻¹ = r := by
    rw [show x * ((C.l k) ^ 2 / C.σSq) * r⁻¹ = (x * (C.l k) ^ 2 / C.σSq) / r by ring, ← hr_sq]
    field_simp [hr_pos.ne']; ring
  rw [subchannelRateDerivP_def, hexp_neg, hinside, Real.logb, Real.log_exp]
  change C.B k * C.T * (C.l k) ^ 2 * r⁻¹ * (1 / Real.log 2) / (C.σSq * r) =
    (C.B k * C.T / Real.log 2) * (((C.l k) ^ 2 / C.σSq) / r ^ 2)
  field_simp [C.hσSq_pos.ne', hr_pos.ne', (Real.log_pos one_lt_two).ne']

private lemma hasDerivAt_subchannelRate_optimalAuxP4_open {K : Type*} (C : SwarmDownlink K)
    (k : K) {x : ℝ} (hx : -C.σSq / (4 * (C.l k) ^ 2) < x) :
    HasDerivAt (fun y ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ y) k) y)
      (subchannelRateDerivP C k (optimalAuxP4 C (fun _ ↦ x) k) x) x := by
  obtain ⟨hs_pos, hr_pos, _, _, hr_deriv⟩ := reduced_aux_root_props C k hx
  let a : ℝ := (C.l k) ^ 2 / C.σSq
  let s : ℝ := Real.sqrt (1 + 4 * x * (C.l k) ^ 2 / C.σSq)
  let r : ℝ → ℝ := fun y ↦ (1 + Real.sqrt (1 + 4 * y * (C.l k) ^ 2 / C.σSq)) / 2
  change 0 < s at hs_pos; change 0 < r x at hr_pos
  have hcomb := (((hr_deriv.log hr_pos.ne').const_mul 2).add
    (hr_deriv.inv hr_pos.ne')).sub_const 1 |>.const_mul (C.B k * C.T / Real.log 2)
  have hev : (fun y ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ y) k) y) =ᶠ[𝓝 x]
      fun y ↦ (C.B k * C.T / Real.log 2) *
        (((fun z ↦ 2 * Real.log (r z)) + fun z ↦ (r z)⁻¹) y - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    dsimp only [Pi.add_apply, r]; exact subchannelRate_optimalAuxP4_closed_form C k hy
  refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [subchannelRateDerivP_optimalAuxP4_eq C k hx]
  change (C.B k * C.T / Real.log 2) * (2 * (a / s / r x) + -(a / s) / r x ^ 2) =
    (C.B k * C.T / Real.log 2) * (a / r x ^ 2)
  have h2r : 2 * r x - 1 = s := by dsimp only [r, s]; ring
  congr 1
  calc 2 * (a / s / r x) + -(a / s) / r x ^ 2 = a * (2 * r x - 1) / (s * r x ^ 2) := by
        field_simp [hs_pos.ne', hr_pos.ne']; ring
    _ = a / r x ^ 2 := by rw [h2r]; field_simp [hs_pos.ne', hr_pos.ne']

/-- Envelope derivative identity for the single-channel reduced rate: for every `p : K → ℝ` and
`k : K` with `0 ≤ p k`, `x ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ x) k) x` has derivative
`subchannelRateDerivP C k (optimalAuxP4 C p k) (p k)` at `p k`. -/
theorem hasDerivAt_subchannelRate_optimalAuxP4 {K : Type*} (C : SwarmDownlink K)
    (p : K → ℝ) (k : K) (hp : 0 ≤ p k) :
    HasDerivAt (fun x ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ x) k) x)
      (subchannelRateDerivP C k (optimalAuxP4 C p k) (p k)) (p k) := by
  have heq : optimalAuxP4 C (fun _ ↦ p k) k = optimalAuxP4 C p k := by simp [optimalAuxP4_apply]
  simpa [heq] using
    hasDerivAt_subchannelRate_optimalAuxP4_open C k (neg_quarter_sigma_lt_of_nonneg C k hp)

/-- Strict monotonicity of `p ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ p) k) p` on `Ici 0`. -/
theorem strictMonoOn_subchannelRate_optimalAuxP4 {K : Type*} (C : SwarmDownlink K) (k : K) :
    StrictMonoOn (fun p ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ p) k) p) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun p hp ↦ (hasDerivAt_subchannelRate_optimalAuxP4_open C k
      (neg_quarter_sigma_lt_of_nonneg C k hp)).continuousAt.continuousWithinAt) fun p hp ↦ ?_
  have hx := neg_quarter_sigma_lt_of_nonneg C k (interior_subset hp)
  obtain ⟨_, hr_pos, _, _, _⟩ := reduced_aux_root_props C k hx
  rw [(hasDerivAt_subchannelRate_optimalAuxP4_open C k hx).deriv,
    subchannelRateDerivP_optimalAuxP4_eq C k hx]
  exact mul_pos (div_pos (mul_pos (C.hB_pos k) C.hT_pos) (Real.log_pos one_lt_two))
    (div_pos (div_pos (sq_pos_of_pos (C.hl_pos k)) C.hσSq_pos) (sq_pos_of_pos hr_pos))

/-- Strict concavity of `p ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ p) k) p` on `[0, +∞)`. -/
theorem strictConcaveOn_subchannelRate_optimalAuxP4 {K : Type*} (C : SwarmDownlink K) (k : K) :
    StrictConcaveOn ℝ (Ici 0) (fun p ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ p) k) p) := by
  have hsub : Ici (0 : ℝ) ⊆ Ioi (-C.σSq / (4 * (C.l k) ^ 2)) :=
    fun p hp ↦ neg_quarter_sigma_lt_of_nonneg C k hp
  refine strictConcaveOn_of_deriv2_neg' (convex_Ici 0)
    (fun p hp ↦ (hasDerivAt_subchannelRate_optimalAuxP4_open C k
      (hsub hp)).continuousAt.continuousWithinAt) fun p hp ↦ ?_
  have hx := hsub hp
  obtain ⟨hs_pos, hr_pos, _, _, hr_deriv⟩ := reduced_aux_root_props C k hx
  let a : ℝ := (C.l k) ^ 2 / C.σSq
  let s : ℝ := Real.sqrt (1 + 4 * p * (C.l k) ^ 2 / C.σSq)
  let r : ℝ → ℝ := fun y ↦ (1 + Real.sqrt (1 + 4 * y * (C.l k) ^ 2 / C.σSq)) / 2
  have ha_pos : 0 < a := div_pos (sq_pos_of_pos (C.hl_pos k)) C.hσSq_pos
  have hr2_deriv : HasDerivAt (fun y ↦ r y * r y) (2 * r p * (a / s)) p :=
    (hr_deriv.mul hr_deriv).congr_deriv (by ring)
  let c : ℝ := (C.B k * C.T / Real.log 2) * a
  have hc_pos : 0 < c :=
    mul_pos (div_pos (mul_pos (C.hB_pos k) C.hT_pos) (Real.log_pos one_lt_two)) ha_pos
  have hev : deriv (fun y ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ y) k) y) =ᶠ[𝓝 p]
      fun y ↦ c * (r y * r y)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    rw [(hasDerivAt_subchannelRate_optimalAuxP4_open C k hy).deriv,
      subchannelRateDerivP_optimalAuxP4_eq C k hy]; dsimp only [c, a, r]; ring
  have hd2 := ((hr2_deriv.inv (mul_pos hr_pos hr_pos).ne').const_mul c).congr_of_eventuallyEq hev
  rw [Function.iterate_succ_apply', Function.iterate_one, hd2.deriv]
  exact mul_neg_of_pos_of_neg hc_pos (div_neg_of_neg_of_pos
    (neg_lt_zero.mpr (mul_pos (mul_pos two_pos hr_pos) (div_pos ha_pos hs_pos)))
    (sq_pos_of_pos (mul_pos hr_pos hr_pos)))

/-- Strict concavity of `optimalValueP4 C` on `{p : K → ℝ | ∀ k, 0 ≤ p k}`. -/
theorem strictConcaveOn_optimalValueP4 {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    StrictConcaveOn ℝ {p : K → ℝ | ∀ k, 0 ≤ p k} (optimalValueP4 C) := by
  refine ⟨fun x hx y hy a b ha hb _ k ↦ add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k)),
    fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hxy
  rw [optimalValueP4_apply, optimalValueP4_apply, optimalValueP4_apply, totalSubchannelRate_def,
    totalSubchannelRate_def, totalSubchannelRate_def]
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · simpa [optimalAuxP4_apply, smul_eq_mul] using
      (strictConcaveOn_subchannelRate_optimalAuxP4 C k).concaveOn.2 (hx k) (hy k) ha.le hb.le hab
  · simpa [optimalAuxP4_apply, smul_eq_mul] using
      (strictConcaveOn_subchannelRate_optimalAuxP4 C k₀).2 (hx k₀) (hy k₀) hk₀ ha hb hab

/-- Projection equivalence for the reduced feasible power set of problem (P2). -/
theorem exists_isFeasibleP2_iff {K : Type*} [Fintype K] (C : SwarmDownlink K) (p : K → ℝ) :
    (∃ w, IsFeasibleP2 C w p) ↔ IsFeasibleP2 C (optimalAuxP4 C p) p :=
  ⟨fun ⟨_, hw⟩ ↦ isFeasibleP2_optimalAuxP4_of_isFeasibleP2 C hw, fun hp ↦ ⟨optimalAuxP4 C p, hp⟩⟩

/-- Convexity of `{p : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C p) p}`. -/
theorem convex_reducedFeasibleP2 {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    Convex ℝ {p : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C p) p} := by
  rintro x hx y hy a b ha hb hab
  rcases isFeasibleP2_iff.mp hx with ⟨hx_oce, hx_sum, hx_nn, _⟩
  rcases isFeasibleP2_iff.mp hy with ⟨hy_oce, hy_sum, hy_nn, _⟩
  have hcomb_nn : ∀ k, 0 ≤ (a • x + b • y) k :=
    fun k ↦ add_nonneg (mul_nonneg ha (hx_nn k)) (mul_nonneg hb (hy_nn k))
  change IsFeasibleP2 C (optimalAuxP4 C (a • x + b • y)) (a • x + b • y)
  rw [isFeasibleP2_iff]
  refine ⟨fun k ↦ ?_, ?_, hcomb_nn, fun k ↦ optimalAuxP4_nonneg C (hcomb_nn k)⟩
  · have hcomb_le : (a • x + b • y) k ≤ max (x k) (y k) :=
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)).trans_eq
        (by linear_combination max (x k) (y k) * hab)
    have hmono := (strictMonoOn_subchannelRate_optimalAuxP4 C k).monotoneOn
      (hcomb_nn k) ((hx_nn k).trans (le_max_left _ _)) hcomb_le
    have hlhs :
        subchannelRate C k (optimalAuxP4 C (fun _ ↦ (a • x + b • y) k) k) ((a • x + b • y) k) =
          subchannelRate C k (optimalAuxP4 C (a • x + b • y) k) ((a • x + b • y) k) := by
      simp [optimalAuxP4_apply]
    rw [hlhs] at hmono; refine hmono.trans ?_
    rcases max_choice (x k) (y k) with hxy | hxy <;> rw [hxy]
    · simpa [optimalAuxP4_apply] using hx_oce k
    · simpa [optimalAuxP4_apply] using hy_oce k
  · calc ∑ k, (a • x + b • y) k = a * ∑ k, x k + b * ∑ k, y k := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ a * C.Pmax + b * C.Pmax :=
        add_le_add (mul_le_mul_of_nonneg_left hx_sum ha) (mul_le_mul_of_nonneg_left hy_sum hb)
      _ = C.Pmax := by linear_combination C.Pmax * hab

/-- Compactness of `{p : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C p) p}`. -/
theorem isCompact_reducedFeasibleP2 {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    IsCompact {p : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C p) p} := by
  have heq : {p : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C p) p} =
      Prod.snd '' {z : (K → ℝ) × (K → ℝ) | IsFeasibleP2 C z.1 z.2} := by
    ext p; simp only [mem_ofPred, mem_image, Prod.exists, exists_eq_right]
    exact (exists_isFeasibleP2_iff C p).symm
  rw [heq]; exact (isCompact_feasibleRegionP2 C).image continuous_snd

private lemma continuousOn_optimalValueP4 {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    ContinuousOn (optimalValueP4 C) {p : K → ℝ | ∀ k, 0 ≤ p k} := by
  let Q : Set (K → ℝ) := {p : K → ℝ | ∀ j, 0 ≤ p j}
  have hcoord : ∀ k : K,
      ContinuousOn (fun p : K → ℝ ↦ subchannelRate C k (optimalAuxP4 C p k) (p k)) Q := fun k ↦ by
    have h1d : ContinuousOn
        (fun x : ℝ ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ x) k) x) (Ici 0) := fun x hx ↦
      (hasDerivAt_subchannelRate_optimalAuxP4_open C k
        (neg_quarter_sigma_lt_of_nonneg C k hx)).continuousAt.continuousWithinAt
    exact (h1d.comp (continuous_apply k).continuousOn (fun p (hp : p ∈ Q) ↦ hp k)).congr
      fun p _ ↦ by simp [optimalAuxP4_apply]
  have hsum : ContinuousOn
      (fun p : K → ℝ ↦ ∑ k, subchannelRate C k (optimalAuxP4 C p k) (p k)) Q := by
    classical
    suffices ∀ s : Finset K,
        ContinuousOn (fun p : K → ℝ ↦ ∑ k ∈ s, subchannelRate C k (optimalAuxP4 C p k) (p k)) Q from
      this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert k s hks ih => simp_rw [Finset.sum_insert hks]; exact (hcoord k).add ih
  exact hsum.congr fun p _ ↦ by rw [optimalValueP4_apply, totalSubchannelRate_def]

/-- Existence and uniqueness of the global maximizer of `optimalValueP4 C` over
`{p : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C p) p}`. -/
theorem existsUnique_optimalPowerP2 {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    ∃! pStar : K → ℝ,
      IsFeasibleP2 C (optimalAuxP4 C pStar) pStar ∧
        IsMaxOn (optimalValueP4 C) {p : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C p) p} pStar := by
  let S : Set (K → ℝ) := {p : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C p) p}
  have h0 : (0 : K → ℝ) ∈ S :=
    isFeasibleP2_optimalAuxP4_of_isFeasibleP2 C (isFeasibleP2_zero_zero C)
  have hsub : S ⊆ {p : K → ℝ | ∀ k, 0 ≤ p k} := fun p hp ↦ (isFeasibleP2_iff.mp hp).2.2.1
  obtain ⟨pStar, hpStar, hmax⟩ := (isCompact_reducedFeasibleP2 C).exists_isMaxOn ⟨0, h0⟩
    ((continuousOn_optimalValueP4 C).mono hsub)
  refine ⟨pStar, ⟨hpStar, hmax⟩, ?_⟩
  rintro q ⟨hq, hmax_q⟩; by_contra hne
  have hmid_mem : ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • pStar) ∈ S :=
    (convex_reducedFeasibleP2 C) hq hpStar (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hsc⟩ := strictConcaveOn_optimalValueP4 C
  have hstrict := hsc (hsub hq) (hsub hpStar) hne
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hle1 : optimalValueP4 C ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • pStar) ≤ optimalValueP4 C pStar :=
    hmax hmid_mem
  have hle2 : optimalValueP4 C pStar ≤ optimalValueP4 C q := hmax_q hpStar
  simp only [smul_eq_mul] at hstrict; linarith

/-- Unique globally optimal transmit-power vector `p^*` solving problem (P2). -/
noncomputable def optimalPowerP2 {K : Type*} [Fintype K] (C : SwarmDownlink K) : K → ℝ :=
  Classical.choose (existsUnique_optimalPowerP2 C).exists
lemma optimalPowerP2_def {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    optimalPowerP2 C = Classical.choose (existsUnique_optimalPowerP2 C).exists := by rfl

/-- Globally optimal auxiliary vector `w^* = G(p^*)` solving problem (P2). -/
noncomputable def optimalAuxP2 {K : Type*} [Fintype K] (C : SwarmDownlink K) : K → ℝ :=
  optimalAuxP4 C (optimalPowerP2 C)
lemma optimalAuxP2_def {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    optimalAuxP2 C = optimalAuxP4 C (optimalPowerP2 C) := by rfl
@[simp, grind =]
lemma optimalAuxP2_apply {K : Type*} [Fintype K] (C : SwarmDownlink K) (k : K) :
    optimalAuxP2 C k = optimalAuxP4 C (optimalPowerP2 C) k := by rfl

/-- Globally optimal mission-related total data rate `R^* = R(w^*, p^*)` of problem (P2). -/
noncomputable def optimalRateP2 {K : Type*} [Fintype K] (C : SwarmDownlink K) : ℝ :=
  totalSubchannelRate C (optimalAuxP2 C) (optimalPowerP2 C)
lemma optimalRateP2_def {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    optimalRateP2 C = totalSubchannelRate C (optimalAuxP2 C) (optimalPowerP2 C) := by rfl

/-- Feasibility and reduced-objective optimality of `(optimalAuxP2 C, optimalPowerP2 C)`. -/
theorem optimalPowerP2_spec {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    IsFeasibleP2 C (optimalAuxP2 C) (optimalPowerP2 C) ∧
      IsMaxOn (optimalValueP4 C) {p : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C p) p}
        (optimalPowerP2 C) := by
  rw [optimalAuxP2_def, optimalPowerP2_def]
  exact Classical.choose_spec (existsUnique_optimalPowerP2 C).exists

/-- Uniqueness characterization of `optimalPowerP2 C` on
`{p : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C p) p}`. -/
theorem eq_optimalPowerP2_of_isMaxOn {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {p : K → ℝ} (hp : IsFeasibleP2 C (optimalAuxP4 C p) p)
    (hmax : IsMaxOn (optimalValueP4 C) {q : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C q) q} p) :
    p = optimalPowerP2 C := by
  rw [optimalPowerP2_def]
  exact (existsUnique_optimalPowerP2 C).unique ⟨hp, hmax⟩
    (Classical.choose_spec (existsUnique_optimalPowerP2 C).exists)

private lemma tendsto_inv_nat_add_two :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Filter.Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity))
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  exact ht.congr fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring

private lemma hasDerivAt_seg_coord (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) * a + t * b) (b - a) 0 :=
  ((((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const a).add
    ((hasDerivAt_id (0 : ℝ)).mul_const b)).congr_deriv (by ring)

private lemma totalSubchannelRate_optimalAuxP2_le_optimalRateP2 {K : Type*} [Fintype K]
    (C : SwarmDownlink K) {q : K → ℝ} (hq : IsFeasibleP2 C (optimalAuxP4 C q) q) :
    totalSubchannelRate C (optimalAuxP2 C) q ≤ optimalRateP2 C := by
  obtain ⟨hpStar, hmax⟩ := optimalPowerP2_spec C
  let pStar : K → ℝ := optimalPowerP2 C
  let wStar : K → ℝ := optimalAuxP2 C
  have hp0 : ∀ k, 0 ≤ pStar k := (isFeasibleP2_iff.mp hpStar).2.2.1
  have hq0 : ∀ k, 0 ≤ q k := (isFeasibleP2_iff.mp hq).2.2.1
  let seg : ℝ → K → ℝ := fun t k ↦ (1 - t) * pStar k + t * q k
  let D : ℝ := ∑ k, subchannelRateDerivP C k (wStar k) (pStar k) * (q k - pStar k)
  let φ : ℝ → ℝ := fun t ↦ optimalValueP4 C (seg t)
  have hseg0 : seg 0 = pStar := by ext k; simp [seg]
  have hseg1 : seg 1 = q := by ext k; simp [seg]
  have hφ_deriv : HasDerivAt φ D 0 := by
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ k, subchannelRate C k (optimalAuxP4 C (seg t) k) (seg t k)) D 0 :=
      HasDerivAt.fun_sum fun k _ ↦ by
        have hval : (1 - (0 : ℝ)) * pStar k + 0 * q k = pStar k := by ring
        have h1d := hasDerivAt_subchannelRate_optimalAuxP4 C pStar k (hp0 k)
        rw [← hval] at h1d
        have hcomp := h1d.comp 0 (hasDerivAt_seg_coord (pStar k) (q k))
        refine (hcomp.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp [seg, optimalAuxP4_apply])).congr_deriv ?_
        rw [hval]; rfl
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [φ]; rw [optimalValueP4_apply, totalSubchannelRate_def]
  let ψ : ℝ → ℝ := fun t ↦ totalSubchannelRate C wStar (seg t)
  have hψ_deriv : HasDerivAt ψ D 0 := by
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k, subchannelRate C k (wStar k) (seg t k)) D 0 :=
      HasDerivAt.fun_sum fun k _ ↦ by
        have hval : (1 - (0 : ℝ)) * pStar k + 0 * q k = pStar k := by ring
        have hlt : -C.σSq * Real.exp (wStar k) / (C.l k) ^ 2 <
            (1 - (0 : ℝ)) * pStar k + 0 * q k := by
          rw [hval, neg_mul, neg_div]
          exact (neg_lt_zero.mpr (div_pos (mul_pos C.hσSq_pos (Real.exp_pos _))
            (sq_pos_of_pos (C.hl_pos k)))).trans_le (hp0 k)
        have hcomp :=
          (hasDerivAt_subchannelRate_p C k hlt).comp 0 (hasDerivAt_seg_coord (pStar k) (q k))
        exact (hcomp.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [hval])
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [ψ]; rw [totalSubchannelRate_def]
  let tSeq : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  have ht_mem : ∀ n : ℕ, tSeq n ∈ Ioo (0 : ℝ) 1 := fun n ↦ ⟨by positivity, by
    rw [div_lt_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hD_nonpos : D ≤ 0 := by
    have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv).comp tendsto_inv_nat_add_two
    refine le_of_tendsto' htend fun n ↦ ?_
    obtain ⟨ht0, ht1⟩ := ht_mem n
    have hseg_mem : seg (tSeq n) ∈ {p : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C p) p} := by
      have heq_seg : seg (tSeq n) = (1 - tSeq n) • pStar + tSeq n • q := by ext k; simp [seg]
      rw [heq_seg]
      exact (convex_reducedFeasibleP2 C) (by simpa [wStar] using hpStar) hq
        (by linarith) ht0.le (by ring)
    have hφ_le : φ (tSeq n) ≤ φ 0 := by dsimp only [φ]; rw [hseg0]; exact hmax hseg_mem
    simp only [Function.comp_apply, zero_add, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le) (sub_nonpos.mpr hφ_le)
  have hψ_diff_le_D : ψ 1 - ψ 0 ≤ D := by
    have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hψ_deriv).comp tendsto_inv_nat_add_two
    refine ge_of_tendsto' htend fun n ↦ ?_
    obtain ⟨ht0, ht1⟩ := ht_mem n
    have hconc_sum : (1 - tSeq n) * ψ 0 + tSeq n * ψ 1 ≤ ψ (tSeq n) := by
      dsimp only [ψ]
      rw [hseg0, hseg1, totalSubchannelRate_def, totalSubchannelRate_def, totalSubchannelRate_def,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      obtain ⟨_, hconc⟩ := (strictConcaveOn_subchannelRate_p C k (wStar k)).concaveOn
      have hstep := hconc (hp0 k) (hq0 k) (a := 1 - tSeq n) (b := tSeq n)
        (by linarith) ht0.le (by ring)
      simpa [seg, smul_eq_mul] using hstep
    simp only [Function.comp_apply, zero_add, smul_eq_mul]
    rw [inv_mul_eq_div, le_div_iff₀ ht0]; linarith
  have hψ1_le : ψ 1 ≤ ψ 0 := by linarith
  dsimp only [ψ] at hψ1_le; rw [hseg1, hseg0] at hψ1_le
  simpa [wStar, pStar, optimalRateP2_def] using hψ1_le

/-- Fixed-point and strong zero-duality-gap theorem for problem (P2): `(optimalAuxP2 C,
optimalPowerP2 C)` satisfies `F(w^*) = p^*`, `G(p^*) = w^*`, and `g(p^*) = R^* = f(w^*)`. -/
theorem optimalP2_fixedPoint_and_zeroGap {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    optimalPowerP3 C (optimalAuxP2 C) = optimalPowerP2 C ∧
      optimalAuxP4 C (optimalPowerP2 C) = optimalAuxP2 C ∧
      optimalValueP4 C (optimalPowerP2 C) = optimalRateP2 C ∧
      optimalValueP3 C (optimalAuxP2 C) = optimalRateP2 C := by
  obtain ⟨hpStar, _⟩ := optimalPowerP2_spec C
  have hpStar_iff := isFeasibleP2_iff.mp hpStar
  have hpStar_mem : optimalPowerP2 C ∈ feasibleSetP3 C (optimalAuxP2 C) :=
    mem_feasibleSetP3_iff.mpr ⟨hpStar_iff.2.1, hpStar_iff.2.2.1, hpStar_iff.1⟩
  have hmaxP3 : IsMaxOn (totalSubchannelRate C (optimalAuxP2 C))
      (feasibleSetP3 C (optimalAuxP2 C)) (optimalPowerP2 C) := fun q hq ↦ by
    have hq_iff := mem_feasibleSetP3_iff.mp hq
    exact totalSubchannelRate_optimalAuxP2_le_optimalRateP2 C
      (isFeasibleP2_optimalAuxP4_of_isFeasibleP2 C
        (isFeasibleP2_iff.mpr ⟨hq_iff.2.2, hq_iff.1, hq_iff.2.1, hpStar_iff.2.2.2⟩))
  have hfp_p : optimalPowerP3 C (optimalAuxP2 C) = optimalPowerP2 C :=
    (eq_optimalPowerP3_of_isMaxOn C hpStar_mem hmaxP3).symm
  have hfp_w : optimalAuxP4 C (optimalPowerP2 C) = optimalAuxP2 C := by rw [optimalAuxP2_def]
  exact ⟨hfp_p, hfp_w, by rw [optimalValueP4_apply, hfp_w, optimalRateP2_def],
    by rw [optimalValueP3_apply, hfp_p, optimalRateP2_def]⟩

/-- Global minimax saddle-point theorem (`IsSaddlePointOn`) for `totalSubchannelRate C` at
`(optimalAuxP2 C, optimalPowerP2 C)`. -/
theorem isSaddlePointOn_totalSubchannelRate_optimalP2 {K : Type*} [Fintype K]
    (C : SwarmDownlink K) :
    IsSaddlePointOn {w : K → ℝ | ∀ k, 0 ≤ w k} {p : K → ℝ | IsFeasibleP2 C (optimalAuxP4 C p) p}
      (totalSubchannelRate C) (optimalAuxP2 C) (optimalPowerP2 C) := by
  intro w hw p hp
  have hp0 := (isFeasibleP2_iff.mp (optimalPowerP2_spec C).1).2.2.1
  refine (totalSubchannelRate_optimalAuxP2_le_optimalRateP2 C hp).trans ?_
  rw [optimalRateP2_def, optimalAuxP2_def]; exact (proposition3_optimal_p4 C hp0).2 hw

/-- Extended-real LQR cost returned after solving problem (P2): finite Kostina–Hassibi lower
bound when `intrinsicEntropyRate A < R^*`, and
`⊤` (`+∞`) when the swarm plant cannot be stabilized. -/
noncomputable def algorithmOutputLQR {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n]
    (C : SwarmDownlink K) (A M CovV S : Matrix n n ℝ) (Nv : ℝ) : EReal :=
  if intrinsicEntropyRate A < optimalRateP2 C then
    (lqrCostLowerBound A M CovV S Nv (optimalRateP2 C) : EReal)
  else ⊤
lemma algorithmOutputLQR_def {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n]
    (C : SwarmDownlink K) (A M CovV S : Matrix n n ℝ) (Nv : ℝ) :
    algorithmOutputLQR C A M CovV S Nv =
      if intrinsicEntropyRate A < optimalRateP2 C then
        (lqrCostLowerBound A M CovV S Nv (optimalRateP2 C) : EReal)
      else ⊤ := by rfl

/-- Finite evaluation of `algorithmOutputLQR` when `intrinsicEntropyRate A < optimalRateP2 C`. -/
theorem algorithmOutputLQR_of_lt {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n]
    (C : SwarmDownlink K) (A M CovV S : Matrix n n ℝ) (Nv : ℝ)
    (hstab : intrinsicEntropyRate A < optimalRateP2 C) :
    algorithmOutputLQR C A M CovV S Nv =
      (lqrCostLowerBound A M CovV S Nv (optimalRateP2 C) : EReal) := by
  rw [algorithmOutputLQR_def]; exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hstab)

/-- Infinite evaluation `algorithmOutputLQR = ⊤` when `optimalRateP2 C ≤ intrinsicEntropyRate A`. -/
theorem algorithmOutputLQR_of_le {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n]
    (C : SwarmDownlink K) (A M CovV S : Matrix n n ℝ) (Nv : ℝ)
    (hunstab : optimalRateP2 C ≤ intrinsicEntropyRate A) :
    algorithmOutputLQR C A M CovV S Nv = ⊤ := by
  rw [algorithmOutputLQR_def]
  exact ite_eq_right_iff.mpr fun hlt ↦ False.elim ((not_lt_of_ge hunstab) hlt)

private lemma rate_le_optimalRateP2_of_isFeasibleP1 {K n : Type*} [Fintype K] [Fintype n]
    [DecidableEq n] (C : SwarmDownlink K) {A M CovV S : Matrix n n ℝ} {Nv : ℝ}
    {p w Rvec : K → ℝ} {Rrate lcost : ℝ}
    (hfeas : IsFeasibleP1 C A M CovV S Nv p w Rvec Rrate lcost) :
    Rrate ≤ optimalRateP2 C := by
  rcases isFeasibleP1_iff.mp hfeas with ⟨_, _, hRsum, hp_sum, hcap, hoce, hp0, _⟩
  let g1 : K → ℝ → ℝ := fun k x ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ x) k) x
  have hg1_zero : ∀ k, g1 k 0 = 0 := fun k ↦ by
    change subchannelRate C k (optimalAuxP4 C 0 k) 0 = 0
    rw [optimalAuxP4_zero, subchannelRate_zero_zero]
  have hg1_cont : ∀ k, ContinuousOn (g1 k) (Icc 0 (p k)) := fun k x hx ↦
    (hasDerivAt_subchannelRate_optimalAuxP4_open C k
      (neg_quarter_sigma_lt_of_nonneg C k hx.1)).continuousAt.continuousWithinAt
  have hex_clamp : ∀ k : K, ∃ qk : ℝ, 0 ≤ qk ∧ qk ≤ p k ∧ g1 k qk = min (C.E k) (g1 k (p k)) :=
    fun k ↦ by
      by_cases hle : g1 k (p k) ≤ C.E k
      · exact ⟨p k, hp0 k, le_rfl, (min_eq_right hle).symm⟩
      · push Not at hle
        obtain ⟨qk, ⟨hqk0, hqkp⟩, hqk_eq⟩ := intermediate_value_Icc (hp0 k) (hg1_cont k)
          ⟨by rw [hg1_zero k]; exact C.hE_nonneg k, hle.le⟩
        exact ⟨qk, hqk0, hqkp, by rw [hqk_eq, min_eq_left hle.le]⟩
  choose pBar hpBar0 hpBar_le hpBar_val using hex_clamp
  have hpBar_feas : IsFeasibleP2 C (optimalAuxP4 C pBar) pBar := by
    rw [isFeasibleP2_iff]
    refine ⟨fun k ↦ ?_, (Finset.sum_le_sum fun k _ ↦ hpBar_le k).trans hp_sum,
      hpBar0, fun k ↦ optimalAuxP4_nonneg C (hpBar0 k)⟩
    have heq : subchannelRate C k (optimalAuxP4 C pBar k) (pBar k) = g1 k (pBar k) := by
      dsimp only [g1]; simp [optimalAuxP4_apply]
    rw [heq, hpBar_val k]; exact min_le_left _ _
  have hval_le : optimalValueP4 C pBar ≤ optimalRateP2 C := by
    have hmax := (optimalPowerP2_spec C).2 hpBar_feas
    rwa [(optimalP2_fixedPoint_and_zeroGap C).2.2.1] at hmax
  have hRvec_le : ∀ k, Rvec k ≤ g1 k (pBar k) := fun k ↦ by
    rw [hpBar_val k]; refine le_min (hoce k) ?_
    have hg1_eq : g1 k (p k) = subchannelRate C k (optimalAuxP4 C p k) (p k) := by
      dsimp only [g1]; simp [optimalAuxP4_apply]
    rw [hg1_eq, subchannelRate_optimalAuxP4_eq_mul_approxErgodicCapacity C (hp0 k)]; exact hcap k
  have hsum_g1 : ∑ k, g1 k (pBar k) = optimalValueP4 C pBar := by
    rw [optimalValueP4_apply, totalSubchannelRate_def]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [g1]; simp [optimalAuxP4_apply]
  exact (hRsum.trans (Finset.sum_le_sum fun k _ ↦ hRvec_le k)).trans (hsum_g1.trans_le hval_le)

/-- Exact infeasibility of problem (P1) when `optimalRateP2 C ≤ intrinsicEntropyRate A`. -/
theorem isEmpty_isFeasibleP1_of_rate_le {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n]
    (C : SwarmDownlink K) (A M CovV S : Matrix n n ℝ) (Nv : ℝ)
    (hunstab : optimalRateP2 C ≤ intrinsicEntropyRate A)
    (p w Rvec : K → ℝ) (Rrate lcost : ℝ) :
    ¬ IsFeasibleP1 C A M CovV S Nv p w Rvec Rrate lcost := fun hfeas ↦ by
  linarith [(isFeasibleP1_iff.mp hfeas).2.1, rate_le_optimalRateP2_of_isFeasibleP1 C hfeas]

/-- End-to-end equivalence and global optimality theorem for problem (P1): whenever `det A ≠ 0`,
`intrinsicEntropyRate A < optimalRateP2 C`, and `0 ≤ Nv`,
the tuple `(optimalPowerP2 C, optimalAuxP2 C, fun k ↦ R_k(w^*_k, p^*_k), optimalRateP2 C)` is
feasible for (P1) and achieves the exact minimum LQR cost (`IsLeast`) over all (P1)-feasible
tuples. -/
theorem isLeast_lqrCost_p1 {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] [Nonempty n]
    (C : SwarmDownlink K) (A M CovV S : Matrix n n ℝ) {Nv : ℝ}
    (hA : A.det ≠ 0) (hstab : intrinsicEntropyRate A < optimalRateP2 C) (hNv : 0 ≤ Nv) :
    IsFeasibleP1 C A M CovV S Nv (optimalPowerP2 C) (optimalAuxP2 C)
        (fun k ↦ subchannelRate C k (optimalAuxP2 C k) (optimalPowerP2 C k))
        (optimalRateP2 C) (lqrCostLowerBound A M CovV S Nv (optimalRateP2 C)) ∧
      IsLeast {lcost : ℝ | ∃ p w Rvec Rrate, IsFeasibleP1 C A M CovV S Nv p w Rvec Rrate lcost}
        (lqrCostLowerBound A M CovV S Nv (optimalRateP2 C)) := by
  rcases isFeasibleP2_iff.mp (optimalPowerP2_spec C).1 with ⟨hoce_s, hsum_s, hp0_s, hw0_s⟩
  have hfeas_star : IsFeasibleP1 C A M CovV S Nv (optimalPowerP2 C) (optimalAuxP2 C)
      (fun k ↦ subchannelRate C k (optimalAuxP2 C k) (optimalPowerP2 C k))
      (optimalRateP2 C) (lqrCostLowerBound A M CovV S Nv (optimalRateP2 C)) := by
    rw [isFeasibleP1_iff]
    refine ⟨le_rfl, hstab, by rw [optimalRateP2_def, totalSubchannelRate_def], hsum_s, fun k ↦ ?_,
      hoce_s, hp0_s, hw0_s⟩
    rw [optimalAuxP2_apply, subchannelRate_optimalAuxP4_eq_mul_approxErgodicCapacity C (hp0_s k)]
  refine ⟨hfeas_star, ⟨⟨optimalPowerP2 C, optimalAuxP2 C, _, optimalRateP2 C, hfeas_star⟩, ?_⟩⟩
  rintro lcost ⟨p, w, Rvec, Rrate, hfeas⟩; have hf := isFeasibleP1_iff.mp hfeas
  exact (antitoneOn_lqrCostLowerBound M CovV S hA hNv hf.2.1 hstab
    (rate_le_optimalRateP2_of_isFeasibleP1 C hfeas)).trans hf.1

end DualitySaddleAndEndToEnd

section Algorithm1AndCertifiedOptimality

/-- Initial auxiliary vector `w^0 = 0`. -/
def initW {K : Type*} : K → ℝ := 0
lemma initW_def {K : Type*} : (initW : K → ℝ) = 0 := by rfl
@[simp, grind =] lemma initW_apply {K : Type*} (k : K) : initW k = 0 := by rfl

/-- Initial transmit-power vector `p^0 = F(w^0)`. -/
noncomputable def initP {K : Type*} [Fintype K] (C : SwarmDownlink K) : K → ℝ :=
  optimalPowerP3 C 0
lemma initP_def {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    initP C = optimalPowerP3 C 0 := by rfl
@[simp, grind =] lemma initP_apply {K : Type*} [Fintype K] (C : SwarmDownlink K) (k : K) :
    initP C k = optimalPowerP3 C 0 k := by rfl

/-- Intermediate convex-combination auxiliary iterate `ŵ^{s+1} = (1 - α) w^s + α G(F(w^s))`. -/
noncomputable def hatW {K : Type*} [Fintype K] (C : SwarmDownlink K) (α : ℝ) (w : K → ℝ) :
    K → ℝ := (1 - α) • w + α • optimalAuxP4 C (optimalPowerP3 C w)
lemma hatW_def {K : Type*} [Fintype K] (C : SwarmDownlink K) (α : ℝ) (w : K → ℝ) :
    hatW C α w = (1 - α) • w + α • optimalAuxP4 C (optimalPowerP3 C w) := by rfl
@[simp, grind =]
lemma hatW_apply {K : Type*} [Fintype K] (C : SwarmDownlink K) (α : ℝ) (w : K → ℝ) (k : K) :
    hatW C α w k = (1 - α) * w k + α * optimalAuxP4 C (optimalPowerP3 C w) k := by rfl

/-- Intermediate convex-combination power iterate `p̂^{s+1} = (1 - β) p^s + β F(G(p^s))`. -/
noncomputable def hatP {K : Type*} [Fintype K] (C : SwarmDownlink K) (β : ℝ) (p : K → ℝ) :
    K → ℝ := (1 - β) • p + β • optimalPowerP3 C (optimalAuxP4 C p)
lemma hatP_def {K : Type*} [Fintype K] (C : SwarmDownlink K) (β : ℝ) (p : K → ℝ) :
    hatP C β p = (1 - β) • p + β • optimalPowerP3 C (optimalAuxP4 C p) := by rfl
@[simp, grind =]
lemma hatP_apply {K : Type*} [Fintype K] (C : SwarmDownlink K) (β : ℝ) (p : K → ℝ) (k : K) :
    hatP C β p k = (1 - β) * p k + β * optimalPowerP3 C (optimalAuxP4 C p) k := by rfl

/-- Backward-feedback auxiliary update `w^{s+1} ∈ argmin {f(w) | w = ŵ^{s+1} or w = G(p^s)}`. -/
noncomputable def nextW {K : Type*} [Fintype K] (C : SwarmDownlink K) (α : ℝ)
    (w p : K → ℝ) : K → ℝ :=
  if optimalValueP3 C (hatW C α w) ≤ optimalValueP3 C (optimalAuxP4 C p) then hatW C α w
  else optimalAuxP4 C p
lemma nextW_def {K : Type*} [Fintype K] (C : SwarmDownlink K) (α : ℝ) (w p : K → ℝ) :
    nextW C α w p =
      if optimalValueP3 C (hatW C α w) ≤ optimalValueP3 C (optimalAuxP4 C p) then hatW C α w
      else optimalAuxP4 C p := by rfl

/-- Exact minimum-value property `f(nextW C α w p) = min(f(hatW C α w), f(G(p)))`. -/
theorem optimalValueP3_nextW {K : Type*} [Fintype K] (C : SwarmDownlink K) (α : ℝ)
    (w p : K → ℝ) :
    optimalValueP3 C (nextW C α w p) =
      min (optimalValueP3 C (hatW C α w)) (optimalValueP3 C (optimalAuxP4 C p)) := by
  rw [nextW_def]; split_ifs with h
  · exact (min_eq_left h).symm
  · push Not at h; exact (min_eq_right h.le).symm

/-- Backward-feedback transmit-power update `p^{s+1} ∈ argmax {g(p) | p = p̂^{s+1} or p =
F(w^s)}`. -/
noncomputable def nextP {K : Type*} [Fintype K] (C : SwarmDownlink K) (β : ℝ)
    (w p : K → ℝ) : K → ℝ :=
  if optimalValueP4 C (optimalPowerP3 C w) ≤ optimalValueP4 C (hatP C β p) then hatP C β p
  else optimalPowerP3 C w
lemma nextP_def {K : Type*} [Fintype K] (C : SwarmDownlink K) (β : ℝ) (w p : K → ℝ) :
    nextP C β w p =
      if optimalValueP4 C (optimalPowerP3 C w) ≤ optimalValueP4 C (hatP C β p) then hatP C β p
      else optimalPowerP3 C w := by rfl

/-- Exact maximum-value property `g(nextP C β w p) = max(g(hatP C β p), g(F(w)))`. -/
theorem optimalValueP4_nextP {K : Type*} [Fintype K] (C : SwarmDownlink K) (β : ℝ)
    (w p : K → ℝ) :
    optimalValueP4 C (nextP C β w p) =
      max (optimalValueP4 C (hatP C β p)) (optimalValueP4 C (optimalPowerP3 C w)) := by
  rw [nextP_def]; split_ifs with h
  · exact (max_eq_left h).symm
  · push Not at h; exact (max_eq_right h.le).symm

/-- Primal-dual steepest descent iterate sequence `(w^s, p^s)` with fixed step lengths
`α = β = pdsdStepLength C` starting from `(initW, initP C)`. -/
noncomputable def pdsdIter {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    ℕ → (K → ℝ) × (K → ℝ)
  | 0 => (initW, initP C)
  | s + 1 =>
    let cur := pdsdIter C s
    (nextW C (pdsdStepLength C) cur.1 cur.2, nextP C (pdsdStepLength C) cur.1 cur.2)
@[simp, grind =]
lemma pdsdIter_zero {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    pdsdIter C 0 = (initW, initP C) := by rfl
@[simp, grind =]
lemma pdsdIter_succ {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) (s : ℕ) :
    pdsdIter C (s + 1) =
      (nextW C (pdsdStepLength C) (pdsdIter C s).1 (pdsdIter C s).2,
        nextP C (pdsdStepLength C) (pdsdIter C s).1 (pdsdIter C s).2) := by rfl

/-- Stopping duality-gap residual `|min(f(w), f(G(p))) - max(g(p), g(F(w)))|`. -/
noncomputable def pdsdGap {K : Type*} [Fintype K] (C : SwarmDownlink K) (w p : K → ℝ) : ℝ :=
  |min (optimalValueP3 C w) (optimalValueP3 C (optimalAuxP4 C p)) -
    max (optimalValueP4 C p) (optimalValueP4 C (optimalPowerP3 C w))|
lemma pdsdGap_def {K : Type*} [Fintype K] (C : SwarmDownlink K) (w p : K → ℝ) :
    pdsdGap C w p = |min (optimalValueP3 C w) (optimalValueP3 C (optimalAuxP4 C p)) -
      max (optimalValueP4 C p) (optimalValueP4 C (optimalPowerP3 C w))| := by rfl

/-- Feasible initialization: `(initW, initP C) = (0, F(0))` belongs to the joint feasible region
of problem (P2). -/
theorem isFeasibleP2_initW_initP {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    IsFeasibleP2 C initW (initP C) := by
  rw [initW_def, initP_def]
  exact isFeasibleP2_optimalPowerP3_of_isFeasibleP2 C (isFeasibleP2_zero_zero C)

private lemma isFeasibleP2_optimalPowerP3_of_zero_oce {K : Type*} [Fintype K]
    (C : SwarmDownlink K) {w : K → ℝ}
    (hw : ∀ k, 0 ≤ w k ∧ subchannelRate C k (w k) 0 ≤ C.E k) :
    IsFeasibleP2 C w (optimalPowerP3 C w) := by
  have hmem := mem_feasibleSetP3_iff.mp (optimalPowerP3_mem_and_isMaxOn C fun k ↦ (hw k).2).1
  exact isFeasibleP2_iff.mpr ⟨hmem.2.2, hmem.1, hmem.2.1, fun k ↦ (hw k).1⟩

private lemma pdsd_step_preserves_feasibility {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1) {w p : K → ℝ}
    (hw : ∀ k, 0 ≤ w k ∧ subchannelRate C k (w k) 0 ≤ C.E k)
    (hp : IsFeasibleP2 C (optimalAuxP4 C p) p) :
    (∀ k, 0 ≤ nextW C α w p k ∧ subchannelRate C k (nextW C α w p k) 0 ≤ C.E k) ∧
      IsFeasibleP2 C (nextW C α w p) (optimalPowerP3 C (nextW C α w p)) ∧
      IsFeasibleP2 C (optimalAuxP4 C (nextP C β w p)) (nextP C β w p) := by
  have hw_gf :=
    isFeasibleP2_optimalAuxP4_of_isFeasibleP2 C (isFeasibleP2_optimalPowerP3_of_zero_oce C hw)
  have hhatW : ∀ k, 0 ≤ hatW C α w k ∧ subchannelRate C k (hatW C α w k) 0 ≤ C.E k := fun k ↦ by
    have hgf := isFeasibleP2_iff.mp hw_gf
    have hw'_oce : subchannelRate C k (optimalAuxP4 C (optimalPowerP3 C w) k) 0 ≤ C.E k :=
      (subchannelRate_zero_le_of_nonneg C k _ (hgf.2.2.1 k)).trans (hgf.1 k)
    rw [hatW_apply]
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (hw k).1) (mul_nonneg hα.1 (hgf.2.2.2 k)),
      ?_⟩
    have hstep := (strictConvexOn_subchannelRate_w C k (le_rfl : (0 : ℝ) ≤ 0)).convexOn.2
      (hw k).1 (hgf.2.2.2 k) (sub_nonneg.mpr hα.2) hα.1 (by ring)
    simp only [smul_eq_mul] at hstep
    exact hstep.trans ((add_le_add (mul_le_mul_of_nonneg_left (hw k).2 (sub_nonneg.mpr hα.2))
      (mul_le_mul_of_nonneg_left hw'_oce hα.1)).trans_eq (by ring))
  have hGp : ∀ k, 0 ≤ optimalAuxP4 C p k ∧ subchannelRate C k (optimalAuxP4 C p k) 0 ≤ C.E k :=
    fun k ↦ by
      have hp_iff := isFeasibleP2_iff.mp hp
      exact ⟨hp_iff.2.2.2 k,
        (subchannelRate_zero_le_of_nonneg C k _ (hp_iff.2.2.1 k)).trans (hp_iff.1 k)⟩
  have hnextW : ∀ k, 0 ≤ nextW C α w p k ∧ subchannelRate C k (nextW C α w p k) 0 ≤ C.E k := by
    rw [nextW_def]; split_ifs <;> assumption
  have hfgp :=
    isFeasibleP2_optimalAuxP4_of_isFeasibleP2 C (isFeasibleP2_optimalPowerP3_of_isFeasibleP2 C hp)
  have hhatP : IsFeasibleP2 C (optimalAuxP4 C (hatP C β p)) (hatP C β p) := by
    rw [hatP_def]; exact (convex_reducedFeasibleP2 C) hp hfgp (sub_nonneg.mpr hβ.2) hβ.1 (by ring)
  have hnextP : IsFeasibleP2 C (optimalAuxP4 C (nextP C β w p)) (nextP C β w p) := by
    rw [nextP_def]; split_ifs <;> assumption
  exact ⟨hnextW, isFeasibleP2_optimalPowerP3_of_zero_oce C hnextW, hnextP⟩

/-- All-step feasible-region invariance of `pdsdIter`: every iterate `(w^s, p^s)` maintains
nonnegativity and zero-power OCE feasibility of `w^s` and joint (P2)-feasibility of `(w^s, F(w^s))`
and `(G(p^s), p^s)`. -/
theorem pdsdIter_feasible_invariant {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (s : ℕ) :
    (∀ k, 0 ≤ (pdsdIter C s).1 k ∧ subchannelRate C k ((pdsdIter C s).1 k) 0 ≤ C.E k) ∧
      IsFeasibleP2 C (pdsdIter C s).1 (optimalPowerP3 C (pdsdIter C s).1) ∧
      IsFeasibleP2 C (optimalAuxP4 C (pdsdIter C s).2) (pdsdIter C s).2 := by
  induction s with
  | zero =>
    have hinit := isFeasibleP2_initW_initP C
    refine ⟨fun k ↦ ?_, ?_, ?_⟩
    · simp only [pdsdIter_zero, initW_apply, subchannelRate_zero_zero]
      exact ⟨le_rfl, C.hE_nonneg k⟩
    · rw [pdsdIter_zero]; change IsFeasibleP2 C initW (optimalPowerP3 C initW)
      rwa [initW_def, ← initP_def, ← initW_def]
    · rw [pdsdIter_zero]; exact isFeasibleP2_optimalAuxP4_of_isFeasibleP2 C hinit
  | succ s ih =>
    have hstep : pdsdStepLength C ∈ Icc (0 : ℝ) 1 :=
      ⟨(pdsdStepLength_mem_Ioc C).1.le, (pdsdStepLength_mem_Ioc C).2⟩
    simpa [pdsdIter_succ] using pdsd_step_preserves_feasibility C hstep hstep ih.1 ih.2.2

/-- Primal-dual bracketing along `pdsdIter` around `optimalRateP2 C`. -/
theorem pdsdIter_primalDual_bracket {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (s : ℕ) :
    max (optimalValueP4 C (pdsdIter C s).2)
        (optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1)) ≤ optimalRateP2 C ∧
      optimalRateP2 C ≤
        min (optimalValueP3 C (pdsdIter C s).1)
          (optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2)) := by
  obtain ⟨hw_s, hfw_s, hgp_s⟩ := pdsdIter_feasible_invariant C s
  obtain ⟨_, hmaxP2⟩ := optimalPowerP2_spec C
  have hfp := optimalP2_fixedPoint_and_zeroGap C
  have hlow1 : optimalValueP4 C (pdsdIter C s).2 ≤ optimalRateP2 C := by
    rw [← hfp.2.2.1]; exact hmaxP2 hgp_s
  have hlow2 : optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1) ≤ optimalRateP2 C := by
    rw [← hfp.2.2.1]; exact hmaxP2 (isFeasibleP2_optimalAuxP4_of_isFeasibleP2 C hfw_s)
  have hpStar_feas : IsFeasibleP2 C (optimalAuxP4 C (optimalPowerP2 C)) (optimalPowerP2 C) := by
    rwa [hfp.2.1]
  have hup1 : optimalRateP2 C ≤ optimalValueP3 C (pdsdIter C s).1 := by
    rw [← hfp.2.2.1]; exact optimalValueP4_le_optimalValueP3 C hpStar_feas fun k ↦ (hw_s k).2
  have hup2 : optimalRateP2 C ≤ optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2) := by
    rw [← hfp.2.2.1]; have hgp_iff := isFeasibleP2_iff.mp hgp_s
    exact optimalValueP4_le_optimalValueP3 C hpStar_feas fun k ↦
      (subchannelRate_zero_le_of_nonneg C k _ (hgp_iff.2.2.1 k)).trans (hgp_iff.1 k)
  exact ⟨max_le hlow1 hlow2, le_min hup1 hup2⟩

/-- Exact unsigned representation of `pdsdGap` along `pdsdIter`. -/
theorem pdsdGap_pdsdIter_eq_sub {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (s : ℕ) :
    pdsdGap C (pdsdIter C s).1 (pdsdIter C s).2 =
      min (optimalValueP3 C (pdsdIter C s).1)
          (optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2)) -
        max (optimalValueP4 C (pdsdIter C s).2)
          (optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1)) := by
  obtain ⟨hlow, hup⟩ := pdsdIter_primalDual_bracket C s
  rw [pdsdGap_def, abs_of_nonneg (sub_nonneg.mpr (hlow.trans hup))]

/-- Certified `δ`-optimality at termination: when
`pdsdGap C (pdsdIter C s).1 (pdsdIter C s).2 ≤ δ`, both upper and lower candidate values lie
within `δ` of `optimalRateP2 C`. -/
theorem pdsdIter_certified_delta_optimal {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {s : ℕ} {δ : ℝ}
    (hstop : pdsdGap C (pdsdIter C s).1 (pdsdIter C s).2 ≤ δ) :
    0 ≤ min (optimalValueP3 C (pdsdIter C s).1)
          (optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2)) - optimalRateP2 C ∧
      min (optimalValueP3 C (pdsdIter C s).1)
          (optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2)) - optimalRateP2 C ≤ δ ∧
      0 ≤ optimalRateP2 C - max (optimalValueP4 C (pdsdIter C s).2)
        (optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1)) ∧
      optimalRateP2 C - max (optimalValueP4 C (pdsdIter C s).2)
        (optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1)) ≤ δ := by
  obtain ⟨hlow, hup⟩ := pdsdIter_primalDual_bracket C s
  rw [pdsdGap_pdsdIter_eq_sub] at hstop
  exact ⟨sub_nonneg.mpr hup, by linarith, sub_nonneg.mpr hlow, by linarith⟩

/-- Exact global optimality at zero stopping gap (`δ = 0`). -/
theorem pdsdIter_exact_optimal_of_gap_zero {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {s : ℕ}
    (hstop : pdsdGap C (pdsdIter C s).1 (pdsdIter C s).2 ≤ 0) :
    min (optimalValueP3 C (pdsdIter C s).1)
        (optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2)) = optimalRateP2 C ∧
      max (optimalValueP4 C (pdsdIter C s).2)
        (optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1)) = optimalRateP2 C ∧
      (if optimalValueP4 C (pdsdIter C s).2 ≤
          optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1) then
        optimalPowerP3 C (pdsdIter C s).1
      else (pdsdIter C s).2) = optimalPowerP2 C := by
  obtain ⟨h1, h2, h3, h4⟩ := pdsdIter_certified_delta_optimal C hstop
  have hmin_eq : min (optimalValueP3 C (pdsdIter C s).1)
      (optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2)) = optimalRateP2 C := by linarith
  have hmax_eq : max (optimalValueP4 C (pdsdIter C s).2)
      (optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1)) = optimalRateP2 C := by linarith
  refine ⟨hmin_eq, hmax_eq, ?_⟩
  obtain ⟨_, hfw_s, hgp_s⟩ := pdsdIter_feasible_invariant C s
  let pCand : K → ℝ :=
    if optimalValueP4 C (pdsdIter C s).2 ≤
        optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1) then
      optimalPowerP3 C (pdsdIter C s).1
    else (pdsdIter C s).2
  have hpCand_feas : IsFeasibleP2 C (optimalAuxP4 C pCand) pCand := by
    dsimp only [pCand]; split_ifs
    · exact isFeasibleP2_optimalAuxP4_of_isFeasibleP2 C hfw_s
    · exact hgp_s
  have hpCand_val : optimalValueP4 C pCand = optimalRateP2 C := by
    dsimp only [pCand]; split_ifs with hle
    · rw [← hmax_eq, max_eq_right hle]
    · push Not at hle; rw [← hmax_eq, max_eq_left hle.le]
  refine eq_optimalPowerP2_of_isMaxOn C hpCand_feas fun q hq ↦ ?_
  change optimalValueP4 C q ≤ optimalValueP4 C pCand
  rw [hpCand_val, ← (optimalP2_fixedPoint_and_zeroGap C).2.2.1]; exact (optimalPowerP2_spec C).2 hq

end Algorithm1AndCertifiedOptimality

section NonVacuityWitness

/-- Joint non-vacuity witness instantiating a concrete heterogeneous two-aircraft (`K = Fin 2`)
communication loop and a two-state (`n = m = Fin 2`) open-loop unstable discrete LTI plant for
which all hypotheses of `strictAntiOn_lqrCostLowerBound` and `isLeast_lqrCost_p1` hold
simultaneously. -/
theorem nonvacuity_fin2_swarm_lti_witness :
    ∃ (C : SwarmDownlink (Fin 2)) (A B Q R S M CovV : Matrix (Fin 2) (Fin 2) ℝ) (Nv : ℝ),
      C.E 0 ≠ C.E 1 ∧ (∀ k : Fin 2, 0 < C.E k) ∧ 0 < C.Pmax ∧
      C.Pmax < ∑ k : Fin 2, powerUpperCap C 0 k ∧ IsSwarmRiccatiPair A B Q R S M ∧
      Q.PosSemidef ∧ R.PosDef ∧ S.PosSemidef ∧ S.IsSymm ∧ A.det ≠ 0 ∧ M.det ≠ 0 ∧
      0 < Nv ∧ Nv = noiseEntropyPower
        (InformationTheory.isotropicGaussianPDF (1 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
      0 < intrinsicEntropyRate A ∧ intrinsicEntropyRate A < optimalRateP2 C ∧
      StrictAntiOn (lqrCostLowerBound A M CovV S Nv) (Ioi (intrinsicEntropyRate A)) ∧
      IsLeast {lcost : ℝ | ∃ p w Rvec Rrate, IsFeasibleP1 C A M CovV S Nv p w Rvec Rrate lcost}
        (lqrCostLowerBound A M CovV S Nv (optimalRateP2 C)) := by
  let C : SwarmDownlink (Fin 2) :=
    { B := fun _ ↦ 1, T := 1, l := fun _ ↦ 1, σSq := 1, E := ![2, 3], Pmax := 4,
      hB_pos := fun _ ↦ one_pos, hT_pos := one_pos, hl_pos := fun _ ↦ one_pos,
      hσSq_pos := one_pos, hE_nonneg := Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩,
      hPmax_nonneg := by norm_num }
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4 / 5, 16 / 5]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 4]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![16 / 5, 16 / 5]
  let CovV : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [one_div, Real.log_inv] at hlt; linarith
  have hcap_eval : ∀ (k : Fin 2) (m : ℕ), C.E k = (m : ℝ) →
      powerUpperCap C 0 k = (2 : ℝ) ^ m - 1 := fun k m hE ↦ by
    rw [powerUpperCap_apply]
    change (1 * Real.exp 0 / 1 ^ 2) *
      (Real.exp (C.E k * Real.log 2 / (1 * 1) - 0 - Real.exp (-0) + 1) - 1) = (2 : ℝ) ^ m - 1
    rw [hE, neg_zero, Real.exp_zero]
    have harg : (m : ℝ) * Real.log 2 / (1 * 1) - 0 - 1 + 1 = Real.log ((2 : ℝ) ^ m) := by
      rw [Real.log_pow]; ring
    rw [harg, Real.exp_log (by positivity)]; ring
  have hcap_gt : C.Pmax < ∑ k : Fin 2, powerUpperCap C 0 k := by
    rw [Fin.sum_univ_two, hcap_eval 0 2 (by norm_num [C]), hcap_eval 1 3 (by norm_num [C])]
    norm_num [C]
  let pTest : Fin 2 → ℝ := fun _ ↦ 2
  have hwTest : ∀ k : Fin 2, optimalAuxP4 C pTest k = Real.log 2 := fun k ↦ by
    rw [optimalAuxP4_apply]
    change Real.log ((1 + Real.sqrt (1 + 4 * 2 * 1 ^ 2 / 1)) / 2) = Real.log 2
    rw [show (1 + 4 * 2 * 1 ^ 2 / 1 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hrate_test : ∀ k : Fin 2,
      subchannelRate C k (optimalAuxP4 C pTest k) (pTest k) = 2 - 1 / (2 * Real.log 2) :=
    fun k ↦ by
      have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
      have hexp_neg2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, hexp2]; norm_num
      rw [hwTest k, subchannelRate_def]
      change (1 * 1 / Real.log 2) *
        (Real.log (1 + 2 * 1 ^ 2 / (Real.exp (Real.log 2) * 1)) +
          (Real.log 2 + Real.exp (-Real.log 2) - 1)) = 2 - 1 / (2 * Real.log 2)
      rw [hexp2, hexp_neg2, show (1 + 2 * 1 ^ 2 / (2 * 1) : ℝ) = 2 by norm_num]
      field_simp [hlog2_pos.ne']; ring
  have hpTest_feas : IsFeasibleP2 C (optimalAuxP4 C pTest) pTest := by
    have hpos_div : 0 < 1 / (2 * Real.log 2) := div_pos one_pos (mul_pos two_pos hlog2_pos)
    rw [isFeasibleP2_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, by rw [Fin.sum_univ_two]; norm_num [pTest, C],
      fun _ ↦ by norm_num [pTest], fun k ↦ by rw [hwTest k]; exact hlog2_pos.le⟩
    · rw [hrate_test 0]; change 2 - 1 / (2 * Real.log 2) ≤ 2; linarith
    · rw [hrate_test 1]; change 2 - 1 / (2 * Real.log 2) ≤ 3; linarith
  have hoptRate_gt_two : 2 < optimalRateP2 C := by
    have hdiv_lt_one : 1 / (2 * Real.log 2) < 1 :=
      (div_lt_one (mul_pos two_pos hlog2_pos)).mpr (by linarith)
    have hg_gt_two : 2 < optimalValueP4 C pTest := by
      rw [optimalValueP4_apply, totalSubchannelRate_def, Fin.sum_univ_two,
        hrate_test 0, hrate_test 1]; linarith
    have hle_opt : optimalValueP4 C pTest ≤ optimalRateP2 C := by
      rw [← (optimalP2_fixedPoint_and_zeroGap C).2.2.1]; exact (optimalPowerP2_spec C).2 hpTest_feas
    exact hg_gt_two.trans_le hle_opt
  have hentropy_A : intrinsicEntropyRate A = 1 := by
    rw [intrinsicEntropyRate_def, Matrix.det_diagonal, Fin.prod_univ_two]
    change Real.logb 2 |(2 : ℝ) * 1| = 1; norm_num
  have hstab : intrinsicEntropyRate A < optimalRateP2 C := by rw [hentropy_A]; linarith
  have hhess : Matrix.lqrControlHessian B R S = Matrix.diagonal ![5, 5] := by
    rw [Matrix.lqrControlHessian_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, R, S] <;> norm_num
  have hhess_inv : (Matrix.lqrControlHessian B R S)⁻¹ = Matrix.diagonal ![1 / 5, 1 / 5] := by
    rw [hhess]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hQ_psd : Q.PosSemidef :=
    (Matrix.PosDef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)).posSemidef
  have hR_pd : R.PosDef := Matrix.PosDef.diagonal (Fin.forall_fin_two.mpr ⟨one_pos, one_pos⟩)
  have hS_psd : S.PosSemidef :=
    (Matrix.PosDef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)).posSemidef
  have hriccati : IsSwarmRiccatiPair A B Q R S M := by
    rw [isSwarmRiccatiPair_iff]
    refine ⟨Matrix.isUnit_lqrControlHessian B hR_pd hS_psd, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Q, S, M]; norm_num
    · rw [riccatiGainTerm_def, hhess_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, S, M] <;> norm_num
  have hA_det : A.det ≠ 0 := by rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hM_det : M.det ≠ 0 := by rw [Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  have hNv_eq :
      (1 : ℝ) = noiseEntropyPower
        (InformationTheory.isotropicGaussianPDF (1 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    (noiseEntropyPower_isotropicGaussianPDF one_pos
      (by simp : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).symm
  exact ⟨C, A, B, Q, R, S, M, CovV, 1, by norm_num [C],
    Fin.forall_fin_two.mpr ⟨by norm_num [C], by norm_num [C]⟩, by norm_num [C], hcap_gt,
    hriccati, hQ_psd, hR_pd, hS_psd, Matrix.isSymm_diagonal _, hA_det, hM_det, one_pos, hNv_eq,
    by rw [hentropy_A]; exact one_pos, hstab,
    strictAntiOn_lqrCostLowerBound M CovV S hA_det one_pos hM_det,
    (isLeast_lqrCost_p1 C A M CovV S hA_det hstab zero_le_one).2⟩

end NonVacuityWitness

end Papers.arxiv_2609_39776
