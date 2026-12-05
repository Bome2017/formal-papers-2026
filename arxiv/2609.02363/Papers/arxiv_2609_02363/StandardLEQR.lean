module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeongjun Jang, "On the Invariance of
   Risk-Sensitive LQR Gain Under Input Randomization", arXiv:2609.02363,
   https://arxiv.org/abs/2609.02363. Original paper copyright (c) 2026 Yeongjun Jang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2609_02363.Defs
public import Papers.arxiv_2609_02363.Policies

/-!
# Standard Risk-Sensitive LQR Solution and Cost-to-Go (`arXiv:2609.02363`)

Formalization of the standard finite-horizon discrete-time risk-sensitive linear quadratic
regulator (LEQR) solution, block Schur positive semidefiniteness of the Riccati recursion,
quadratic cost-to-go identity, almost-everywhere uniqueness of the optimal feedback law, and
unconditional feasibility in the risk-seeking regime (`θ < 0`), following Yeongjun Jang,
*On the Invariance of Risk-Sensitive LQR Gain Under Input Randomization* (`arXiv:2609.02363`).

## Main declarations

* `posSemidef_leqrGammaBlock`, `posSemidef_leqrRiccatiP_of_lt`:
  positive semidefiniteness of the Riccati block matrix `leqrGammaBlock` and its Schur complement
  `leqrRiccatiP`.
* `isAdmissibleLEQRPolicy_leqrOptimalFeedbackPolicy`,
  `leqrPolicyCost_leqrOptimalFeedbackPolicy`: admissibility and exact quadratic
  cost-to-go evaluation of `leqrOptimalFeedbackPolicy` for both `θ > 0` and `θ < 0`.
* `le_leqrPolicyCost_of_isAdmissible`,
  `coe_le_leqrPolicyCostEReal_of_isCausal`: global optimality lower bound across all
  admissible (and extended-real causal) policies for both `θ > 0` and `θ < 0`.
* `leqrCostToGo_eq`, `leqrOptimalCost_eq`: closed-form quadratic
  cost-to-go $V_t(x) = \langle x, P_t x\rangle + \eta_t$ and optimal initial cost $J^* = V_0(x_0)$.
* `leqrPolicyCost_eq_leqrCostToGo_iff_ae`,
  `leqrPolicyCost_eq_leqrCostToGo_iff_ae_optimal`: almost-everywhere characterization
  of optimal admissible policies along the closed-loop trajectory.
* `leqrCostToGo_eq_of_neg`, `leqrOptimalCost_eq_of_neg`,
  `isAdmissibleLEQRPolicy_leqrOptimalFeedbackPolicy_of_neg`: unconditional
  risk-seeking (`θ < 0`) corollaries without an explicit `IsLEQRFeasible` hypothesis.

## Source correspondence

* `\label{eq:Gamma}` (Appendix B): `posSemidef_leqrGammaBlock`,
  `posSemidef_leqrRiccatiP_of_lt`.
* `\label{lem:LEQR}`, `\label{apdx:LEQR}`:
  `isAdmissibleLEQRPolicy_leqrOptimalFeedbackPolicy`,
  `leqrPolicyCost_leqrOptimalFeedbackPolicy`,
  `le_leqrPolicyCost_of_isAdmissible`,
  `coe_le_leqrPolicyCostEReal_of_isCausal`, `leqrCostToGo_eq`,
  `leqrPolicyCost_eq_leqrCostToGo_iff_ae`,
  `leqrPolicyCost_eq_leqrCostToGo_iff_ae_optimal`,
  `leqrOptimalCost_eq`.
* Risk-seeking unconditional remark (Section 2, after Lemma 1):
  `leqrCostToGo_eq_of_neg`, `leqrOptimalCost_eq_of_neg`,
  `isAdmissibleLEQRPolicy_leqrOptimalFeedbackPolicy_of_neg`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2609_02363

/-! ### 1. Block Schur Positive Semidefiniteness -/

section GammaBlockPositivity

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
  {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {N : ℕ} {θ : ℝ} {t : ℕ}

private lemma transpose_transpose_mul_mul {p q r : Type*} [Fintype p] (M : Matrix p q ℝ)
    {S : Matrix p p ℝ} (hS : S.IsSymm) (K : Matrix p r ℝ) :
    (Mᵀ * S * K)ᵀ = Kᵀ * S * M := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq,
    Matrix.mul_assoc]

private lemma dotProduct_transpose_mul_mul_mulVec_right {p q r : Type*}
    [Fintype p] [Fintype q] [Fintype r]
    (M : Matrix p q ℝ) (S : Matrix p p ℝ) (K : Matrix p r ℝ) (x : q → ℝ) (y : r → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * K) *ᵥ y) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (K *ᵥ y)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (K *ᵥ y)), Matrix.vecMul_transpose]

/-- Positive semidefiniteness of the Riccati block matrix `leqrGammaBlock` under `Q_t ⪰ 0`,
`R_t ≻ 0`, and `P̃_{t+1} ⪰ 0`. -/
theorem posSemidef_leqrGammaBlock
    (hQ : (Q t).PosSemidef) (hR : (R t).PosDef)
    (hPtil : (leqrRiccatiPtilde A B Q R W N θ t).PosSemidef) :
    (leqrGammaBlock A B Q R W N θ t).PosSemidef := by
  set Ptil := leqrRiccatiPtilde A B Q R W N θ t
  have hPtil_symm : Ptil.IsSymm := hPtil.isHermitian.isSymm
  have h11 : (Q t + (A t)ᵀ * Ptil * A t).IsHermitian := by
    refine hQ.isHermitian.add ?_
    rw [Matrix.isHermitian_iff_isSymm]
    exact transpose_transpose_mul_mul (A t) hPtil_symm (A t)
  have h12 : ((A t)ᵀ * Ptil * B t)ᴴ = (B t)ᵀ * Ptil * A t := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact transpose_transpose_mul_mul (A t) hPtil_symm (B t)
  have h22 : (leqrRiccatiHtilde A B Q R W N θ t).IsHermitian := by
    rw [leqrRiccatiHtilde_eq_lqrControlHessian]
    exact (Matrix.posDef_lqrControlHessian (B t) hR hPtil).isHermitian
  rw [leqrGammaBlock_def]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.fromBlocks h11 h12 h22)
    fun z ↦ ?_
  rw [← Sum.elim_comp_inl_inr z, Matrix.star_sumElim_dotProduct_fromBlocks_mulVec]
  simp only [star_trivial]
  set x : n → ℝ := z ∘ Sum.inl
  set u : m → ℝ := z ∘ Sum.inr
  have hquad : x ⬝ᵥ ((Q t + (A t)ᵀ * Ptil * A t) *ᵥ x) +
        x ⬝ᵥ (((A t)ᵀ * Ptil * B t) *ᵥ u) +
        u ⬝ᵥ (((B t)ᵀ * Ptil * A t) *ᵥ x) +
        u ⬝ᵥ (leqrRiccatiHtilde A B Q R W N θ t *ᵥ u) =
      x ⬝ᵥ (Q t *ᵥ x) + u ⬝ᵥ (R t *ᵥ u) +
        (A t *ᵥ x + B t *ᵥ u) ⬝ᵥ (Ptil *ᵥ (A t *ᵥ x + B t *ᵥ u)) := by
    have hcross : (B t *ᵥ u) ⬝ᵥ (Ptil *ᵥ (A t *ᵥ x)) =
        (A t *ᵥ x) ⬝ᵥ (Ptil *ᵥ (B t *ᵥ u)) := by
      rw [Matrix.dotProduct_mulVec]
      nth_rw 1 [← hPtil_symm.eq]
      rw [Matrix.vecMul_transpose, dotProduct_comm]
    rw [leqrRiccatiHtilde_def]
    change x ⬝ᵥ ((Q t + (A t)ᵀ * Ptil * A t) *ᵥ x) +
          x ⬝ᵥ (((A t)ᵀ * Ptil * B t) *ᵥ u) +
          u ⬝ᵥ (((B t)ᵀ * Ptil * A t) *ᵥ x) +
          u ⬝ᵥ ((R t + (B t)ᵀ * Ptil * B t) *ᵥ u) =
        x ⬝ᵥ (Q t *ᵥ x) + u ⬝ᵥ (R t *ᵥ u) +
          (A t *ᵥ x + B t *ᵥ u) ⬝ᵥ (Ptil *ᵥ (A t *ᵥ x + B t *ᵥ u))
    rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_transpose_mul_mul_mulVec_right (A t) Ptil (A t),
      dotProduct_transpose_mul_mul_mulVec_right (A t) Ptil (B t),
      dotProduct_transpose_mul_mul_mulVec_right (B t) Ptil (A t),
      dotProduct_transpose_mul_mul_mulVec_right (B t) Ptil (B t), hcross]
    ring
  rw [hquad]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x
  · simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg u
  · simpa only [star_trivial] using hPtil.dotProduct_mulVec_nonneg (A t *ᵥ x + B t *ᵥ u)

/-- Positive semidefiniteness of `leqrRiccatiP A B Q R W N θ t` for `t < N` via the Schur
complement of `leqrRiccatiHtilde` in `leqrGammaBlock`. -/
theorem posSemidef_leqrRiccatiP_of_lt
    (ht : t < N) (hQ : (Q t).PosSemidef) (hR : (R t).PosDef)
    (hPtil : (leqrRiccatiPtilde A B Q R W N θ t).PosSemidef) :
    (leqrRiccatiP A B Q R W N θ t).PosSemidef := by
  have hPtil_symm : (leqrRiccatiPtilde A B Q R W N θ t).IsSymm := hPtil.isHermitian.isSymm
  rw [← schurComplement_leqrGammaBlock A B Q R W ht hPtil_symm]
  have hblock : (Matrix.fromBlocks
      (Q t + (A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t)
      ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t)
      ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t)ᴴ
      (leqrRiccatiHtilde A B Q R W N θ t)).PosSemidef := by
    have hconj : ((A t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * B t)ᴴ =
        (B t)ᵀ * leqrRiccatiPtilde A B Q R W N θ t * A t := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      exact transpose_transpose_mul_mul (A t) hPtil_symm (B t)
    rw [hconj, ← leqrGammaBlock_def]
    exact posSemidef_leqrGammaBlock hQ hR hPtil
  have hH : (leqrRiccatiHtilde A B Q R W N θ t).PosDef := by
    rw [leqrRiccatiHtilde_eq_lqrControlHessian]
    exact Matrix.posDef_lqrControlHessian (B t) hR hPtil
  exact Matrix.posSemidef_schurComplement_of_fromBlocks hblock hH

end GammaBlockPositivity

/-! ### 2. Hybrid Exponential-Quadratic Cost and `ENNReal` Step Telescoping -/

section HybridTelescoping

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private def hybridCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (k : ℕ) (w : Fin N → EuclideanSpace ℝ n) : ℝ :=
  (∑ j ∈ Finset.Ico t k,
      (⟪leqrPolicyTraj A B t x pol w j, (Q j).toEuclideanLin (leqrPolicyTraj A B t x pol w j)⟫ +
        ⟪pol j w, (R j).toEuclideanLin (pol j w)⟫)) +
    ⟪leqrPolicyTraj A B t x pol w k,
      (leqrRiccatiP A B Q R W N θ k).toEuclideanLin (leqrPolicyTraj A B t x pol w k)⟫ +
    leqrRiccatiEta A B Q R W N θ k

private def stepExcess (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (k : ℕ) (w : Fin N → EuclideanSpace ℝ n) : ℝ :=
  ⟪pol k w - (leqrGain A B Q R W N θ k).toEuclideanLin (leqrPolicyTraj A B t x pol w k),
    (leqrRiccatiHtilde A B Q R W N θ k).toEuclideanLin
      (pol k w - (leqrGain A B Q R W N θ k).toEuclideanLin (leqrPolicyTraj A B t x pol w k))⟫

private lemma measurable_quad_comp {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (M : Matrix ι ι ℝ) {f : Ω → EuclideanSpace ℝ ι} (hf : Measurable f) :
    Measurable fun ω ↦ ⟪f ω, M.toEuclideanLin (f ω)⟫ :=
  ((continuous_id.inner
    (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin)).measurable).comp hf

private lemma measurable_hybridCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    {N : ℕ} (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hpol : IsCausalLEQRPolicy N pol) {k : ℕ} (hk : k ≤ N) :
    Measurable fun w ↦ hybridCost A B Q R W N θ t x pol k w := by
  have hx := (measurable_and_congr_leqrPolicyTraj A B t x hpol).1
  have hpol_m := (isCausalLEQRPolicy_iff.mp hpol).1
  refine ((Finset.measurable_sum (Finset.Ico t k) fun j hj ↦ ?_).add
    (measurable_quad_comp (leqrRiccatiP A B Q R W N θ k) (hx k hk))).add measurable_const
  rw [Finset.mem_Ico] at hj
  have hjN : j < N := lt_of_lt_of_le hj.2 hk
  exact (measurable_quad_comp (Q j) (hx j hjN.le)).add
    (measurable_quad_comp (R j) (hpol_m j hjN))

private lemma measurable_stepExcess (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    {N : ℕ} (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hpol : IsCausalLEQRPolicy N pol) {k : ℕ} (hk : k < N) :
    Measurable fun w ↦ stepExcess A B Q R W N θ t x pol k w := by
  have hx := (measurable_and_congr_leqrPolicyTraj A B t x hpol).1 k hk.le
  have hdiff : Measurable fun w ↦
      pol k w - (leqrGain A B Q R W N θ k).toEuclideanLin (leqrPolicyTraj A B t x pol w k) :=
    ((isCausalLEQRPolicy_iff.mp hpol).1 k hk).sub
      ((LinearMap.continuous_of_finiteDimensional
        (leqrGain A B Q R W N θ k).toEuclideanLin).measurable.comp hx)
  exact measurable_quad_comp (leqrRiccatiHtilde A B Q R W N θ k) hdiff

private lemma hybridCost_terminal (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (w : Fin N → EuclideanSpace ℝ n) :
    hybridCost A B Q R W N θ t x pol N w =
      leqrQuadCost Q R t N (leqrPolicyTraj A B t x pol w) (fun k ↦ pol k w) := by
  rw [hybridCost, leqrQuadCost_def, leqrRiccatiP_terminal, leqrRiccatiEta_terminal, add_zero,
    add_comm]

private lemma hybridCost_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    (w : Fin N → EuclideanSpace ℝ n) :
    hybridCost A B Q R W N θ t x pol t w =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ + leqrRiccatiEta A B Q R W N θ t := by
  rw [hybridCost, Finset.Ico_self, Finset.sum_empty, zero_add, leqrPolicyTraj_self]

private lemma stepExcess_nonneg (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    {k : ℕ} (hH : (leqrRiccatiHtilde A B Q R W N θ k).PosDef)
    (w : Fin N → EuclideanSpace ℝ n) :
    0 ≤ stepExcess A B Q R W N θ t x pol k w :=
  inner_toEuclideanLin_nonneg hH.posSemidef _

private lemma stepExcess_eq_zero_iff (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    (N : ℕ) (θ : ℝ) (t : ℕ) (x : EuclideanSpace ℝ n)
    (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m)
    {k : ℕ} (hH : (leqrRiccatiHtilde A B Q R W N θ k).PosDef)
    (w : Fin N → EuclideanSpace ℝ n) :
    stepExcess A B Q R W N θ t x pol k w = 0 ↔
      pol k w = (leqrGain A B Q R W N θ k).toEuclideanLin (leqrPolicyTraj A B t x pol w k) := by
  rw [stepExcess, inner_toEuclideanLin_eq_zero_iff hH, sub_eq_zero]

private lemma hybridCost_update (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ)
    {N : ℕ} (θ : ℝ) {t k : ℕ} (htk : t ≤ k) (hkN : k < N) (x : EuclideanSpace ℝ n)
    {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hpol : IsCausalLEQRPolicy N pol)
    (w : Fin N → EuclideanSpace ℝ n) (v : EuclideanSpace ℝ n) :
    hybridCost A B Q R W N θ t x pol (k + 1) (Function.update w ⟨k, hkN⟩ v) =
      ((∑ j ∈ Finset.Ico t k,
          (⟪leqrPolicyTraj A B t x pol w j, (Q j).toEuclideanLin (leqrPolicyTraj A B t x pol w j)⟫ +
            ⟪pol j w, (R j).toEuclideanLin (pol j w)⟫)) +
        ⟪leqrPolicyTraj A B t x pol w k, (Q k).toEuclideanLin (leqrPolicyTraj A B t x pol w k)⟫ +
        ⟪pol k w, (R k).toEuclideanLin (pol k w)⟫ +
        leqrRiccatiEta A B Q R W N θ (k + 1)) +
      ⟪((A k).toEuclideanLin (leqrPolicyTraj A B t x pol w k) + (B k).toEuclideanLin (pol k w)) + v,
        (leqrRiccatiP A B Q R W N θ (k + 1)).toEuclideanLin
          (((A k).toEuclideanLin (leqrPolicyTraj A B t x pol w k) +
            (B k).toEuclideanLin (pol k w)) + v)⟫ := by
  set s : Fin N := ⟨k, hkN⟩
  set w' : Fin N → EuclideanSpace ℝ n := Function.update w s v
  have hcongr := (measurable_and_congr_leqrPolicyTraj A B t x hpol).2
  have hpol_c := (isCausalLEQRPolicy_iff.mp hpol).2
  have hupd_lt : ∀ m ≤ k, ∀ j : Fin N, j.1 < m → w' j = w j := fun m hm j hj ↦ by
    dsimp only [w']
    rw [Function.update_of_ne (fun hjs ↦ by have h1 : j.1 = k := congrArg Fin.val hjs; omega)]
  have hx_eq : ∀ m ≤ k, leqrPolicyTraj A B t x pol w' m = leqrPolicyTraj A B t x pol w m :=
    fun m hm ↦ hcongr m (le_trans hm hkN.le) w' w (hupd_lt m hm)
  have hu_eq : ∀ m ≤ k, pol m w' = pol m w := fun m hm ↦
    hpol_c m (lt_of_le_of_lt hm hkN) w' w (hupd_lt m hm)
  have hstep : leqrPolicyTraj A B t x pol w' (k + 1) =
      ((A k).toEuclideanLin (leqrPolicyTraj A B t x pol w k) +
        (B k).toEuclideanLin (pol k w)) + v := by
    rw [leqrPolicyTraj_succ_of_ge A B htk x pol w', hx_eq k le_rfl, hu_eq k le_rfl,
      extendFinSeq_of_lt w' hkN]
    dsimp only [w', s]
    rw [Function.update_self, leqrStep_def]
  have hsum : ∑ j ∈ Finset.Ico t (k + 1),
        (⟪leqrPolicyTraj A B t x pol w' j, (Q j).toEuclideanLin (leqrPolicyTraj A B t x pol w' j)⟫ +
          ⟪pol j w', (R j).toEuclideanLin (pol j w')⟫) =
      (∑ j ∈ Finset.Ico t k,
          (⟪leqrPolicyTraj A B t x pol w j, (Q j).toEuclideanLin (leqrPolicyTraj A B t x pol w j)⟫ +
            ⟪pol j w, (R j).toEuclideanLin (pol j w)⟫)) +
        (⟪leqrPolicyTraj A B t x pol w k, (Q k).toEuclideanLin (leqrPolicyTraj A B t x pol w k)⟫ +
          ⟪pol k w, (R k).toEuclideanLin (pol k w)⟫) := by
    rw [Finset.sum_Ico_succ_top htk, hx_eq k le_rfl, hu_eq k le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [hx_eq j hj.2.le, hu_eq j hj.2.le]
  rw [hybridCost, hsum, hstep]
  ring

private lemma lintegral_exp_hybridCost_succ
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {N : ℕ} {θ : ℝ}
    (hθ : θ ≠ 0) (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hW : ∀ j < N, (W j).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    {t k : ℕ} (htk : t ≤ k) (hkN : k < N) (x : EuclideanSpace ℝ n)
    {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hpol : IsCausalLEQRPolicy N pol) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol (k + 1) w))
        ∂(leqrNoiseMeasure N W) =
      ∫⁻ w, ENNReal.ofReal (Real.exp (θ * (hybridCost A B Q R W N θ t x pol k w +
        stepExcess A B Q R W N θ t x pol k w))) ∂(leqrNoiseMeasure N W) := by
  have hinfo := isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hfeas
  have hPnext : (leqrRiccatiP A B Q R W N θ (k + 1)).PosSemidef := hinfo.2.1 (k + 1) hkN
  have hPtil : (leqrRiccatiPtilde A B Q R W N θ k).PosSemidef := hinfo.2.2.1 k hkN
  have hS : (leqrPrecisionPencil (W k) (leqrRiccatiP A B Q R W N θ (k + 1)) θ).PosDef := by
    rw [← leqrRiccatiS_eq_leqrPrecisionPencil]; exact hfeas k hkN
  have hd_pos : 0 < (leqrRiccatiS A B Q R W N θ k * W k).det := (hinfo.1 k hkN).2.2
  have hmeas : Measurable fun w ↦
      ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol (k + 1) w)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_hybridCost A B Q R W
        θ t x hpol hkN)))
  rw [lintegral_leqrNoiseMeasure_update N W ⟨k, hkN⟩ hmeas]
  refine lintegral_congr fun w ↦ ?_
  set c₀ : ℝ := (∑ j ∈ Finset.Ico t k,
      (⟪leqrPolicyTraj A B t x pol w j, (Q j).toEuclideanLin (leqrPolicyTraj A B t x pol w j)⟫ +
        ⟪pol j w, (R j).toEuclideanLin (pol j w)⟫)) +
    ⟪leqrPolicyTraj A B t x pol w k, (Q k).toEuclideanLin (leqrPolicyTraj A B t x pol w k)⟫ +
    ⟪pol k w, (R k).toEuclideanLin (pol k w)⟫ +
    leqrRiccatiEta A B Q R W N θ (k + 1)
  set z : EuclideanSpace ℝ n :=
    (A k).toEuclideanLin (leqrPolicyTraj A B t x pol w k) + (B k).toEuclideanLin (pol k w)
  have hstep_integrand : ∀ v,
      ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol (k + 1)
          (Function.update w ⟨k, hkN⟩ v))) =
        ENNReal.ofReal (Real.exp (θ * c₀)) *
          ENNReal.ofReal (Real.exp (θ * ⟪z + v,
            (leqrRiccatiP A B Q R W N θ (k + 1)).toEuclideanLin (z + v)⟫)) := by
    intro v
    rw [hybridCost_update A B Q R W θ htk hkN x hpol w v, mul_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp_rw [hstep_integrand]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    gaussInt_lintegral hPnext (hW k hkN) hS z,
    ← leqrRiccatiPtilde_eq_leqrTiltedMatrix, ← leqrRiccatiS_eq_leqrPrecisionPencil,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have hlog : θ * (-(1 / (2 * θ)) * Real.log (leqrRiccatiS A B Q R W N θ k * W k).det) =
      -(Real.log (leqrRiccatiS A B Q R W N θ k * W k).det / 2) := by
    field_simp
  have hsqrt_inv : (Real.sqrt (leqrRiccatiS A B Q R W N θ k * W k).det)⁻¹ =
      Real.exp (θ * (-(1 / (2 * θ)) * Real.log (leqrRiccatiS A B Q R W N θ k * W k).det)) := by
    rw [hlog, Real.exp_neg, ← Real.log_sqrt hd_pos.le, Real.exp_log (Real.sqrt_pos.mpr hd_pos)]
  rw [div_eq_mul_inv, hsqrt_inv, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hcomp := leqr_step_completion_of_squares A B Q R W hkN (θ := θ) (hR k hkN) hPtil
    (leqrPolicyTraj A B t x pol w k) (pol k w)
  have heta := leqrRiccatiEta_of_lt A B Q R W hkN θ
  dsimp only [z, c₀]
  rw [hybridCost, stepExcess]
  linear_combination θ * hcomp - θ * heta

private lemma lintegral_exp_hybridCost_self
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (W : ℕ → Matrix n n ℝ) (N : ℕ) (θ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ n)
    (pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol t w))
        ∂(leqrNoiseMeasure N W) =
      ENNReal.ofReal (Real.exp (θ * (⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        leqrRiccatiEta A B Q R W N θ t))) := by
  simp_rw [hybridCost_self, lintegral_const, measure_univ, mul_one]

private lemma lintegral_exp_hybridCost_le_of_pos
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {N : ℕ} {θ : ℝ}
    (hθ : 0 < θ) (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hW : ∀ j < N, (W j).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    {t : ℕ} (x : EuclideanSpace ℝ n)
    {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hpol : IsCausalLEQRPolicy N pol) {k₁ k₂ : ℕ} (htk₁ : t ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ ≤ N) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol k₁ w))
        ∂(leqrNoiseMeasure N W) ≤
      ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol k₂ w))
        ∂(leqrNoiseMeasure N W) := by
  have hH := (isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hfeas).2.2.2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁₂
  clear hk₁₂
  induction d with
  | zero => simp
  | succ d ih =>
    have hkN : k₁ + d < N := by omega
    have hstep_le :
        ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol (k₁ + d) w))
            ∂(leqrNoiseMeasure N W) ≤
          ∫⁻ w, ENNReal.ofReal (Real.exp (θ * (hybridCost A B Q R W N θ t x pol (k₁ + d) w +
            stepExcess A B Q R W N θ t x pol (k₁ + d) w))) ∂(leqrNoiseMeasure N W) := by
      refine lintegral_mono_ae (ae_of_all _ fun w ↦ ENNReal.ofReal_le_ofReal ?_)
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ.le)
      exact le_add_of_nonneg_right (stepExcess_nonneg A B Q R W N θ t x pol (hH _ hkN) w)
    rw [show k₁ + (d + 1) = (k₁ + d) + 1 by omega,
      lintegral_exp_hybridCost_succ hθ.ne' hQ hR hW hfeas (by omega) hkN x hpol]
    exact (ih (by omega)).trans hstep_le

private lemma lintegral_exp_hybridCost_le_of_neg
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {N : ℕ} {θ : ℝ}
    (hθ : θ < 0) (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hW : ∀ j < N, (W j).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    {t : ℕ} (x : EuclideanSpace ℝ n)
    {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hpol : IsCausalLEQRPolicy N pol) {k₁ k₂ : ℕ} (htk₁ : t ≤ k₁) (hk₁₂ : k₁ ≤ k₂)
    (hk₂ : k₂ ≤ N) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol k₂ w))
        ∂(leqrNoiseMeasure N W) ≤
      ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol k₁ w))
        ∂(leqrNoiseMeasure N W) := by
  have hH := (isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hfeas).2.2.2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁₂
  clear hk₁₂
  induction d with
  | zero => simp
  | succ d ih =>
    have hkN : k₁ + d < N := by omega
    have hstep_le :
        ∫⁻ w, ENNReal.ofReal (Real.exp (θ * (hybridCost A B Q R W N θ t x pol (k₁ + d) w +
            stepExcess A B Q R W N θ t x pol (k₁ + d) w))) ∂(leqrNoiseMeasure N W) ≤
          ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol (k₁ + d) w))
            ∂(leqrNoiseMeasure N W) := by
      refine lintegral_mono_ae (ae_of_all _ fun w ↦ ENNReal.ofReal_le_ofReal ?_)
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ hθ.le)
      exact le_add_of_nonneg_right (stepExcess_nonneg A B Q R W N θ t x pol (hH _ hkN) w)
    rw [show k₁ + (d + 1) = (k₁ + d) + 1 by omega,
      lintegral_exp_hybridCost_succ hθ.ne hQ hR hW hfeas (by omega) hkN x hpol]
    exact hstep_le.trans (ih (by omega))

private lemma lintegral_exp_hybridCost_eq_of_ae_feedback
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {N : ℕ} {θ : ℝ}
    (hθ : θ ≠ 0) (hQ : ∀ j ≤ N, (Q j).PosSemidef) (hR : ∀ j < N, (R j).PosDef)
    (hW : ∀ j < N, (W j).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    {t : ℕ} (ht : t ≤ N) (x : EuclideanSpace ℝ n)
    {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hpol : IsCausalLEQRPolicy N pol)
    (hae : ∀ k, t ≤ k → k < N → ∀ᵐ w ∂(leqrNoiseMeasure N W),
      pol k w = (leqrGain A B Q R W N θ k).toEuclideanLin (leqrPolicyTraj A B t x pol w k)) :
    leqrExpMomentENNReal A B Q R W N θ t x pol =
      ENNReal.ofReal (Real.exp (θ * (⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        leqrRiccatiEta A B Q R W N θ t))) := by
  have hH := (isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hfeas).2.2.2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
  have hstep : ∀ m ≤ d,
      ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol (t + m) w))
          ∂(leqrNoiseMeasure N W) =
        ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol t w))
          ∂(leqrNoiseMeasure N W) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hkN : t + m < N := by omega
      rw [show t + (m + 1) = (t + m) + 1 by omega,
        lintegral_exp_hybridCost_succ hθ hQ hR hW hfeas (by omega) hkN x hpol]
      have hcongr :
          (fun w ↦ ENNReal.ofReal (Real.exp (θ * (hybridCost A B Q R W N θ t x pol (t + m) w +
              stepExcess A B Q R W N θ t x pol (t + m) w)))) =ᵐ[leqrNoiseMeasure N W]
            fun w ↦ ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol (t + m) w)) :=
        (hae (t + m) (by omega) hkN).mono fun w hw ↦ by
          dsimp only
          have hex : stepExcess A B Q R W N θ t x pol (t + m) w = 0 :=
            (stepExcess_eq_zero_iff A B Q R W N θ t x pol (hH _ hkN) w).mpr hw
          rw [hex, add_zero]
      rw [lintegral_congr_ae hcongr, ih (by omega)]
  have hN := hstep d le_rfl
  rw [← hd] at hN
  rw [leqrExpMomentENNReal_def]
  simp_rw [← hybridCost_terminal A B Q R W N θ t x pol]
  exact hN.trans (lintegral_exp_hybridCost_self A B Q R W N θ t x pol)

private lemma integral_exp_quadCost_pos
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {N : ℕ} {θ : ℝ} {t : ℕ}
    {x : EuclideanSpace ℝ n} {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hadm : IsAdmissibleLEQRPolicy A B Q R W N θ t x pol) :
    0 < ∫ w, Real.exp (θ * leqrQuadCost Q R t N (leqrPolicyTraj A B t x pol w) (fun k ↦ pol k w))
      ∂(leqrNoiseMeasure N W) := by
  have hpos := (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hadm.2).mpr
  have hsupp : Function.support (fun w ↦ Real.exp (θ * leqrQuadCost Q R t N
      (leqrPolicyTraj A B t x pol w) (fun k ↦ pol k w))) = Set.univ := by
    ext w; simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ] at hpos
  exact hpos zero_lt_one

private lemma leqrExpMomentENNReal_eq_ofReal_integral
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {N : ℕ} {θ : ℝ} {t : ℕ}
    {x : EuclideanSpace ℝ n} {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hadm : IsAdmissibleLEQRPolicy A B Q R W N θ t x pol) :
    leqrExpMomentENNReal A B Q R W N θ t x pol =
      ENNReal.ofReal (∫ w, Real.exp (θ * leqrQuadCost Q R t N (leqrPolicyTraj A B t x pol w)
        (fun k ↦ pol k w)) ∂(leqrNoiseMeasure N W)) := by
  rw [leqrExpMomentENNReal_def,
    ← ofReal_integral_eq_lintegral_ofReal hadm.2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]

private lemma leqrPolicyCost_eq_iff_expMoment
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {N : ℕ} {θ : ℝ} (hθ : θ ≠ 0) {t : ℕ}
    {x : EuclideanSpace ℝ n} {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hadm : IsAdmissibleLEQRPolicy A B Q R W N θ t x pol) (V : ℝ) :
    leqrPolicyCost A B Q R W N θ t x pol = V ↔
      leqrExpMomentENNReal A B Q R W N θ t x pol = ENNReal.ofReal (Real.exp (θ * V)) := by
  have hint_pos := integral_exp_quadCost_pos hadm
  rw [leqrPolicyCost_def, leqrExpMomentENNReal_eq_ofReal_integral hadm,
    ENNReal.ofReal_eq_ofReal_iff hint_pos.le (Real.exp_pos _).le]
  constructor
  · intro h
    have hlog : Real.log (∫ w, Real.exp (θ * leqrQuadCost Q R t N (leqrPolicyTraj A B t x pol w)
        (fun k ↦ pol k w)) ∂(leqrNoiseMeasure N W)) = θ * V := by
      have hmul := congrArg (θ * ·) h
      field_simp at hmul
      exact hmul
    rw [← hlog, Real.exp_log hint_pos]
  · intro h
    rw [h, Real.log_exp]
    field_simp

end HybridTelescoping

/-! ### 3. Main Risk-Sensitive LQR Optimality Theorems -/

section LemmaLEQR

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
  {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {N : ℕ} {θ : ℝ} {t : ℕ}
  {x : EuclideanSpace ℝ n} {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}

private lemma leqrExpMomentENNReal_leqrOptimalFeedbackPolicy
    (hθ : θ ≠ 0) (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    (ht : t ≤ N) (x : EuclideanSpace ℝ n) :
    leqrExpMomentENNReal A B Q R W N θ t x (leqrOptimalFeedbackPolicy A B Q R W N θ t x) =
      ENNReal.ofReal (Real.exp (θ * (⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        leqrRiccatiEta A B Q R W N θ t))) :=
  lintegral_exp_hybridCost_eq_of_ae_feedback hθ hQ hR hW hfeas ht x
    (isCausalLEQRPolicy_leqrOptimalFeedbackPolicy A B Q R W N θ t x)
    fun k _ _ ↦ ae_of_all _ fun w ↦ by
      rw [leqrOptimalFeedbackPolicy_def, leqrLinearFeedbackPolicy_eq_gain_mul_traj]

/-- Admissibility of `leqrOptimalFeedbackPolicy` for `t ≤ N` and `θ ≠ 0` under `IsLEQRFeasible`.
-/
theorem isAdmissibleLEQRPolicy_leqrOptimalFeedbackPolicy
    (hθ : θ ≠ 0) (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    (ht : t ≤ N) (x : EuclideanSpace ℝ n) :
    IsAdmissibleLEQRPolicy A B Q R W N θ t x
      (leqrOptimalFeedbackPolicy A B Q R W N θ t x) := by
  rw [isAdmissibleLEQRPolicy_iff_leqrExpMomentENNReal_lt_top
    (isCausalLEQRPolicy_leqrOptimalFeedbackPolicy A B Q R W N θ t x),
    leqrExpMomentENNReal_leqrOptimalFeedbackPolicy hθ hQ hR hW hfeas ht x]
  exact ENNReal.ofReal_lt_top

/-- Exact risk-sensitive cost of `leqrOptimalFeedbackPolicy`:
$J(u^*) = \langle x, P_t x\rangle + \eta_t$ for `t ≤ N`. -/
theorem leqrPolicyCost_leqrOptimalFeedbackPolicy
    (hθ : θ ≠ 0) (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    (ht : t ≤ N) (x : EuclideanSpace ℝ n) :
    leqrPolicyCost A B Q R W N θ t x (leqrOptimalFeedbackPolicy A B Q R W N θ t x) =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ + leqrRiccatiEta A B Q R W N θ t :=
  (leqrPolicyCost_eq_iff_expMoment hθ
    (isAdmissibleLEQRPolicy_leqrOptimalFeedbackPolicy hθ hQ hR hW hfeas ht x) _).mpr
    (leqrExpMomentENNReal_leqrOptimalFeedbackPolicy hθ hQ hR hW hfeas ht x)

/-- Global optimality lower bound across every admissible causal policy `pol` for both `θ > 0`
and `θ < 0`: $\langle x, P_t x\rangle + \eta_t \le J(\mathrm{pol})$. -/
theorem le_leqrPolicyCost_of_isAdmissible
    (hθ : θ ≠ 0) (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    (ht : t ≤ N) (hadm : IsAdmissibleLEQRPolicy A B Q R W N θ t x pol) :
    ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ + leqrRiccatiEta A B Q R W N θ t ≤
      leqrPolicyCost A B Q R W N θ t x pol := by
  set V : ℝ := ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ + leqrRiccatiEta A B Q R W N θ t
  have hint_pos := integral_exp_quadCost_pos hadm
  have hofReal := leqrExpMomentENNReal_eq_ofReal_integral hadm
  rw [leqrExpMomentENNReal_def] at hofReal
  simp_rw [← hybridCost_terminal A B Q R W N θ t x pol] at hofReal
  rw [leqrPolicyCost_def]
  rcases lt_or_gt_of_ne hθ with hθ_neg | hθ_pos
  · have hle := lintegral_exp_hybridCost_le_of_neg hθ_neg hQ hR hW hfeas x hadm.1 le_rfl ht le_rfl
    rw [lintegral_exp_hybridCost_self, hofReal] at hle
    simp_rw [hybridCost_terminal A B Q R W N θ t x pol] at hle
    rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hle
    have hlog := Real.log_le_log hint_pos hle
    rw [Real.log_exp] at hlog
    have hdiv : 1 / θ ≤ 0 := one_div_nonpos.mpr hθ_neg.le
    have hmul := mul_le_mul_of_nonpos_left hlog hdiv
    have hcancel : (1 / θ) * (θ * V) = V := by field_simp
    rwa [hcancel] at hmul
  · have hle := lintegral_exp_hybridCost_le_of_pos hθ_pos hQ hR hW hfeas x hadm.1 le_rfl ht le_rfl
    rw [lintegral_exp_hybridCost_self, hofReal] at hle
    simp_rw [hybridCost_terminal A B Q R W N θ t x pol] at hle
    rw [ENNReal.ofReal_le_ofReal_iff hint_pos.le] at hle
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at hlog
    have hdiv : 0 ≤ 1 / θ := one_div_nonneg.mpr hθ_pos.le
    have hmul := mul_le_mul_of_nonneg_left hlog hdiv
    have hcancel : (1 / θ) * (θ * V) = V := by field_simp
    rwa [hcancel] at hmul

/-- Extended-real lower bound for any causal policy `pol` (including non-integrable policies when
`θ > 0`):
$(\langle x, P_t x\rangle + \eta_t : \overline{\mathbb{R}}) \le J_{\mathrm{EReal}}(\mathrm{pol})$.
-/
theorem coe_le_leqrPolicyCostEReal_of_isCausal
    (hθ : θ ≠ 0) (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    (ht : t ≤ N) (hpol : IsCausalLEQRPolicy N pol) :
    ((⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ +
        leqrRiccatiEta A B Q R W N θ t : ℝ) : EReal) ≤
      leqrPolicyCostEReal A B Q R W N θ t x pol := by
  by_cases hadm : IsAdmissibleLEQRPolicy A B Q R W N θ t x pol
  · rw [leqrPolicyCostEReal_eq_coe_of_isAdmissible hadm, EReal.coe_le_coe_iff]
    exact le_leqrPolicyCost_of_isAdmissible hθ hQ hR hW hfeas ht hadm
  · rcases lt_or_gt_of_ne hθ with hθ_neg | hθ_pos
    · exfalso; apply hadm
      rw [isAdmissibleLEQRPolicy_iff_leqrExpMomentENNReal_lt_top hpol, leqrExpMomentENNReal_def]
      simp_rw [← hybridCost_terminal A B Q R W N θ t x pol]
      have hle := lintegral_exp_hybridCost_le_of_neg hθ_neg hQ hR hW hfeas x hpol le_rfl ht le_rfl
      rw [lintegral_exp_hybridCost_self] at hle
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    · have htop : leqrExpMomentENNReal A B Q R W N θ t x pol = ⊤ := by
        by_contra hne
        exact hadm ((isAdmissibleLEQRPolicy_iff_leqrExpMomentENNReal_lt_top hpol).mpr
          (lt_top_iff_ne_top.mpr hne))
      rw [leqrPolicyCostEReal_def, htop]
      simp [hθ_pos.le]

/-- Closed-form quadratic cost-to-go identity:
$V_t(x) = \langle x, P_t x\rangle + \eta_t$ for all `t ≤ N` and `x : EuclideanSpace ℝ n`. -/
theorem leqrCostToGo_eq
    (hθ : θ ≠ 0) (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    (ht : t ≤ N) (x : EuclideanSpace ℝ n) :
    leqrCostToGo A B Q R W N θ t x =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ + leqrRiccatiEta A B Q R W N θ t := by
  rw [leqrCostToGo_def]
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · exact ⟨leqrOptimalFeedbackPolicy A B Q R W N θ t x,
      isAdmissibleLEQRPolicy_leqrOptimalFeedbackPolicy hθ hQ hR hW hfeas ht x,
      (leqrPolicyCost_leqrOptimalFeedbackPolicy hθ hQ hR hW hfeas ht x).symm⟩
  · rintro J ⟨pol, hadm, rfl⟩
    exact le_leqrPolicyCost_of_isAdmissible hθ hQ hR hW hfeas ht hadm

/-- Almost-everywhere optimality characterization: an admissible policy `pol` achieves
`leqrCostToGo` iff `pol k w = K̃_k x_k(w)` holds `(leqrNoiseMeasure N W)`-a.e. for every
`t ≤ k < N`. -/
theorem leqrPolicyCost_eq_leqrCostToGo_iff_ae
    (hθ : θ ≠ 0) (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    (ht : t ≤ N) (hadm : IsAdmissibleLEQRPolicy A B Q R W N θ t x pol) :
    leqrPolicyCost A B Q R W N θ t x pol = leqrCostToGo A B Q R W N θ t x ↔
      ∀ k, t ≤ k → k < N →
        ∀ᵐ w ∂(leqrNoiseMeasure N W),
          pol k w = (leqrGain A B Q R W N θ k).toEuclideanLin
            (leqrPolicyTraj A B t x pol w k) := by
  rw [leqrCostToGo_eq hθ hQ hR hW hfeas ht x, leqrPolicyCost_eq_iff_expMoment hθ hadm]
  set μ := leqrNoiseMeasure N W
  have hH := (isLEQRWellDefined_and_posSemidef_of_isLEQRFeasible hQ hR hW hfeas).2.2.2
  constructor
  · intro hmom k htk hkN
    have hI_eq :
        ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol N w)) ∂μ =
          ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol t w)) ∂μ := by
      simp_rw [hybridCost_terminal A B Q R W N θ t x pol]
      rw [← leqrExpMomentENNReal_def, hmom, ← lintegral_exp_hybridCost_self A B Q R W N θ t x pol]
    set f : (Fin N → EuclideanSpace ℝ n) → ℝ≥0∞ :=
      fun w ↦ ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol k w))
    set g : (Fin N → EuclideanSpace ℝ n) → ℝ≥0∞ :=
      fun w ↦ ENNReal.ofReal (Real.exp (θ * (hybridCost A B Q R W N θ t x pol k w +
        stepExcess A B Q R W N θ t x pol k w)))
    have hf_meas : Measurable f :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_hybridCost A B Q R W θ t x hadm.1 hkN.le)))
    have hg_meas : Measurable g :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_hybridCost A B Q R W θ t x hadm.1 hkN.le).add
          (measurable_stepExcess A B Q R W θ t x hadm.1 hkN))))
    have hstep_id : ∫⁻ w, g w ∂μ =
        ∫⁻ w, ENNReal.ofReal (Real.exp (θ * hybridCost A B Q R W N θ t x pol (k + 1) w)) ∂μ :=
      (lintegral_exp_hybridCost_succ hθ hQ hR hW hfeas htk hkN x hadm.1).symm
    have hfg_ae : f =ᵐ[μ] g := by
      rcases lt_or_gt_of_ne hθ with hθ_neg | hθ_pos
      · have h1 := lintegral_exp_hybridCost_le_of_neg hθ_neg hQ hR hW hfeas x hadm.1 htk
          (Nat.le_succ k) hkN
        have h2 := lintegral_exp_hybridCost_le_of_neg hθ_neg hQ hR hW hfeas x hadm.1
          (Nat.le_trans htk (Nat.le_succ k)) hkN (le_refl N)
        have h3 := lintegral_exp_hybridCost_le_of_neg hθ_neg hQ hR hW hfeas x hadm.1
          (le_refl t) htk hkN.le
        have htop : ∫⁻ w, g w ∂μ ≠ ⊤ := by
          rw [hstep_id]
          exact ((h1.trans h3).trans_lt (by
            rw [lintegral_exp_hybridCost_self]; exact ENNReal.ofReal_lt_top)).ne
        have hgf_le : g ≤ᵐ[μ] f := ae_of_all _ fun w ↦ ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
            (le_add_of_nonneg_right (stepExcess_nonneg A B Q R W N θ t x pol (hH k hkN) w))
            hθ_neg.le))
        have hfg_int : ∫⁻ w, f w ∂μ ≤ ∫⁻ w, g w ∂μ := by
          rw [hstep_id]; exact h3.trans (hI_eq.symm.le.trans h2)
        exact (MeasureTheory.ae_eq_of_ae_le_of_lintegral_le hgf_le htop
          hf_meas.aemeasurable hfg_int).symm
      · have h1 := lintegral_exp_hybridCost_le_of_pos hθ_pos hQ hR hW hfeas x hadm.1 htk
          (Nat.le_succ k) hkN
        have h2 := lintegral_exp_hybridCost_le_of_pos hθ_pos hQ hR hW hfeas x hadm.1
          (Nat.le_trans htk (Nat.le_succ k)) hkN (le_refl N)
        have h3 := lintegral_exp_hybridCost_le_of_pos hθ_pos hQ hR hW hfeas x hadm.1
          (le_refl t) htk hkN.le
        have htop : ∫⁻ w, f w ∂μ ≠ ⊤ := by
          have hfin : ∫⁻ w, ENNReal.ofReal (Real.exp
              (θ * hybridCost A B Q R W N θ t x pol N w)) ∂μ ≠ ⊤ := by
            rw [hI_eq, lintegral_exp_hybridCost_self]; exact ENNReal.ofReal_ne_top
          exact ((h1.trans h2).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
        have hfg_le : f ≤ᵐ[μ] g := ae_of_all _ fun w ↦ ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (stepExcess_nonneg A B Q R W N θ t x pol (hH k hkN) w))
            hθ_pos.le))
        have hgf_int : ∫⁻ w, g w ∂μ ≤ ∫⁻ w, f w ∂μ := by
          rw [hstep_id]; exact h2.trans (hI_eq.le.trans h3)
        exact MeasureTheory.ae_eq_of_ae_le_of_lintegral_le hfg_le htop
          hg_meas.aemeasurable hgf_int
    refine hfg_ae.mono fun w hw ↦ ?_
    rw [ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le,
      Real.exp_eq_exp] at hw
    have hmul : θ * stepExcess A B Q R W N θ t x pol k w = 0 := by linarith
    have hex : stepExcess A B Q R W N θ t x pol k w = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hθ
    exact (stepExcess_eq_zero_iff A B Q R W N θ t x pol (hH k hkN) w).mp hex
  · intro hae
    exact lintegral_exp_hybridCost_eq_of_ae_feedback hθ hQ hR hW hfeas ht x hadm.1 hae

private lemma ae_eq_leqrPolicyTraj_optimal_of_ae_feedback
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {N : ℕ} {θ : ℝ} {t : ℕ}
    {x : EuclideanSpace ℝ n} {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hfeedback : ∀ k, t ≤ k → k < N → ∀ᵐ w ∂(leqrNoiseMeasure N W),
      pol k w = (leqrGain A B Q R W N θ k).toEuclideanLin (leqrPolicyTraj A B t x pol w k)) :
    ∀ k, t ≤ k → k ≤ N → ∀ᵐ w ∂(leqrNoiseMeasure N W),
      leqrPolicyTraj A B t x pol w k =
        leqrPolicyTraj A B t x (leqrOptimalFeedbackPolicy A B Q R W N θ t x) w k := by
  intro k htk hkN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htk
  induction d with
  | zero =>
    refine ae_of_all _ fun w ↦ ?_
    rw [Nat.add_zero, leqrPolicyTraj_self, leqrPolicyTraj_self]
  | succ d ih =>
    have hkd : t + d < N := by omega
    have ih' := ih (by omega) hkd.le
    have hfb := hfeedback (t + d) (by omega) hkd
    refine (ih'.and hfb).mono fun w ⟨hxw, huw⟩ ↦ ?_
    rw [show t + (d + 1) = (t + d) + 1 by omega,
      leqrPolicyTraj_succ_of_ge A B (by omega), leqrPolicyTraj_succ_of_ge A B (by omega), huw, hxw,
      leqrOptimalFeedbackPolicy_def, ← leqrLinearFeedbackPolicy_eq_gain_mul_traj]

private lemma ae_eq_leqrPolicyTraj_optimal_of_ae_optimal
    {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {W : ℕ → Matrix n n ℝ} {N : ℕ} {θ : ℝ} {t : ℕ}
    {x : EuclideanSpace ℝ n} {pol : ℕ → (Fin N → EuclideanSpace ℝ n) → EuclideanSpace ℝ m}
    (hopt : ∀ k, t ≤ k → k < N → ∀ᵐ w ∂(leqrNoiseMeasure N W),
      pol k w = leqrOptimalFeedbackPolicy A B Q R W N θ t x k w) :
    ∀ k, t ≤ k → k ≤ N → ∀ᵐ w ∂(leqrNoiseMeasure N W),
      leqrPolicyTraj A B t x pol w k =
        leqrPolicyTraj A B t x (leqrOptimalFeedbackPolicy A B Q R W N θ t x) w k := by
  intro k htk hkN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htk
  induction d with
  | zero =>
    refine ae_of_all _ fun w ↦ ?_
    rw [Nat.add_zero, leqrPolicyTraj_self, leqrPolicyTraj_self]
  | succ d ih =>
    have hkd : t + d < N := by omega
    have ih' := ih (by omega) hkd.le
    have hu := hopt (t + d) (by omega) hkd
    refine (ih'.and hu).mono fun w ⟨hxw, huw⟩ ↦ ?_
    rw [show t + (d + 1) = (t + d) + 1 by omega,
      leqrPolicyTraj_succ_of_ge A B (by omega), leqrPolicyTraj_succ_of_ge A B (by omega), hxw, huw]

/-- Almost-everywhere coincidence with `leqrOptimalFeedbackPolicy`: an admissible policy `pol`
achieves `leqrCostToGo` iff `pol k =ᵐ leqrOptimalFeedbackPolicy ... k` for every `t ≤ k < N`. -/
theorem leqrPolicyCost_eq_leqrCostToGo_iff_ae_optimal
    (hθ : θ ≠ 0) (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    (ht : t ≤ N) (hadm : IsAdmissibleLEQRPolicy A B Q R W N θ t x pol) :
    leqrPolicyCost A B Q R W N θ t x pol = leqrCostToGo A B Q R W N θ t x ↔
      ∀ k, t ≤ k → k < N →
        ∀ᵐ w ∂(leqrNoiseMeasure N W),
          pol k w = leqrOptimalFeedbackPolicy A B Q R W N θ t x k w := by
  rw [leqrPolicyCost_eq_leqrCostToGo_iff_ae hθ hQ hR hW hfeas ht hadm]
  constructor
  · intro hfb k htk hkN
    have htraj := ae_eq_leqrPolicyTraj_optimal_of_ae_feedback hfb k htk hkN.le
    refine ((hfb k htk hkN).and htraj).mono fun w ⟨huw, hxw⟩ ↦ ?_
    rw [huw, hxw, leqrOptimalFeedbackPolicy_def, ← leqrLinearFeedbackPolicy_eq_gain_mul_traj]
  · intro hopt k htk hkN
    have htraj := ae_eq_leqrPolicyTraj_optimal_of_ae_optimal hopt k htk hkN.le
    refine ((hopt k htk hkN).and htraj).mono fun w ⟨huw, hxw⟩ ↦ ?_
    rw [huw, leqrOptimalFeedbackPolicy_def, leqrLinearFeedbackPolicy_eq_gain_mul_traj,
      ← leqrOptimalFeedbackPolicy_def, ← hxw]

/-- Optimal initial finite-horizon risk-sensitive LQR cost:
$J^* = V_0(x^{\mathrm{ini}}) = \langle x^{\mathrm{ini}}, P_0 x^{\mathrm{ini}}\rangle + \eta_0$. -/
theorem leqrOptimalCost_eq
    (hθ : θ ≠ 0) (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (hfeas : IsLEQRFeasible A B Q R W N θ)
    (x_ini : EuclideanSpace ℝ n) :
    leqrOptimalCost A B Q R W N θ x_ini =
      ⟪x_ini, (leqrRiccatiP A B Q R W N θ 0).toEuclideanLin x_ini⟫ +
        leqrRiccatiEta A B Q R W N θ 0 := by
  rw [leqrOptimalCost_def]
  exact leqrCostToGo_eq hθ hQ hR hW hfeas (Nat.zero_le N) x_ini

/-- Unconditional risk-seeking (`θ < 0`) cost-to-go identity without an explicit
`IsLEQRFeasible` hypothesis (derived via `isLEQRFeasible_of_neg`). -/
theorem leqrCostToGo_eq_of_neg
    (hθ : θ < 0) (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (ht : t ≤ N) (x : EuclideanSpace ℝ n) :
    leqrCostToGo A B Q R W N θ t x =
      ⟪x, (leqrRiccatiP A B Q R W N θ t).toEuclideanLin x⟫ + leqrRiccatiEta A B Q R W N θ t :=
  leqrCostToGo_eq hθ.ne hQ hR hW (isLEQRFeasible_of_neg hQ hR hW hθ) ht x

/-- Unconditional risk-seeking (`θ < 0`) optimal initial cost identity without an explicit
`IsLEQRFeasible` hypothesis. -/
theorem leqrOptimalCost_eq_of_neg
    (hθ : θ < 0) (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (x_ini : EuclideanSpace ℝ n) :
    leqrOptimalCost A B Q R W N θ x_ini =
      ⟪x_ini, (leqrRiccatiP A B Q R W N θ 0).toEuclideanLin x_ini⟫ +
        leqrRiccatiEta A B Q R W N θ 0 :=
  leqrOptimalCost_eq hθ.ne hQ hR hW (isLEQRFeasible_of_neg hQ hR hW hθ) x_ini

/-- Unconditional risk-seeking (`θ < 0`) admissibility of `leqrOptimalFeedbackPolicy` for
`t ≤ N`. -/
theorem isAdmissibleLEQRPolicy_leqrOptimalFeedbackPolicy_of_neg
    (hθ : θ < 0) (hQ : ∀ k ≤ N, (Q k).PosSemidef) (hR : ∀ k < N, (R k).PosDef)
    (hW : ∀ k < N, (W k).PosDef) (ht : t ≤ N) (x : EuclideanSpace ℝ n) :
    IsAdmissibleLEQRPolicy A B Q R W N θ t x
      (leqrOptimalFeedbackPolicy A B Q R W N θ t x) :=
  isAdmissibleLEQRPolicy_leqrOptimalFeedbackPolicy hθ.ne hQ hR hW
    (isLEQRFeasible_of_neg hQ hR hW hθ) ht x

end LemmaLEQR

end Papers.arxiv_2609_02363
