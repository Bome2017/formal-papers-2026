/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Boyu Han, Ivano Notarnicola, Karl H.
   Johansson, Apostolos I. Rikos, "Affine-coupled Distributed Optimization via Distributed
   Proximal Jacobian ADMM with Quantized Communication", arXiv:2604.14861 (v1),
   https://arxiv.org/abs/2604.14861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_14861.Problem
public import Papers.arxiv_2604_14861.QuantizedConsensus
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# QDPJ-ADMM Algorithm, Proximal Step-Size Condition, and Quantized Synchronization

Operator-norm proximal step-size condition, Appendix A matrix positivity lemmas, QDPJ-ADMM
local updates, DFQAC coordination inputs, step and trace execution semantics, node
synchronization and residual error bounds, and a two-node intended-domain non-vacuity witness.

## Main declarations

* **Operator norm & proximal condition**: `Papers.arxiv_2604_14861.matApplyCLM`,
  `Papers.arxiv_2604_14861.matApplyCLM_apply`, `Papers.arxiv_2604_14861.norm_matApply_le`,
  `Papers.arxiv_2604_14861.quadNormSq_transpose_mul_self_le`,
  `Papers.arxiv_2604_14861.posSemidef_opNorm_sq_smul_one_sub`,
  `Papers.arxiv_2604_14861.IsProximalCondition`,
  `Papers.arxiv_2604_14861.IsProximalCondition.proxMat_isSymm`,
  `Papers.arxiv_2604_14861.IsProximalCondition.proxMat_posDef`,
  `Papers.arxiv_2604_14861.IsProximalCondition.primal_residual_mat_posDef`,
  `Papers.arxiv_2604_14861.IsProximalCondition.primal_residual_mat_posSemidef`,
  `Papers.arxiv_2604_14861.IsProximalCondition.primal_residual_mat_isSymm`,
  `Papers.arxiv_2604_14861.IsProximalCondition.primal_metric_mat_posDef`,
  `Papers.arxiv_2604_14861.IsProximalCondition.primal_metric_mat_isSymm`.
* **QDPJ-ADMM inputs, updates & trace semantics**: `Papers.arxiv_2604_14861.qdpjInput`,
  `Papers.arxiv_2604_14861.avg_qdpjInput_eq_constraintResidual`,
  `Papers.arxiv_2604_14861.paperQdpjInput`, `Papers.arxiv_2604_14861.IsQDPJLocalUpdate`,
  `Papers.arxiv_2604_14861.IsQDPJStep`, `Papers.arxiv_2604_14861.IsQDPJTrace`,
  `Papers.arxiv_2604_14861.IsPaperQDPJStep`, `Papers.arxiv_2604_14861.IsPaperQDPJTrace`.
* **Synchronization & error bounds**: `Papers.arxiv_2604_14861.IsQDPJStep.dHat'_eq`,
  `Papers.arxiv_2604_14861.IsQDPJStep.dHat'_norm_sub_le`,
  `Papers.arxiv_2604_14861.IsQDPJStep.lamHat'_eq`,
  `Papers.arxiv_2604_14861.IsQDPJTrace.dHat_eq_and_lamHat_eq`,
  `Papers.arxiv_2604_14861.IsQDPJTrace.dHat_succ_norm_sub_le`.
* **Non-vacuity witnesses**: `Papers.arxiv_2604_14861.isProximalCondition_twoNodeQuadraticProblem`.

## Source correspondence

Formalizes `arXiv:2604.14861v1`:

* Section 4.1 (Algorithm 1, Eqs. (9)–(11)): `Papers.arxiv_2604_14861.IsQDPJLocalUpdate`,
  `Papers.arxiv_2604_14861.qdpjInput` (repaired),
  `Papers.arxiv_2604_14861.paperQdpjInput` (unrepaired),
  `Papers.arxiv_2604_14861.IsQDPJStep`, `Papers.arxiv_2604_14861.IsQDPJTrace`.
* Section 4.2 (Theorem 1, Eq. (15)) and Appendix A (auxiliary functional `Θ`):
  `Papers.arxiv_2604_14861.IsProximalCondition`,
  `Papers.arxiv_2604_14861.IsProximalCondition.primal_residual_mat_posDef`,
  `Papers.arxiv_2604_14861.IsProximalCondition.primal_metric_mat_posDef`.
-/

@[expose] public section

noncomputable section

open scoped Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2604_14861

/-! ### 1. Operator norm and proximal step-size condition -/

section OperatorNormAndProximal

/-- Continuous linear map induced by `Papers.arxiv_2604_14861.matApply A` on Euclidean spaces. -/
def matApplyCLM {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := matApply A
      map_add' := matApply_add A
      map_smul' := fun c x ↦ by simp }

@[simp, grind =]
theorem matApplyCLM_apply {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matApplyCLM A v = matApply A v :=
  rfl

/-- Operator-norm bound `‖matApply A v‖ ≤ ‖matApplyCLM A‖ * ‖v‖`. -/
theorem norm_matApply_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖matApply A v‖ ≤ ‖matApplyCLM A‖ * ‖v‖ := by
  rw [← matApplyCLM_apply]
  exact (matApplyCLM A).le_opNorm v

private lemma quadNormSq_transpose_mul_self_eq {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadNormSq (Aᵀ * A) v = ‖matApply A v‖ ^ 2 := by
  rw [quadNormSq_def, ← real_inner_self_eq_norm_sq, inner_matApply_eq A (matApply A v) v,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, matApply_apply, ← Matrix.mulVec_mulVec]
  simp [dotProduct, mul_comm, matApply_def]

/-- Quadratic-form bound `vᵀ (Aᵀ A) v ≤ ‖matApplyCLM A‖^2 * ‖v‖^2`. -/
theorem quadNormSq_transpose_mul_self_le {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    quadNormSq (Aᵀ * A) v ≤ ‖matApplyCLM A‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [quadNormSq_transpose_mul_self_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_matApply_le A v) 2

/-- The matrix `‖matApplyCLM A‖^2 • I - Aᵀ * A` is positive semidefinite. -/
theorem posSemidef_opNorm_sq_smul_one_sub {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    (‖matApplyCLM A‖ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) - Aᵀ * A).PosSemidef := by
  have hherm : (‖matApplyCLM A‖ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ) - Aᵀ * A).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp [Matrix.one_apply, eq_comm, Matrix.mul_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hnorm : dotProduct x x = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, dotProduct, Real.norm_eq_abs, sq]
  have hquad : dotProduct x ((Aᵀ * A) *ᵥ x) = quadNormSq (Aᵀ * A) v := by
    simp [v, quadNormSq_def]
  have hle : quadNormSq (Aᵀ * A) v ≤ ‖matApplyCLM A‖ ^ 2 * ‖v‖ ^ 2 :=
    quadNormSq_transpose_mul_self_le A v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hnorm, hquad]
  linarith

/-- Proximal step-size condition (Section 4.2, Theorem 1, Eq. (15)):
`P_i ≻ ρ * (N / (2 - γ) - 1) * ‖A_i‖^2 * I` for every node `i`. -/
def IsProximalCondition {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (rho gamma : ℝ)
    (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ) : Prop :=
  ∀ i : V,
    (proxMat i -
      (rho * ((Fintype.card V : ℝ) / (2 - gamma) - 1) * ‖matApplyCLM (P.coupMat i)‖ ^ 2) •
        (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ)).PosDef

theorem isProximalCondition_iff {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (rho gamma : ℝ)
    (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ) :
    IsProximalCondition P rho gamma proxMat ↔
      ∀ i : V,
        (proxMat i -
          (rho * ((Fintype.card V : ℝ) / (2 - gamma) - 1) * ‖matApplyCLM (P.coupMat i)‖ ^ 2) •
            (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ)).PosDef :=
  Iff.rfl

private lemma one_lt_card_div_two_sub {V : Type*} [Fintype V] (hV : Nontrivial V)
    {gamma : ℝ} (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2) :
    1 < (Fintype.card V : ℝ) / (2 - gamma) := by
  have hcard : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr hV
  have hden_pos : 0 < 2 - gamma := sub_pos.mpr hgamma2
  have hden_lt : 2 - gamma < 2 := by linarith
  rw [one_lt_div hden_pos]
  linarith

/-- Each local proximal matrix satisfying `IsProximalCondition` is symmetric. -/
theorem IsProximalCondition.proxMat_isSymm {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {P : AffineCoupledProblem V n m} {rho gamma : ℝ}
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (h : IsProximalCondition P rho gamma proxMat) (i : V) :
    (proxMat i).IsSymm := by
  set c : ℝ := rho * ((Fintype.card V : ℝ) / (2 - gamma) - 1) * ‖matApplyCLM (P.coupMat i)‖ ^ 2
  have hherm : (proxMat i - c • (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ)).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (h i).isHermitian
  have hone : (c • (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ)).IsSymm := by
    ext a b
    simp [Matrix.one_apply, eq_comm]
  simpa using hherm.add hone

/-- Each local proximal matrix satisfying `IsProximalCondition` is positive definite
when `Nontrivial V`, `0 ≤ rho`, and `0 < gamma < 2`. -/
theorem IsProximalCondition.proxMat_posDef {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {P : AffineCoupledProblem V n m} {rho gamma : ℝ}
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hV : Nontrivial V) (hrho : 0 ≤ rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2)
    (h : IsProximalCondition P rho gamma proxMat) (i : V) :
    (proxMat i).PosDef := by
  set c : ℝ := rho * ((Fintype.card V : ℝ) / (2 - gamma) - 1) * ‖matApplyCLM (P.coupMat i)‖ ^ 2
  have hc : 0 ≤ c := by
    have h1 := one_lt_card_div_two_sub hV hgamma0 hgamma2
    exact mul_nonneg (mul_nonneg hrho (sub_nonneg.mpr h1.le)) (sq_nonneg _)
  have hsum : proxMat i =
      (proxMat i - c • (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ)) +
        c • (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ) := by
    abel
  rw [hsum]
  exact (h i).add_posSemidef (Matrix.PosSemidef.one.smul hc)

/-- Appendix A positivity: under `IsProximalCondition` with `Nontrivial V`, `0 < rho`,
and `0 < gamma < 2`, the matrix
`rho • (A_iᵀ * A_i) + P_i - (rho / ((2 - gamma) / N)) • (A_iᵀ * A_i)` is positive definite. -/
theorem IsProximalCondition.primal_residual_mat_posDef {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {P : AffineCoupledProblem V n m} {rho gamma : ℝ}
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hV : Nontrivial V) (hrho : 0 < rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2)
    (h : IsProximalCondition P rho gamma proxMat) (i : V) :
    (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
      (rho / ((2 - gamma) / (Fintype.card V : ℝ))) •
        ((P.coupMat i)ᵀ * P.coupMat i)).PosDef := by
  set A := P.coupMat i
  set α : ℝ := rho * ((Fintype.card V : ℝ) / (2 - gamma) - 1)
  have h1 : 1 < (Fintype.card V : ℝ) / (2 - gamma) :=
    one_lt_card_div_two_sub hV hgamma0 hgamma2
  have hα : 0 ≤ α := mul_nonneg hrho.le (sub_nonneg.mpr h1.le)
  have hcoeff : rho / ((2 - gamma) / (Fintype.card V : ℝ)) - rho = α := by
    dsimp only [α]
    rw [div_div_eq_mul_div]
    ring
  have hdecomp :
      rho • (Aᵀ * A) + proxMat i -
          (rho / ((2 - gamma) / (Fintype.card V : ℝ))) • (Aᵀ * A) =
        (proxMat i - (α * ‖matApplyCLM A‖ ^ 2) • (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ)) +
          α • (‖matApplyCLM A‖ ^ 2 • (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ) - Aᵀ * A) := by
    rw [← hcoeff]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdecomp]
  exact (h i).add_posSemidef ((posSemidef_opNorm_sq_smul_one_sub A).smul hα)

/-- Positive semidefiniteness of the Appendix A primal residual matrix
`rho • (A_iᵀ * A_i) + P_i - (rho / ((2 - gamma) / N)) • (A_iᵀ * A_i)`. -/
theorem IsProximalCondition.primal_residual_mat_posSemidef {V : Type*} [Fintype V]
    {n : V → ℕ} {m : ℕ} {P : AffineCoupledProblem V n m} {rho gamma : ℝ}
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hV : Nontrivial V) (hrho : 0 < rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2)
    (h : IsProximalCondition P rho gamma proxMat) (i : V) :
    (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
      (rho / ((2 - gamma) / (Fintype.card V : ℝ))) •
        ((P.coupMat i)ᵀ * P.coupMat i)).PosSemidef :=
  (h.primal_residual_mat_posDef hV hrho hgamma0 hgamma2 i).posSemidef

/-- Symmetry of the Appendix A primal residual matrix
`rho • (A_iᵀ * A_i) + P_i - (rho / ((2 - gamma) / N)) • (A_iᵀ * A_i)`. -/
theorem IsProximalCondition.primal_residual_mat_isSymm {V : Type*} [Fintype V]
    {n : V → ℕ} {m : ℕ} {P : AffineCoupledProblem V n m} {rho gamma : ℝ}
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hV : Nontrivial V) (hrho : 0 < rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2)
    (h : IsProximalCondition P rho gamma proxMat) (i : V) :
    (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i -
      (rho / ((2 - gamma) / (Fintype.card V : ℝ))) •
        ((P.coupMat i)ᵀ * P.coupMat i)).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp
    (h.primal_residual_mat_posDef hV hrho hgamma0 hgamma2 i).isHermitian

/-- Symmetry of the primal metric matrix `rho • (A_iᵀ * A_i) + P_i`. -/
theorem IsProximalCondition.primal_metric_mat_isSymm {V : Type*} [Fintype V]
    {n : V → ℕ} {m : ℕ} {P : AffineCoupledProblem V n m} {rho gamma : ℝ}
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (h : IsProximalCondition P rho gamma proxMat) (i : V) :
    (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i).IsSymm := by
  have hAA : ((P.coupMat i)ᵀ * P.coupMat i).IsSymm := by
    ext a b
    simp [Matrix.mul_apply, mul_comm]
  exact (hAA.smul rho).add (h.proxMat_isSymm i)

/-- Positive definiteness of the primal metric matrix `rho • (A_iᵀ * A_i) + P_i` when
`Nontrivial V`, `0 ≤ rho`, and `0 < gamma < 2`. -/
theorem IsProximalCondition.primal_metric_mat_posDef {V : Type*} [Fintype V]
    {n : V → ℕ} {m : ℕ} {P : AffineCoupledProblem V n m} {rho gamma : ℝ}
    {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    (hV : Nontrivial V) (hrho : 0 ≤ rho) (hgamma0 : 0 < gamma) (hgamma2 : gamma < 2)
    (h : IsProximalCondition P rho gamma proxMat) (i : V) :
    (rho • ((P.coupMat i)ᵀ * P.coupMat i) + proxMat i).PosDef := by
  have hAA : ((P.coupMat i)ᵀ * P.coupMat i).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (P.coupMat i)
  exact Matrix.PosDef.posSemidef_add (hAA.smul hrho)
    (h.proxMat_posDef hV hrho hgamma0 hgamma2 i)

end OperatorNormAndProximal

/-! ### 2. QDPJ-ADMM inputs, local updates, and step/trace semantics -/

section QDPJAlgorithm

/-- Repaired DFQAC coordination input `N • (A_i x_i) - b` at node `i` (Section 4.1, Eq. (10)),
whose average across `V` equals `P.constraintResidual x`. -/
def qdpjInput {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m)
    (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) (i : V) :
    EuclideanSpace ℝ (Fin m) :=
  (Fintype.card V : ℝ) • matApply (P.coupMat i) (x i) - P.rhs

theorem qdpjInput_def {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m)
    (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) (i : V) :
    qdpjInput P x i = (Fintype.card V : ℝ) • matApply (P.coupMat i) (x i) - P.rhs :=
  rfl

/-- Unrepaired DFQAC coordination input `N • (A_i x_i - b)` as written in `arXiv:2604.14861v1`. -/
def paperQdpjInput {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m)
    (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) (i : V) :
    EuclideanSpace ℝ (Fin m) :=
  (Fintype.card V : ℝ) • (matApply (P.coupMat i) (x i) - P.rhs)

theorem paperQdpjInput_def {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m)
    (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) (i : V) :
    paperQdpjInput P x i = (Fintype.card V : ℝ) • (matApply (P.coupMat i) (x i) - P.rhs) :=
  rfl

/-- The network average of `qdpjInput` equals `P.constraintResidual x` whenever
`Nonempty V`. -/
theorem avg_qdpjInput_eq_constraintResidual {V : Type*} [Fintype V] [Nonempty V]
    {n : V → ℕ} {m : ℕ} (P : AffineCoupledProblem V n m)
    (x : (i : V) → EuclideanSpace ℝ (Fin (n i))) :
    ((Fintype.card V : ℝ)⁻¹) • ∑ i : V, qdpjInput P x i = P.constraintResidual x := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [qdpjInput_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Finset.smul_sum, smul_sub]
  rw [smul_smul, inv_mul_cancel₀ hcard, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul, P.constraintResidual_def]

/-- Local QDPJ-ADMM primal subproblem optimality at node `i` (Section 4.1, Eq. (9)):
`x' i` minimizes `f_i(ξ) + (1/2) ‖ξ - x_i‖_{P_i}^2 + (ρ/2) ‖A_i ξ - A_i x_i + d̂_i + λ̂_i / ρ‖^2`
over `ℝ^{n_i}`. -/
def IsQDPJLocalUpdate {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (rho : ℝ)
    (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (x : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (dHat lamHat : V → EuclideanSpace ℝ (Fin m))
    (x' : (i : V) → EuclideanSpace ℝ (Fin (n i))) (i : V) : Prop :=
  IsMinOn (fun ξ : EuclideanSpace ℝ (Fin (n i)) ↦
      P.obj i ξ + (1 / 2) * quadNormSq (proxMat i) (ξ - x i) +
        (rho / 2) * ‖matApply (P.coupMat i) ξ - matApply (P.coupMat i) (x i) +
          dHat i + rho⁻¹ • lamHat i‖ ^ 2)
    Set.univ (x' i)

theorem isQDPJLocalUpdate_iff {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (rho : ℝ)
    (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (x : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (dHat lamHat : V → EuclideanSpace ℝ (Fin m))
    (x' : (i : V) → EuclideanSpace ℝ (Fin (n i))) (i : V) :
    IsQDPJLocalUpdate P rho proxMat x dHat lamHat x' i ↔
      IsMinOn (fun ξ : EuclideanSpace ℝ (Fin (n i)) ↦
          P.obj i ξ + (1 / 2) * quadNormSq (proxMat i) (ξ - x i) +
            (rho / 2) * ‖matApply (P.coupMat i) ξ - matApply (P.coupMat i) (x i) +
              dHat i + rho⁻¹ • lamHat i‖ ^ 2)
        Set.univ (x' i) :=
  Iff.rfl

/-- Single QDPJ-ADMM iteration `(x, d̂, λ̂) ↦ (x', d̂', λ̂')` using the repaired DFQAC input
`qdpjInput`: (1) parallel local primal minimization, (2) finite-time terminating
DFQAC run on `qdpjInput P x'`, and (3) local dual update `λ̂'_i = λ̂_i + (γ ρ) • d̂'_i`. -/
def IsQDPJStep {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (G : Digraph V) (D : ℕ)
    (rho gamma Δ : ℝ) (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (x : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (dHat lamHat : V → EuclideanSpace ℝ (Fin m))
    (x' : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (dHat' lamHat' : V → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ i : V, IsQDPJLocalUpdate P rho proxMat x dHat lamHat x' i) ∧
    (∃ (tr : ℕ → DFQACState V m) (T : ℕ),
      IsDFQACRun G D (qdpjInput P x') Δ tr ∧
        IsDFQACTerminated D (tr T) ∧
        ∀ i : V, dHat' i = dfqacOutput Δ (tr T) i) ∧
    (∀ i : V, lamHat' i = lamHat i + (gamma * rho) • dHat' i)

/-- Infinite 0-based execution trace of QDPJ-ADMM (`xSeq 0` represents initial `x^{[1]}`). -/
def IsQDPJTrace {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (G : Digraph V) (D : ℕ)
    (rho gamma Δ : ℝ) (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (xSeq : ℕ → (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (dHatSeq lamHatSeq : ℕ → V → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k : ℕ, IsQDPJStep P G D rho gamma Δ proxMat
    (xSeq k) (dHatSeq k) (lamHatSeq k)
    (xSeq (k + 1)) (dHatSeq (k + 1)) (lamHatSeq (k + 1))

/-- Single QDPJ-ADMM iteration using the unrepaired source input `paperQdpjInput`. -/
def IsPaperQDPJStep {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (G : Digraph V) (D : ℕ)
    (rho gamma Δ : ℝ) (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (x : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (dHat lamHat : V → EuclideanSpace ℝ (Fin m))
    (x' : (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (dHat' lamHat' : V → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ i : V, IsQDPJLocalUpdate P rho proxMat x dHat lamHat x' i) ∧
    (∃ (tr : ℕ → DFQACState V m) (T : ℕ),
      IsDFQACRun G D (paperQdpjInput P x') Δ tr ∧
        IsDFQACTerminated D (tr T) ∧
        ∀ i : V, dHat' i = dfqacOutput Δ (tr T) i) ∧
    (∀ i : V, lamHat' i = lamHat i + (gamma * rho) • dHat' i)

/-- Infinite 0-based execution trace of QDPJ-ADMM using `Papers.arxiv_2604_14861.paperQdpjInput`. -/
def IsPaperQDPJTrace {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    (P : AffineCoupledProblem V n m) (G : Digraph V) (D : ℕ)
    (rho gamma Δ : ℝ) (proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (xSeq : ℕ → (i : V) → EuclideanSpace ℝ (Fin (n i)))
    (dHatSeq lamHatSeq : ℕ → V → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ k : ℕ, IsPaperQDPJStep P G D rho gamma Δ proxMat
    (xSeq k) (dHatSeq k) (lamHatSeq k)
    (xSeq (k + 1)) (dHatSeq (k + 1)) (lamHatSeq (k + 1))

/-- After any valid `IsQDPJStep` over a strongly connected network with `0 < Δ`,
all nodes agree on the updated residual estimate `dHat'`. -/
theorem IsQDPJStep.dHat'_eq {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {P : AffineCoupledProblem V n m} {G : Digraph V} {D : ℕ}
    {rho gamma Δ : ℝ} {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    {x : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHat lamHat : V → EuclideanSpace ℝ (Fin m)}
    {x' : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHat' lamHat' : V → EuclideanSpace ℝ (Fin m)}
    (hstep : IsQDPJStep P G D rho gamma Δ proxMat x dHat lamHat x' dHat' lamHat')
    (hG : IsStronglyConnectedNetwork G D) (hΔ : 0 < Δ) (i j : V) :
    dHat' i = dHat' j := by
  let _ : Nonempty V := hG.1.to_nonempty
  rcases hstep.2.1 with ⟨tr, T, hrun, hterm, hdHat'⟩
  have hbound := dfqac_output_error_bound hG.2.1 hG.2.2.2 hΔ hrun hterm
  rw [hdHat' i, hdHat' j]
  exact hbound.1 i j

/-- After any valid `IsQDPJStep` over a strongly connected network with `0 < Δ`,
each node's estimate `dHat' i` approximates `P.constraintResidual x'` within `2 * √m * Δ`. -/
theorem IsQDPJStep.dHat'_norm_sub_le {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {P : AffineCoupledProblem V n m} {G : Digraph V} {D : ℕ}
    {rho gamma Δ : ℝ} {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    {x : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHat lamHat : V → EuclideanSpace ℝ (Fin m)}
    {x' : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHat' lamHat' : V → EuclideanSpace ℝ (Fin m)}
    (hstep : IsQDPJStep P G D rho gamma Δ proxMat x dHat lamHat x' dHat' lamHat')
    (hG : IsStronglyConnectedNetwork G D) (hΔ : 0 < Δ) (i : V) :
    ‖dHat' i - P.constraintResidual x'‖ ≤ 2 * Real.sqrt m * Δ := by
  let _ : Nonempty V := hG.1.to_nonempty
  rcases hstep.2.1 with ⟨tr, T, hrun, hterm, hdHat'⟩
  have hbound := dfqac_output_error_bound hG.2.1 hG.2.2.2 hΔ hrun hterm
  rw [hdHat' i, ← avg_qdpjInput_eq_constraintResidual P x']
  exact hbound.2.2 i

/-- If the dual estimates `lamHat` are synchronized across all nodes before an
`IsQDPJStep`, then the updated dual estimates `lamHat'` remain synchronized. -/
theorem IsQDPJStep.lamHat'_eq {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {P : AffineCoupledProblem V n m} {G : Digraph V} {D : ℕ}
    {rho gamma Δ : ℝ} {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    {x : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHat lamHat : V → EuclideanSpace ℝ (Fin m)}
    {x' : (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHat' lamHat' : V → EuclideanSpace ℝ (Fin m)}
    (hstep : IsQDPJStep P G D rho gamma Δ proxMat x dHat lamHat x' dHat' lamHat')
    (hG : IsStronglyConnectedNetwork G D) (hΔ : 0 < Δ)
    (hlam : ∀ i j : V, lamHat i = lamHat j) (i j : V) :
    lamHat' i = lamHat' j := by
  rw [hstep.2.2 i, hstep.2.2 j, hlam i j, hstep.dHat'_eq hG hΔ i j]

/-- Along an `Papers.arxiv_2604_14861.IsQDPJTrace`, if the initial estimates `dHatSeq 0` and
`lamHatSeq 0` are synchronized across nodes, then `dHatSeq k` and `lamHatSeq k` remain synchronized
for all `k : ℕ`. -/
theorem IsQDPJTrace.dHat_eq_and_lamHat_eq {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {P : AffineCoupledProblem V n m} {G : Digraph V} {D : ℕ}
    {rho gamma Δ : ℝ} {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    {xSeq : ℕ → (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHatSeq lamHatSeq : ℕ → V → EuclideanSpace ℝ (Fin m)}
    (htr : IsQDPJTrace P G D rho gamma Δ proxMat xSeq dHatSeq lamHatSeq)
    (hG : IsStronglyConnectedNetwork G D) (hΔ : 0 < Δ)
    (hd0 : ∀ i j : V, dHatSeq 0 i = dHatSeq 0 j)
    (hlam0 : ∀ i j : V, lamHatSeq 0 i = lamHatSeq 0 j)
    (k : ℕ) (i j : V) :
    dHatSeq k i = dHatSeq k j ∧ lamHatSeq k i = lamHatSeq k j := by
  induction k generalizing i j with
  | zero => exact ⟨hd0 i j, hlam0 i j⟩
  | succ k ih =>
    exact ⟨(htr k).dHat'_eq hG hΔ i j,
      (htr k).lamHat'_eq hG hΔ (fun a b ↦ (ih a b).2) i j⟩

/-- Along an `Papers.arxiv_2604_14861.IsQDPJTrace`, every post-update estimate `dHatSeq (k + 1) i`
satisfies `‖dHatSeq (k + 1) i - P.constraintResidual (xSeq (k + 1))‖ ≤ 2 * √m * Δ`. -/
theorem IsQDPJTrace.dHat_succ_norm_sub_le {V : Type*} [Fintype V] {n : V → ℕ} {m : ℕ}
    {P : AffineCoupledProblem V n m} {G : Digraph V} {D : ℕ}
    {rho gamma Δ : ℝ} {proxMat : (i : V) → Matrix (Fin (n i)) (Fin (n i)) ℝ}
    {xSeq : ℕ → (i : V) → EuclideanSpace ℝ (Fin (n i))}
    {dHatSeq lamHatSeq : ℕ → V → EuclideanSpace ℝ (Fin m)}
    (htr : IsQDPJTrace P G D rho gamma Δ proxMat xSeq dHatSeq lamHatSeq)
    (hG : IsStronglyConnectedNetwork G D) (hΔ : 0 < Δ) (k : ℕ) (i : V) :
    ‖dHatSeq (k + 1) i - P.constraintResidual (xSeq (k + 1))‖ ≤ 2 * Real.sqrt m * Δ :=
  (htr k).dHat'_norm_sub_le hG hΔ i

end QDPJAlgorithm

/-! ### 3. Non-vacuity witness -/

section NonVacuityWitness

/-- `twoNodeQuadraticProblem` satisfies `Papers.arxiv_2604_14861.IsProximalCondition` for `rho = 1`,
`gamma = 1`, and `proxMat _ = 2 • 1`. -/
theorem isProximalCondition_twoNodeQuadraticProblem :
    IsProximalCondition twoNodeQuadraticProblem 1 1
      (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro i
  have hnorm_le : ‖matApplyCLM (twoNodeQuadraticProblem.coupMat i)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hact : matApplyCLM (twoNodeQuadraticProblem.coupMat i) v = v := by
      ext r
      simp
    rw [hact, one_mul]
  have hsq_le : ‖matApplyCLM (twoNodeQuadraticProblem.coupMat i)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (matApplyCLM (twoNodeQuadraticProblem.coupMat i)), hnorm_le]
  set c : ℝ := 1 * ((Fintype.card (Fin 2) : ℝ) / (2 - 1) - 1) *
    ‖matApplyCLM (twoNodeQuadraticProblem.coupMat i)‖ ^ 2
  have hc_le : c ≤ 1 := by
    have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
    dsimp only [c]
    rw [hcard]
    linarith
  have hpos : 0 < 2 - c := by linarith
  have hmat :
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - c • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        (2 - c) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext a b
    simp [sub_mul]
  rw [hmat]
  exact Matrix.PosDef.one.smul hpos

end NonVacuityWitness

end Papers.arxiv_2604_14861
