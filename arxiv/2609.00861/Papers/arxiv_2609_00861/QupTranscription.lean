module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmine Giordano, "Low-Thrust Trajectory
   Optimization with Quantum Computing and Sequential Convex Programming", arXiv:2609.00861,
   https://arxiv.org/abs/2609.00861v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00861.Defs
public import Papers.arxiv_2609_00861.Dynamics
public import Papers.arxiv_2609_00861.QuboEncoding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Unconstrained Problem (Problem 2) and QUBO Matrix Assembly (Problem 3)

Formalization of Section 3.1 (Eqs. 15–27, Problem 2 `\label{eq:J2}`, and Problem 3) of Carmine
Giordano, *Low-Thrust Trajectory Optimization with Quantum Computing and Sequential Convex
Programming* (`arXiv:2609.00861v1`): block-vector packing of $(\mathbf{x}, \mathbf{u},
\boldsymbol{\nu})$ and slack variables $\boldsymbol{\sigma}$, equality penalty assembly
$(A_{eq}\mathbf{y} - \mathbf{b}_{eq})^T(A_{eq}\mathbf{y} - \mathbf{b}_{eq})$, inequality slack
penalty assembly $(G\mathbf{y} + \boldsymbol{\sigma} - \mathbf{h})^T(G\mathbf{y} +
\boldsymbol{\sigma} - \mathbf{h})$ (including a formal counterexample to the leading minus sign in
source Eq. `\label{eq:h}`), trust-region quadratic penalty assembly $J_R$, unified Problem 2
quadratic form, and Problem 3 fixed-point QUBO reduction with $13 N n_b = 312$ binary variables at
$N = 4, n_b = 6$.

## Main declarations

- **Block packing & equivalences**: `yIndexEquiv`, `packYVec`, `unpackYState`, `unpackYCtrl`,
  `unpackYVirt`, `dotProduct_packYVec`, `qupIndexEquiv`, `packQUPVec`, `unpackQUPY`,
  `unpackQUPSigma`, `quboBinaryVarCount`, `quboBinaryVarCount_N4_nb6`.
- **Equality penalty (Eqs. 15–17)**: `aeqMatrix`, `beqVec`, `aeqMatrix_mulVec_sub_beqVec`,
  `eqPenaltyQuad`, `eqPenaltyQuad_eq_quadForm`, `eqPenaltyQuad_nonneg`,
  `eqPenaltyQuad_eq_zero_iff`.
- **Inequality slack penalty (Eqs. 18–19)**: `ineqMatrix`, `ineqRhs`, `sourcePaperIneqRhs`,
  `ineqMatrix_mulVec_le_rhs_iff`, `ineqPenaltyQuad`, `ineqPenaltyQuad_eq_quadForm`,
  `exists_nonneg_slack_ineqPenaltyQuad_eq_zero_iff`, `erratum_sourcePaperIneqRhs_infeasible`.
- **Trust-region quadratic form (Eqs. 20–22)**: `trQuadMat`, `trLinVec`, `trConst`,
  `trViolation`, `trPenaltyQuad`, `trViolation_eq_normSq_sub`, `trViolation_le_zero_iff`,
  `trViolation_le_zero_of_l2_sum_le`.
- **Problem 2 (QUP) & Problem 3 (QUBO) reduction (Eqs. 23–27)**: `baseObjMat`, `baseObjLin`,
  `baseQuadObj`, `qupObjective`, `qupFullMat`, `qupFullLin`, `qupFullConst`,
  `qupObjective_eq_quboObj`, `exists_isQUBOMinSol_quSCP_subproblem`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.00861v1`), Section 3.1:
- `\label{eq:Aeq}`, line 251: `aeqMatrix`, `beqVec`,
  `aeqMatrix_mulVec_sub_beqVec`, `eqPenaltyQuad`, `eqPenaltyQuad_eq_quadForm`.
- `\label{eq:G}`, line 275: `ineqMatrix`, `ineqRhs`, `sourcePaperIneqRhs`,
  `ineqPenaltyQuad`, `exists_nonneg_slack_ineqPenaltyQuad_eq_zero_iff`,
  `erratum_sourcePaperIneqRhs_infeasible`.
- Line 279, line 299: `trQuadMat`, `trLinVec`, `trConst`,
  `trViolation`, `trPenaltyQuad`, `trViolation_eq_normSq_sub`,
  `trViolation_le_zero_of_l2_sum_le`.
- Line 302, Problem 3, and Section 4 line 547: `baseQuadObj`, `qupObjective`,
  `qupObjective_eq_quboObj`, `exists_isQUBOMinSol_quSCP_subproblem`, `quboBinaryVarCount_N4_nb6`.

## Formalization Notes

- **Section 3.1, Eq. `\label{eq:h}` (leading minus sign on inequality RHS $\mathbf{h}$)**:
  Eq. writes $\mathbf{h} = -T_{\max}[(1+\bar{w}_1)e^{-\bar{w}_1} +
  T_{\max}e^{-\bar{w}_i}m_0,\; (1+\bar{w}_2)e^{-\bar{w}_2},\; \dots,\;
  (1+\bar{w}_N)e^{-\bar{w}_N}]^T$. Because $T_{\max} > 0$, $(1+\bar{w}_k)e^{-\bar{w}_k} > 0$ for
  $\bar{w}_k > -1$, and $m_0 > 0$, the leading minus sign makes every entry of $\mathbf{h}$
  strictly negative, whereas $(G\mathbf{y} + \boldsymbol{\sigma})_k = \Gamma_k + T_{\max}
  e^{-\bar{w}_k} w_k + \sigma_k \ge 0$ whenever $\Gamma_k \ge 0, \sigma_k \ge 0, w_k \ge 0$ (and
  for $k = 1$ with fixed $\mathbf{x}_1$, $(G\mathbf{y} + \boldsymbol{\sigma})_1 = \Gamma_1 +
  \sigma_1 \ge 0$). Thus $G\mathbf{y} + \boldsymbol{\sigma} = \mathbf{h}$ has no feasible
  solution (`erratum_sourcePaperIneqRhs_infeasible`). Omitting the leading minus sign gives the
  consistent inequality $G\mathbf{y} \le \mathbf{h}$ matching Eq..
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2609_00861

/-! ### 1. Block-structured decision vector packing (`Fin (12 * N)` and `Fin (13 * N)`) -/

section VectorPacking

/-- Explicit block decomposition equivalence
`(Fin N × Fin 5) ⊕ (Fin N × Fin 2) ⊕ (Fin N × Fin 5) ≃ Fin (12 * N)`
indexing state variables $\mathbf{x}_k \in \mathbb{R}^5$, controls $\mathbf{u}_k \in \mathbb{R}^2$,
and virtual controls $\boldsymbol{\nu}_k \in \mathbb{R}^5$ across $N$ segments. -/
def yIndexEquiv (N : ℕ) :
    ((Fin N × Fin 5) ⊕ (Fin N × Fin 2) ⊕ (Fin N × Fin 5)) ≃ Fin (12 * N) where
  toFun
    | .inl (k, i) => ⟨5 * k.1 + i.1, by omega⟩
    | .inr (.inl (k, j)) => ⟨5 * N + 2 * k.1 + j.1, by omega⟩
    | .inr (.inr (k, i)) => ⟨7 * N + 5 * k.1 + i.1, by omega⟩
  invFun idx :=
    if h1 : idx.1 < 5 * N then .inl (⟨idx.1 / 5, by omega⟩, ⟨idx.1 % 5, by omega⟩)
    else if h2 : idx.1 < 7 * N then
      .inr (.inl (⟨(idx.1 - 5 * N) / 2, by omega⟩, ⟨(idx.1 - 5 * N) % 2, by omega⟩))
    else .inr (.inr (⟨(idx.1 - 7 * N) / 5, by omega⟩, ⟨(idx.1 - 7 * N) % 5, by omega⟩))
  left_inv p := by
    rcases p with ⟨k, i⟩ | ⟨k, j⟩ | ⟨k, i⟩ <;> dsimp <;> split_ifs <;>
      (try simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]) <;> omega
  right_inv idx := by ext; dsimp; split_ifs <;> dsimp <;> omega

/-- Packs `(x, u, nu)` into a single vector $\mathbf{y} \in \mathbb{R}^{12 N}$. -/
def packYVec {N : ℕ} (x : Fin N → Fin 5 → ℝ) (u : Fin N → Fin 2 → ℝ)
    (nu : Fin N → Fin 5 → ℝ) (idx : Fin (12 * N)) : ℝ :=
  match (yIndexEquiv N).symm idx with
  | .inl (k, i) => x k i
  | .inr (.inl (k, j)) => u k j
  | .inr (.inr (k, i)) => nu k i

/-- Extracts state block $\mathbf{x}_k \in \mathbb{R}^5$ from $\mathbf{y} \in \mathbb{R}^{12 N}$. -/
def unpackYState {N : ℕ} (y : Fin (12 * N) → ℝ) (k : Fin N) (i : Fin 5) : ℝ :=
  y (yIndexEquiv N (.inl (k, i)))

/-- Extracts control block $\mathbf{u}_k \in \mathbb{R}^2$ from
$\mathbf{y} \in \mathbb{R}^{12 N}$. -/
def unpackYCtrl {N : ℕ} (y : Fin (12 * N) → ℝ) (k : Fin N) (j : Fin 2) : ℝ :=
  y (yIndexEquiv N (.inr (.inl (k, j))))

/-- Extracts virtual-control block $\boldsymbol{\nu}_k \in \mathbb{R}^5$ from
$\mathbf{y} \in \mathbb{R}^{12 N}$. -/
def unpackYVirt {N : ℕ} (y : Fin (12 * N) → ℝ) (k : Fin N) (i : Fin 5) : ℝ :=
  y (yIndexEquiv N (.inr (.inr (k, i))))

@[simp] lemma unpackYState_packYVec {N : ℕ} (x : Fin N → Fin 5 → ℝ)
    (u : Fin N → Fin 2 → ℝ) (nu : Fin N → Fin 5 → ℝ) :
    unpackYState (packYVec x u nu) = x := by
  ext k i; simp [unpackYState, packYVec]

@[simp] lemma unpackYCtrl_packYVec {N : ℕ} (x : Fin N → Fin 5 → ℝ)
    (u : Fin N → Fin 2 → ℝ) (nu : Fin N → Fin 5 → ℝ) :
    unpackYCtrl (packYVec x u nu) = u := by
  ext k j; simp [unpackYCtrl, packYVec]

@[simp] lemma unpackYVirt_packYVec {N : ℕ} (x : Fin N → Fin 5 → ℝ)
    (u : Fin N → Fin 2 → ℝ) (nu : Fin N → Fin 5 → ℝ) :
    unpackYVirt (packYVec x u nu) = nu := by
  ext k i; simp [unpackYVirt, packYVec]

@[simp] lemma packYVec_unpack {N : ℕ} (y : Fin (12 * N) → ℝ) :
    packYVec (unpackYState y) (unpackYCtrl y) (unpackYVirt y) = y := by
  ext idx; simp only [packYVec, unpackYState, unpackYCtrl, unpackYVirt]
  cases h : (yIndexEquiv N).symm idx with
  | inl p =>
    have h1 := congrArg (yIndexEquiv N) h; simp only [Equiv.apply_symm_apply] at h1; rw [h1]
  | inr q => cases q with
    | inl p =>
      have h1 := congrArg (yIndexEquiv N) h; simp only [Equiv.apply_symm_apply] at h1; rw [h1]
    | inr p =>
      have h1 := congrArg (yIndexEquiv N) h; simp only [Equiv.apply_symm_apply] at h1; rw [h1]

/-- Block inner-product decomposition on `Fin (12 * N) → ℝ`. -/
theorem dotProduct_unpackY {N : ℕ} (y₁ y₂ : Fin (12 * N) → ℝ) :
    y₁ ⬝ᵥ y₂ =
      (∑ k : Fin N, unpackYState y₁ k ⬝ᵥ unpackYState y₂ k) +
      (∑ k : Fin N, unpackYCtrl y₁ k ⬝ᵥ unpackYCtrl y₂ k) +
      (∑ k : Fin N, unpackYVirt y₁ k ⬝ᵥ unpackYVirt y₂ k) := by
  rw [dotProduct, ← (yIndexEquiv N).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, unpackYState, unpackYCtrl, unpackYVirt,
    dotProduct, add_assoc]

/-- Block decomposition `Fin (12 * N) ⊕ Fin N ≃ Fin (13 * N)` combining $\mathbf{y}$ and the
$N$ inequality slack variables $\boldsymbol{\sigma}$. -/
def qupIndexEquiv (N : ℕ) : Fin (12 * N) ⊕ Fin N ≃ Fin (13 * N) where
  toFun
    | .inl idx => ⟨idx.1, by omega⟩
    | .inr k => ⟨12 * N + k.1, by omega⟩
  invFun idx :=
    if h : idx.1 < 12 * N then .inl ⟨idx.1, h⟩ else .inr ⟨idx.1 - 12 * N, by omega⟩
  left_inv p := by
    rcases p with idx | k
    · dsimp; split_ifs
      · rfl
      · omega
    · dsimp; split_ifs
      · omega
      · simp only [Sum.inr.injEq, Fin.ext_iff]; omega
  right_inv idx := by ext; dsimp; split_ifs <;> dsimp; omega

/-- Packs $\mathbf{y} \in \mathbb{R}^{12 N}$ and $\boldsymbol{\sigma} \in \mathbb{R}^N$ into
$\hat{\mathbf{y}} \in \mathbb{R}^{13 N}$. -/
def packQUPVec {N : ℕ} (y : Fin (12 * N) → ℝ) (sigma : Fin N → ℝ) (idx : Fin (13 * N)) : ℝ :=
  match (qupIndexEquiv N).symm idx with
  | .inl i => y i
  | .inr k => sigma k

/-- Extracts $\mathbf{y} \in \mathbb{R}^{12 N}$ from $\hat{\mathbf{y}} \in \mathbb{R}^{13 N}$. -/
def unpackQUPY {N : ℕ} (yHat : Fin (13 * N) → ℝ) (i : Fin (12 * N)) : ℝ :=
  yHat (qupIndexEquiv N (.inl i))

/-- Extracts $\boldsymbol{\sigma} \in \mathbb{R}^N$ from
$\hat{\mathbf{y}} \in \mathbb{R}^{13 N}$. -/
def unpackQUPSigma {N : ℕ} (yHat : Fin (13 * N) → ℝ) (k : Fin N) : ℝ :=
  yHat (qupIndexEquiv N (.inr k))

@[simp] lemma unpackQUPY_packQUPVec {N : ℕ} (y : Fin (12 * N) → ℝ) (sigma : Fin N → ℝ) :
    unpackQUPY (packQUPVec y sigma) = y := by
  ext i; simp [unpackQUPY, packQUPVec]

@[simp] lemma unpackQUPSigma_packQUPVec {N : ℕ} (y : Fin (12 * N) → ℝ) (sigma : Fin N → ℝ) :
    unpackQUPSigma (packQUPVec y sigma) = sigma := by
  ext k; simp [unpackQUPSigma, packQUPVec]

/-- Total number of binary QUBO decision variables $13 N n_b$ for $N$ segments and bit-depth
$n_b$ (Section 4, line 547). -/
def quboBinaryVarCount (N nb : ℕ) : ℕ := 13 * N * nb

/-- For $N = 4$ and $n_b = 6$, the QUBO formulation comprises $312$ binary variables
(Section 4, line 547). -/
theorem quboBinaryVarCount_N4_nb6 : quboBinaryVarCount 4 6 = 312 := rfl

end VectorPacking

/-! ### 2. Equality constraint matrix $A_{eq}$, $\mathbf{b}_{eq}$, and $J_{eq}$ (Eqs. 15–17) -/

section EqualityPenalty

/-- Block equality constraint matrix $A_{eq} \in \mathbb{R}^{(5N) \times (12N)}$ encoding the
linearized FOH defect equations across $N$ segments. -/
def aeqMatrix {N : ℕ} (M : Fin N → FOHMatrices) :
    Matrix (Fin N × Fin 5) (Fin (12 * N)) ℝ :=
  Matrix.of fun row col ↦
    match (yIndexEquiv N).symm col with
    | .inl (m, j) =>
      (if m = row.1 then -(if row.2 = j then (1 : ℝ) else 0) else 0) +
      (if m.1 + 1 = row.1.1 then (M row.1).Ahat row.2 j else 0)
    | .inr (.inl (m, j)) =>
      (if m = row.1 then (M row.1).BhatPlus row.2 j else 0) +
      (if m.1 + 1 = row.1.1 then (M row.1).BhatMinus row.2 j else 0)
    | .inr (.inr (m, j)) =>
      if m = row.1 then (if row.2 = j then (1 : ℝ) else 0) else 0

/-- Right-hand side vector $\mathbf{b}_{eq} \in \mathbb{R}^{5N}$ incorporating initial boundary
conditions $(\mathbf{x}_0, \mathbf{u}_0)$ and affine residuals $\mathbf{q}_k$. -/
def beqVec {N : ℕ} (M : Fin N → FOHMatrices) (x0 : Fin 5 → ℝ) (u0 : Fin 2 → ℝ)
    (row : Fin N × Fin 5) : ℝ :=
  if row.1.1 = 0 then
    (-(M row.1).qVec - (M row.1).Ahat *ᵥ x0 - (M row.1).BhatMinus *ᵥ u0) row.2
  else
    -(M row.1).qVec row.2

/-- Exact equivalence between $A_{eq}\mathbf{y} - \mathbf{b}_{eq}$ and the segmentwise FOH
defects $\Delta_k$. -/
theorem aeqMatrix_mulVec_sub_beqVec {N : ℕ} (M : Fin N → FOHMatrices)
    (x0 : Fin 5 → ℝ) (u0 : Fin 2 → ℝ) (y : Fin (12 * N) → ℝ) (k : Fin N) (i : Fin 5) :
    (aeqMatrix M *ᵥ y - beqVec M x0 u0) (k, i) =
      -(if k.1 = 0 then
        fohDefect (M k) x0 (unpackYState y k) u0 (unpackYCtrl y k) (unpackYVirt y k) i
      else
        fohDefect (M k) (unpackYState y ⟨k.1 - 1, by omega⟩) (unpackYState y k)
          (unpackYCtrl y ⟨k.1 - 1, by omega⟩) (unpackYCtrl y k) (unpackYVirt y k) i) := by
  have hmul : (aeqMatrix M *ᵥ y) (k, i) =
      (-unpackYState y k i + ∑ m : Fin N, if m.1 + 1 = k.1 then
        ((M k).Ahat *ᵥ unpackYState y m) i else 0) +
      (((M k).BhatPlus *ᵥ unpackYCtrl y k) i + ∑ m : Fin N, if m.1 + 1 = k.1 then
        ((M k).BhatMinus *ᵥ unpackYCtrl y m) i else 0) +
      unpackYVirt y k i := by
    rw [Matrix.mulVec, dotProduct, ← (yIndexEquiv N).sum_comp]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, aeqMatrix, Matrix.of_apply,
      Equiv.symm_apply_apply]
    have hx1 : (∑ x : Fin N, ∑ x_1 : Fin 5,
        ((if x = k then -(if i = x_1 then (1 : ℝ) else 0) else 0) +
          if x.1 + 1 = k.1 then (M k).Ahat i x_1 else 0) * y (yIndexEquiv N (.inl (x, x_1)))) =
        -unpackYState y k i + ∑ m : Fin N, if m.1 + 1 = k.1 then
          ((M k).Ahat *ᵥ unpackYState y m) i else 0 := by
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single i]
          · simp [unpackYState]
          · intro j _ hj; simp [Ne.symm hj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro m _ hm; exact Finset.sum_eq_zero fun j _ ↦ by simp [hm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · refine Finset.sum_congr rfl fun (m : Fin N) _ ↦ ?_
        by_cases hm : m.1 + 1 = k.1 <;> simp [hm, unpackYState, Matrix.mulVec, dotProduct]
    have hu1 : (∑ x : Fin N, ∑ x_1 : Fin 2,
        ((if x = k then (M k).BhatPlus i x_1 else 0) +
          if x.1 + 1 = k.1 then (M k).BhatMinus i x_1 else 0) *
          y (yIndexEquiv N (.inr (.inl (x, x_1))))) =
        ((M k).BhatPlus *ᵥ unpackYCtrl y k) i + ∑ m : Fin N, if m.1 + 1 = k.1 then
          ((M k).BhatMinus *ᵥ unpackYCtrl y m) i else 0 := by
      simp only [add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single k]
        · simp [unpackYCtrl, Matrix.mulVec, dotProduct]
        · intro m _ hm; exact Finset.sum_eq_zero fun j _ ↦ by simp [hm]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · refine Finset.sum_congr rfl fun (m : Fin N) _ ↦ ?_
        by_cases hm : m.1 + 1 = k.1 <;> simp [hm, unpackYCtrl, Matrix.mulVec, dotProduct]
    have hv1 : (∑ x : Fin N, ∑ x_1 : Fin 5,
        (if x = k then (if i = x_1 then (1 : ℝ) else 0) else 0) *
          y (yIndexEquiv N (.inr (.inr (x, x_1))))) = unpackYVirt y k i := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single i]
        · simp [unpackYVirt]
        · intro j _ hj; simp [Ne.symm hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro m _ hm; exact Finset.sum_eq_zero fun j _ ↦ by simp [hm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hx1, hu1, hv1, ← add_assoc]
  rw [Pi.sub_apply, hmul, beqVec]
  by_cases hk : k.1 = 0
  · simp only [hk, ↓reduceIte]
    have hnone_x : (∑ m : Fin N, if m.1 + 1 = 0 then
        ((M k).Ahat *ᵥ unpackYState y m) i else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp
    have hnone_u : (∑ m : Fin N, if m.1 + 1 = 0 then
        ((M k).BhatMinus *ᵥ unpackYCtrl y m) i else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp
    rw [hnone_x, hnone_u, Pi.sub_apply, Pi.sub_apply, Pi.neg_apply, fohDefect_apply]
    ring
  · simp only [hk, ↓reduceIte]
    let kPrev : Fin N := ⟨k.1 - 1, by omega⟩
    have hunique_x : (∑ m : Fin N, if m.1 + 1 = k.1 then
        ((M k).Ahat *ᵥ unpackYState y m) i else 0) =
        ((M k).Ahat *ᵥ unpackYState y kPrev) i := by
      rw [Finset.sum_eq_single kPrev]
      · simp [kPrev]; omega
      · intro m _ hne
        have hm : m.1 + 1 ≠ k.1 := fun h ↦ hne (Fin.ext (by dsimp [kPrev]; omega))
        simp [hm]
      · intro hmem; exact absurd (Finset.mem_univ kPrev) hmem
    have hunique_u : (∑ m : Fin N, if m.1 + 1 = k.1 then
        ((M k).BhatMinus *ᵥ unpackYCtrl y m) i else 0) =
        ((M k).BhatMinus *ᵥ unpackYCtrl y kPrev) i := by
      rw [Finset.sum_eq_single kPrev]
      · simp [kPrev]; omega
      · intro m _ hne
        have hm : m.1 + 1 ≠ k.1 := fun h ↦ hne (Fin.ext (by dsimp [kPrev]; omega))
        simp [hm]
      · intro hmem; exact absurd (Finset.mem_univ kPrev) hmem
    rw [hunique_x, hunique_u, fohDefect_apply]
    dsimp only [kPrev]
    ring

/-- Quadratic equality penalty $J_{eq}(\mathbf{y}) =
(A_{eq}\mathbf{y} - \mathbf{b}_{eq})^T(A_{eq}\mathbf{y} - \mathbf{b}_{eq})$ from Eq. (17). -/
def eqPenaltyQuad {N : ℕ} (Aeq : Matrix (Fin N × Fin 5) (Fin (12 * N)) ℝ)
    (beq : Fin N × Fin 5 → ℝ) (y : Fin (12 * N) → ℝ) : ℝ :=
  (Aeq *ᵥ y - beq) ⬝ᵥ (Aeq *ᵥ y - beq)

/-- Exact quadratic expansion
$J_{eq}(\mathbf{y}) = \mathbf{y}^T (A_{eq}^T A_{eq}) \mathbf{y} -
2 (A_{eq}^T \mathbf{b}_{eq})^T \mathbf{y} + \mathbf{b}_{eq}^T \mathbf{b}_{eq}$ (Eq. 17). -/
theorem eqPenaltyQuad_eq_quadForm {N : ℕ} (Aeq : Matrix (Fin N × Fin 5) (Fin (12 * N)) ℝ)
    (beq : Fin N × Fin 5 → ℝ) (y : Fin (12 * N) → ℝ) :
    eqPenaltyQuad Aeq beq y =
      y ⬝ᵥ ((Aeqᵀ * Aeq) *ᵥ y) + (-2 • (Aeqᵀ *ᵥ beq)) ⬝ᵥ y + (beq ⬝ᵥ beq) := by
  have h1 : (Aeq *ᵥ y) ⬝ᵥ (Aeq *ᵥ y) = y ⬝ᵥ ((Aeqᵀ * Aeq) *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  have h2 : (Aeq *ᵥ y) ⬝ᵥ beq = (Aeqᵀ *ᵥ beq) ⬝ᵥ y := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h3 : beq ⬝ᵥ (Aeq *ᵥ y) = (Aeqᵀ *ᵥ beq) ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [eqPenaltyQuad, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, h3, zsmul_eq_mul]
  push_cast
  simp only [dotProduct, Pi.neg_apply, Pi.mul_apply, Pi.ofNat_apply, neg_mul,
    Finset.sum_neg_distrib, two_mul, add_mul, Finset.sum_add_distrib]
  ring

/-- Nonnegativity of `eqPenaltyQuad`. -/
theorem eqPenaltyQuad_nonneg {N : ℕ} (Aeq : Matrix (Fin N × Fin 5) (Fin (12 * N)) ℝ)
    (beq : Fin N × Fin 5 → ℝ) (y : Fin (12 * N) → ℝ) :
    0 ≤ eqPenaltyQuad Aeq beq y :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- `eqPenaltyQuad Aeq beq y = 0` holds if and only if `Aeq *ᵥ y = beq`. -/
theorem eqPenaltyQuad_eq_zero_iff {N : ℕ} (Aeq : Matrix (Fin N × Fin 5) (Fin (12 * N)) ℝ)
    (beq : Fin N × Fin 5 → ℝ) (y : Fin (12 * N) → ℝ) :
    eqPenaltyQuad Aeq beq y = 0 ↔ Aeq *ᵥ y = beq := by
  rw [eqPenaltyQuad, dotProduct]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _]
  refine ⟨fun h ↦ funext fun r ↦ ?_, by rintro rfl r _; simp⟩
  have hr := mul_self_eq_zero.mp (h r (Finset.mem_univ r))
  exact sub_eq_zero.mp hr

end EqualityPenalty

/-! ### 3. Inequality constraint matrix $G$, slack $\boldsymbol{\sigma}$, and $J_{ineq}$ -/

section InequalityPenalty

/-- Linearized thrust inequality matrix $G \in \mathbb{R}^{N \times (12N)}$. -/
noncomputable def ineqMatrix {N : ℕ} (tMax : ℝ) (wBar : Fin N → ℝ) :
    Matrix (Fin N) (Fin (12 * N)) ℝ :=
  Matrix.of fun k col ↦
    match (yIndexEquiv N).symm col with
    | .inl (m, j) => if m = k ∧ j = 4 then tMax * Real.exp (-wBar k) else 0
    | .inr (.inl (m, j)) => if m = k ∧ j = 0 then 1 else 0
    | .inr (.inr _) => 0

/-- Corrected inequality right-hand side
$h_k = T_{\max} (1 + \bar{w}_k) e^{-\bar{w}_k}$ matching Eq.. -/
noncomputable def ineqRhs {N : ℕ} (tMax : ℝ) (wBar : Fin N → ℝ) (k : Fin N) : ℝ :=
  tMax * (1 + wBar k) * Real.exp (-wBar k)

/-- Literal right-hand side formula from source Eq. (`\label{eq:h}`, line 270) carrying the
erroneous leading minus sign. -/
noncomputable def sourcePaperIneqRhs {N : ℕ} (tMax m0 : ℝ) (wBar : Fin N → ℝ) (k : Fin N) : ℝ :=
  -tMax * (if k.1 = 0 then
    (1 + wBar k) * Real.exp (-wBar k) + tMax * Real.exp (-wBar k) * m0
  else
    (1 + wBar k) * Real.exp (-wBar k))

/-- Row evaluation `(ineqMatrix tMax wBar *ᵥ y) k`. -/
theorem ineqMatrix_mulVec_apply {N : ℕ} (tMax : ℝ) (wBar : Fin N → ℝ)
    (y : Fin (12 * N) → ℝ) (k : Fin N) :
    (ineqMatrix tMax wBar *ᵥ y) k =
      controlGamma (unpackYCtrl y k) +
        tMax * Real.exp (-wBar k) * vecLogMass (unpackYState y k) := by
  rw [Matrix.mulVec, dotProduct, ← (yIndexEquiv N).sum_comp]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, ineqMatrix, Matrix.of_apply,
    Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, add_zero, unpackYState, unpackYCtrl,
    controlGamma_def, vecLogMass_def]
  have hx : (∑ x : Fin N, ∑ x_1 : Fin 5,
      (if x = k ∧ x_1 = 4 then tMax * Real.exp (-wBar k) else 0) *
        y (yIndexEquiv N (.inl (x, x_1)))) =
      tMax * Real.exp (-wBar k) * y (yIndexEquiv N (.inl (k, 4))) := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single (4 : Fin 5)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h4; exact absurd (Finset.mem_univ (4 : Fin 5)) h4
    · intro m _ hm; exact Finset.sum_eq_zero fun j _ ↦ by simp [hm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hu : (∑ x : Fin N, ∑ x_1 : Fin 2,
      (if x = k ∧ x_1 = 0 then (1 : ℝ) else 0) *
        y (yIndexEquiv N (.inr (.inl (x, x_1))))) =
      y (yIndexEquiv N (.inr (.inl (k, 0)))) := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single (0 : Fin 2)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ (0 : Fin 2)) h0
    · intro m _ hm; exact Finset.sum_eq_zero fun j _ ↦ by simp [hm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hx, hu, add_comm]

/-- Equivalence between `G *ᵥ y ≤ ineqRhs` and the linearized thrust upper bound
$\Gamma_k \le T_{\max} e^{-\bar{w}_k}(1 - w_k + \bar{w}_k)$ from Eq.. -/
theorem ineqMatrix_mulVec_le_rhs_iff {N : ℕ} (tMax : ℝ) (wBar : Fin N → ℝ)
    (y : Fin (12 * N) → ℝ) (k : Fin N) :
    (ineqMatrix tMax wBar *ᵥ y) k ≤ ineqRhs tMax wBar k ↔
      controlGamma (unpackYCtrl y k) ≤
        linearizedThrustUpper tMax (wBar k) (vecLogMass (unpackYState y k)) := by
  rw [ineqMatrix_mulVec_apply, ineqRhs, linearizedThrustUpper_apply]
  constructor <;> intro h <;> linarith

/-- Quadratic slack-augmented inequality penalty
$J_{ineq}(\mathbf{y}, \boldsymbol{\sigma}) =
(G\mathbf{y} + \boldsymbol{\sigma} - \mathbf{h})^T
(G\mathbf{y} + \boldsymbol{\sigma} - \mathbf{h})$ from Eq. (19). -/
def ineqPenaltyQuad {N : ℕ} (G : Matrix (Fin N) (Fin (12 * N)) ℝ)
    (h : Fin N → ℝ) (y : Fin (12 * N) → ℝ) (sigma : Fin N → ℝ) : ℝ :=
  (G *ᵥ y + sigma - h) ⬝ᵥ (G *ᵥ y + sigma - h)
lemma ineqPenaltyQuad_def {N : ℕ} (G : Matrix (Fin N) (Fin (12 * N)) ℝ)
    (h : Fin N → ℝ) (y : Fin (12 * N) → ℝ) (sigma : Fin N → ℝ) :
    ineqPenaltyQuad G h y sigma = (G *ᵥ y + sigma - h) ⬝ᵥ (G *ᵥ y + sigma - h) := rfl

/-- Exact quadratic expansion of `ineqPenaltyQuad` matching line 275 of the source. -/
theorem ineqPenaltyQuad_eq_quadForm {N : ℕ} (G : Matrix (Fin N) (Fin (12 * N)) ℝ)
    (h : Fin N → ℝ) (y : Fin (12 * N) → ℝ) (sigma : Fin N → ℝ) :
    ineqPenaltyQuad G h y sigma =
      y ⬝ᵥ ((Gᵀ * G) *ᵥ y) + sigma ⬝ᵥ sigma +
        2 * (sigma ⬝ᵥ (G *ᵥ y)) - 2 * (h ⬝ᵥ (G *ᵥ y)) - 2 * (h ⬝ᵥ sigma) + (h ⬝ᵥ h) := by
  have h1 : (G *ᵥ y) ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ ((Gᵀ * G) *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  simp only [ineqPenaltyQuad, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, h1,
    dotProduct_comm (G *ᵥ y) sigma, dotProduct_comm (G *ᵥ y) h, dotProduct_comm sigma h]
  ring

/-- Nonnegativity of `ineqPenaltyQuad`. -/
theorem ineqPenaltyQuad_nonneg {N : ℕ} (G : Matrix (Fin N) (Fin (12 * N)) ℝ)
    (h : Fin N → ℝ) (y : Fin (12 * N) → ℝ) (sigma : Fin N → ℝ) :
    0 ≤ ineqPenaltyQuad G h y sigma := by
  rw [ineqPenaltyQuad, dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- `ineqPenaltyQuad G h y sigma = 0` holds if and only if `G *ᵥ y + sigma = h`. -/
theorem ineqPenaltyQuad_eq_zero_iff {N : ℕ} (G : Matrix (Fin N) (Fin (12 * N)) ℝ)
    (h : Fin N → ℝ) (y : Fin (12 * N) → ℝ) (sigma : Fin N → ℝ) :
    ineqPenaltyQuad G h y sigma = 0 ↔ G *ᵥ y + sigma = h := by
  rw [ineqPenaltyQuad, dotProduct,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _]
  refine ⟨fun h0 ↦ funext fun k ↦ sub_eq_zero.mp (mul_self_eq_zero.mp (h0 k (Finset.mem_univ k))),
    by rintro rfl k _; simp⟩

/-- Existence of a nonnegative slack vector `sigma ≥ 0` achieving `ineqPenaltyQuad G h y sigma = 0`
is equivalent to `G *ᵥ y ≤ h` coordinatewise. -/
theorem exists_nonneg_slack_ineqPenaltyQuad_eq_zero_iff {N : ℕ}
    (G : Matrix (Fin N) (Fin (12 * N)) ℝ) (h : Fin N → ℝ) (y : Fin (12 * N) → ℝ) :
    (∃ sigma : Fin N → ℝ, (∀ k, 0 ≤ sigma k) ∧ ineqPenaltyQuad G h y sigma = 0) ↔
      ∀ k, (G *ᵥ y) k ≤ h k := by
  constructor
  · rintro ⟨sigma, hsig, heq⟩
    have hsum := (ineqPenaltyQuad_eq_zero_iff G h y sigma).mp heq
    intro k
    have hk := congrFun hsum k
    rw [Pi.add_apply] at hk
    linarith [hsig k]
  · intro hle
    refine ⟨fun k ↦ h k - (G *ᵥ y) k, fun k ↦ sub_nonneg.mpr (hle k),
      (ineqPenaltyQuad_eq_zero_iff G h y _).mpr ?_⟩
    ext k; simp

/-- **Source Erratum Counterexample (Section 3.1, Eq. `\label{eq:h}`)**:
with the leading minus sign in `sourcePaperIneqRhs`, whenever `0 < tMax`, `0 < m0`, `0 ≤ wBar k`,
`0 ≤ controlGamma (unpackYCtrl y k)`, `0 ≤ vecLogMass (unpackYState y k)`, and `0 ≤ sigma k`,
we have `sourcePaperIneqRhs tMax m0 wBar k < 0 ≤ (ineqMatrix tMax wBar *ᵥ y + sigma) k`, so no
nonnegative-thrust, nonnegative-slack configuration satisfies
`G *ᵥ y + sigma = sourcePaperIneqRhs`. -/
theorem erratum_sourcePaperIneqRhs_infeasible {N : ℕ} {tMax m0 : ℝ}
    (htMax : 0 < tMax) (hm0 : 0 < m0) {wBar : Fin N → ℝ} {y : Fin (12 * N) → ℝ}
    {sigma : Fin N → ℝ} (k : Fin N)
    (hwBar : 0 ≤ wBar k) (hGamma : 0 ≤ controlGamma (unpackYCtrl y k))
    (hw : 0 ≤ vecLogMass (unpackYState y k)) (hsig : 0 ≤ sigma k) :
    sourcePaperIneqRhs tMax m0 wBar k < (ineqMatrix tMax wBar *ᵥ y + sigma) k := by
  have hexp : 0 < Real.exp (-wBar k) := Real.exp_pos _
  have hterm1 : 0 < (1 + wBar k) * Real.exp (-wBar k) := mul_pos (by linarith) hexp
  have hrhs_neg : sourcePaperIneqRhs tMax m0 wBar k < 0 := by
    rw [sourcePaperIneqRhs]
    split_ifs
    · have h2 : 0 < tMax * Real.exp (-wBar k) * m0 := mul_pos (mul_pos htMax hexp) hm0
      nlinarith
    · nlinarith
  have hlhs_nonneg : 0 ≤ (ineqMatrix tMax wBar *ᵥ y + sigma) k := by
    rw [Pi.add_apply, ineqMatrix_mulVec_apply]
    have hprod : 0 ≤ tMax * Real.exp (-wBar k) * vecLogMass (unpackYState y k) :=
      mul_nonneg (mul_nonneg htMax.le hexp.le) hw
    linarith
  exact hrhs_neg.trans_le hlhs_nonneg

end InequalityPenalty

/-! ### 4. Quadratic trust-region penalty $J_R$ (Eqs. 20–22) -/

section TrustRegionQuadratic

/-- Block-diagonal trust-region quadratic matrix
$G_R = \mathrm{diag}(I_{n_x}, \tau^2 I_{n_u}, 0)$ from Eq.. -/
def trQuadMat {N : ℕ} (tau : ℝ) : Matrix (Fin (12 * N)) (Fin (12 * N)) ℝ :=
  Matrix.of fun r c ↦
    match (yIndexEquiv N).symm r, (yIndexEquiv N).symm c with
    | .inl p, .inl q => if p = q then 1 else 0
    | .inr (.inl p), .inr (.inl q) => if p = q then tau ^ 2 else 0
    | _, _ => 0

/-- Trust-region linear vector $\mathbf{g}_R = [-2\bar{\mathbf{x}}^T, -2\tau^2\bar{\mathbf{u}}^T,
\mathbf{0}^T]^T$ from Eq.. -/
def trLinVec {N : ℕ} (tau : ℝ) (xBar : Fin N → Fin 5 → ℝ)
    (uBar : Fin N → Fin 2 → ℝ) (idx : Fin (12 * N)) : ℝ :=
  match (yIndexEquiv N).symm idx with
  | .inl (k, i) => -2 * xBar k i
  | .inr (.inl (k, j)) => -2 * tau ^ 2 * uBar k j
  | .inr (.inr _) => 0

/-- Trust-region constant $h_R = \|\bar{\mathbf{x}}\|_2^2 + \tau^2 \|\bar{\mathbf{u}}\|_2^2 -
R^2 / (n_x + n_u)$ with $n_x + n_u = 7N$ from Eq. (22). -/
noncomputable def trConst {N : ℕ} (tau R : ℝ) (xBar : Fin N → Fin 5 → ℝ)
    (uBar : Fin N → Fin 2 → ℝ) : ℝ :=
  (∑ k : Fin N, l2NormSq (xBar k)) + tau ^ 2 * (∑ k : Fin N, l2NormSq (uBar k)) -
    R ^ 2 / ((7 * N : ℕ) : ℝ)

/-- Signed quadratic trust-region residual
$\delta_R(\mathbf{y}) = \mathbf{y}^T G_R \mathbf{y} + \mathbf{g}_R^T \mathbf{y} + h_R$. -/
noncomputable def trViolation {N : ℕ} (tau R : ℝ) (xBar : Fin N → Fin 5 → ℝ)
    (uBar : Fin N → Fin 2 → ℝ) (y : Fin (12 * N) → ℝ) : ℝ :=
  y ⬝ᵥ (trQuadMat tau *ᵥ y) + trLinVec tau xBar uBar ⬝ᵥ y + trConst tau R xBar uBar

/-- Slack-augmented trust-region penalty $J_R(\mathbf{y}, \sigma_R) =
\delta_R(\mathbf{y}) + \sigma_R$ from Eq. (21). -/
noncomputable def trPenaltyQuad {N : ℕ} (tau R : ℝ) (xBar : Fin N → Fin 5 → ℝ)
    (uBar : Fin N → Fin 2 → ℝ) (y : Fin (12 * N) → ℝ) (sigmaR : ℝ) : ℝ :=
  trViolation tau R xBar uBar y + sigmaR

/-- **Exact Completing-the-Square Identity for `trViolation` (Eqs. 21–22)**:
$\mathbf{y}^T G_R \mathbf{y} + \mathbf{g}_R^T \mathbf{y} + h_R =
\|\mathbf{x} - \bar{\mathbf{x}}\|_2^2 + \tau^2 \|\mathbf{u} - \bar{\mathbf{u}}\|_2^2 -
R^2 / (7N)$. -/
theorem trViolation_eq_normSq_sub {N : ℕ} (tau R : ℝ) (xBar : Fin N → Fin 5 → ℝ)
    (uBar : Fin N → Fin 2 → ℝ) (y : Fin (12 * N) → ℝ) :
    trViolation tau R xBar uBar y =
      (∑ k : Fin N, l2NormSq (unpackYState y k - xBar k)) +
        tau ^ 2 * (∑ k : Fin N, l2NormSq (unpackYCtrl y k - uBar k)) -
        R ^ 2 / ((7 * N : ℕ) : ℝ) := by
  have hquad : y ⬝ᵥ (trQuadMat tau *ᵥ y) =
      (∑ k : Fin N, l2NormSq (unpackYState y k)) +
        tau ^ 2 * (∑ k : Fin N, l2NormSq (unpackYCtrl y k)) := by
    rw [dotProduct, ← (yIndexEquiv N).sum_comp]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
    have hmul_x : ∀ (k : Fin N) (i : Fin 5),
        (∑ c : Fin (12 * N), trQuadMat tau (yIndexEquiv N (.inl (k, i))) c * y c) =
          unpackYState y k i := by
      intro k i; rw [← (yIndexEquiv N).sum_comp]
      simp [trQuadMat, unpackYState, Fintype.sum_sum_type]
    have hmul_u : ∀ (k : Fin N) (j : Fin 2),
        (∑ c : Fin (12 * N), trQuadMat tau (yIndexEquiv N (.inr (.inl (k, j)))) c * y c) =
          tau ^ 2 * unpackYCtrl y k j := by
      intro k j; rw [← (yIndexEquiv N).sum_comp]
      simp [trQuadMat, unpackYCtrl, Fintype.sum_sum_type]
    have hmul_v : ∀ (k : Fin N) (i : Fin 5),
        (∑ c : Fin (12 * N), trQuadMat tau (yIndexEquiv N (.inr (.inr (k, i)))) c * y c) = 0 := by
      intro k i; rw [← (yIndexEquiv N).sum_comp]
      simp [trQuadMat]
    simp only [hmul_x, hmul_u, hmul_v, mul_zero, Finset.sum_const_zero, add_zero, unpackYState,
      unpackYCtrl, l2NormSq_def, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq _).symm
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin : trLinVec tau xBar uBar ⬝ᵥ y =
      (-2 * ∑ k : Fin N, ∑ i : Fin 5, xBar k i * unpackYState y k i) +
        (-2 * tau ^ 2 * ∑ k : Fin N, ∑ j : Fin 2, uBar k j * unpackYCtrl y k j) := by
    rw [dotProduct, ← (yIndexEquiv N).sum_comp]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, trLinVec, Equiv.symm_apply_apply,
      zero_mul, Finset.sum_const_zero, add_zero, unpackYState, unpackYCtrl, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hx_sq : (∑ k : Fin N, ∑ i : Fin 5, unpackYState y k i ^ 2) +
      (-2 * ∑ k : Fin N, ∑ i : Fin 5, xBar k i * unpackYState y k i) +
      (∑ k : Fin N, ∑ i : Fin 5, xBar k i ^ 2) =
      ∑ k : Fin N, ∑ i : Fin 5, (unpackYState y k i - xBar k i) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hu_sq : (∑ k : Fin N, ∑ j : Fin 2, tau ^ 2 * unpackYCtrl y k j ^ 2) +
      (-2 * tau ^ 2 * ∑ k : Fin N, ∑ j : Fin 2, uBar k j * unpackYCtrl y k j) +
      (∑ k : Fin N, ∑ j : Fin 2, tau ^ 2 * uBar k j ^ 2) =
      ∑ k : Fin N, ∑ j : Fin 2, tau ^ 2 * (unpackYCtrl y k j - uBar k j) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [trViolation, hquad, hlin, trConst]
  simp only [l2NormSq_def, Pi.sub_apply, Finset.mul_sum] at hx_sq hu_sq ⊢
  linarith

/-- Characterization `trViolation ≤ 0` as the squared $\ell_2$ trust-region ball. -/
theorem trViolation_le_zero_iff {N : ℕ} (tau R : ℝ) (xBar : Fin N → Fin 5 → ℝ)
    (uBar : Fin N → Fin 2 → ℝ) (y : Fin (12 * N) → ℝ) :
    trViolation tau R xBar uBar y ≤ 0 ↔
      (∑ k : Fin N, l2NormSq (unpackYState y k - xBar k)) +
        tau ^ 2 * (∑ k : Fin N, l2NormSq (unpackYCtrl y k - uBar k)) ≤
        R ^ 2 / ((7 * N : ℕ) : ℝ) := by
  rw [trViolation_eq_normSq_sub, sub_nonpos]

/-- The $\ell_2$ sum bound $\|\mathbf{x} - \bar{\mathbf{x}}\|_2 +
\tau \|\mathbf{u} - \bar{\mathbf{u}}\|_2 \le R / \sqrt{7N}$ (Eq. 20) implies
`trViolation ≤ 0`. -/
theorem trViolation_le_zero_of_l2_sum_le {N : ℕ} (hN : 0 < N) {tau R : ℝ}
    (htau : 0 ≤ tau) (xBar : Fin N → Fin 5 → ℝ)
    (uBar : Fin N → Fin 2 → ℝ) (y : Fin (12 * N) → ℝ)
    (h : Real.sqrt (∑ k : Fin N, l2NormSq (unpackYState y k - xBar k)) +
        tau * Real.sqrt (∑ k : Fin N, l2NormSq (unpackYCtrl y k - uBar k)) ≤
        R / Real.sqrt ((7 * N : ℕ) : ℝ)) :
    trViolation tau R xBar uBar y ≤ 0 := by
  rw [trViolation_le_zero_iff]
  set sx := Real.sqrt (∑ k : Fin N, l2NormSq (unpackYState y k - xBar k))
  set su := Real.sqrt (∑ k : Fin N, l2NormSq (unpackYCtrl y k - uBar k))
  have hsx : 0 ≤ sx := Real.sqrt_nonneg _
  have hsu : 0 ≤ su := Real.sqrt_nonneg _
  have hsq_x : sx ^ 2 = ∑ k : Fin N, l2NormSq (unpackYState y k - xBar k) :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ l2NormSq_nonneg _)
  have hsq_u : su ^ 2 = ∑ k : Fin N, l2NormSq (unpackYCtrl y k - uBar k) :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ l2NormSq_nonneg _)
  have h7N : (0 : ℝ) < ((7 * N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_rhs : (R / Real.sqrt ((7 * N : ℕ) : ℝ)) ^ 2 = R ^ 2 / ((7 * N : ℕ) : ℝ) := by
    rw [div_pow, Real.sq_sqrt h7N.le]
  have hsq_lhs : sx ^ 2 + tau ^ 2 * su ^ 2 ≤ (sx + tau * su) ^ 2 := by
    nlinarith [mul_nonneg hsx (mul_nonneg htau hsu)]
  have hpow : (sx + tau * su) ^ 2 ≤ (R / Real.sqrt ((7 * N : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  rw [← hsq_x, ← hsq_u]
  linarith

end TrustRegionQuadratic

/-! ### 5. Full Problem 2 (QUP) and Problem 3 (QUBO) reduction (Eqs. 23–27) -/

section Problem2ToProblem3

/-- Base quadratic objective matrix $Q_0 = \mathrm{diag}(0, 0, \kappa^2 I_{5N})$ from Eq. (23). -/
def baseObjMat {N : ℕ} (kappa : ℝ) : Matrix (Fin (12 * N)) (Fin (12 * N)) ℝ :=
  Matrix.of fun r c ↦
    match (yIndexEquiv N).symm r, (yIndexEquiv N).symm c with
    | .inr (.inr p), .inr (.inr q) => if p = q then kappa ^ 2 else 0
    | _, _ => 0

/-- Base objective linear vector $\mathbf{q}_0$ placing $-1$ on the terminal log-mass coordinate
$w_{N-1}$ (Eq. 23). -/
def baseObjLin {N : ℕ} (idx : Fin (12 * N)) : ℝ :=
  match (yIndexEquiv N).symm idx with
  | .inl (k, i) => if k.1 = N - 1 ∧ i = 4 then -1 else 0
  | _ => 0

/-- Base Problem 2 objective
$J_0(\mathbf{y}) = -w_{N-1} + \kappa^2 \sum_k \|\boldsymbol{\nu}_k\|_2^2$ from Eq. (23). -/
noncomputable def baseQuadObj {N : ℕ} (hN : 0 < N) (kappa : ℝ) (y : Fin (12 * N) → ℝ) : ℝ :=
  -vecLogMass (unpackYState y ⟨N - 1, by omega⟩) +
    kappa ^ 2 * ∑ k : Fin N, l2NormSq (unpackYVirt y k)

/-- Exact quadratic representation $J_0(\mathbf{y}) = \mathbf{y}^T Q_0 \mathbf{y} +
\mathbf{q}_0^T \mathbf{y}$ (Eq. 23). -/
theorem baseQuadObj_eq_quadForm {N : ℕ} (hN : 0 < N) (kappa : ℝ) (y : Fin (12 * N) → ℝ) :
    baseQuadObj hN kappa y =
      y ⬝ᵥ (baseObjMat kappa *ᵥ y) + baseObjLin ⬝ᵥ y := by
  have hquad : y ⬝ᵥ (baseObjMat kappa *ᵥ y) =
      kappa ^ 2 * ∑ k : Fin N, l2NormSq (unpackYVirt y k) := by
    rw [dotProduct, ← (yIndexEquiv N).sum_comp]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
    have hx : ∀ (k : Fin N) (i : Fin 5),
        (∑ c : Fin (12 * N), baseObjMat kappa (yIndexEquiv N (.inl (k, i))) c * y c) = 0 := by
      intro k i; rw [← (yIndexEquiv N).sum_comp]; simp [baseObjMat]
    have hu : ∀ (k : Fin N) (j : Fin 2),
        (∑ c : Fin (12 * N),
          baseObjMat kappa (yIndexEquiv N (.inr (.inl (k, j)))) c * y c) = 0 := by
      intro k j; rw [← (yIndexEquiv N).sum_comp]; simp [baseObjMat]
    have hv : ∀ (k : Fin N) (i : Fin 5),
        (∑ c : Fin (12 * N), baseObjMat kappa (yIndexEquiv N (.inr (.inr (k, i)))) c * y c) =
          kappa ^ 2 * unpackYVirt y k i := by
      intro k i; rw [← (yIndexEquiv N).sum_comp]
      simp [baseObjMat, unpackYVirt, Fintype.sum_sum_type]
    simp only [hx, hu, hv, mul_zero, Finset.sum_const_zero, zero_add, unpackYVirt, l2NormSq_def,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hlin : baseObjLin ⬝ᵥ y = -vecLogMass (unpackYState y ⟨N - 1, by omega⟩) := by
    rw [dotProduct, ← (yIndexEquiv N).sum_comp]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, baseObjLin, Equiv.symm_apply_apply,
      zero_mul, Finset.sum_const_zero, add_zero, unpackYState, vecLogMass_def]
    rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
    · rw [Finset.sum_eq_single (4 : Fin 5)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h4; exact absurd (Finset.mem_univ (4 : Fin 5)) h4
    · intro k _ hk
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hk' : k.1 ≠ N - 1 := fun h ↦ hk (Fin.ext h)
        simp [hk']
    · intro hk; exact absurd (Finset.mem_univ _) hk
  rw [baseQuadObj, hquad, hlin, add_comm]

/-- Full Problem 2 (QUP) penalty-augmented objective (`\label{eq:J2}`, Eq. 24). -/
noncomputable def qupObjective {N : ℕ} (hN : 0 < N) (kappa tau R rho1 rho2 rho3 : ℝ)
    (Aeq : Matrix (Fin N × Fin 5) (Fin (12 * N)) ℝ) (beq : Fin N × Fin 5 → ℝ)
    (G : Matrix (Fin N) (Fin (12 * N)) ℝ) (h : Fin N → ℝ)
    (xBar : Fin N → Fin 5 → ℝ) (uBar : Fin N → Fin 2 → ℝ)
    (y : Fin (12 * N) → ℝ) (sigma : Fin N → ℝ) (sigmaR : ℝ) : ℝ :=
  baseQuadObj hN kappa y +
    rho1 * eqPenaltyQuad Aeq beq y +
    rho2 * ineqPenaltyQuad G h y sigma +
    rho3 * trPenaltyQuad tau R xBar uBar y sigmaR

/-- Combined quadratic matrix $\mathcal{Q}_{\mathrm{QUP}} \in \mathbb{R}^{(13N) \times (13N)}$
for Problem 2 on $\hat{\mathbf{y}} = [\mathbf{y}, \boldsymbol{\sigma}]$. -/
def qupFullMat {N : ℕ} (kappa tau rho1 rho2 rho3 : ℝ)
    (Aeq : Matrix (Fin N × Fin 5) (Fin (12 * N)) ℝ)
    (G : Matrix (Fin N) (Fin (12 * N)) ℝ) : Matrix (Fin (13 * N)) (Fin (13 * N)) ℝ :=
  Matrix.of fun r c ↦
    match (qupIndexEquiv N).symm r, (qupIndexEquiv N).symm c with
    | .inl i, .inl j =>
      ((baseObjMat kappa + rho1 • (Aeqᵀ * Aeq) + rho2 • (Gᵀ * G) + rho3 • trQuadMat tau :
        Matrix (Fin (12 * N)) (Fin (12 * N)) ℝ)) i j
    | .inl i, .inr k => rho2 * G k i
    | .inr k, .inl j => rho2 * G k j
    | .inr k₁, .inr k₂ => if k₁ = k₂ then rho2 else 0

/-- Combined linear vector $\mathbf{c}_{\mathrm{QUP}} \in \mathbb{R}^{13N}$ for Problem 2. -/
def qupFullLin {N : ℕ} (tau rho1 rho2 rho3 : ℝ)
    (Aeq : Matrix (Fin N × Fin 5) (Fin (12 * N)) ℝ) (beq : Fin N × Fin 5 → ℝ)
    (G : Matrix (Fin N) (Fin (12 * N)) ℝ) (h : Fin N → ℝ)
    (xBar : Fin N → Fin 5 → ℝ) (uBar : Fin N → Fin 2 → ℝ)
    (idx : Fin (13 * N)) : ℝ :=
  match (qupIndexEquiv N).symm idx with
  | .inl i =>
    ((baseObjLin + (-2 * rho1) • (Aeqᵀ *ᵥ beq) + (-2 * rho2) • (Gᵀ *ᵥ h) +
      rho3 • trLinVec tau xBar uBar : Fin (12 * N) → ℝ)) i
  | .inr k => -2 * rho2 * h k

/-- Combined constant offset $c_{0,\mathrm{QUP}} \in \mathbb{R}$ for Problem 2. -/
noncomputable def qupFullConst {N : ℕ} (tau R rho1 rho2 rho3 : ℝ)
    (beq : Fin N × Fin 5 → ℝ) (h : Fin N → ℝ)
    (xBar : Fin N → Fin 5 → ℝ) (uBar : Fin N → Fin 2 → ℝ) (sigmaR : ℝ) : ℝ :=
  rho1 * (beq ⬝ᵥ beq) + rho2 * (h ⬝ᵥ h) + rho3 * (trConst tau R xBar uBar + sigmaR)

/-- **Problem 2 Quadratic Form Theorem**: `qupObjective` equals
`Optimization.Qubo.quboObj` applied to `qupFullMat`, `qupFullLin`, `qupFullConst`, and
`packQUPVec y sigma`. -/
theorem qupObjective_eq_quboObj {N : ℕ} (hN : 0 < N) (kappa tau R rho1 rho2 rho3 : ℝ)
    (Aeq : Matrix (Fin N × Fin 5) (Fin (12 * N)) ℝ) (beq : Fin N × Fin 5 → ℝ)
    (G : Matrix (Fin N) (Fin (12 * N)) ℝ) (h : Fin N → ℝ)
    (xBar : Fin N → Fin 5 → ℝ) (uBar : Fin N → Fin 2 → ℝ)
    (y : Fin (12 * N) → ℝ) (sigma : Fin N → ℝ) (sigmaR : ℝ) :
    qupObjective hN kappa tau R rho1 rho2 rho3 Aeq beq G h xBar uBar y sigma sigmaR =
      Optimization.Qubo.quboObj (qupFullMat kappa tau rho1 rho2 rho3 Aeq G)
        (qupFullLin tau rho1 rho2 rho3 Aeq beq G h xBar uBar)
        (qupFullConst tau R rho1 rho2 rho3 beq h xBar uBar sigmaR)
        (packQUPVec y sigma) := by
  let yHat := packQUPVec y sigma
  have hquad : yHat ⬝ᵥ (qupFullMat kappa tau rho1 rho2 rho3 Aeq G *ᵥ yHat) =
      y ⬝ᵥ (baseObjMat kappa *ᵥ y) + rho1 * (y ⬝ᵥ ((Aeqᵀ * Aeq) *ᵥ y)) +
        rho2 * (y ⬝ᵥ ((Gᵀ * G) *ᵥ y) + sigma ⬝ᵥ sigma + 2 * (sigma ⬝ᵥ (G *ᵥ y))) +
        rho3 * (y ⬝ᵥ (trQuadMat tau *ᵥ y)) := by
    rw [dotProduct, ← (qupIndexEquiv N).sum_comp]
    simp only [Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
    have h1 : ∀ i : Fin (12 * N),
        (∑ c : Fin (13 * N), qupFullMat kappa tau rho1 rho2 rho3 Aeq G
          (qupIndexEquiv N (.inl i)) c * yHat c) =
        (baseObjMat kappa *ᵥ y) i + rho1 * ((Aeqᵀ * Aeq) *ᵥ y) i +
          rho2 * ((Gᵀ * G) *ᵥ y) i + rho3 * (trQuadMat tau *ᵥ y) i +
          rho2 * ∑ k : Fin N, G k i * sigma k := by
      intro i; rw [← (qupIndexEquiv N).sum_comp]
      simp only [Fintype.sum_sum_type, qupFullMat, Matrix.of_apply, Equiv.symm_apply_apply,
        yHat, packQUPVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Matrix.mulVec, dotProduct]
    have h2 : ∀ k : Fin N,
        (∑ c : Fin (13 * N), qupFullMat kappa tau rho1 rho2 rho3 Aeq G
          (qupIndexEquiv N (.inr k)) c * yHat c) =
        rho2 * (G *ᵥ y) k + rho2 * sigma k := by
      intro k; rw [← (qupIndexEquiv N).sum_comp]
      simp only [Fintype.sum_sum_type, qupFullMat, Matrix.of_apply, Equiv.symm_apply_apply,
        yHat, packQUPVec, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        mul_assoc, ← Finset.mul_sum, Matrix.mulVec, dotProduct]
    have hcross : (∑ i : Fin (12 * N), y i * ∑ k : Fin N, G k i * sigma k) =
        ∑ k : Fin N, sigma k * ∑ i : Fin (12 * N), G k i * y i := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hpull1 : ∀ (c : ℝ) (f : Fin (12 * N) → ℝ),
        (∑ x : Fin (12 * N), y x * (c * f x)) = c * ∑ x : Fin (12 * N), y x * f x := fun c f ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hpull2 : ∀ (c : ℝ) (f : Fin N → ℝ),
        (∑ x : Fin N, sigma x * (c * f x)) = c * ∑ x : Fin N, sigma x * f x := fun c f ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    simp only [h1, h2]
    simp only [yHat, packQUPVec, Equiv.symm_apply_apply, mul_add, Finset.sum_add_distrib]
    rw [hpull1 rho1, hpull1 rho2, hpull1 rho3, hpull1 rho2, hpull2 rho2, hpull2 rho2]
    simp only [Matrix.mulVec, dotProduct]
    rw [hcross]
    ring
  have hlin : qupFullLin tau rho1 rho2 rho3 Aeq beq G h xBar uBar ⬝ᵥ yHat =
      baseObjLin ⬝ᵥ y + rho1 * ((-2 • (Aeqᵀ *ᵥ beq)) ⬝ᵥ y) +
        rho2 * (-2 * (h ⬝ᵥ (G *ᵥ y)) - 2 * (h ⬝ᵥ sigma)) +
        rho3 * (trLinVec tau xBar uBar ⬝ᵥ y) := by
    rw [dotProduct, ← (qupIndexEquiv N).sum_comp]
    have hGh : (∑ i : Fin (12 * N), (∑ k : Fin N, G k i * h k) * y i) =
        ∑ k : Fin N, h k * ∑ i : Fin (12 * N), G k i * y i := by
      simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [Fintype.sum_sum_type, qupFullLin, Equiv.symm_apply_apply, yHat, packQUPVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat,
      add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, dotProduct,
      Matrix.mulVec, Matrix.transpose_apply]
    rw [hGh]
    ring
  rw [qupObjective, baseQuadObj_eq_quadForm, eqPenaltyQuad_eq_quadForm,
    ineqPenaltyQuad_eq_quadForm, trPenaltyQuad, trViolation, Optimization.Qubo.quboObj_apply,
    hquad, hlin, qupFullConst]
  ring

/-- **Problem 3 QUBO Existence Theorem for quSCP Subproblems**: for every $N \ge 1$,
bit-depth $n_b \ge 1$, and box bounds $\hat{\mathbf{y}}_{\min} \le \hat{\mathbf{y}}_{\max}$ on
`Fin (13 * N)`, the diagonal-absorbed fixed-point QUBO matrix admits a global binary minimizer
$\hat{\mathbf{z}}^\star \in \{0, 1\}^{(13 N) \times n_b}$ whose decoded continuous point minimizes
`qupObjective` over the binary grid. -/
theorem exists_isQUBOMinSol_quSCP_subproblem {N nb : ℕ} (hN : 0 < N) (hnb : 1 ≤ nb)
    (kappa tau R rho1 rho2 rho3 : ℝ)
    (Aeq : Matrix (Fin N × Fin 5) (Fin (12 * N)) ℝ) (beq : Fin N × Fin 5 → ℝ)
    (G : Matrix (Fin N) (Fin (12 * N)) ℝ) (h : Fin N → ℝ)
    (xBar : Fin N → Fin 5 → ℝ) (uBar : Fin N → Fin 2 → ℝ) (sigmaR : ℝ)
    {yHatMin yHatMax : Fin (13 * N) → ℝ} (hy : ∀ i, yHatMin i ≤ yHatMax i) :
    let Q := qupFullMat kappa tau rho1 rho2 rho3 Aeq G
    let q := qupFullLin tau rho1 rho2 rho3 Aeq beq G h xBar uBar
    let D := encodingMatrix yHatMin yHatMax nb
    ∃ z : Fin (13 * N) × Fin nb → ℝ,
      Optimization.Qubo.IsQUBOMinSol
        (absorbDiag (quadSubstMat D Q) (quadSubstLin yHatMin D Q q)) 0 0 z ∧
      UnitCommitment.IsBinaryVec z ∧
      ∀ z', UnitCommitment.IsBinaryVec z' →
        let d := vecFixedPointDecode yHatMin yHatMax nb z
        let d' := vecFixedPointDecode yHatMin yHatMax nb z'
        qupObjective hN kappa tau R rho1 rho2 rho3 Aeq beq G h xBar uBar
            (unpackQUPY d) (unpackQUPSigma d) sigmaR ≤
          qupObjective hN kappa tau R rho1 rho2 rho3 Aeq beq G h xBar uBar
            (unpackQUPY d') (unpackQUPSigma d') sigmaR := by
  intro Q q D
  obtain ⟨z, hz_qubo, hz_bin, _, hz_opt⟩ :=
    exists_isQUBOMinSol_fixedPoint_problem3 hnb hy q Q
      (qupFullConst tau R rho1 rho2 rho3 beq h xBar uBar sigmaR)
  refine ⟨z, hz_qubo, hz_bin, fun z' hz' ↦ ?_⟩
  have hpack : ∀ w : Fin (13 * N) → ℝ, packQUPVec (unpackQUPY w) (unpackQUPSigma w) = w := by
    intro w; ext idx; simp only [packQUPVec, unpackQUPY, unpackQUPSigma]
    cases hidx : (qupIndexEquiv N).symm idx with
    | inl i =>
      have h1 := congrArg (qupIndexEquiv N) hidx; simp only [Equiv.apply_symm_apply] at h1; rw [h1]
    | inr k =>
      have h1 := congrArg (qupIndexEquiv N) hidx; simp only [Equiv.apply_symm_apply] at h1; rw [h1]
  dsimp only
  rw [qupObjective_eq_quboObj, qupObjective_eq_quboObj, hpack, hpack]
  exact hz_opt z' hz'

end Problem2ToProblem3

end Papers.arxiv_2609_00861
