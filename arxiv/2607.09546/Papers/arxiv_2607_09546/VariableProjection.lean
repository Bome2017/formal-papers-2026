module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Loucheur, P. -A. Absil, Michel
   Journée, "Graph-Regularized Low-Rank Matrix Completion by Variable Projection",
   arXiv:2607.09546 (v1), https://arxiv.org/abs/2607.09546. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09546.Defs
public import TauCeti.Geometry.Manifold.Instances.Stiefel
public import TauCeti.Topology.Grassmannian.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variable Projection, Optimality, and Grassmann Invariance for GR-RTRMC

This module establishes the well-posedness of the inner least-squares subproblem in GR-RTRMC,
constructs the optimal right factor $W_U$ and the variable-projection reduced cost function
$f(U) = h(U, W_U)$, proves $O(r)$-invariance on the Stiefel manifold and descent to the
Grassmann manifold $\mathrm{Gr}(m, r)$, proves full $\mathrm{GL}(r)$-invariance when
$\lambda_u = \lambda_w = 0$, and exhibits a counterexample to non-orthogonal $\mathrm{GL}(r)$
invariance when $\lambda_w > 0$.

## Main declarations

- `Papers.arxiv_2607_09546.innerSystemMatrix_posDef`: positive definiteness and uniform
  coercivity of $A(U)$ for $U^T U = I_r$, $\lambda > 0$, $\lambda_w \ge 0$, $L_w \succeq 0$,
  and positive confidence weights on $\Omega$.
- `Papers.arxiv_2607_09546.optRightFactor`: closed-form optimal right factor
  $W_U = \mathrm{unvec}(A(U)^{-1} b(U))$.
- `Papers.arxiv_2607_09546.optRightFactor_isGlobalMin`,
  `Papers.arxiv_2607_09546.optRightFactor_unique_min`: global optimality and uniqueness of
  $W_U$.
- `Papers.arxiv_2607_09546.reducedCost`: variable-projection reduced cost $f(U) = h(U, W_U)$.
- `Papers.arxiv_2607_09546.optRightFactor_mul_orth`,
  `Papers.arxiv_2607_09546.reducedCost_mul_orth`: $O(r)$-equivariance $W_{UQ} = Q^T W_U$
  and $O(r)$-invariance $f(UQ) = f(U)$ for $Q \in O(r)$.
- `Papers.arxiv_2607_09546.stiefelMatrixEquiv`,
  `Papers.arxiv_2607_09546.grassmannReducedCost`: equivalence with `TauCeti.stiefel` and
  well-defined descent to `TauCeti.finiteGrassmannian`.
- `Papers.arxiv_2607_09546.fullObjective_mul_gl_of_zero_reg`,
  `Papers.arxiv_2607_09546.isGlobalMin_fullObjective_mul_gl_of_zero_reg`,
  `Papers.arxiv_2607_09546.optRightFactor_mul_gl_of_zero_reg`,
  `Papers.arxiv_2607_09546.gl_invariance_fails_when_graph_reg_pos`: $\mathrm{GL}(r)$
  invariance of `fullObjective` when $\lambda_u = \lambda_w = 0$ (and of `optRightFactor` when
  $\lambda = \lambda_w = 0$) and a counterexample refuting $\mathrm{GL}(r)$-equivariance of
  the true `fullObjective` minimizer $W_U$ when graph regularization is positive.

## Source correspondence

- `chapter/model.tex` (`eq:wu-definition`, `eq:reduced-cost`,
  `eq:f-grassmann`, `eq:gr-problem`, `eq:wu-solution`, lines 16–60, 146–198)
-/

@[expose] public section

namespace Papers.arxiv_2607_09546

open Matrix
open scoped Kronecker

section CoercivityAndMinimizer

/-- Uniform coercivity lower bound $\min(\{\lambda^2\} \cup \{C_{ij}^2 : (i,j) \in \Omega\})$
for the inner quadratic system $A(U)$. -/
noncomputable def coerciveConst {m n : ℕ} (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) : ℝ :=
  (insert (lam ^ 2) ((Finset.univ : Finset (Fin m × Fin n)).image fun p ↦
    if p ∈ Ω then (C p.1 p.2) ^ 2 else lam ^ 2)).min' (Finset.insert_nonempty _ _)

theorem coerciveConst_pos {m n : ℕ} (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : ConfidenceSupport Ω C) {lam : ℝ} (hlam : 0 < lam) :
    0 < coerciveConst Ω C lam := by
  rw [coerciveConst, Finset.lt_min'_iff]
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · positivity
  · rcases Finset.mem_image.mp hy' with ⟨p, _, rfl⟩
    split_ifs with hp
    · have hCp := hC.1 p hp
      positivity
    · positivity

theorem coerciveConst_le_sq_of_mem {m n : ℕ} {Ω : Set (Fin m × Fin n)} [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {i : Fin m} {j : Fin n} (hij : (i, j) ∈ Ω) :
    coerciveConst Ω C lam ≤ (C i j) ^ 2 := by
  rw [coerciveConst]
  refine Finset.min'_le _ _ (Finset.mem_insert_of_mem ?_)
  refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
  simp [hij]

theorem coerciveConst_le_lam_sq {m n : ℕ} (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    coerciveConst Ω C lam ≤ lam ^ 2 := by
  rw [coerciveConst]
  exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)

/-- Symmetry of the inner least-squares matrix $A(U)$ when $L_w$ is symmetric. -/
theorem innerSystemMatrix_isSymm {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.IsSymm)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    (innerSystemMatrix Ω C Lw lam lamW U).IsSymm := by
  ext a b
  have h1 : (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Uᵀ) *
      Matrix.diagonal (vec (cHat Ω C lam)) *
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ U))ᵀ =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Uᵀ) *
      Matrix.diagonal (vec (cHat Ω C lam)) *
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ U) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose,
      Matrix.transpose_one, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h2 : (Lw ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ =
      Lw ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, hLw]
  have hT : (innerSystemMatrix Ω C Lw lam lamW U)ᵀ =
      innerSystemMatrix Ω C Lw lam lamW U := by
    rw [innerSystemMatrix_def, Matrix.transpose_add, Matrix.transpose_add, h1,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_smul, h2]
  exact congrFun (congrFun hT a) b

/-- Uniform quadratic lower bound $w^T A(U) w \ge c_{\min} \|w\|_2^2$ on the Stiefel manifold. -/
theorem innerSystemMatrix_quadForm_ge {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.PosSemidef)
    {lam lamW : ℝ} (hlamW : 0 ≤ lamW)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) (W : Matrix (Fin r) (Fin n) ℝ) :
    coerciveConst Ω C lam * (vec W ⬝ᵥ vec W) ≤
      vec W ⬝ᵥ (innerSystemMatrix Ω C Lw lam lamW U *ᵥ vec W) := by
  have hLwSymm : Lw.IsSymm := by
    ext i j
    exact congrFun (congrFun hLw.1 i) j
  rw [innerSystemMatrix_mulVec_vec Ω C hLwSymm, dotProduct_vec, dotProduct_vec,
    frobInner_def, ← frobNormSq_def]
  have hUW :
      frobInner W (Uᵀ * (cHat Ω C lam ⊙ (U * W))) =
        frobInner (U * W) (cHat Ω C lam ⊙ (U * W)) := by
    rw [frobInner_eq_trace_transpose_mul, frobInner_eq_trace_transpose_mul,
      Matrix.transpose_mul, Matrix.mul_assoc]
  have hExp :
      frobInner W (Uᵀ * (cHat Ω C lam ⊙ (U * W)) + (lam ^ 2) • W + lamW • (W * Lw)) =
        frobInner (U * W) (cHat Ω C lam ⊙ (U * W)) +
          lam ^ 2 * frobNormSq W +
          lamW * dirichletSeminormSq Lw Wᵀ := by
    simp only [frobInner_def, frobNormSq_def, dirichletSeminormSq_def, trace, diag,
      transpose_transpose, Finset.mul_sum]
    have hsplit :
        (∑ k : Fin r, ∑ j : Fin n,
            W k j * ((Uᵀ * (cHat Ω C lam ⊙ (U * W))) k j + lam ^ 2 * W k j +
              lamW * (W * Lw) k j)) =
          (∑ k : Fin r, ∑ j : Fin n, W k j * (Uᵀ * (cHat Ω C lam ⊙ (U * W))) k j) +
            (∑ k : Fin r, ∑ j : Fin n, lam ^ 2 * (W k j * W k j)) +
            ∑ k : Fin r, ∑ j : Fin n, lamW * ((W * Lw) k j * Wᵀ j k) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·)
        (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          ring)) ?_
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change W k j * (lamW * (W * Lw) k j) = lamW * ((W * Lw) k j * W k j)
      ring
    refine hsplit.trans ?_
    rw [← frobInner_def, hUW]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (∑ j : Fin n, lamW * ((W * Lw) k j * Wᵀ j k)) = lamW * (W * Lw * Wᵀ) k k
    rw [Matrix.mul_apply, Finset.mul_sum]
  rw [hExp, ← frobNormSq_mul_eq_of_isStiefel hU W]
  have hGraphNonneg : 0 ≤ lamW * dirichletSeminormSq Lw Wᵀ :=
    mul_nonneg hlamW (dirichletSeminormSq_nonneg hLw Wᵀ)
  have hDataBound :
      coerciveConst Ω C lam * frobNormSq (U * W) ≤
        frobInner (U * W) (cHat Ω C lam ⊙ (U * W)) + lam ^ 2 * frobNormSq (U * W) := by
    simp only [frobNormSq_def, frobInner_def, hadamard_apply, cHat_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : (i, j) ∈ Ω
    · simp only [hij, ↓reduceIte]
      have hc : coerciveConst Ω C lam ≤ (C i j) ^ 2 := coerciveConst_le_sq_of_mem C lam hij
      have hsq : 0 ≤ (U * W) i j * (U * W) i j := mul_self_nonneg _
      nlinarith
    · simp only [hij, ↓reduceIte]
      have hc : coerciveConst Ω C lam ≤ lam ^ 2 := coerciveConst_le_lam_sq Ω C lam
      have hsq : 0 ≤ (U * W) i j * (U * W) i j := mul_self_nonneg _
      nlinarith
  linarith

/-- Positive definiteness of $A(U)$ for every $U \in \mathrm{St}(m, r)$ when $\lambda > 0$,
$\lambda_w \ge 0$, $L_w \succeq 0$, and $C_{ij} > 0$ on $\Omega$. -/
theorem innerSystemMatrix_posDef {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : ConfidenceSupport Ω C)
    {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.PosSemidef)
    {lam lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    (innerSystemMatrix Ω C Lw lam lamW U).PosDef := by
  have hLwSymm : Lw.IsSymm := by
    ext i j
    exact congrFun (congrFun hLw.1 i) j
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext a b
    exact congrFun (congrFun (innerSystemMatrix_isSymm Ω C hLwSymm lam lamW U) a) b
  · let w : Fin n × Fin r → ℝ := fun p ↦ x p
    let W : Matrix (Fin r) (Fin n) ℝ := unvec w
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hx
      ext p
      exact congrFun h0 p
    have hw_pos : 0 < w ⬝ᵥ w := by
      have hnonneg : 0 ≤ w ⬝ᵥ w :=
        Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (w p)
      refine lt_of_le_of_ne hnonneg ?_
      intro heq
      apply hw_ne
      ext p
      have hp : w p * w p = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ mul_self_nonneg (w q)).mp heq.symm p
          (Finset.mem_univ p)
      exact mul_self_eq_zero.mp hp
    have hbound := innerSystemMatrix_quadForm_ge Ω C hLw (lam := lam) hlamW hU W
    rw [vec_unvec] at hbound
    have hc : 0 < coerciveConst Ω C lam := coerciveConst_pos Ω hC hlam
    have hpos : 0 < w ⬝ᵥ (innerSystemMatrix Ω C Lw lam lamW U *ᵥ w) :=
      lt_of_lt_of_le (mul_pos hc hw_pos) hbound
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hsum :
        (∑ i : Fin n × Fin r, x.sum fun j xj ↦
          star (x i) * innerSystemMatrix Ω C Lw lam lamW U i j * xj) =
        w ⬝ᵥ (innerSystemMatrix Ω C Lw lam lamW U *ᵥ w) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum, mul_assoc, w]
    rw [hsum]
    exact hpos

theorem isUnit_innerSystemMatrix_of_posDef {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (hPos : (innerSystemMatrix Ω C Lw lam lamW U).PosDef) :
    IsUnit (innerSystemMatrix Ω C Lw lam lamW U) :=
  hPos.isUnit

/-- Closed-form optimal right factor $W_U = \mathrm{unvec}(A(U)^{-1} b(U))$ minimizing
$W \mapsto h(U, W)$. -/
noncomputable def optRightFactor {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin r) (Fin n) ℝ :=
  unvec ((innerSystemMatrix Ω C Lw lam lamW U)⁻¹ *ᵥ innerSystemRhs Ω C M U)

theorem optRightFactor_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    optRightFactor Ω C M Lw lam lamW U =
      unvec ((innerSystemMatrix Ω C Lw lam lamW U)⁻¹ *ᵥ innerSystemRhs Ω C M U) := rfl

theorem innerSystemMatrix_mulVec_vec_optRightFactor {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (hUnit : IsUnit (innerSystemMatrix Ω C Lw lam lamW U)) :
    innerSystemMatrix Ω C Lw lam lamW U *ᵥ vec (optRightFactor Ω C M Lw lam lamW U) =
      innerSystemRhs Ω C M U := by
  rw [optRightFactor_def, vec_unvec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit),
    Matrix.one_mulVec]

/-- First-order optimality equation $\nabla_W h(U, W_U) = 0$:
$U^T (\hat{C} \odot (U W_U) - C^{(2)} \odot M_\Omega) + \lambda^2 W_U + \lambda_w W_U L_w = 0$. -/
theorem optRightFactor_matrix_eq {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.IsSymm)
    (lam lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (hUnit : IsUnit (innerSystemMatrix Ω C Lw lam lamW U)) :
    Uᵀ * (cHat Ω C lam ⊙ (U * optRightFactor Ω C M Lw lam lamW U) -
        (C ⊙ C) ⊙ projOmega Ω M) +
      (lam ^ 2) • optRightFactor Ω C M Lw lam lamW U +
      lamW • (optRightFactor Ω C M Lw lam lamW U * Lw) = 0 := by
  have hvec := innerSystemMatrix_mulVec_vec_optRightFactor Ω C M Lw lam lamW U hUnit
  rw [innerSystemMatrix_mulVec_vec Ω C hLw, innerSystemRhs_def] at hvec
  have hmat :
      Uᵀ * (cHat Ω C lam ⊙ (U * optRightFactor Ω C M Lw lam lamW U)) +
        (lam ^ 2) • optRightFactor Ω C M Lw lam lamW U +
        lamW • (optRightFactor Ω C M Lw lam lamW U * Lw) =
      Uᵀ * ((C ⊙ C) ⊙ projOmega Ω M) := by
    have h1 := congrArg unvec hvec
    rwa [unvec_vec, unvec_vec] at h1
  rw [Matrix.mul_sub, ← hmat]
  abel

/-- Exact quadratic excess identity around $W_U$:
$h(U, W) - h(U, W_U) = \frac{1}{2} \mathrm{vec}(W - W_U)^T A(U) \mathrm{vec}(W - W_U)$. -/
theorem stiefelObjective_sub_optRightFactor {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.IsSymm)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (hUnit : IsUnit (innerSystemMatrix Ω C Lw lam lamW U))
    (W : Matrix (Fin r) (Fin n) ℝ) :
    stiefelObjective Ω C M Lu Lw lam lamU lamW U W -
      stiefelObjective Ω C M Lu Lw lam lamU lamW U (optRightFactor Ω C M Lw lam lamW U) =
      (1 / 2) * (vec (W - optRightFactor Ω C M Lw lam lamW U) ⬝ᵥ
        (innerSystemMatrix Ω C Lw lam lamW U *ᵥ
          vec (W - optRightFactor Ω C M Lw lam lamW U))) := by
  set A := innerSystemMatrix Ω C Lw lam lamW U
  set b := innerSystemRhs Ω C M U
  set W₀ := optRightFactor Ω C M Lw lam lamW U
  have hSymm : A.IsSymm := innerSystemMatrix_isSymm Ω C hLw lam lamW U
  have hAW₀ : A *ᵥ vec W₀ = b :=
    innerSystemMatrix_mulVec_vec_optRightFactor Ω C M Lw lam lamW U hUnit
  rw [stiefelObjective_eq_quadForm Ω C M Lu hLw, stiefelObjective_eq_quadForm Ω C M Lu hLw]
  have hCross : vec W₀ ⬝ᵥ (A *ᵥ vec W) = vec W ⬝ᵥ (A *ᵥ vec W₀) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm]
  have hExpand :
      vec (W - W₀) ⬝ᵥ (A *ᵥ vec (W - W₀)) =
        vec W ⬝ᵥ (A *ᵥ vec W) - 2 * ((vec W - vec W₀) ⬝ᵥ b) - vec W₀ ⬝ᵥ (A *ᵥ vec W₀) := by
    rw [vec_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hCross, hAW₀, sub_dotProduct]
    ring
  dsimp only [A, b, W₀] at hExpand hAW₀ ⊢
  rw [hExpand, hAW₀, sub_dotProduct, dotProduct_comm (innerSystemRhs Ω C M U)
    (vec (optRightFactor Ω C M Lw lam lamW U)), dotProduct_comm (innerSystemRhs Ω C M U) (vec W)]
  ring

/-- Global optimality of $W_U$: $h(U, W_U) \le h(U, W)$ for all $W \in \mathbb{R}^{r \times n}$. -/
theorem optRightFactor_isGlobalMin {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : ConfidenceSupport Ω C) (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.PosSemidef)
    {lam lamU lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (W : Matrix (Fin r) (Fin n) ℝ) :
    fullObjective Ω C M Lu Lw lam lamU lamW U (optRightFactor Ω C M Lw lam lamW U) ≤
      fullObjective Ω C M Lu Lw lam lamU lamW U W := by
  have hLwSymm : Lw.IsSymm := by
    ext i j
    exact congrFun (congrFun hLw.1 i) j
  have hPos := innerSystemMatrix_posDef Ω hC hLw hlam hlamW hU
  rw [fullObjective_eq_stiefelObjective Ω hC.2 M Lu Lw lam lamU lamW hU,
    fullObjective_eq_stiefelObjective Ω hC.2 M Lu Lw lam lamU lamW hU]
  have hdiff := stiefelObjective_sub_optRightFactor Ω C M Lu hLwSymm lam lamU lamW U hPos.isUnit W
  have hquad :
      0 ≤ vec (W - optRightFactor Ω C M Lw lam lamW U) ⬝ᵥ
        (innerSystemMatrix Ω C Lw lam lamW U *ᵥ
          vec (W - optRightFactor Ω C M Lw lam lamW U)) := by
    have hb := innerSystemMatrix_quadForm_ge Ω C hLw (lam := lam) hlamW hU
      (W - optRightFactor Ω C M Lw lam lamW U)
    have hc : 0 ≤ coerciveConst Ω C lam *
        (vec (W - optRightFactor Ω C M Lw lam lamW U) ⬝ᵥ
          vec (W - optRightFactor Ω C M Lw lam lamW U)) :=
      mul_nonneg (le_of_lt (coerciveConst_pos Ω hC hlam))
        (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _)
    linarith
  linarith

/-- Uniqueness of the global minimizer $W_U$ of $W \mapsto h(U, W)$. -/
theorem optRightFactor_unique_min {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : ConfidenceSupport Ω C) (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.PosSemidef)
    {lam lamU lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (W : Matrix (Fin r) (Fin n) ℝ) :
    fullObjective Ω C M Lu Lw lam lamU lamW U W =
        fullObjective Ω C M Lu Lw lam lamU lamW U (optRightFactor Ω C M Lw lam lamW U) ↔
      W = optRightFactor Ω C M Lw lam lamW U := by
  constructor
  · intro heq
    have hLwSymm : Lw.IsSymm := by
      ext i j
      exact congrFun (congrFun hLw.1 i) j
    have hPos := innerSystemMatrix_posDef Ω hC hLw hlam hlamW hU
    rw [fullObjective_eq_stiefelObjective Ω hC.2 M Lu Lw lam lamU lamW hU,
      fullObjective_eq_stiefelObjective Ω hC.2 M Lu Lw lam lamU lamW hU] at heq
    have hdiff := stiefelObjective_sub_optRightFactor Ω C M Lu hLwSymm lam lamU lamW U hPos.isUnit W
    rw [heq, sub_self] at hdiff
    have hb := innerSystemMatrix_quadForm_ge Ω C hLw (lam := lam) hlamW hU
      (W - optRightFactor Ω C M Lw lam lamW U)
    have hc : 0 < coerciveConst Ω C lam := coerciveConst_pos Ω hC hlam
    have hnonneg :
        0 ≤ vec (W - optRightFactor Ω C M Lw lam lamW U) ⬝ᵥ
          vec (W - optRightFactor Ω C M Lw lam lamW U) :=
      Finset.sum_nonneg fun p _ ↦ mul_self_nonneg _
    have hzero :
        vec (W - optRightFactor Ω C M Lw lam lamW U) ⬝ᵥ
          vec (W - optRightFactor Ω C M Lw lam lamW U) = 0 := by
      nlinarith
    rw [dotProduct_vec, frobInner_def, ← frobNormSq_def, frobNormSq_eq_zero_iff, sub_eq_zero]
      at hzero
    exact hzero
  · rintro rfl
    rfl

end CoercivityAndMinimizer

section ReducedCostAndGrassmann

/-- Variable-projection reduced cost function $f(U) = h(U, W_U)$. -/
noncomputable def reducedCost {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) : ℝ :=
  fullObjective Ω C M Lu Lw lam lamU lamW U (optRightFactor Ω C M Lw lam lamW U)

theorem reducedCost_def {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) :
    reducedCost Ω C M Lu Lw lam lamU lamW U =
      fullObjective Ω C M Lu Lw lam lamU lamW U (optRightFactor Ω C M Lw lam lamW U) := rfl

/-- Grassmann Stiefel-representation formula (`eq:f-grassmann`) for $f(U)$ when $U^T U = I_r$. -/
theorem reducedCost_eq_fGrassmann {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    reducedCost Ω C M Lu Lw lam lamU lamW U =
      (1 / 2) * omegaNormSq Ω (C ⊙ (U * optRightFactor Ω C M Lw lam lamW U - M)) +
        (lam ^ 2 / 2) * (frobNormSq (optRightFactor Ω C M Lw lam lamW U) -
          omegaNormSq Ω (U * optRightFactor Ω C M Lw lam lamW U)) +
        (lamU / 2) * dirichletSeminormSq Lu U +
        (lamW / 2) * dirichletSeminormSq Lw (optRightFactor Ω C M Lw lam lamW U)ᵀ := by
  rw [reducedCost_def, fullObjective_def, omegaComplNormSq_mul_eq_of_isStiefel Ω hU]

/-- Envelope value identity $f(U) = c(U) - \frac{1}{2} b(U)^T \mathrm{vec}(W_U)$. -/
theorem reducedCost_eq_half_value {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : ∀ p ∉ Ω, C p.1 p.2 = 0)
    (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.IsSymm)
    (lam lamU lamW : ℝ)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (hUnit : IsUnit (innerSystemMatrix Ω C Lw lam lamW U)) :
    reducedCost Ω C M Lu Lw lam lamU lamW U =
      innerConstant Ω C M Lu lamU U -
        (1 / 2) * (innerSystemRhs Ω C M U ⬝ᵥ vec (optRightFactor Ω C M Lw lam lamW U)) := by
  rw [reducedCost_def, fullObjective_eq_stiefelObjective Ω hC M Lu Lw lam lamU lamW hU,
    stiefelObjective_eq_quadForm Ω C M Lu hLw,
    innerSystemMatrix_mulVec_vec_optRightFactor Ω C M Lw lam lamW U hUnit,
    dotProduct_comm (vec (optRightFactor Ω C M Lw lam lamW U)) (innerSystemRhs Ω C M U)]
  ring

private theorem orth_mul_transpose_self {r : ℕ} (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    (Q : Matrix (Fin r) (Fin r) ℝ) * (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 := by
  have hQ : (Q : Matrix (Fin r) (Fin r) ℝ) * star (Q : Matrix (Fin r) (Fin r) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp Q.2
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hQ

private theorem orth_transpose_mul_self {r : ℕ} (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * (Q : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  have hQ : star (Q : Matrix (Fin r) (Fin r) ℝ) * (Q : Matrix (Fin r) (Fin r) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp Q.2
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hQ

/-- Orthogonal right action preserves the full GR-RTRMC objective:
$h(U Q, Q^T W) = h(U, W)$ for every $Q \in O(r)$. -/
theorem fullObjective_mul_orth {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin r) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    fullObjective Ω C M Lu Lw lam lamU lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ))
        ((Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * W) =
      fullObjective Ω C M Lu Lw lam lamU lamW U W := by
  have hQ := orth_mul_transpose_self Q
  have hUW :
      (U * (Q : Matrix (Fin r) (Fin r) ℝ)) * ((Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * W) =
        U * W := by
    rw [Matrix.mul_assoc U, ← Matrix.mul_assoc (Q : Matrix (Fin r) (Fin r) ℝ), hQ,
      Matrix.one_mul]
  have hLu :
      dirichletSeminormSq Lu (U * (Q : Matrix (Fin r) (Fin r) ℝ)) =
        dirichletSeminormSq Lu U := by
    simp only [dirichletSeminormSq_def, Matrix.transpose_mul]
    calc
      ((Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * Uᵀ * Lu * (U * (Q : Matrix (Fin r) (Fin r) ℝ))).trace
        = ((Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * (Uᵀ * Lu * U *
            (Q : Matrix (Fin r) (Fin r) ℝ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Uᵀ * Lu * U * (Q : Matrix (Fin r) (Fin r) ℝ)) *
            (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ).trace := by
          rw [Matrix.trace_mul_comm]
      _ = (Uᵀ * Lu * U).trace := by
          rw [Matrix.mul_assoc (Uᵀ * Lu * U), hQ, Matrix.mul_one]
  have hLw :
      dirichletSeminormSq Lw ((Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * W)ᵀ =
        dirichletSeminormSq Lw Wᵀ := by
    simp only [dirichletSeminormSq_def, Matrix.transpose_mul, transpose_transpose]
    calc
      ((Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * W * Lw * (Wᵀ * (Q : Matrix (Fin r) (Fin r) ℝ))).trace
        = ((Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * (W * Lw * Wᵀ *
            (Q : Matrix (Fin r) (Fin r) ℝ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((W * Lw * Wᵀ * (Q : Matrix (Fin r) (Fin r) ℝ)) *
            (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ).trace := by
          rw [Matrix.trace_mul_comm]
      _ = (W * Lw * Wᵀ).trace := by
          rw [Matrix.mul_assoc (W * Lw * Wᵀ), hQ, Matrix.mul_one]
  rw [fullObjective_def, fullObjective_def, hUW, hLu, hLw]

/-- Orthogonal equivariance of the optimal right factor: $W_{UQ} = Q^T W_U$ for $Q \in O(r)$. -/
theorem optRightFactor_mul_orth {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : ConfidenceSupport Ω C) (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.PosSemidef)
    {lam lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    optRightFactor Ω C M Lw lam lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ)) =
      (Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * optRightFactor Ω C M Lw lam lamW U := by
  have hQtQ := orth_transpose_mul_self Q
  have hUQ :
      (U * (Q : Matrix (Fin r) (Fin r) ℝ))ᵀ * (U * (Q : Matrix (Fin r) (Fin r) ℝ)) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul,
      hQtQ]
  symm
  rw [← optRightFactor_unique_min Ω hC M Lu hLw hlam (lamU := 0) hlamW hUQ]
  refine le_antisymm ?_ (optRightFactor_isGlobalMin Ω hC M Lu hLw hlam (lamU := 0) hlamW hUQ _)
  calc
    fullObjective Ω C M Lu Lw lam 0 lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ))
        ((Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * optRightFactor Ω C M Lw lam lamW U)
      = fullObjective Ω C M Lu Lw lam 0 lamW U (optRightFactor Ω C M Lw lam lamW U) :=
        fullObjective_mul_orth Ω C M Lu Lw lam 0 lamW U _ Q
    _ ≤ fullObjective Ω C M Lu Lw lam 0 lamW U
          ((Q : Matrix (Fin r) (Fin r) ℝ) *
            optRightFactor Ω C M Lw lam lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ))) :=
        optRightFactor_isGlobalMin Ω hC M Lu hLw hlam (lamU := 0) hlamW hU _
    _ = fullObjective Ω C M Lu Lw lam 0 lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ))
          ((Q : Matrix (Fin r) (Fin r) ℝ)ᵀ * ((Q : Matrix (Fin r) (Fin r) ℝ) *
            optRightFactor Ω C M Lw lam lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ)))) :=
        (fullObjective_mul_orth Ω C M Lu Lw lam 0 lamW U _ Q).symm
    _ = fullObjective Ω C M Lu Lw lam 0 lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ))
          (optRightFactor Ω C M Lw lam lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ))) := by
        rw [← Matrix.mul_assoc, hQtQ, Matrix.one_mul]

/-- Invariance of the reconstructed low-rank matrix under $O(r)$ basis changes:
$(U Q) W_{UQ} = U W_U$. -/
theorem product_optRightFactor_mul_orth {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : ConfidenceSupport Ω C) (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.PosSemidef)
    {lam lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    (U * (Q : Matrix (Fin r) (Fin r) ℝ)) *
        optRightFactor Ω C M Lw lam lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ)) =
      U * optRightFactor Ω C M Lw lam lamW U := by
  have hQ := orth_mul_transpose_self Q
  rw [optRightFactor_mul_orth Ω hC M Lu hLw hlam hlamW hU Q, Matrix.mul_assoc U,
    ← Matrix.mul_assoc (Q : Matrix (Fin r) (Fin r) ℝ), hQ, Matrix.one_mul]

/-- Orthogonal invariance of the reduced cost on the Stiefel manifold: $f(U Q) = f(U)$ for
$Q \in O(r)$. -/
theorem reducedCost_mul_orth {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : ConfidenceSupport Ω C) (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.PosSemidef)
    {lam lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW)
    (lamU : ℝ) {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    reducedCost Ω C M Lu Lw lam lamU lamW (U * (Q : Matrix (Fin r) (Fin r) ℝ)) =
      reducedCost Ω C M Lu Lw lam lamU lamW U := by
  rw [reducedCost_def, reducedCost_def,
    optRightFactor_mul_orth Ω hC M Lu hLw hlam hlamW hU Q]
  exact fullObjective_mul_orth Ω C M Lu Lw lam lamU lamW U _ Q

/-- Equivalence between matrix Stiefel elements $\{U \in \mathbb{R}^{m \times r} : U^T U = I_r\}$
and `TauCeti.stiefel (EuclideanSpace ℝ (Fin m)) r`. -/
noncomputable def stiefelMatrixEquiv (m r : ℕ) :
    {U : Matrix (Fin m) (Fin r) ℝ // Uᵀ * U = 1} ≃
      TauCeti.stiefel (EuclideanSpace ℝ (Fin m)) r where
  toFun U := ⟨fun k ↦ WithLp.toLp 2 (fun i : Fin m ↦ U.1 i k), by
    rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite]
    intro k l
    have hkl : (U.1ᵀ * U.1) k l = (1 : Matrix (Fin r) (Fin r) ℝ) k l :=
      congrFun (congrFun U.2 k) l
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.mul_apply, Matrix.one_apply] at hkl ⊢
    simpa [mul_comm] using hkl⟩
  invFun v := ⟨Matrix.of fun i k ↦ (v.1 k).ofLp i, by
    ext k l
    have hv := orthonormal_iff_ite.mp (TauCeti.mem_stiefel_iff.mp v.2) k l
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at hv ⊢
    simpa [mul_comm] using hv⟩
  left_inv U := by
    ext i k
    rfl
  right_inv v := Subtype.ext (funext fun _ ↦ rfl)

/-- Column space of a matrix $U \in \mathbb{R}^{m \times r}$ as a submodule of $\mathbb{R}^m$. -/
def colSubmodule {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) : Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ (Set.range fun k : Fin r ↦ fun i : Fin m ↦ U i k)

theorem colSubmodule_def {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) :
    colSubmodule U = Submodule.span ℝ (Set.range fun k : Fin r ↦ fun i : Fin m ↦ U i k) := rfl

theorem mem_colSubmodule_iff {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) (x : Fin m → ℝ) :
    x ∈ colSubmodule U ↔ ∃ c : Fin r → ℝ, U *ᵥ c = x := by
  rw [colSubmodule_def, Finsupp.mem_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun k ↦ c k, ?_⟩
    ext i
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rintro ⟨c, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm c, ?_⟩
    ext i
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl

theorem colSubmodule_mul_orth {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    colSubmodule (U * (Q : Matrix (Fin r) (Fin r) ℝ)) = colSubmodule U := by
  have hQ := orth_mul_transpose_self Q
  ext x
  rw [mem_colSubmodule_iff, mem_colSubmodule_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨(Q : Matrix (Fin r) (Fin r) ℝ) *ᵥ c, by rw [Matrix.mulVec_mulVec]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨(Q : Matrix (Fin r) (Fin r) ℝ)ᵀ *ᵥ c, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ, Matrix.mul_one]

/-- Any two orthonormal bases $U_1, U_2 \in \mathrm{St}(m, r)$ spanning the same subspace differ
by an orthogonal matrix $Q = U_1^T U_2 \in O(r)$ with $U_2 = U_1 Q$. -/
theorem exists_orth_of_colSubmodule_eq {m r : ℕ}
    {U₁ U₂ : Matrix (Fin m) (Fin r) ℝ} (hU₁ : U₁ᵀ * U₁ = 1) (hU₂ : U₂ᵀ * U₂ = 1)
    (hSpan : colSubmodule U₁ = colSubmodule U₂) :
    ∃ Q : Matrix.orthogonalGroup (Fin r) ℝ, U₂ = U₁ * (Q : Matrix (Fin r) (Fin r) ℝ) := by
  have hCols : ∀ k : Fin r, ∃ c : Fin r → ℝ, U₁ *ᵥ c = fun i ↦ U₂ i k := by
    intro k
    have hk : (fun i ↦ U₂ i k) ∈ colSubmodule U₂ :=
      Submodule.subset_span ⟨k, rfl⟩
    rw [← hSpan, mem_colSubmodule_iff] at hk
    exact hk
  choose C hC using hCols
  let Cmat : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun j k ↦ C k j
  have hU₂Eq : U₂ = U₁ * Cmat := by
    ext i k
    have hCk := congrFun (hC k) i
    simpa [Cmat, Matrix.mul_apply, mulVec, dotProduct] using hCk.symm
  have hQEq : U₁ᵀ * U₂ = Cmat := by
    rw [hU₂Eq, ← Matrix.mul_assoc, hU₁, Matrix.one_mul]
  have hOrth : (U₁ᵀ * U₂) ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    calc
      (U₁ᵀ * U₂)ᵀ * (U₁ᵀ * U₂)
        = U₂ᵀ * (U₁ * (U₁ᵀ * U₂)) := by
          rw [Matrix.transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = U₂ᵀ * (U₁ * Cmat) := by rw [hQEq]
      _ = U₂ᵀ * U₂ := by rw [← hU₂Eq]
      _ = 1 := hU₂
  let Q : Matrix.orthogonalGroup (Fin r) ℝ := ⟨U₁ᵀ * U₂, hOrth⟩
  refine ⟨Q, ?_⟩
  change U₂ = U₁ * (U₁ᵀ * U₂)
  rw [hQEq, hU₂Eq]

/-- Every $r$-dimensional subspace $V \in \mathrm{Gr}(m, r)$ admits an orthonormal basis
$U \in \mathrm{St}(m, r)$ spanning $V$. -/
theorem exists_stiefel_colSubmodule_eq {m r : ℕ} (V : TauCeti.finiteGrassmannian ℝ r m) :
    ∃ U : {U : Matrix (Fin m) (Fin r) ℝ // Uᵀ * U = 1}, colSubmodule U.1 = V.1 := by
  let e : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := V.1.map e.toLinearMap
  have hdim : Module.finrank ℝ W = r := by
    rw [LinearEquiv.finrank_map_eq]
    exact V.2
  have hb' : Nonempty (OrthonormalBasis (Fin r) ℝ W) :=
    ⟨(stdOrthonormalBasis ℝ W).reindex (Fintype.equivOfCardEq (by simp [hdim]))⟩
  rcases hb' with ⟨b'⟩
  let U : Matrix (Fin m) (Fin r) ℝ :=
    Matrix.of fun i k ↦ (b' k : EuclideanSpace ℝ (Fin m)).ofLp i
  have hU : Uᵀ * U = 1 := by
    ext k l
    have hkl := orthonormal_iff_ite.mp b'.orthonormal k l
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct] at hkl
    simp only [Matrix.mul_apply, U, Matrix.of_apply, Matrix.one_apply] at hkl ⊢
    simpa [mul_comm] using hkl
  refine ⟨⟨U, hU⟩, ?_⟩
  have hSpanW :
      Submodule.span ℝ (Set.range fun k : Fin r ↦ (b' k : EuclideanSpace ℝ (Fin m))) = W := by
    have h1 := congrArg (Submodule.map W.subtype) b'.toBasis.span_eq
    rw [Submodule.map_span, ← Set.range_comp] at h1
    simpa [Function.comp_def] using h1
  ext x
  constructor
  · intro hx
    rw [mem_colSubmodule_iff] at hx
    rcases hx with ⟨c, rfl⟩
    have hsum : (U *ᵥ c) = ∑ k : Fin r, c k • (fun i ↦ U i k) := by
      ext i
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hsum]
    refine Submodule.sum_mem V.1 fun k _ ↦ Submodule.smul_mem V.1 (c k) ?_
    have hk : (b' k : EuclideanSpace ℝ (Fin m)) ∈ W := (b' k).2
    rcases Submodule.mem_map.mp hk with ⟨y, hyV, hyEq⟩
    have hyx : y = fun i ↦ U i k := by
      ext i
      have := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) hyEq
      simpa [U, e] using this
    rwa [← hyx]
  · intro hxV
    have hexW : e x ∈ W := Submodule.mem_map.mpr ⟨x, hxV, rfl⟩
    rw [← hSpanW, Finsupp.mem_span_range_iff_exists_finsupp] at hexW
    rcases hexW with ⟨c, hc⟩
    rw [colSubmodule_def, Finsupp.mem_span_range_iff_exists_finsupp]
    refine ⟨c, ?_⟩
    ext i
    have hci := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) hc
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hci
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simpa [U, e] using hci

/-- Well-defined variable-projection objective descended to `TauCeti.finiteGrassmannian ℝ r m`. -/
noncomputable def grassmannReducedCost {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam lamU lamW : ℝ) (V : TauCeti.finiteGrassmannian ℝ r m) : ℝ :=
  reducedCost Ω C M Lu Lw lam lamU lamW (exists_stiefel_colSubmodule_eq V).choose.1

/-- Independence of representative: for every $U \in \mathrm{St}(m, r)$, evaluating
`grassmannReducedCost` at $\mathrm{col}(U) \in \mathrm{Gr}(m, r)$ recovers `reducedCost U`. -/
theorem grassmannReducedCost_eq_reducedCost {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    {C : Matrix (Fin m) (Fin n) ℝ} (hC : ConfidenceSupport Ω C) (M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) {Lw : Matrix (Fin n) (Fin n) ℝ} (hLw : Lw.PosSemidef)
    {lam lamW : ℝ} (hlam : 0 < lam) (hlamW : 0 ≤ lamW)
    (lamU : ℝ) (V : TauCeti.finiteGrassmannian ℝ r m)
    {U : Matrix (Fin m) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hSpan : colSubmodule U = V.1) :
    grassmannReducedCost Ω C M Lu Lw lam lamU lamW V =
      reducedCost Ω C M Lu Lw lam lamU lamW U := by
  let U₀ := (exists_stiefel_colSubmodule_eq V).choose
  have hSpan₀ : colSubmodule U₀.1 = colSubmodule U :=
    (exists_stiefel_colSubmodule_eq V).choose_spec.trans hSpan.symm
  rcases exists_orth_of_colSubmodule_eq U₀.2 hU hSpan₀ with ⟨Q, hUQ⟩
  change reducedCost Ω C M Lu Lw lam lamU lamW U₀.1 = reducedCost Ω C M Lu Lw lam lamU lamW U
  rw [hUQ]
  exact (reducedCost_mul_orth Ω hC M Lu hLw hlam hlamW lamU U₀.2 Q).symm

end ReducedCostAndGrassmann

section GeneralLinearCaseAndCounterexample

/-- When $\lambda_u = \lambda_w = 0$, the full objective is invariant under all invertible
transformations $G \in \mathrm{GL}(r)$: $h(U G, G^{-1} W) = h(U, W)$. -/
theorem fullObjective_mul_gl_of_zero_reg {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) (W : Matrix (Fin r) (Fin n) ℝ)
    (G : Matrix.GeneralLinearGroup (Fin r) ℝ) :
    fullObjective Ω C M Lu Lw lam 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ))
        (((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) * W) =
      fullObjective Ω C M Lu Lw lam 0 0 U W := by
  have hG :
      (G : Matrix (Fin r) (Fin r) ℝ) *
        ((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) = 1 :=
    Units.mul_inv G
  have hUW :
      (U * (G : Matrix (Fin r) (Fin r) ℝ)) *
          (((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) * W) =
        U * W := by
    rw [Matrix.mul_assoc U, ← Matrix.mul_assoc (G : Matrix (Fin r) (Fin r) ℝ), hG,
      Matrix.one_mul]
  simp only [fullObjective_def, zero_div, zero_mul, add_zero]
  rw [hUW]

/-- When $\lambda_u = \lambda_w = 0$ (for any $\lambda \in \mathbb{R}$), global minimality for
the full objective $h(U, W)$ is $\mathrm{GL}(r)$-equivariant: if $W_U$ minimizes $h(U, \cdot)$,
then $G^{-1} W_U$ minimizes $h(U G, \cdot)$. -/
theorem isGlobalMin_fullObjective_mul_gl_of_zero_reg {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ)
    (Lu : Matrix (Fin m) (Fin m) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (U : Matrix (Fin m) (Fin r) ℝ) (W_U : Matrix (Fin r) (Fin n) ℝ)
    (G : Matrix.GeneralLinearGroup (Fin r) ℝ)
    (hMin : ∀ W : Matrix (Fin r) (Fin n) ℝ,
      fullObjective Ω C M Lu Lw lam 0 0 U W_U ≤ fullObjective Ω C M Lu Lw lam 0 0 U W) :
    ∀ W : Matrix (Fin r) (Fin n) ℝ,
      fullObjective Ω C M Lu Lw lam 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ))
          (((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) * W_U) ≤
        fullObjective Ω C M Lu Lw lam 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ)) W := by
  intro W
  rw [fullObjective_mul_gl_of_zero_reg]
  have hGW :
      fullObjective Ω C M Lu Lw lam 0 0 U ((G : Matrix (Fin r) (Fin r) ℝ) * W) =
        fullObjective Ω C M Lu Lw lam 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ)) W := by
    have h := fullObjective_mul_gl_of_zero_reg Ω C M Lu Lw lam U
      ((G : Matrix (Fin r) (Fin r) ℝ) * W) G
    have hinv :
        ((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
          ((G : Matrix (Fin r) (Fin r) ℝ) * W) = W := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [hinv] at h
    exact h.symm
  rw [← hGW]
  exact hMin ((G : Matrix (Fin r) (Fin r) ℝ) * W)

/-- Unregularized ($\lambda = \lambda_u = \lambda_w = 0$) equivariance of the Stiefel-reformed
formula `optRightFactor` under arbitrary invertible $G \in \mathrm{GL}(r)$:
$W_{UG} = G^{-1} W_U$. -/
theorem optRightFactor_mul_gl_of_zero_reg {m n r : ℕ}
    (Ω : Set (Fin m × Fin n)) [DecidablePred (· ∈ Ω)]
    (C M : Matrix (Fin m) (Fin n) ℝ) (Lw : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin r) ℝ) (G : Matrix.GeneralLinearGroup (Fin r) ℝ)
    (hUnitU : IsUnit (innerSystemMatrix Ω C Lw 0 0 U))
    (hUnitG : IsUnit (innerSystemMatrix Ω C Lw 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ)))) :
    optRightFactor Ω C M Lw 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ)) =
      ((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
        optRightFactor Ω C M Lw 0 0 U := by
  have hAG_eq :
      innerSystemMatrix Ω C Lw 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ)) =
        innerSystemMatrix Ω C 0 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ)) := by
    simp [innerSystemMatrix_def]
  have hAU_eq :
      innerSystemMatrix Ω C Lw 0 0 U = innerSystemMatrix Ω C 0 0 0 U := by
    simp [innerSystemMatrix_def]
  have hOptEq :
      optRightFactor Ω C M Lw 0 0 U = optRightFactor Ω C M 0 0 0 U := by
    simp [optRightFactor_def, hAU_eq]
  have hUnitU0 : IsUnit (innerSystemMatrix Ω C 0 0 0 U) := by
    rwa [← hAU_eq]
  have hEq :
      innerSystemMatrix Ω C Lw 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ)) *ᵥ
          vec (((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
            optRightFactor Ω C M Lw 0 0 U) =
        innerSystemRhs Ω C M (U * (G : Matrix (Fin r) (Fin r) ℝ)) := by
    have hG :
        (G : Matrix (Fin r) (Fin r) ℝ) *
          ((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) = 1 :=
      Units.mul_inv G
    have hProd :
        (U * (G : Matrix (Fin r) (Fin r) ℝ)) *
            (((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
              optRightFactor Ω C M Lw 0 0 U) =
          U * optRightFactor Ω C M Lw 0 0 U := by
      rw [Matrix.mul_assoc U, ← Matrix.mul_assoc (G : Matrix (Fin r) (Fin r) ℝ), hG,
        Matrix.one_mul]
    rw [hAG_eq, innerSystemMatrix_mulVec_vec Ω C (Lw := 0) Matrix.isSymm_zero, hProd]
    have hOptU := optRightFactor_matrix_eq Ω C M (Lw := 0) Matrix.isSymm_zero 0 0 U hUnitU0
    rw [← hOptEq] at hOptU
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, add_zero]
      at hOptU ⊢
    have hU' :
        Uᵀ * (cHat Ω C 0 ⊙ (U * optRightFactor Ω C M Lw 0 0 U)) =
          Uᵀ * ((C ⊙ C) ⊙ projOmega Ω M) := by
      rw [Matrix.mul_sub, sub_eq_zero] at hOptU
      exact hOptU
    rw [innerSystemRhs_def]
    congr 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc (G : Matrix (Fin r) (Fin r) ℝ)ᵀ,
      hU', Matrix.mul_assoc]
  have hSol := innerSystemMatrix_mulVec_vec_optRightFactor Ω C M Lw 0 0
    (U * (G : Matrix (Fin r) (Fin r) ℝ)) hUnitG
  set AG := innerSystemMatrix Ω C Lw 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ))
  have hDetG : IsUnit AG.det := (Matrix.isUnit_iff_isUnit_det AG).mp hUnitG
  have hVecEq :
      vec (optRightFactor Ω C M Lw 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ))) =
        vec (((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
          optRightFactor Ω C M Lw 0 0 U) := by
    calc
      vec (optRightFactor Ω C M Lw 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ)))
        = AG⁻¹ *ᵥ (AG *ᵥ
            vec (optRightFactor Ω C M Lw 0 0 (U * (G : Matrix (Fin r) (Fin r) ℝ)))) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDetG, Matrix.one_mulVec]
      _ = AG⁻¹ *ᵥ (AG *ᵥ
            vec (((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
              optRightFactor Ω C M Lw 0 0 U)) := by
          rw [hSol, hEq]
      _ = vec (((G⁻¹ : Matrix.GeneralLinearGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) *
            optRightFactor Ω C M Lw 0 0 U) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDetG, Matrix.one_mulVec]
  simpa [unvec_vec] using congrArg unvec hVecEq

/-- Counterexample refuting $\mathrm{GL}(r)$-equivariance of the true `fullObjective` minimizer
$W_U = \mathrm{argmin}_W h(U, W)$ when graph regularization is active
(`chapter/model.tex`, lines 30–38). On a non-degenerate $2 \times 2$ rank-$1$ instance with
genuine graph Laplacians $L_u = L_w = L(K_2)$, $\lambda = \lambda_u = \lambda_w = 1$,
$U \in \mathrm{St}(2, 1)$, and $G = 2 I_1 \in \mathrm{GL}(1)$ (so $U G$ has full column rank),
the unique global minimizers $W_U$ of $h(U, \cdot)$ and $W_{UG}$ of $h(U G, \cdot)$ satisfy
$W_{UG} \ne G^{-1} W_U$, $(U G) W_{UG} \ne U W_U$, and $h(U G, W_{UG}) \ne h(U, W_U)$. -/
theorem gl_invariance_fails_when_graph_reg_pos :
    ∃ (Ω : Set (Fin 2 × Fin 2)) (_ : DecidablePred (· ∈ Ω))
      (C M : Matrix (Fin 2) (Fin 2) ℝ)
      (Gu Gw : SimpleGraph (Fin 2)) (_ : DecidableRel Gu.Adj) (_ : DecidableRel Gw.Adj)
      (U : Matrix (Fin 2) (Fin 1) ℝ) (G : Matrix.GeneralLinearGroup (Fin 1) ℝ)
      (W_U W_UG : Matrix (Fin 1) (Fin 2) ℝ),
      let Lu := Gu.lapMatrix ℝ
      let Lw := Gw.lapMatrix ℝ
      ConfidenceSupport Ω C ∧
      Lu.PosSemidef ∧ Lw.PosSemidef ∧
      Uᵀ * U = 1 ∧
      Function.Injective (U * (G : Matrix (Fin 1) (Fin 1) ℝ)).mulVec ∧
      W_U = optRightFactor Ω C M Lw 1 1 U ∧
      (∀ W, fullObjective Ω C M Lu Lw 1 1 1 U W_U ≤ fullObjective Ω C M Lu Lw 1 1 1 U W) ∧
      (∀ W, fullObjective Ω C M Lu Lw 1 1 1 U W = fullObjective Ω C M Lu Lw 1 1 1 U W_U →
        W = W_U) ∧
      (∀ W, fullObjective Ω C M Lu Lw 1 1 1 (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) W_UG ≤
        fullObjective Ω C M Lu Lw 1 1 1 (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) W) ∧
      (∀ W, fullObjective Ω C M Lu Lw 1 1 1 (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) W =
        fullObjective Ω C M Lu Lw 1 1 1 (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) W_UG →
        W = W_UG) ∧
      W_UG ≠ ((G⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) * W_U ∧
      (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) * W_UG ≠ U * W_U ∧
      fullObjective Ω C M Lu Lw 1 1 1 (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) W_UG ≠
        fullObjective Ω C M Lu Lw 1 1 1 U W_U := by
  let Ω : Set (Fin 2 × Fin 2) := {(0, 0)}
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 4 else 0
  let G2 : SimpleGraph (Fin 2) := ⊤
  let L2 : Matrix (Fin 2) (Fin 2) ℝ := G2.lapMatrix ℝ
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let G : Matrix.GeneralLinearGroup (Fin 1) ℝ :=
    ⟨(2 : ℝ) • 1, (1 / 2 : ℝ) • 1,
      by ext i j; fin_cases i; fin_cases j; simp,
      by ext i j; fin_cases i; fin_cases j; simp⟩
  let W_U : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 8 / 3 else 4 / 3
  let W_UG : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 5 / 3 else 1 / 3
  have hC : ConfidenceSupport Ω C := by
    refine ⟨?_, ?_⟩
    · intro ⟨i, j⟩ hp
      fin_cases i <;> fin_cases j <;> simp [Ω, C] at hp ⊢
    · intro ⟨i, j⟩ hp
      fin_cases i <;> fin_cases j <;> simp [Ω, C] at hp ⊢
  have hL2 : L2.PosSemidef := SimpleGraph.posSemidef_lapMatrix ℝ G2
  have hDirL2 : ∀ X : Matrix (Fin 2) (Fin 1) ℝ,
      dirichletSeminormSq L2 X = (X 0 0 - X 1 0) ^ 2 := by
    intro X
    change dirichletSeminormSq (G2.lapMatrix ℝ) X = (X 0 0 - X 1 0) ^ 2
    rw [dirichletSeminormSq_lapMatrix_eq]
    simp only [G2, SimpleGraph.top_adj, Fin.sum_univ_one, Fin.sum_univ_two, ne_eq,
      not_true_eq_false, ↓reduceIte, zero_ne_one, not_false_eq_true, one_ne_zero]
    ring
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, U]
  let UG : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 2 else 0
  have hUG_eq : U * (G : Matrix (Fin 1) (Fin 1) ℝ) = UG := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, U, G, UG]
  have hUG_inj : Function.Injective (U * (G : Matrix (Fin 1) (Fin 1) ℝ)).mulVec := by
    intro x y hxy
    rw [hUG_eq] at hxy
    have h0 := congrFun hxy 0
    simp only [mulVec, dotProduct, Fin.sum_univ_one, UG, Matrix.of_apply, ↓reduceIte] at h0
    ext i
    fin_cases i
    dsimp
    linarith
  have hObjU : ∀ W : Matrix (Fin 1) (Fin 2) ℝ,
      fullObjective Ω C M L2 L2 1 1 1 U W =
        (1 / 2) * ((W 0 0 - 8 / 3) ^ 2 + (W 0 1 - 4 / 3) ^ 2 +
          ((W 0 0 - 8 / 3) - (W 0 1 - 4 / 3)) ^ 2) + 19 / 6 := by
    intro W
    have h1 : omegaNormSq Ω (C ⊙ (U * W - M)) = (W 0 0 - 4) ^ 2 := by
      simp [omegaNormSq_def, Fin.sum_univ_two, hadamard_apply, Matrix.mul_apply, Ω, C, M, U]
    have h2 : omegaComplNormSq Ω (U * W) = (W 0 1) ^ 2 := by
      simp [omegaComplNormSq_def, Fin.sum_univ_two, Matrix.mul_apply, Ω, U]
    have h3 : dirichletSeminormSq L2 U = 1 := by
      rw [hDirL2]
      simp [U]
    have h4 : dirichletSeminormSq L2 Wᵀ = (W 0 0 - W 0 1) ^ 2 := by
      rw [hDirL2]
      simp [Matrix.transpose_apply]
    rw [fullObjective_def, h1, h2, h3, h4]
    ring
  have hObjUG : ∀ W : Matrix (Fin 1) (Fin 2) ℝ,
      fullObjective Ω C M L2 L2 1 1 1 (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) W =
        (1 / 2) * ((2 * (W 0 0 - 5 / 3)) ^ 2 + (2 * (W 0 1 - 1 / 3)) ^ 2 +
          ((W 0 0 - 5 / 3) - (W 0 1 - 1 / 3)) ^ 2) + 10 / 3 := by
    intro W
    rw [hUG_eq]
    have h1 : omegaNormSq Ω (C ⊙ (UG * W - M)) = (2 * W 0 0 - 4) ^ 2 := by
      simp [omegaNormSq_def, Fin.sum_univ_two, hadamard_apply, Matrix.mul_apply, Ω, C, M, UG]
    have h2 : omegaComplNormSq Ω (UG * W) = (2 * W 0 1) ^ 2 := by
      simp [omegaComplNormSq_def, Fin.sum_univ_two, Matrix.mul_apply, Ω, UG]
    have h3 : dirichletSeminormSq L2 UG = 4 := by
      rw [hDirL2]
      simp [UG]
      norm_num
    have h4 : dirichletSeminormSq L2 Wᵀ = (W 0 0 - W 0 1) ^ 2 := by
      rw [hDirL2]
      simp [Matrix.transpose_apply]
    rw [fullObjective_def, h1, h2, h3, h4]
    ring
  have hValU : fullObjective Ω C M L2 L2 1 1 1 U W_U = 19 / 6 := by
    rw [hObjU]
    simp only [W_U, Matrix.of_apply, ↓reduceIte, one_ne_zero]
    norm_num
  have hValUG :
      fullObjective Ω C M L2 L2 1 1 1 (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) W_UG = 10 / 3 := by
    rw [hObjUG]
    simp only [W_UG, Matrix.of_apply, ↓reduceIte, one_ne_zero]
    norm_num
  have hMinU : ∀ W,
      fullObjective Ω C M L2 L2 1 1 1 U W_U ≤ fullObjective Ω C M L2 L2 1 1 1 U W := by
    intro W
    rw [hValU, hObjU]
    have h1 : 0 ≤ (W 0 0 - 8 / 3) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (W 0 1 - 4 / 3) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ((W 0 0 - 8 / 3) - (W 0 1 - 4 / 3)) ^ 2 := sq_nonneg _
    linarith
  have hUniqU : ∀ W,
      fullObjective Ω C M L2 L2 1 1 1 U W = fullObjective Ω C M L2 L2 1 1 1 U W_U →
      W = W_U := by
    intro W hEq
    rw [hValU, hObjU] at hEq
    have h1 : 0 ≤ (W 0 0 - 8 / 3) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (W 0 1 - 4 / 3) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ((W 0 0 - 8 / 3) - (W 0 1 - 4 / 3)) ^ 2 := sq_nonneg _
    have ha : (W 0 0 - 8 / 3) ^ 2 = 0 := by linarith
    have hb : (W 0 1 - 4 / 3) ^ 2 = 0 := by linarith
    have hw0 : W 0 0 = 8 / 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp ha)
    have hw1 : W 0 1 = 4 / 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp hb)
    ext i j
    fin_cases i; fin_cases j <;> simp [W_U, hw0, hw1]
  have hMinUG : ∀ W,
      fullObjective Ω C M L2 L2 1 1 1 (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) W_UG ≤
        fullObjective Ω C M L2 L2 1 1 1 (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) W := by
    intro W
    rw [hValUG, hObjUG]
    have h1 : 0 ≤ (2 * (W 0 0 - 5 / 3)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (2 * (W 0 1 - 1 / 3)) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ((W 0 0 - 5 / 3) - (W 0 1 - 1 / 3)) ^ 2 := sq_nonneg _
    linarith
  have hUniqUG : ∀ W,
      fullObjective Ω C M L2 L2 1 1 1 (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) W =
        fullObjective Ω C M L2 L2 1 1 1 (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) W_UG →
      W = W_UG := by
    intro W hEq
    rw [hValUG, hObjUG] at hEq
    have h1 : 0 ≤ (2 * (W 0 0 - 5 / 3)) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (2 * (W 0 1 - 1 / 3)) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ((W 0 0 - 5 / 3) - (W 0 1 - 1 / 3)) ^ 2 := sq_nonneg _
    have ha : (2 * (W 0 0 - 5 / 3)) ^ 2 = 0 := by linarith
    have hb : (2 * (W 0 1 - 1 / 3)) ^ 2 = 0 := by linarith
    have hw0 : W 0 0 = 5 / 3 := by linarith [sq_eq_zero_iff.mp ha]
    have hw1 : W 0 1 = 1 / 3 := by linarith [sq_eq_zero_iff.mp hb]
    ext i j
    fin_cases i; fin_cases j <;> simp [W_UG, hw0, hw1]
  have hWU_opt : W_U = optRightFactor Ω C M L2 1 1 U := by
    have hOptMin :=
      optRightFactor_isGlobalMin Ω hC M L2 hL2 (lamU := 1) zero_lt_one zero_le_one hU W_U
    have hOptLe := hMinU (optRightFactor Ω C M L2 1 1 U)
    exact (hUniqU (optRightFactor Ω C M L2 1 1 U) (le_antisymm hOptMin hOptLe)).symm
  have hNeW :
      W_UG ≠ ((G⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) * W_U := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, W_UG, W_U, G, Matrix.of_apply, ↓reduceIte] at h00
    norm_num at h00
  have hNeProd : (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) * W_UG ≠ U * W_U := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, U, G, W_UG, W_U, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte] at h00
    norm_num at h00
  have hNeVal :
      fullObjective Ω C M L2 L2 1 1 1 (U * (G : Matrix (Fin 1) (Fin 1) ℝ)) W_UG ≠
        fullObjective Ω C M L2 L2 1 1 1 U W_U := by
    rw [hValUG, hValU]
    norm_num
  exact ⟨Ω, inferInstance, C, M, G2, G2, inferInstance, inferInstance, U, G, W_U, W_UG,
    hC, hL2, hL2, hU, hUG_inj, hWU_opt, hMinU, hUniqU, hMinUG, hUniqUG, hNeW, hNeProd, hNeVal⟩

end GeneralLinearCaseAndCounterexample

end Papers.arxiv_2607_09546
