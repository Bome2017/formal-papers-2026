module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Marieke Heidema, Henk J. van
   Waarde, "Robust stabilization of discrete-time linear systems requires nonlinear dynamic
   feedback", arXiv:2608.19010, https://arxiv.org/abs/2608.19010. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral-Norm Matrix-Pair Balls, Partial Lyapunov Stability, and Robust Dynamic Stabilization

This module formalizes the foundational objects, stability notions, and problem formulation for
robust stabilization of discrete-time linear time-invariant (LTI) input-state systems
$x(t + 1) = A x(t) + B u(t)$ by nonlinear dynamic state-feedback controllers
$z(t + 1) = f(x(t), z(t))$, $u(t) = g(x(t), z(t))$.

Specifically, on canonical Euclidean state spaces `EuclideanSpace ℝ (Fin n)` and real matrix-pair
uncertainty sets `Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)`, we establish:

* **Spectral-norm balls of matrix pairs**: `Papers.arxiv_2608_19010.matrixPairBall` representing
  $\mathcal{B}_r(A_0, B_0) = \{(A, B) \mid \|[A_0 - A \;\; B_0 - B]\| \le r\}$ under the Euclidean
  ($\ell^2$) operator norm (`Matrix.Norms.L2Operator`), together with block-column operator-norm
  estimates, componentwise perturbation bounds, closedness, compactness, neighborhood membership at
  the center for positive radii, and finite subcovering of compact uncertainty sets.
* **Partial and full-state discrete-time Lyapunov stability**: partitioned trajectory projections
  `Papers.arxiv_2608_19010.partialTraj₁` and `Papers.arxiv_2608_19010.partialTraj₂` for $\xi(t +
  1) = h(\xi(t))$ on
  $\mathbb{R}^{n_1} \times \mathbb{R}^{n_2}$, uniform partial Lyapunov stability
  `Papers.arxiv_2608_19010.IsPartiallyLyapunovStable`, partial global asymptotic stability
  `Papers.arxiv_2608_19010.IsPartiallyGloballyAsymptoticallyStable`, full-state autonomous
  counterparts
  `Papers.arxiv_2608_19010.IsLyapunovStable` and
  `Papers.arxiv_2608_19010.IsGloballyAsymptoticallyStable`, and exact decoupling
  bridges for triangular product maps $(x, z) \mapsto (h(x), f(x, z))$.
* **Closed-loop dynamic state-feedback and robust stabilization**: the closed-loop transition map
  `Papers.arxiv_2608_19010.closedLoopMap`, plant and controller trajectory projections
  `Papers.arxiv_2608_19010.closedLoopState`
  and `Papers.arxiv_2608_19010.closedLoopCtrlState`, closed-loop global asymptotic stability with
  respect to the
  plant state `Papers.arxiv_2608_19010.HasClosedLoopGASOn`, boundedness of controller trajectories
  `Papers.arxiv_2608_19010.HasBoundedCtrlStateOn`, uniform $\alpha$-exponential plant decay
  `Papers.arxiv_2608_19010.HasAlphaExpDecayOn`, robust dynamic stabilization
  `Papers.arxiv_2608_19010.EnablesRobustStabilization`,
  robust $\alpha$-exponential stabilization
  `Papers.arxiv_2608_19010.EnablesRobustAlphaExpStabilization`, and
  robust exponential stabilization `Papers.arxiv_2608_19010.EnablesRobustExpStabilization`.
* **Structural implications and sanity benchmarks**: proof that uniform $\alpha$-exponential decay
  with $\alpha \le 1$ implies partial global asymptotic stability (hence robust
  $\alpha$-exponential stabilization implies robust stabilization), rate monotonicity in $\alpha$,
  uncertainty-set anti-monotonicity under inclusion, positive stabilization of $\{(0, 0)\}$ for all
  $\alpha > 0$, and unstabilizability of uncontrollable unstable pairs $(2 I_n, 0)$ for $n \ge 1$.

## Main declarations

* **Spectral-norm matrix-pair balls**:
  `Papers.arxiv_2608_19010.l2_opNorm_le_fromCols_left`,
  `Papers.arxiv_2608_19010.l2_opNorm_le_fromCols_right`,
  `Papers.arxiv_2608_19010.l2_opNorm_fromCols_sq_le`, `Papers.arxiv_2608_19010.matrixPairBall`,
  `Papers.arxiv_2608_19010.matrixPairBall_def`,
  `Papers.arxiv_2608_19010.mem_matrixPairBall_iff`,
  `Papers.arxiv_2608_19010.self_mem_matrixPairBall`,
  `Papers.arxiv_2608_19010.matrixPairBall_of_neg`,
  `Papers.arxiv_2608_19010.matrixPairBall_zero`,
  `Papers.arxiv_2608_19010.matrixPairBall_mono`,
  `Papers.arxiv_2608_19010.norm_sub_fst_le_of_mem_matrixPairBall`,
  `Papers.arxiv_2608_19010.norm_fst_sub_le_of_mem_matrixPairBall`,
  `Papers.arxiv_2608_19010.norm_sub_snd_le_of_mem_matrixPairBall`,
  `Papers.arxiv_2608_19010.norm_snd_sub_le_of_mem_matrixPairBall`,
  `Papers.arxiv_2608_19010.isClosed_matrixPairBall`,
  `Papers.arxiv_2608_19010.isCompact_matrixPairBall`,
  `Papers.arxiv_2608_19010.matrixPairBall_mem_nhds`,
  `Papers.arxiv_2608_19010.exists_finset_cover_matrixPairBall`.
* **Partial and autonomous Lyapunov stability**:
  `Papers.arxiv_2608_19010.partialTraj₁`, `Papers.arxiv_2608_19010.partialTraj₂`,
  `Papers.arxiv_2608_19010.partialTraj₁_def`,
  `Papers.arxiv_2608_19010.partialTraj₂_def`, `Papers.arxiv_2608_19010.partialTraj_succ`,
  `Papers.arxiv_2608_19010.partialTraj₁_succ`,
  `Papers.arxiv_2608_19010.partialTraj₂_succ`, `Papers.arxiv_2608_19010.partialTraj₁_add`,
  `Papers.arxiv_2608_19010.partialTraj₂_add`,
  `Papers.arxiv_2608_19010.IsPartiallyLyapunovStable`,
  `Papers.arxiv_2608_19010.IsPartiallyGloballyAsymptoticallyStable`,
  `Papers.arxiv_2608_19010.IsLyapunovStable`,
  `Papers.arxiv_2608_19010.IsGloballyAsymptoticallyStable`,
  `Papers.arxiv_2608_19010.isPartiallyLyapunovStable_prodMap_fst_iff`,
  `Papers.arxiv_2608_19010.isPartiallyGloballyAsymptoticallyStable_prodMap_fst_iff`.
* **Closed-loop dynamic feedback and robust stabilization**:
  `Papers.arxiv_2608_19010.closedLoopMap`, `Papers.arxiv_2608_19010.closedLoopState`,
  `Papers.arxiv_2608_19010.closedLoopCtrlState`,
  `Papers.arxiv_2608_19010.closedLoopState_def`,
  `Papers.arxiv_2608_19010.closedLoopCtrlState_def`,
  `Papers.arxiv_2608_19010.closedLoopState_add`,
  `Papers.arxiv_2608_19010.closedLoopCtrlState_add`,
  `Papers.arxiv_2608_19010.HasClosedLoopGASOn`, `Papers.arxiv_2608_19010.HasBoundedCtrlStateOn`,
  `Papers.arxiv_2608_19010.hasBoundedCtrlStateOn_iff_exists_norm_le`,
  `Papers.arxiv_2608_19010.HasAlphaExpDecayOn`,
  `Papers.arxiv_2608_19010.EnablesRobustStabilization`,
  `Papers.arxiv_2608_19010.EnablesRobustAlphaExpStabilization`,
  `Papers.arxiv_2608_19010.EnablesRobustExpStabilization`,
  `Papers.arxiv_2608_19010.HasAlphaExpDecayOn.hasClosedLoopGASOn`,
  `Papers.arxiv_2608_19010.EnablesRobustAlphaExpStabilization.enablesRobustStabilization`,
  `Papers.arxiv_2608_19010.EnablesRobustExpStabilization.enablesRobustStabilization`,
  `Papers.arxiv_2608_19010.enablesRobustAlphaExpStabilization_singleton_zero`,
  `Papers.arxiv_2608_19010.not_enablesRobustStabilization_of_two_smul_one_zero_mem`.

## Source correspondence

Corresponds to Sections II and III of Amir Shakouri, Marieke Heidema, and Henk J. van Waarde,
*Robust Stabilization of Discrete-Time Linear Systems Requires Nonlinear Dynamic Feedback*
(`arXiv:2608.19010`):
* `Preliminaries.tex` (Section II, `\input{preliminaries}` at
  `root.tex:125`):
  * Spectral-norm matrix-pair ball $\mathcal{B}_r(\hat{A}, \hat{B})$ (`lines 5–10`, eq. (1)):
    `Papers.arxiv_2608_19010.matrixPairBall` and its operator-norm and topological properties.
  * Partitioned discrete-time trajectories (`lines 20–34`) and Definition 1
    (`lines 35–45`): `Papers.arxiv_2608_19010.partialTraj₁`,
    `Papers.arxiv_2608_19010.partialTraj₂`,
    `Papers.arxiv_2608_19010.IsPartiallyLyapunovStable`,
    `Papers.arxiv_2608_19010.IsPartiallyGloballyAsymptoticallyStable`,
    `Papers.arxiv_2608_19010.IsLyapunovStable`,
    `Papers.arxiv_2608_19010.IsGloballyAsymptoticallyStable`.
* `problem_statement.tex` (Section III):
  * Plant, dynamic state-feedback law, and closed-loop interconnection (`lines 5–36`):
    `closedLoopMap`,
    `Papers.arxiv_2608_19010.closedLoopState`, `Papers.arxiv_2608_19010.closedLoopCtrlState`.
  * Properties `(P1)`, `(P2)`, and `(P3)` (`lines 47–48, 63`): `HasClosedLoopGASOn`,
    `Papers.arxiv_2608_19010.HasBoundedCtrlStateOn`,
    `Papers.arxiv_2608_19010.HasAlphaExpDecayOn`.
  * Definition 2 (`lines 43–51`) and Definition 3
    (`lines 59–66`):
    `Papers.arxiv_2608_19010.EnablesRobustStabilization`,
    `Papers.arxiv_2608_19010.EnablesRobustAlphaExpStabilization`,
    `Papers.arxiv_2608_19010.EnablesRobustExpStabilization`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2608_19010

open scoped Matrix

/-! ### 1. Spectral-Norm Balls of Matrix Pairs -/

section MatrixPairBall

open scoped Matrix.Norms.L2Operator

private lemma norm_toLp_sumElim_zero_right {n₁ n₂ : ℕ} (x : EuclideanSpace ℝ (Fin n₁)) :
    ‖(WithLp.toLp 2 (Sum.elim x.ofLp (0 : Fin n₂ → ℝ)) :
      EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂))‖ = ‖x‖ := by
  have hsq :
      ‖(WithLp.toLp 2 (Sum.elim x.ofLp (0 : Fin n₂ → ℝ)) :
        EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂))‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (Sum.elim x.ofLp (0 : Fin n₂ → ℝ)) :
    EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂)), norm_nonneg x]

private lemma norm_toLp_sumElim_zero_left {n₁ n₂ : ℕ} (y : EuclideanSpace ℝ (Fin n₂)) :
    ‖(WithLp.toLp 2 (Sum.elim (0 : Fin n₁ → ℝ) y.ofLp) :
      EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂))‖ = ‖y‖ := by
  have hsq :
      ‖(WithLp.toLp 2 (Sum.elim (0 : Fin n₁ → ℝ) y.ofLp) :
        EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂))‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (Sum.elim (0 : Fin n₁ → ℝ) y.ofLp) :
    EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂)), norm_nonneg y]

/-- The Euclidean operator norm of the left block $M_1$ is at most the Euclidean operator norm of
the horizontal concatenation $[M_1 \;\; M_2]$. -/
theorem l2_opNorm_le_fromCols_left {n n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin n) (Fin n₁) ℝ) (M₂ : Matrix (Fin n) (Fin n₂) ℝ) :
    ‖M₁‖ ≤ ‖Matrix.fromCols M₁ M₂‖ := by
  rw [Matrix.l2_opNorm_def M₁]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂) := WithLp.toLp 2 (Sum.elim x.ofLp 0)
  have hy : (EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.fromCols M₁ M₂ *ᵥ y.ofLp) =
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M₁ x := by
    ext i
    simp [y, Matrix.fromCols_mulVec]
  calc
    ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M₁ x‖
      = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.fromCols M₁ M₂ *ᵥ y.ofLp)‖ := by rw [hy]
    _ ≤ ‖Matrix.fromCols M₁ M₂‖ * ‖y‖ := Matrix.l2_opNorm_mulVec (Matrix.fromCols M₁ M₂) y
    _ = ‖Matrix.fromCols M₁ M₂‖ * ‖x‖ := by rw [norm_toLp_sumElim_zero_right]

/-- The Euclidean operator norm of the right block $M_2$ is at most the Euclidean operator norm of
the horizontal concatenation $[M_1 \;\; M_2]$. -/
theorem l2_opNorm_le_fromCols_right {n n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin n) (Fin n₁) ℝ) (M₂ : Matrix (Fin n) (Fin n₂) ℝ) :
    ‖M₂‖ ≤ ‖Matrix.fromCols M₁ M₂‖ := by
  rw [Matrix.l2_opNorm_def M₂]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  let z : EuclideanSpace ℝ (Fin n₁ ⊕ Fin n₂) := WithLp.toLp 2 (Sum.elim 0 y.ofLp)
  have hz : (EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.fromCols M₁ M₂ *ᵥ z.ofLp) =
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M₂ y := by
    ext i
    simp [z, Matrix.fromCols_mulVec]
  calc
    ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M₂ y‖
      = ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.fromCols M₁ M₂ *ᵥ z.ofLp)‖ := by rw [hz]
    _ ≤ ‖Matrix.fromCols M₁ M₂‖ * ‖z‖ := Matrix.l2_opNorm_mulVec (Matrix.fromCols M₁ M₂) z
    _ = ‖Matrix.fromCols M₁ M₂‖ * ‖y‖ := by rw [norm_toLp_sumElim_zero_left]

/-- Squared Euclidean operator-norm bound for a horizontal block matrix:
$\|[M_1 \;\; M_2]\|^2 \le \|M_1\|^2 + \|M_2\|^2$. -/
theorem l2_opNorm_fromCols_sq_le {n n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin n) (Fin n₁) ℝ) (M₂ : Matrix (Fin n) (Fin n₂) ℝ) :
    ‖Matrix.fromCols M₁ M₂‖ ^ 2 ≤ ‖M₁‖ ^ 2 + ‖M₂‖ ^ 2 := by
  let C := Real.sqrt (‖M₁‖ ^ 2 + ‖M₂‖ ^ 2)
  have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
  have hle : ‖Matrix.fromCols M₁ M₂‖ ≤ C := by
    rw [Matrix.l2_opNorm_def (Matrix.fromCols M₁ M₂)]
    refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun w ↦ ?_
    let w₁ : EuclideanSpace ℝ (Fin n₁) := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
    let w₂ : EuclideanSpace ℝ (Fin n₂) := WithLp.toLp 2 (w.ofLp ∘ Sum.inr)
    have hw_eq : w.ofLp = Sum.elim w₁.ofLp w₂.ofLp := by
      ext k
      cases k <;> rfl
    have hw_sq : ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq w₁, EuclideanSpace.norm_sq_eq w₂,
        EuclideanSpace.norm_sq_eq w, Fintype.sum_sum_type]
      rfl
    have hsplit :
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (Matrix.fromCols M₁ M₂)) w =
          (EuclideanSpace.equiv (Fin n) ℝ).symm (M₁ *ᵥ w₁.ofLp) +
            (EuclideanSpace.equiv (Fin n) ℝ).symm (M₂ *ᵥ w₂.ofLp) := by
      ext i
      simp [hw_eq, Matrix.fromCols_mulVec]
    have htri :
        ‖((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)
          (Matrix.fromCols M₁ M₂)) w‖ ≤ ‖M₁‖ * ‖w₁‖ + ‖M₂‖ * ‖w₂‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans
        (add_le_add (Matrix.l2_opNorm_mulVec M₁ w₁) (Matrix.l2_opNorm_mulVec M₂ w₂))
    have hcs : (‖M₁‖ * ‖w₁‖ + ‖M₂‖ * ‖w₂‖) ^ 2 ≤ (‖M₁‖ ^ 2 + ‖M₂‖ ^ 2) * ‖w‖ ^ 2 := by
      rw [← hw_sq]
      nlinarith [sq_nonneg (‖M₁‖ * ‖w₂‖ - ‖M₂‖ * ‖w₁‖)]
    have hcw_sq : (C * ‖w‖) ^ 2 = (‖M₁‖ ^ 2 + ‖M₂‖ ^ 2) * ‖w‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hle_cw : ‖M₁‖ * ‖w₁‖ + ‖M₂‖ * ‖w₂‖ ≤ C * ‖w‖ :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp (hcw_sq ▸ hcs)
    exact htri.trans hle_cw
  calc
    ‖Matrix.fromCols M₁ M₂‖ ^ 2 ≤ C ^ 2 := by gcongr
    _ = ‖M₁‖ ^ 2 + ‖M₂‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- The closed spectral-norm ball $\mathcal{B}_r(A_0, B_0)$ of discrete-time linear system matrix
pairs $(A, B) \in \mathbb{R}^{n \times n} \times \mathbb{R}^{n \times m}$ satisfying
$\|[A_0 - A \;\; B_0 - B]\| \le r$ with respect to the Euclidean ($\ell^2$) operator norm. -/
def matrixPairBall {n m : ℕ} (r : ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {ab | ‖Matrix.fromCols (A₀ - ab.1) (B₀ - ab.2)‖ ≤ r}

theorem matrixPairBall_def {n m : ℕ} (r : ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    matrixPairBall r A₀ B₀ = {ab | ‖Matrix.fromCols (A₀ - ab.1) (B₀ - ab.2)‖ ≤ r} := rfl

@[simp, grind =]
theorem mem_matrixPairBall_iff {n m : ℕ} {r : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {ab : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ} :
    ab ∈ matrixPairBall r A₀ B₀ ↔ ‖Matrix.fromCols (A₀ - ab.1) (B₀ - ab.2)‖ ≤ r := Iff.rfl

/-- The center pair $(A_0, B_0)$ belongs to $\mathcal{B}_r(A_0, B_0)$ whenever $0 \le r$. -/
theorem self_mem_matrixPairBall {n m : ℕ} {r : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ} (hr : 0 ≤ r) :
    (A₀, B₀) ∈ matrixPairBall r A₀ B₀ := by simpa using hr

/-- For $r < 0$, the spectral-norm ball $\mathcal{B}_r(A_0, B_0)$ is empty. -/
theorem matrixPairBall_of_neg {n m : ℕ} {r : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ} (hr : r < 0) :
    matrixPairBall r A₀ B₀ = ∅ := by
  ext ab
  simp only [mem_matrixPairBall_iff, Set.mem_empty_iff_false, iff_false]
  intro hle
  linarith [norm_nonneg (Matrix.fromCols (A₀ - ab.1) (B₀ - ab.2))]

/-- The radius-zero spectral-norm ball $\mathcal{B}_0(A_0, B_0)$ reduces to $\{(A_0, B_0)\}$. -/
@[simp]
theorem matrixPairBall_zero {n m : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    matrixPairBall 0 A₀ B₀ = {(A₀, B₀)} := by
  ext ⟨A, B⟩
  simp only [mem_matrixPairBall_iff, norm_le_zero_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro hzero
    rw [← Matrix.fromCols_zero, Matrix.fromCols_ext_iff] at hzero
    exact ⟨(sub_eq_zero.mp hzero.1).symm, (sub_eq_zero.mp hzero.2).symm⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Spectral-norm matrix-pair balls are monotone with respect to the radius. -/
theorem matrixPairBall_mono {n m : ℕ} {r₁ r₂ : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ} (hr : r₁ ≤ r₂) :
    matrixPairBall r₁ A₀ B₀ ⊆ matrixPairBall r₂ A₀ B₀ := by
  intro ab hab
  rw [mem_matrixPairBall_iff] at hab ⊢
  exact hab.trans hr

/-- If $(A, B) \in \mathcal{B}_r(A_0, B_0)$, then $\|A_0 - A\| \le r$ in the Euclidean operator
norm. -/
theorem norm_sub_fst_le_of_mem_matrixPairBall {n m : ℕ} {r : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {ab : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ}
    (hab : ab ∈ matrixPairBall r A₀ B₀) : ‖A₀ - ab.1‖ ≤ r :=
  (l2_opNorm_le_fromCols_left (A₀ - ab.1) (B₀ - ab.2)).trans (mem_matrixPairBall_iff.mp hab)

/-- If $(A, B) \in \mathcal{B}_r(A_0, B_0)$, then $\|A - A_0\| \le r$ in the Euclidean operator
norm. -/
theorem norm_fst_sub_le_of_mem_matrixPairBall {n m : ℕ} {r : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {ab : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ}
    (hab : ab ∈ matrixPairBall r A₀ B₀) : ‖ab.1 - A₀‖ ≤ r := by
  rw [norm_sub_rev]
  exact norm_sub_fst_le_of_mem_matrixPairBall hab

/-- If $(A, B) \in \mathcal{B}_r(A_0, B_0)$, then $\|B_0 - B\| \le r$ in the Euclidean operator
norm. -/
theorem norm_sub_snd_le_of_mem_matrixPairBall {n m : ℕ} {r : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {ab : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ}
    (hab : ab ∈ matrixPairBall r A₀ B₀) : ‖B₀ - ab.2‖ ≤ r :=
  (l2_opNorm_le_fromCols_right (A₀ - ab.1) (B₀ - ab.2)).trans (mem_matrixPairBall_iff.mp hab)

/-- If $(A, B) \in \mathcal{B}_r(A_0, B_0)$, then $\|B - B_0\| \le r$ in the Euclidean operator
norm. -/
theorem norm_snd_sub_le_of_mem_matrixPairBall {n m : ℕ} {r : ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ}
    {ab : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ}
    (hab : ab ∈ matrixPairBall r A₀ B₀) : ‖ab.2 - B₀‖ ≤ r := by
  rw [norm_sub_rev]
  exact norm_sub_snd_le_of_mem_matrixPairBall hab

private lemma continuous_norm_fromCols_sub {n m : ℕ}
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    Continuous (fun ab : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ ↦
      ‖Matrix.fromCols (A₀ - ab.1) (B₀ - ab.2)‖) := by
  refine continuous_norm.comp (continuous_matrix fun i j ↦ ?_)
  cases j with
  | inl k => exact (continuous_const.sub continuous_fst).matrix_elem i k
  | inr k => exact (continuous_const.sub continuous_snd).matrix_elem i k

/-- Every spectral-norm matrix-pair ball $\mathcal{B}_r(A_0, B_0)$ is closed. -/
theorem isClosed_matrixPairBall {n m : ℕ} (r : ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    IsClosed (matrixPairBall r A₀ B₀) :=
  isClosed_le (continuous_norm_fromCols_sub A₀ B₀) continuous_const

/-- Every spectral-norm matrix-pair ball $\mathcal{B}_r(A_0, B_0)$ is compact. -/
theorem isCompact_matrixPairBall {n m : ℕ} (r : ℝ)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    IsCompact (matrixPairBall r A₀ B₀) := by
  by_cases hr : r < 0
  · rw [matrixPairBall_of_neg hr]
    exact isCompact_empty
  · let boxA : Set (Matrix (Fin n) (Fin n) ℝ) :=
      Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ Set.Icc (A₀ i j - r) (A₀ i j + r)
    let boxB : Set (Matrix (Fin n) (Fin m) ℝ) :=
      Set.pi Set.univ fun i ↦ Set.pi Set.univ fun k ↦ Set.Icc (B₀ i k - r) (B₀ i k + r)
    have hboxA : IsCompact boxA :=
      isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ isCompact_Icc
    have hboxB : IsCompact boxB :=
      isCompact_univ_pi fun i ↦ isCompact_univ_pi fun k ↦ isCompact_Icc
    refine (hboxA.prod hboxB).of_isClosed_subset (isClosed_matrixPairBall r A₀ B₀) ?_
    intro ab hab
    refine ⟨fun i _ j _ ↦ ?_, fun i _ k _ ↦ ?_⟩
    · have hentry : ‖(ab.1 - A₀) i j‖ ≤ r :=
        (Matrix.norm_apply_le_l2_opNorm (ab.1 - A₀) i j).trans
          (norm_fst_sub_le_of_mem_matrixPairBall hab)
      rw [Matrix.sub_apply, Real.norm_eq_abs, abs_sub_le_iff] at hentry
      exact ⟨by linarith [hentry.2], by linarith [hentry.1]⟩
    · have hentry : ‖(ab.2 - B₀) i k‖ ≤ r :=
        (Matrix.norm_apply_le_l2_opNorm (ab.2 - B₀) i k).trans
          (norm_snd_sub_le_of_mem_matrixPairBall hab)
      rw [Matrix.sub_apply, Real.norm_eq_abs, abs_sub_le_iff] at hentry
      exact ⟨by linarith [hentry.2], by linarith [hentry.1]⟩

/-- For $0 < r$, the closed spectral-norm ball $\mathcal{B}_r(A_0, B_0)$ is a neighborhood of its
center $(A_0, B_0)$. -/
theorem matrixPairBall_mem_nhds {n m : ℕ} {r : ℝ} (hr : 0 < r)
    (A₀ : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    matrixPairBall r A₀ B₀ ∈ nhds (A₀, B₀) := by
  refine Filter.mem_of_superset
    ((isOpen_lt (continuous_norm_fromCols_sub A₀ B₀) continuous_const).mem_nhds ?_)
    fun ab hab ↦ le_of_lt hab
  simpa using hr

/-- Every compact set of matrix pairs can be covered by finitely many spectral-norm balls of any
strictly positive radius centered at points of the set. -/
theorem exists_finset_cover_matrixPairBall {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hK : IsCompact S_pk) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ),
      (↑s : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) ⊆ S_pk ∧
        S_pk ⊆ ⋃ ab ∈ s, matrixPairBall r ab.1 ab.2 := by
  obtain ⟨s, hs_sub, hs_cov⟩ := hK.elim_nhds_subcover
    (fun ab ↦ matrixPairBall r ab.1 ab.2)
    (fun ab _ ↦ matrixPairBall_mem_nhds hr ab.1 ab.2)
  exact ⟨s, fun ab hab ↦ hs_sub ab hab, hs_cov⟩

end MatrixPairBall

/-! ### 2. Partial Lyapunov Stability and Autonomous Stability -/

section PartialTraj

variable {n₁ n₂ : ℕ}
  (h : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
    EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))

/-- First block component $\xi_1(t, \xi_{10}, \xi_{20}) \in \mathbb{R}^{n_1}$ of the trajectory of
the discrete-time autonomous system $\xi(t + 1) = h(\xi(t))$ on
$\mathbb{R}^{n_1} \times \mathbb{R}^{n_2}$ from initial state $(\xi_{10}, \xi_{20})$. -/
def partialTraj₁ (t : ℕ) (ξ₁₀ : EuclideanSpace ℝ (Fin n₁))
    (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) : EuclideanSpace ℝ (Fin n₁) :=
  (h^[t] (ξ₁₀, ξ₂₀)).1

/-- Second block component $\xi_2(t, \xi_{10}, \xi_{20}) \in \mathbb{R}^{n_2}$ of the trajectory of
the discrete-time autonomous system $\xi(t + 1) = h(\xi(t))$ on
$\mathbb{R}^{n_1} \times \mathbb{R}^{n_2}$ from initial state $(\xi_{10}, \xi_{20})$. -/
def partialTraj₂ (t : ℕ) (ξ₁₀ : EuclideanSpace ℝ (Fin n₁))
    (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) : EuclideanSpace ℝ (Fin n₂) :=
  (h^[t] (ξ₁₀, ξ₂₀)).2

theorem partialTraj₁_def (t : ℕ) (ξ₁₀ : EuclideanSpace ℝ (Fin n₁))
    (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) : partialTraj₁ h t ξ₁₀ ξ₂₀ = (h^[t] (ξ₁₀, ξ₂₀)).1 := rfl

theorem partialTraj₂_def (t : ℕ) (ξ₁₀ : EuclideanSpace ℝ (Fin n₁))
    (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) : partialTraj₂ h t ξ₁₀ ξ₂₀ = (h^[t] (ξ₁₀, ξ₂₀)).2 := rfl

@[simp, grind =]
theorem partialTraj₁_zero (ξ₁₀ : EuclideanSpace ℝ (Fin n₁))
    (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) : partialTraj₁ h 0 ξ₁₀ ξ₂₀ = ξ₁₀ := rfl

@[simp, grind =]
theorem partialTraj₂_zero (ξ₁₀ : EuclideanSpace ℝ (Fin n₁))
    (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) : partialTraj₂ h 0 ξ₁₀ ξ₂₀ = ξ₂₀ := rfl

@[simp]
theorem partialTraj_mk (t : ℕ) (ξ₁₀ : EuclideanSpace ℝ (Fin n₁))
    (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) :
    (partialTraj₁ h t ξ₁₀ ξ₂₀, partialTraj₂ h t ξ₁₀ ξ₂₀) = h^[t] (ξ₁₀, ξ₂₀) := Prod.mk.eta

/-- One-step recurrence $\xi(t + 1) = h(\xi(t))$ for the partitioned trajectory components. -/
theorem partialTraj_succ (t : ℕ) (ξ₁₀ : EuclideanSpace ℝ (Fin n₁))
    (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) :
    (partialTraj₁ h (t + 1) ξ₁₀ ξ₂₀, partialTraj₂ h (t + 1) ξ₁₀ ξ₂₀) =
      h (partialTraj₁ h t ξ₁₀ ξ₂₀, partialTraj₂ h t ξ₁₀ ξ₂₀) := by
  rw [partialTraj_mk, partialTraj_mk, Function.iterate_succ_apply']

theorem partialTraj₁_succ (t : ℕ) (ξ₁₀ : EuclideanSpace ℝ (Fin n₁))
    (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) :
    partialTraj₁ h (t + 1) ξ₁₀ ξ₂₀ =
      (h (partialTraj₁ h t ξ₁₀ ξ₂₀, partialTraj₂ h t ξ₁₀ ξ₂₀)).1 :=
  congr_arg Prod.fst (partialTraj_succ h t ξ₁₀ ξ₂₀)

theorem partialTraj₂_succ (t : ℕ) (ξ₁₀ : EuclideanSpace ℝ (Fin n₁))
    (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) :
    partialTraj₂ h (t + 1) ξ₁₀ ξ₂₀ =
      (h (partialTraj₁ h t ξ₁₀ ξ₂₀, partialTraj₂ h t ξ₁₀ ξ₂₀)).2 :=
  congr_arg Prod.snd (partialTraj_succ h t ξ₁₀ ξ₂₀)

theorem partialTraj₁_add (t₁ t₂ : ℕ) (ξ₁₀ : EuclideanSpace ℝ (Fin n₁))
    (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) :
    partialTraj₁ h (t₁ + t₂) ξ₁₀ ξ₂₀ =
      partialTraj₁ h t₁ (partialTraj₁ h t₂ ξ₁₀ ξ₂₀) (partialTraj₂ h t₂ ξ₁₀ ξ₂₀) := by
  simp [partialTraj₁_def, partialTraj₂_def, Function.iterate_add_apply]

theorem partialTraj₂_add (t₁ t₂ : ℕ) (ξ₁₀ : EuclideanSpace ℝ (Fin n₁))
    (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) :
    partialTraj₂ h (t₁ + t₂) ξ₁₀ ξ₂₀ =
      partialTraj₂ h t₁ (partialTraj₁ h t₂ ξ₁₀ ξ₂₀) (partialTraj₂ h t₂ ξ₁₀ ξ₂₀) := by
  simp [partialTraj₁_def, partialTraj₂_def, Function.iterate_add_apply]

end PartialTraj

section PartialStability

/-- Partial Lyapunov stability of $\xi(t + 1) = h(\xi(t))$ with respect to the first state block
$\xi_1$ (uniformly in $\xi_{20}$): for every $\varepsilon > 0$ there exists $\delta > 0$ such that
$\|\xi_{10}\| \le \delta$ implies $\|\xi_1(t, \xi_{10}, \xi_{20})\| \le \varepsilon$ for all
$t \in \mathbb{N}$ and all $\xi_{20} \in \mathbb{R}^{n_2}$. -/
def IsPartiallyLyapunovStable {n₁ n₂ : ℕ}
    (h : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (ξ₁₀ : EuclideanSpace ℝ (Fin n₁)) (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)),
    ‖ξ₁₀‖ ≤ δ → ∀ t : ℕ, ‖partialTraj₁ h t ξ₁₀ ξ₂₀‖ ≤ ε

theorem isPartiallyLyapunovStable_def {n₁ n₂ : ℕ}
    (h : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :
    IsPartiallyLyapunovStable h =
      (∀ ε > 0, ∃ δ > 0, ∀ (ξ₁₀ : EuclideanSpace ℝ (Fin n₁)) (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)),
        ‖ξ₁₀‖ ≤ δ → ∀ t : ℕ, ‖partialTraj₁ h t ξ₁₀ ξ₂₀‖ ≤ ε) := rfl

@[simp, grind =]
theorem isPartiallyLyapunovStable_iff {n₁ n₂ : ℕ}
    {h : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)} :
    IsPartiallyLyapunovStable h ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (ξ₁₀ : EuclideanSpace ℝ (Fin n₁)) (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)),
        ‖ξ₁₀‖ ≤ δ → ∀ t : ℕ, ‖partialTraj₁ h t ξ₁₀ ξ₂₀‖ ≤ ε := Iff.rfl

/-- Under partial Lyapunov stability with respect to $\xi_1$, trajectories initialized with
$\xi_{10} = 0$ satisfy $\xi_1(t, 0, \xi_{20}) = 0$ for all $t$ and all $\xi_{20}$. -/
theorem IsPartiallyLyapunovStable.partialTraj₁_zero_left {n₁ n₂ : ℕ}
    {h : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)}
    (hh : IsPartiallyLyapunovStable h) (t : ℕ) (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) :
    partialTraj₁ h t 0 ξ₂₀ = 0 := by
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨δ, hδ, hstab⟩ := hh ε hε
  exact hstab 0 ξ₂₀ (by simp [hδ.le]) t

/-- Partial global asymptotic stability of $\xi(t + 1) = h(\xi(t))$ with respect to the first
state block $\xi_1$: partial Lyapunov stability with respect to $\xi_1$ together with convergence
$\lim_{t \to \infty} \xi_1(t, \xi_{10}, \xi_{20}) = 0$ for all $(\xi_{10}, \xi_{20})$. -/
def IsPartiallyGloballyAsymptoticallyStable {n₁ n₂ : ℕ}
    (h : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) : Prop :=
  IsPartiallyLyapunovStable h ∧
    ∀ (ξ₁₀ : EuclideanSpace ℝ (Fin n₁)) (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)),
      Filter.Tendsto (fun t : ℕ ↦ partialTraj₁ h t ξ₁₀ ξ₂₀) Filter.atTop (nhds 0)

theorem isPartiallyGloballyAsymptoticallyStable_def {n₁ n₂ : ℕ}
    (h : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :
    IsPartiallyGloballyAsymptoticallyStable h =
      (IsPartiallyLyapunovStable h ∧
        ∀ (ξ₁₀ : EuclideanSpace ℝ (Fin n₁)) (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)),
          Filter.Tendsto (fun t : ℕ ↦ partialTraj₁ h t ξ₁₀ ξ₂₀) Filter.atTop (nhds 0)) := rfl

@[simp, grind =]
theorem isPartiallyGloballyAsymptoticallyStable_iff {n₁ n₂ : ℕ}
    {h : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)} :
    IsPartiallyGloballyAsymptoticallyStable h ↔
      IsPartiallyLyapunovStable h ∧
        ∀ (ξ₁₀ : EuclideanSpace ℝ (Fin n₁)) (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)),
          Filter.Tendsto (fun t : ℕ ↦ partialTraj₁ h t ξ₁₀ ξ₂₀) Filter.atTop (nhds 0) := Iff.rfl

/-- Partial global asymptotic stability implies partial Lyapunov stability. -/
theorem IsPartiallyGloballyAsymptoticallyStable.isPartiallyLyapunovStable {n₁ n₂ : ℕ}
    {h : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)}
    (hh : IsPartiallyGloballyAsymptoticallyStable h) : IsPartiallyLyapunovStable h := hh.1

/-- Partial global asymptotic stability implies $\lim_{t \to \infty} \xi_1(t, \xi_{10}, \xi_{20})
= 0$ for all initial conditions $(\xi_{10}, \xi_{20})$. -/
theorem IsPartiallyGloballyAsymptoticallyStable.tendsto_zero {n₁ n₂ : ℕ}
    {h : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) →
      EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)}
    (hh : IsPartiallyGloballyAsymptoticallyStable h)
    (ξ₁₀ : EuclideanSpace ℝ (Fin n₁)) (ξ₂₀ : EuclideanSpace ℝ (Fin n₂)) :
    Filter.Tendsto (fun t : ℕ ↦ partialTraj₁ h t ξ₁₀ ξ₂₀) Filter.atTop (nhds 0) :=
  hh.2 ξ₁₀ ξ₂₀

/-- Lyapunov stability of the origin for a full-state discrete-time autonomous system
$x(t + 1) = h(x(t))$ on $\mathbb{R}^n$. -/
def IsLyapunovStable {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ ≤ δ → ∀ t : ℕ, ‖h^[t] x₀‖ ≤ ε

theorem isLyapunovStable_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsLyapunovStable h =
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ ≤ δ → ∀ t : ℕ, ‖h^[t] x₀‖ ≤ ε) :=
  rfl

@[simp, grind =]
theorem isLyapunovStable_iff {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsLyapunovStable h ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ ≤ δ → ∀ t : ℕ, ‖h^[t] x₀‖ ≤ ε :=
  Iff.rfl

/-- Every discrete-time map that is Lyapunov stable at the origin fixes $0$. -/
theorem IsLyapunovStable.map_zero {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hh : IsLyapunovStable h) :
    h 0 = 0 := by
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨δ, hδ, hstab⟩ := hh ε hε
  simpa using hstab 0 (by simp [hδ.le]) 1

/-- Global asymptotic stability of the origin for a full-state discrete-time autonomous system
$x(t + 1) = h(x(t))$ on $\mathbb{R}^n$. -/
def IsGloballyAsymptoticallyStable {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLyapunovStable h ∧
    ∀ x₀ : EuclideanSpace ℝ (Fin n), Filter.Tendsto (fun t : ℕ ↦ h^[t] x₀) Filter.atTop (nhds 0)

theorem isGloballyAsymptoticallyStable_def {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsGloballyAsymptoticallyStable h =
      (IsLyapunovStable h ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Filter.Tendsto (fun t : ℕ ↦ h^[t] x₀) Filter.atTop (nhds 0)) := rfl

@[simp, grind =]
theorem isGloballyAsymptoticallyStable_iff {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsGloballyAsymptoticallyStable h ↔
      IsLyapunovStable h ∧
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Filter.Tendsto (fun t : ℕ ↦ h^[t] x₀) Filter.atTop (nhds 0) := Iff.rfl

/-- Global asymptotic stability implies Lyapunov stability. -/
theorem IsGloballyAsymptoticallyStable.isLyapunovStable {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsGloballyAsymptoticallyStable h) : IsLyapunovStable h := hh.1

/-- Global asymptotic stability implies $\lim_{t \to \infty} h^t(x_0) = 0$ for every $x_0$. -/
theorem IsGloballyAsymptoticallyStable.tendsto_zero {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsGloballyAsymptoticallyStable h) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun t : ℕ ↦ h^[t] x₀) Filter.atTop (nhds 0) := hh.2 x₀

/-- Every globally asymptotically stable discrete-time map fixes $0$. -/
theorem IsGloballyAsymptoticallyStable.map_zero {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : IsGloballyAsymptoticallyStable h) : h 0 = 0 := hh.isLyapunovStable.map_zero

@[simp]
theorem partialTraj₁_prodMap_fst {n₁ n₂ : ℕ}
    (h : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (f : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂))
    (t : ℕ) (x₀ : EuclideanSpace ℝ (Fin n₁)) (z₀ : EuclideanSpace ℝ (Fin n₂)) :
    partialTraj₁ (fun xz ↦ (h xz.1, f xz)) t x₀ z₀ = h^[t] x₀ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [partialTraj₁_succ, ih, Function.iterate_succ_apply']

/-- A triangular product system $(x, z) \mapsto (h(x), f(x, z))$ whose first coordinate evolves
autonomously is partially Lyapunov stable with respect to $x$ if and only if $h$ is Lyapunov
stable. -/
theorem isPartiallyLyapunovStable_prodMap_fst_iff {n₁ n₂ : ℕ}
    (h : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (f : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂)) :
    IsPartiallyLyapunovStable (fun xz ↦ (h xz.1, f xz)) ↔ IsLyapunovStable h := by
  simp only [isPartiallyLyapunovStable_iff, isLyapunovStable_iff, partialTraj₁_prodMap_fst]
  exact ⟨fun hh ε hε ↦ let ⟨δ, hδ, hb⟩ := hh ε hε; ⟨δ, hδ, fun x₀ hx₀ ↦ hb x₀ 0 hx₀⟩,
    fun hh ε hε ↦ let ⟨δ, hδ, hb⟩ := hh ε hε; ⟨δ, hδ, fun x₀ _ hx₀ ↦ hb x₀ hx₀⟩⟩

/-- A triangular product system $(x, z) \mapsto (h(x), f(x, z))$ whose first coordinate evolves
autonomously is partially globally asymptotically stable with respect to $x$ if and only if $h$ is
globally asymptotically stable. -/
theorem isPartiallyGloballyAsymptoticallyStable_prodMap_fst_iff {n₁ n₂ : ℕ}
    (h : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁))
    (f : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) → EuclideanSpace ℝ (Fin n₂)) :
    IsPartiallyGloballyAsymptoticallyStable (fun xz ↦ (h xz.1, f xz)) ↔
      IsGloballyAsymptoticallyStable h := by
  rw [isPartiallyGloballyAsymptoticallyStable_def, isGloballyAsymptoticallyStable_def,
    isPartiallyLyapunovStable_prodMap_fst_iff]
  simp only [partialTraj₁_prodMap_fst]
  exact and_congr_right fun _ ↦ ⟨fun ht x₀ ↦ ht x₀ 0, fun ht x₀ _ ↦ ht x₀⟩

end PartialStability

/-! ### 3. Closed-Loop Dynamic State-Feedback and Problem Formulation -/

section ClosedLoopTraj

variable {n m p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
  (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m))

/-- One-step state-transition map of the closed-loop discrete-time system interconnecting the
plant $x(t + 1) = A x(t) + B u(t)$ with the dynamic state-feedback controller
$z(t + 1) = f(x(t), z(t))$, $u(t) = g(x(t), z(t))$. -/
noncomputable def closedLoopMap :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) :=
  fun xz ↦ (WithLp.toLp 2 (A *ᵥ xz.1.ofLp + B *ᵥ (g xz).ofLp), f xz)

theorem closedLoopMap_def :
    closedLoopMap A B f g =
      fun xz ↦ (WithLp.toLp 2 (A *ᵥ xz.1.ofLp + B *ᵥ (g xz).ofLp), f xz) := rfl

@[simp, grind =]
theorem closedLoopMap_apply (xz : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :
    closedLoopMap A B f g xz = (WithLp.toLp 2 (A *ᵥ xz.1.ofLp + B *ᵥ (g xz).ofLp), f xz) := rfl

/-- Plant state trajectory $x(t, x_0, z_0) \in \mathbb{R}^n$ of the closed-loop interconnection
starting from initial plant state $x_0$ and initial controller state $z_0$. -/
noncomputable def closedLoopState (t : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin n) :=
  partialTraj₁ (closedLoopMap A B f g) t x₀ z₀

/-- Controller state trajectory $z(t, x_0, z_0) \in \mathbb{R}^p$ of the closed-loop interconnection
starting from initial plant state $x_0$ and initial controller state $z_0$. -/
noncomputable def closedLoopCtrlState (t : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  partialTraj₂ (closedLoopMap A B f g) t x₀ z₀

theorem closedLoopState_def (t : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin p)) :
    closedLoopState A B f g t x₀ z₀ = partialTraj₁ (closedLoopMap A B f g) t x₀ z₀ := rfl

theorem closedLoopCtrlState_def (t : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin p)) :
    closedLoopCtrlState A B f g t x₀ z₀ = partialTraj₂ (closedLoopMap A B f g) t x₀ z₀ := rfl

@[simp, grind =]
theorem closedLoopState_zero (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)) :
    closedLoopState A B f g 0 x₀ z₀ = x₀ := rfl

@[simp, grind =]
theorem closedLoopState_succ (t : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin p)) :
    closedLoopState A B f g (t + 1) x₀ z₀ =
      WithLp.toLp 2 (A *ᵥ (closedLoopState A B f g t x₀ z₀).ofLp +
        B *ᵥ (g (closedLoopState A B f g t x₀ z₀, closedLoopCtrlState A B f g t x₀ z₀)).ofLp) := by
  rw [closedLoopState_def, partialTraj₁_succ, closedLoopMap_apply, ← closedLoopState_def,
    ← closedLoopCtrlState_def]

@[simp, grind =]
theorem closedLoopCtrlState_zero (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)) :
    closedLoopCtrlState A B f g 0 x₀ z₀ = z₀ := rfl

@[simp, grind =]
theorem closedLoopCtrlState_succ (t : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin p)) :
    closedLoopCtrlState A B f g (t + 1) x₀ z₀ =
      f (closedLoopState A B f g t x₀ z₀, closedLoopCtrlState A B f g t x₀ z₀) := by
  rw [closedLoopCtrlState_def, partialTraj₂_succ, closedLoopMap_apply, ← closedLoopState_def,
    ← closedLoopCtrlState_def]

theorem closedLoopState_add (t₁ t₂ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin p)) :
    closedLoopState A B f g (t₁ + t₂) x₀ z₀ =
      closedLoopState A B f g t₁
        (closedLoopState A B f g t₂ x₀ z₀) (closedLoopCtrlState A B f g t₂ x₀ z₀) :=
  partialTraj₁_add (closedLoopMap A B f g) t₁ t₂ x₀ z₀

theorem closedLoopCtrlState_add (t₁ t₂ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (z₀ : EuclideanSpace ℝ (Fin p)) :
    closedLoopCtrlState A B f g (t₁ + t₂) x₀ z₀ =
      closedLoopCtrlState A B f g t₁
        (closedLoopState A B f g t₂ x₀ z₀) (closedLoopCtrlState A B f g t₂ x₀ z₀) :=
  partialTraj₂_add (closedLoopMap A B f g) t₁ t₂ x₀ z₀

end ClosedLoopTraj

section ClosedLoop

/-- Closed-loop global asymptotic stability with respect to the plant state $x$ across an
uncertainty set $\Sigma_{\mathrm{pk}}$: for every $(A, B) \in \Sigma_{\mathrm{pk}}$, the
closed-loop interconnection induced by $(f, g)$ is partially globally asymptotically stable with
respect to $x$. -/
def HasClosedLoopGASOn {n m p : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ))
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ ab ∈ S_pk, IsPartiallyGloballyAsymptoticallyStable (closedLoopMap ab.1 ab.2 f g)

theorem hasClosedLoopGASOn_def {n m p : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ))
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)) :
    HasClosedLoopGASOn S_pk f g =
      (∀ ab ∈ S_pk, IsPartiallyGloballyAsymptoticallyStable (closedLoopMap ab.1 ab.2 f g)) :=
  rfl

@[grind =]
theorem hasClosedLoopGASOn_iff {n m p : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)} :
    HasClosedLoopGASOn S_pk f g ↔
      ∀ ab ∈ S_pk, IsPartiallyGloballyAsymptoticallyStable (closedLoopMap ab.1 ab.2 f g) :=
  Iff.rfl

@[simp]
theorem hasClosedLoopGASOn_empty {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)) :
    HasClosedLoopGASOn (∅ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) f g :=
  fun _ hab ↦ False.elim hab

/-- Closed-loop global asymptotic stability on $\Sigma_2$ restricts to any subset
$\Sigma_1 \subseteq \Sigma_2$. -/
theorem HasClosedLoopGASOn.of_subset {n m p : ℕ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    (hsub : S₁ ⊆ S₂) (h : HasClosedLoopGASOn S₂ f g) :
    HasClosedLoopGASOn S₁ f g :=
  fun ab hab ↦ h ab (hsub hab)

/-- Trajectory-wise boundedness of the controller state $z(t, x_0, z_0)$ across an uncertainty set
$\Sigma_{\mathrm{pk}}$: for every initial plant state $x_0$, initial controller state $z_0$, and
$(A, B) \in \Sigma_{\mathrm{pk}}$, the set $\{z(t, x_0, z_0) \mid t \in \mathbb{N}\}$ is bounded in
$\mathbb{R}^p$. -/
def HasBoundedCtrlStateOn {n m p : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ))
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)),
    ∀ ab ∈ S_pk, Bornology.IsBounded
      (Set.range fun t : ℕ ↦ closedLoopCtrlState ab.1 ab.2 f g t x₀ z₀)

theorem hasBoundedCtrlStateOn_def {n m p : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ))
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)) :
    HasBoundedCtrlStateOn S_pk f g =
      (∀ (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)),
        ∀ ab ∈ S_pk, Bornology.IsBounded
          (Set.range fun t : ℕ ↦ closedLoopCtrlState ab.1 ab.2 f g t x₀ z₀)) :=
  rfl

@[grind =]
theorem hasBoundedCtrlStateOn_iff {n m p : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)} :
    HasBoundedCtrlStateOn S_pk f g ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)),
        ∀ ab ∈ S_pk, Bornology.IsBounded
          (Set.range fun t : ℕ ↦ closedLoopCtrlState ab.1 ab.2 f g t x₀ z₀) :=
  Iff.rfl

/-- Controller-state boundedness across $\Sigma_{\mathrm{pk}}$ is equivalent to the existence, for
each $(x_0, z_0)$ and $(A, B) \in \Sigma_{\mathrm{pk}}$, of a finite norm bound $M \in \mathbb{R}$
with $\|z(t, x_0, z_0)\| \le M$ for all $t \in \mathbb{N}$. -/
theorem hasBoundedCtrlStateOn_iff_exists_norm_le {n m p : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)} :
    HasBoundedCtrlStateOn S_pk f g ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)),
        ∀ ab ∈ S_pk, ∃ M : ℝ, ∀ t : ℕ, ‖closedLoopCtrlState ab.1 ab.2 f g t x₀ z₀‖ ≤ M := by
  rw [hasBoundedCtrlStateOn_iff]
  refine forall_congr' fun x₀ ↦ forall_congr' fun z₀ ↦ forall₂_congr fun ab _ ↦ ?_
  rw [isBounded_iff_forall_norm_le]
  simp only [Set.forall_mem_range]

@[simp]
theorem hasBoundedCtrlStateOn_empty {n m p : ℕ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)) :
    HasBoundedCtrlStateOn (∅ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) f g :=
  fun _ _ _ hab ↦ False.elim hab

/-- Controller-state boundedness on $\Sigma_2$ restricts to any subset
$\Sigma_1 \subseteq \Sigma_2$. -/
theorem HasBoundedCtrlStateOn.of_subset {n m p : ℕ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    (hsub : S₁ ⊆ S₂) (h : HasBoundedCtrlStateOn S₂ f g) :
    HasBoundedCtrlStateOn S₁ f g :=
  fun x₀ z₀ ab hab ↦ h x₀ z₀ ab (hsub hab)

/-- Uniform $\alpha$-exponential decay of the closed-loop plant state across $\Sigma_{\mathrm{pk}}$:
there exist $c \ge 1$ and $\eta \in [0, \alpha)$ such that
$\|x(t, x_0, z_0)\| \le c \eta^t \|x_0\|$ for all $(A, B) \in \Sigma_{\mathrm{pk}}$,
$x_0 \in \mathbb{R}^n$, $z_0 \in \mathbb{R}^p$, and $t \in \mathbb{N}$. -/
def HasAlphaExpDecayOn {n m p : ℕ} (α : ℝ)
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ))
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ c ≥ (1 : ℝ), ∃ η ∈ Set.Ico (0 : ℝ) α,
    ∀ ab ∈ S_pk, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)) (t : ℕ),
      ‖closedLoopState ab.1 ab.2 f g t x₀ z₀‖ ≤ c * η ^ t * ‖x₀‖

theorem hasAlphaExpDecayOn_def {n m p : ℕ} (α : ℝ)
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ))
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)) :
    HasAlphaExpDecayOn α S_pk f g =
      (∃ c ≥ (1 : ℝ), ∃ η ∈ Set.Ico (0 : ℝ) α,
        ∀ ab ∈ S_pk, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)) (t : ℕ),
          ‖closedLoopState ab.1 ab.2 f g t x₀ z₀‖ ≤ c * η ^ t * ‖x₀‖) :=
  rfl

@[grind =]
theorem hasAlphaExpDecayOn_iff {n m p : ℕ} {α : ℝ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)} :
    HasAlphaExpDecayOn α S_pk f g ↔
      ∃ c ≥ (1 : ℝ), ∃ η ∈ Set.Ico (0 : ℝ) α,
        ∀ ab ∈ S_pk, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p)) (t : ℕ),
          ‖closedLoopState ab.1 ab.2 f g t x₀ z₀‖ ≤ c * η ^ t * ‖x₀‖ :=
  Iff.rfl

/-- Uniform $\alpha$-exponential decay requires $\alpha > 0$ since $\eta \in [0, \alpha)$ is
nonempty. -/
theorem HasAlphaExpDecayOn.alpha_pos {n m p : ℕ} {α : ℝ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    (h : HasAlphaExpDecayOn α S_pk f g) :
    0 < α := by
  obtain ⟨_, _, η, ⟨hη₀, hηα⟩, _⟩ := h
  linarith

/-- Uniform $\alpha$-exponential decay is monotone in the rate upper bound $\alpha$. -/
theorem HasAlphaExpDecayOn.mono_alpha {n m p : ℕ} {α₁ α₂ : ℝ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    (h : HasAlphaExpDecayOn α₁ S_pk f g) (hα : α₁ ≤ α₂) :
    HasAlphaExpDecayOn α₂ S_pk f g := by
  obtain ⟨c, hc, η, ⟨hη₀, hη₁⟩, hb⟩ := h
  exact ⟨c, hc, η, ⟨hη₀, hη₁.trans_le hα⟩, hb⟩

/-- Uniform $\alpha$-exponential decay on $\Sigma_2$ restricts to any subset
$\Sigma_1 \subseteq \Sigma_2$. -/
theorem HasAlphaExpDecayOn.of_subset {n m p : ℕ} {α : ℝ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    (hsub : S₁ ⊆ S₂) (h : HasAlphaExpDecayOn α S₂ f g) :
    HasAlphaExpDecayOn α S₁ f g := by
  obtain ⟨c, hc, η, hη, hb⟩ := h
  exact ⟨c, hc, η, hη, fun ab hab ↦ hb ab (hsub hab)⟩

/-- When $\alpha \le 1$, uniform $\alpha$-exponential decay of the closed-loop plant state implies
partial global asymptotic stability with respect to the plant state across
$\Sigma_{\mathrm{pk}}$. -/
theorem HasAlphaExpDecayOn.hasClosedLoopGASOn {n m p : ℕ} {α : ℝ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)}
    (h : HasAlphaExpDecayOn α S_pk f g) (hα : α ≤ 1) :
    HasClosedLoopGASOn S_pk f g := by
  obtain ⟨c, hc, η, ⟨hη₀, hηα⟩, hbound⟩ := h
  have hc_pos : 0 < c := by linarith
  have hη₁ : η < 1 := hηα.trans_le hα
  intro ab hab
  rw [isPartiallyGloballyAsymptoticallyStable_def]
  constructor
  · rw [isPartiallyLyapunovStable_def]
    intro ε hε
    refine ⟨ε / c, div_pos hε hc_pos, fun x₀ z₀ hx₀ t ↦ ?_⟩
    calc
      ‖partialTraj₁ (closedLoopMap ab.1 ab.2 f g) t x₀ z₀‖
        = ‖closedLoopState ab.1 ab.2 f g t x₀ z₀‖ := rfl
      _ ≤ c * η ^ t * ‖x₀‖ := hbound ab hab x₀ z₀ t
      _ ≤ c * 1 * ‖x₀‖ := by
          gcongr
          exact pow_le_one₀ hη₀ hη₁.le
      _ = c * ‖x₀‖ := by ring
      _ ≤ c * (ε / c) := by gcongr
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'
  · intro x₀ z₀
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ hbound ab hab x₀ z₀ t) ?_
    simpa using ((tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hη₀ hη₁)).mul
        (tendsto_const_nhds (x := ‖x₀‖)))

/-- An uncertainty set $\Sigma_{\mathrm{pk}}$ enables robust stabilization if there exist a
positive controller dimension $p > 0$ and feedback maps $f : \mathbb{R}^n \times \mathbb{R}^p \to
\mathbb{R}^p$ and $g : \mathbb{R}^n \times \mathbb{R}^p \to \mathbb{R}^m$ achieving closed-loop
global asymptotic stability with respect to $x$ and bounded controller state trajectories across
$\Sigma_{\mathrm{pk}}$. -/
def EnablesRobustStabilization {n m : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) : Prop :=
  ∃ p : ℕ, 0 < p ∧
    ∃ (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)),
      HasClosedLoopGASOn S_pk f g ∧ HasBoundedCtrlStateOn S_pk f g

theorem enablesRobustStabilization_def {n m : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :
    EnablesRobustStabilization S_pk =
      (∃ p : ℕ, 0 < p ∧
        ∃ (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
          (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)),
          HasClosedLoopGASOn S_pk f g ∧ HasBoundedCtrlStateOn S_pk f g) :=
  rfl

@[grind =]
theorem enablesRobustStabilization_iff {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)} :
    EnablesRobustStabilization S_pk ↔
      ∃ p : ℕ, 0 < p ∧
        ∃ (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
          (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)),
          HasClosedLoopGASOn S_pk f g ∧ HasBoundedCtrlStateOn S_pk f g :=
  Iff.rfl

/-- An uncertainty set $\Sigma_{\mathrm{pk}}$ enables robust $\alpha$-exponential stabilization if
there exist a positive controller dimension $p > 0$ and feedback maps
$f : \mathbb{R}^n \times \mathbb{R}^p \to \mathbb{R}^p$ and
$g : \mathbb{R}^n \times \mathbb{R}^p \to \mathbb{R}^m$ achieving bounded controller state
trajectories and uniform $\alpha$-exponential decay of the plant state across
$\Sigma_{\mathrm{pk}}$. -/
def EnablesRobustAlphaExpStabilization {n m : ℕ} (α : ℝ)
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) : Prop :=
  ∃ p : ℕ, 0 < p ∧
    ∃ (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)),
      HasBoundedCtrlStateOn S_pk f g ∧ HasAlphaExpDecayOn α S_pk f g

theorem enablesRobustAlphaExpStabilization_def {n m : ℕ} (α : ℝ)
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :
    EnablesRobustAlphaExpStabilization α S_pk =
      (∃ p : ℕ, 0 < p ∧
        ∃ (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
          (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)),
          HasBoundedCtrlStateOn S_pk f g ∧ HasAlphaExpDecayOn α S_pk f g) :=
  rfl

@[grind =]
theorem enablesRobustAlphaExpStabilization_iff {n m : ℕ} {α : ℝ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)} :
    EnablesRobustAlphaExpStabilization α S_pk ↔
      ∃ p : ℕ, 0 < p ∧
        ∃ (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
          (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m)),
          HasBoundedCtrlStateOn S_pk f g ∧ HasAlphaExpDecayOn α S_pk f g :=
  Iff.rfl

/-- An uncertainty set $\Sigma_{\mathrm{pk}}$ enables robust exponential stabilization when it
enables robust $1$-exponential stabilization. -/
def EnablesRobustExpStabilization {n m : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) : Prop :=
  EnablesRobustAlphaExpStabilization 1 S_pk

theorem enablesRobustExpStabilization_def {n m : ℕ}
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :
    EnablesRobustExpStabilization S_pk = EnablesRobustAlphaExpStabilization 1 S_pk :=
  rfl

@[simp, grind =]
theorem enablesRobustExpStabilization_iff {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)} :
    EnablesRobustExpStabilization S_pk ↔ EnablesRobustAlphaExpStabilization 1 S_pk :=
  Iff.rfl

/-- For $\alpha \le 1$, robust $\alpha$-exponential stabilization implies robust stabilization. -/
theorem EnablesRobustAlphaExpStabilization.enablesRobustStabilization {n m : ℕ} {α : ℝ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (h : EnablesRobustAlphaExpStabilization α S_pk) (hα : α ≤ 1) :
    EnablesRobustStabilization S_pk := by
  obtain ⟨p, hp, f, g, hctrl, hexp⟩ := h
  exact ⟨p, hp, f, g, hexp.hasClosedLoopGASOn hα, hctrl⟩

/-- Robust exponential stabilization ($\alpha = 1$) implies robust stabilization. -/
theorem EnablesRobustExpStabilization.enablesRobustStabilization {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (h : EnablesRobustExpStabilization S_pk) :
    EnablesRobustStabilization S_pk :=
  EnablesRobustAlphaExpStabilization.enablesRobustStabilization h le_rfl

/-- Robust $\alpha$-exponential stabilization is monotone in the rate bound $\alpha$. -/
theorem EnablesRobustAlphaExpStabilization.mono_alpha {n m : ℕ} {α₁ α₂ : ℝ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (h : EnablesRobustAlphaExpStabilization α₁ S_pk) (hα : α₁ ≤ α₂) :
    EnablesRobustAlphaExpStabilization α₂ S_pk := by
  obtain ⟨p, hp, f, g, hctrl, hexp⟩ := h
  exact ⟨p, hp, f, g, hctrl, hexp.mono_alpha hα⟩

/-- Robust stabilization is anti-monotone with respect to uncertainty-set inclusion. -/
theorem EnablesRobustStabilization.of_subset {n m : ℕ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hsub : S₁ ⊆ S₂) (h : EnablesRobustStabilization S₂) :
    EnablesRobustStabilization S₁ := by
  obtain ⟨p, hp, f, g, hgas, hctrl⟩ := h
  exact ⟨p, hp, f, g, hgas.of_subset hsub, hctrl.of_subset hsub⟩

/-- Robust $\alpha$-exponential stabilization is anti-monotone with respect to uncertainty-set
inclusion. -/
theorem EnablesRobustAlphaExpStabilization.of_subset {n m : ℕ} {α : ℝ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hsub : S₁ ⊆ S₂) (h : EnablesRobustAlphaExpStabilization α S₂) :
    EnablesRobustAlphaExpStabilization α S₁ := by
  obtain ⟨p, hp, f, g, hctrl, hexp⟩ := h
  exact ⟨p, hp, f, g, hctrl.of_subset hsub, hexp.of_subset hsub⟩

/-- Robust exponential stabilization is anti-monotone with respect to uncertainty-set inclusion. -/
theorem EnablesRobustExpStabilization.of_subset {n m : ℕ}
    {S₁ S₂ : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)}
    (hsub : S₁ ⊆ S₂) (h : EnablesRobustExpStabilization S₂) :
    EnablesRobustExpStabilization S₁ :=
  EnablesRobustAlphaExpStabilization.of_subset hsub h

/-- Robust $\alpha$-exponential stabilization cannot hold when $\alpha \le 0$. -/
theorem not_enablesRobustAlphaExpStabilization_of_nonpos {n m : ℕ} {α : ℝ} (hα : α ≤ 0)
    (S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) :
    ¬ EnablesRobustAlphaExpStabilization α S_pk := by
  rintro ⟨_, _, _, _, _, hexp⟩
  linarith [hexp.alpha_pos]

/-- The singleton zero system $\{(0, 0)\}$ enables robust $\alpha$-exponential stabilization for
every $\alpha > 0$, witnessed by a scalar zero controller ($p = 1$, $f = 0$, $g = 0$). -/
theorem enablesRobustAlphaExpStabilization_singleton_zero {n m : ℕ} {α : ℝ} (hα : 0 < α) :
    EnablesRobustAlphaExpStabilization α
      ({(0, 0)} : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)) := by
  refine ⟨1, Nat.zero_lt_one, 0, 0, ?_, ?_⟩
  · rw [hasBoundedCtrlStateOn_iff_exists_norm_le]
    rintro x₀ z₀ _ ⟨rfl, rfl⟩
    refine ⟨‖z₀‖, fun t ↦ ?_⟩
    cases t with
    | zero => simp
    | succ t => simp
  · refine ⟨1, le_rfl, 0, ⟨le_rfl, hα⟩, ?_⟩
    rintro _ ⟨rfl, rfl⟩ x₀ z₀ t
    cases t with
    | zero => simp
    | succ t => simp

/-- For $n > 0$, any uncertainty set containing the uncontrollable unstable pair $(2 I_n, 0)$ does
not enable robust stabilization. -/
theorem not_enablesRobustStabilization_of_two_smul_one_zero_mem {n m : ℕ}
    {S_pk : Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ)} (hn : 0 < n)
    (hmem : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ), (0 : Matrix (Fin n) (Fin m) ℝ)) ∈ S_pk) :
    ¬ EnablesRobustStabilization S_pk := by
  rintro ⟨p, _, f, g, hgas, _⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have htraj : ∀ t : ℕ,
      closedLoopState ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
        (0 : Matrix (Fin n) (Fin m) ℝ) f g t e₀ 0 = ((2 : ℝ) ^ t) • e₀ := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [closedLoopState_succ, ih]
      ext i
      simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.one_mulVec, Matrix.zero_mulVec,
        add_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      ring
  have htend := (hgas _ hmem).tendsto_zero e₀ 0
  have hnorm_tend : Filter.Tendsto (fun t : ℕ ↦ ((2 : ℝ) ^ t)) Filter.atTop (nhds 0) := by
    have hn0 := htend.norm
    simp only [norm_zero, ← closedLoopState_def, htraj, norm_smul, Real.norm_of_nonneg
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ _), he₀_norm, mul_one] at hn0
    exact hn0
  have hge_one : ∀ t : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ t := fun t ↦ one_le_pow₀ (by norm_num)
  have hle_zero : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hnorm_tend (Filter.Eventually.of_forall hge_one)
  linarith

end ClosedLoop

end Papers.arxiv_2608_19010
