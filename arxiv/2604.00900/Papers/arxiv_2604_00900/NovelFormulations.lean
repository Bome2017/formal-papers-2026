module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Sasfi, Jaap Eising, Florian Dörfler,
   "Soft projections for robust data-driven control", arXiv:2604.00900 (v1),
   https://arxiv.org/abs/2604.00900. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00900.SoftProjections

/-!
# Soft Projections for Robust Data-Driven Control: Novel Formulations and Online Updates

This module formalizes **Section IV** (*Data-driven control using soft projections*, including
**Theorem 2** `thm:generalizing_DeePC` and the Section IV.A spectral comparison of the closed-form
solution operators) and **Section V** (*Online data-driven control*, including **Proposition 1**
`prop:update` and a non-vacuity witness on genuine carriers) of `arXiv:2604.00900v1`.

## Main Definitions and Results

### Section IV: Data-Driven Control Using Soft Projections
- `Papers.«arxiv-2604.00900».squaredSoftProjObjective`,
  `Papers.«arxiv-2604.00900».squaredSoftProjOptTraj`,
  `Papers.«arxiv-2604.00900».isMinOn_squaredSoftProjObjective_iff`:
  the squared soft-projection penalty formulation (8) (`eq:indicator_approx_squared`),
  $$\|w - w_0\|_W^2 + \alpha \|(I - \tilde{P}_H) w\|_2^2,$$
  and its unique unconstrained closed-form minimizer
  $w^\star_{(8)} = \left(W + \alpha (I - \tilde{P}_H)^2\right)^{-1} W w_0$.
- `Papers.«arxiv-2604.00900».linearSoftProjObjective`,
  `Papers.«arxiv-2604.00900».linearSoftProjOptTraj`,
  `Papers.«arxiv-2604.00900».linearSoftProjOptTraj_eq_inv_add_inv`,
  `Papers.«arxiv-2604.00900».isMinOn_linearSoftProjObjective_iff`:
  the linear soft-projection quadratic-form formulation (9) (`eq:indicator_approx`),
  $$\|w - w_0\|_W^2 + \frac{\hat{\alpha}}{\delta} w^\top (I - \tilde{P}_H) w,$$
  its unique unconstrained closed-form minimizer
  $w^\star_{(9)} = \left(W + \frac{\hat{\alpha}}{\delta} (I - \tilde{P}_H)\right)^{-1} W w_0$,
  and its reformulation
  $w^\star_{(9)} = \left(W + \hat{\alpha} (H H^\top + \delta I)^{-1}\right)^{-1} W w_0$.
- `Papers.«arxiv-2604.00900».weightedSoftProj_eq_inv_add_smul_inv_mul_transpose_self`,
  `Papers.«arxiv-2604.00900».deePCOptTraj_eq_inv_add_smul_inv_mul_transpose_self`,
  `Papers.«arxiv-2604.00900».thm_generalizing_DeePC`:
  **Theorem 2 (`thm:generalizing_DeePC`)** and its full push-through identity proof: when $H$ has
  full row rank and $\hat{\alpha} = \lambda_g > 0$,
  $w^\star_{\mathrm{DeePC}} = \left(W + \lambda_g (H H^\top)^{-1}\right)^{-1} W w_0$ and
  $w^\star_{(9)}(\delta) \to w^\star_{\mathrm{DeePC}}$ as $\delta \to 0^+$.

### Section IV.A: Closed-Form Solution Operators and Spectral Filtering
- `Papers.«arxiv-2604.00900».solutionMapSquared`,
  `Papers.«arxiv-2604.00900».solutionMapLinear`,
  `Papers.«arxiv-2604.00900».eigenvalueSquaredFilter`,
  `Papers.«arxiv-2604.00900».eigenvalueLinearFilter`,
  `Papers.«arxiv-2604.00900».solutionMapSquared_mulVec_of_mul_transpose_mulVec_eq`,
  `Papers.«arxiv-2604.00900».solutionMapLinear_mulVec_of_mul_transpose_mulVec_eq`:
  closed-form solution operators $M_{(8)} = (I + \alpha \delta^2 (H H^\top + \delta I)^{-2})^{-1}$
  and $M_{(9)} = (I + \hat{\alpha} (H H^\top + \delta I)^{-1})^{-1}$ for $W = I$, together with
  their exact eigenvalue filter formulas
  $$\lambda_i(M_{(8)}) = \frac{(\sigma_i^2 + \delta)^2}{(\sigma_i^2 + \delta)^2 + \alpha \delta^2},
  \qquad \lambda_i(M_{(9)}) = \frac{\sigma_i^2 + \delta}{\sigma_i^2 + \delta + \hat{\alpha}}.$$

### Section V: Online Rank-One Soft-Projector Updates (Proposition 1)
- `Papers.«arxiv-2604.00900».appendCol`,
  `Papers.«arxiv-2604.00900».onlineResidual`,
  `Papers.«arxiv-2604.00900».onlineGamma`,
  `Papers.«arxiv-2604.00900».onlineSoftProjUpdate`,
  `Papers.«arxiv-2604.00900».traceRegParam`,
  `Papers.«arxiv-2604.00900».onlineDeltaUpdate`,
  `Papers.«arxiv-2604.00900».prop_update_delta`,
  `Papers.«arxiv-2604.00900».prop_update_softProj`,
  `Papers.«arxiv-2604.00900».prop_update_counterexample_time_varying_delta`:
  **Proposition 1 (`prop:update`)**: the trace recursion
  $\delta_t = \epsilon \mathrm{tr}(H_t H_t^\top) = \delta_{t-1} +
  \epsilon \|w^\mathrm{d}_{t-L,t}\|_2^2$
  and the exact Sherman–Morrison rank-one update for the weighted soft projector at parameter
  $\delta_{t-1}$, together with a counterexample showing that evaluating the LHS at the distinct
  updated parameter $\delta_t \neq \delta_{t-1}$ breaks equality in (10).
-/

public section

namespace Papers.arxiv_2604_00900

open Matrix Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder Topology

/-! ### Section IV: Data-Driven Control Formulations Using Soft Projections -/

section NovelControlFormulations

variable {n D : Type*} [Fintype n] [DecidableEq n] [Fintype D] [DecidableEq D]

/-- The objective function of the squared soft-projection control formulation (8)
(`eq:indicator_approx_squared`, Section IV, lines 344–348):
$$J_{(8)}(w) := \|w - w_0\|_W^2 + \alpha \|(I - \tilde{P}_H) w\|_2^2.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def squaredSoftProjObjective (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (w₀ : n → ℝ) (alpha delta : ℝ) (w : n → ℝ) : ℝ :=
  weightedNormSq W (w - w₀) + alpha * vecL2NormSq ((1 - softProj H delta) *ᵥ w)

/-- Definitional expansion of `squaredSoftProjObjective`. -/
theorem squaredSoftProjObjective_def (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (w₀ : n → ℝ) (alpha delta : ℝ) (w : n → ℝ) :
    squaredSoftProjObjective H W w₀ alpha delta w =
      weightedNormSq W (w - w₀) + alpha * vecL2NormSq ((1 - softProj H delta) *ᵥ w) := rfl

/-- For $W \succ 0$ and $\alpha \ge 0$, the Hessian matrix
$W + \alpha (I - \tilde{P}_H)^2$ of formulation (8) is symmetric positive definite. -/
theorem posDef_weight_add_smul_sq_one_sub_softProj (H : Matrix n D ℝ) {W : Matrix n n ℝ}
    {alpha : ℝ} (hW : W.PosDef) (halpha : 0 ≤ alpha) (delta : ℝ) :
    (W + alpha • ((1 - softProj H delta) * (1 - softProj H delta))).PosDef := by
  have hsymm : (1 - softProj H delta)ᵀ = 1 - softProj H delta := by
    rw [transpose_sub, transpose_one, transpose_softProj]
  have hPSD : ((1 - softProj H delta) * (1 - softProj H delta)).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose (1 - softProj H delta)
    rwa [conjTranspose_eq_transpose_of_trivial, hsymm] at h
  exact hW.add_posSemidef (hPSD.smul halpha)

/-- For $W \succ 0$ and $\alpha \ge 0$, $W + \alpha (I - \tilde{P}_H)^2$ is invertible
(`IsUnit`). -/
theorem isUnit_weight_add_smul_sq_one_sub_softProj (H : Matrix n D ℝ) {W : Matrix n n ℝ}
    {alpha : ℝ} (hW : W.PosDef) (halpha : 0 ≤ alpha) (delta : ℝ) :
    IsUnit (W + alpha • ((1 - softProj H delta) * (1 - softProj H delta))) :=
  (posDef_weight_add_smul_sq_one_sub_softProj H hW halpha delta).isUnit

/-- The unconstrained optimal trajectory of the squared soft-projection formulation (8)
(`eq:indicator_approx_squared`, Section IV):
$$w^\star_{(8)} := \left(W + \alpha (I - \tilde{P}_H)^2\right)^{-1} W w_0.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def squaredSoftProjOptTraj (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (w₀ : n → ℝ) (alpha delta : ℝ) : n → ℝ :=
  (W + alpha • ((1 - softProj H delta) * (1 - softProj H delta)))⁻¹ *ᵥ (W *ᵥ w₀)

/-- Definitional expansion of `squaredSoftProjOptTraj`. -/
theorem squaredSoftProjOptTraj_def (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (w₀ : n → ℝ) (alpha delta : ℝ) :
    squaredSoftProjOptTraj H W w₀ alpha delta =
      (W + alpha • ((1 - softProj H delta) * (1 - softProj H delta)))⁻¹ *ᵥ (W *ᵥ w₀) := rfl

/-- Completion of the square for the squared soft-projection objective (8): for $W \succ 0$ and
$\alpha \ge 0$,
$$J_{(8)}(w) = J_{(8)}(w^\star_{(8)}) +
  \|w - w^\star_{(8)}\|_{W + \alpha (I - \tilde{P}_H)^2}^2.$$ -/
theorem squaredSoftProjObjective_eq_add_weightedNormSq_sub (H : Matrix n D ℝ)
    {W : Matrix n n ℝ} (w₀ : n → ℝ) {alpha : ℝ} (delta : ℝ)
    (hW : W.PosDef) (halpha : 0 ≤ alpha) (w : n → ℝ) :
    squaredSoftProjObjective H W w₀ alpha delta w =
      squaredSoftProjObjective H W w₀ alpha delta (squaredSoftProjOptTraj H W w₀ alpha delta) +
        weightedNormSq (W + alpha • ((1 - softProj H delta) * (1 - softProj H delta)))
          (w - squaredSoftProjOptTraj H W w₀ alpha delta) := by
  set Q := 1 - softProj H delta
  set A := W + alpha • (Q * Q)
  set wStar := squaredSoftProjOptTraj H W w₀ alpha delta
  set d := w - wStar
  have hQ_symm : Qᵀ = Q := by rw [transpose_sub, transpose_one, transpose_softProj]
  have hW_symm : W.IsSymm := by simpa [IsSymm] using hW.isHermitian
  have hA_symm : A.IsSymm := by
    dsimp [A]
    rw [IsSymm, transpose_add, hW_symm.eq, transpose_smul, transpose_mul, hQ_symm]
  have hdetA : IsUnit A.det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_weight_add_smul_sq_one_sub_softProj H hW halpha delta)
  have hnorm_eq : A *ᵥ wStar = W *ᵥ w₀ := by
    dsimp [wStar, squaredSoftProjOptTraj, A, Q]
    rw [mulVec_mulVec, mul_nonsing_inv _ hdetA, one_mulVec]
  have hw : w = wStar + d := by dsimp [d]; abel
  have hterm1 : weightedNormSq W (w - w₀) =
      weightedNormSq W (wStar - w₀) + 2 * ((wStar - w₀) ⬝ᵥ (W *ᵥ d)) + weightedNormSq W d := by
    have hsplit : w - w₀ = (wStar - w₀) + d := by dsimp [d]; abel
    rw [hsplit, weightedNormSq_add hW_symm]
  have hQ_quad (u : n → ℝ) : vecL2NormSq (Q *ᵥ u) = u ⬝ᵥ ((Q * Q) *ᵥ u) := by
    calc vecL2NormSq (Q *ᵥ u) = u ⬝ᵥ ((Qᵀ * Q) *ᵥ u) :=
          (dotProduct_transpose_mul_self_mulVec Q u).symm
      _ = u ⬝ᵥ ((Q * Q) *ᵥ u) := by rw [hQ_symm]
  have hQQ_symm : (Q * Q).IsSymm := by rw [IsSymm, transpose_mul, hQ_symm]
  have hterm2 : vecL2NormSq (Q *ᵥ w) =
      vecL2NormSq (Q *ᵥ wStar) + 2 * (wStar ⬝ᵥ ((Q * Q) *ᵥ d)) + vecL2NormSq (Q *ᵥ d) := by
    rw [hQ_quad w, hQ_quad wStar, hQ_quad d, ← weightedNormSq_def, ← weightedNormSq_def,
      ← weightedNormSq_def, hw, weightedNormSq_add hQQ_symm]
  have hAd : weightedNormSq A d = weightedNormSq W d + alpha * vecL2NormSq (Q *ᵥ d) := by
    rw [weightedNormSq_def, weightedNormSq_def, hQ_quad d]
    dsimp [A]
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hcross : (wStar - w₀) ⬝ᵥ (W *ᵥ d) + alpha * (wStar ⬝ᵥ ((Q * Q) *ᵥ d)) = 0 := by
    have hW_dot : (wStar - w₀) ⬝ᵥ (W *ᵥ d) = (W *ᵥ (wStar - w₀)) ⬝ᵥ d := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hW_symm.eq]
    have hQQ_dot : wStar ⬝ᵥ ((Q * Q) *ᵥ d) = ((Q * Q) *ᵥ wStar) ⬝ᵥ d := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hQQ_symm.eq]
    rw [hW_dot, hQQ_dot, ← smul_eq_mul, ← smul_dotProduct, ← smul_mulVec, ← add_dotProduct]
    have hzero : W *ᵥ (wStar - w₀) + (alpha • (Q * Q)) *ᵥ wStar = 0 := by
      calc W *ᵥ (wStar - w₀) + (alpha • (Q * Q)) *ᵥ wStar
          = A *ᵥ wStar - W *ᵥ w₀ := by
            dsimp [A]; rw [mulVec_sub, add_mulVec]; abel
        _ = 0 := by rw [hnorm_eq, sub_self]
    rw [hzero, zero_dotProduct]
  calc squaredSoftProjObjective H W w₀ alpha delta w
      = weightedNormSq W (w - w₀) + alpha * vecL2NormSq (Q *ᵥ w) := rfl
    _ = (weightedNormSq W (wStar - w₀) + alpha * vecL2NormSq (Q *ᵥ wStar)) +
          (weightedNormSq W d + alpha * vecL2NormSq (Q *ᵥ d)) +
          2 * ((wStar - w₀) ⬝ᵥ (W *ᵥ d) + alpha * (wStar ⬝ᵥ ((Q * Q) *ᵥ d))) := by
        rw [hterm1, hterm2]; ring
    _ = squaredSoftProjObjective H W w₀ alpha delta wStar + weightedNormSq A d := by
        rw [hcross, mul_zero, add_zero, ← hAd]; rfl

/-- **Unique unconstrained optimality for the squared soft-projection formulation (8)**:
when $W \succ 0$ and $\alpha \ge 0$, $w^\star_{(8)}$ (`squaredSoftProjOptTraj`) is the unique
global minimizer of Problem (8) over $\mathcal{C} = \mathbb{R}^{qL}$. -/
theorem isMinOn_squaredSoftProjObjective_iff (H : Matrix n D ℝ) {W : Matrix n n ℝ}
    (w₀ : n → ℝ) {alpha : ℝ} (delta : ℝ) (hW : W.PosDef) (halpha : 0 ≤ alpha) (w : n → ℝ) :
    IsMinOn (squaredSoftProjObjective H W w₀ alpha delta) Set.univ w ↔
      w = squaredSoftProjOptTraj H W w₀ alpha delta := by
  have hPD := posDef_weight_add_smul_sq_one_sub_softProj H hW halpha delta
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle : squaredSoftProjObjective H W w₀ alpha delta w ≤
        squaredSoftProjObjective H W w₀ alpha delta
          (squaredSoftProjOptTraj H W w₀ alpha delta) :=
      hmin trivial
    rw [squaredSoftProjObjective_eq_add_weightedNormSq_sub H w₀ delta hW halpha w] at hle
    have hnonneg : 0 ≤ weightedNormSq
        (W + alpha • ((1 - softProj H delta) * (1 - softProj H delta)))
        (w - squaredSoftProjOptTraj H W w₀ alpha delta) :=
      weightedNormSq_nonneg_of_posSemidef hPD.posSemidef _
    have hzero : weightedNormSq
        (W + alpha • ((1 - softProj H delta) * (1 - softProj H delta)))
        (w - squaredSoftProjOptTraj H W w₀ alpha delta) = 0 := by linarith
    exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff_of_posDef hPD).mp hzero)
  · rintro rfl v _
    change squaredSoftProjObjective H W w₀ alpha delta
        (squaredSoftProjOptTraj H W w₀ alpha delta) ≤
      squaredSoftProjObjective H W w₀ alpha delta v
    rw [squaredSoftProjObjective_eq_add_weightedNormSq_sub H w₀ delta hW halpha v]
    linarith [weightedNormSq_nonneg_of_posSemidef hPD.posSemidef
      (v - squaredSoftProjOptTraj H W w₀ alpha delta)]

/-! #### Alternative Linear Soft-Projection Formulation (9) and Theorem 2 -/

/-- The objective function of the linear soft-projection control formulation (9)
(`eq:indicator_approx`, Section IV, lines 357–361):
$$J_{(9)}(w) := \|w - w_0\|_W^2 + \frac{\hat{\alpha}}{\delta} w^\top (I - \tilde{P}_H) w.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearSoftProjObjective (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (w₀ : n → ℝ) (alphaHat delta : ℝ) (w : n → ℝ) : ℝ :=
  weightedNormSq W (w - w₀) + (alphaHat / delta) * (w ⬝ᵥ ((1 - softProj H delta) *ᵥ w))

/-- Definitional expansion of `linearSoftProjObjective`. -/
theorem linearSoftProjObjective_def (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (w₀ : n → ℝ) (alphaHat delta : ℝ) (w : n → ℝ) :
    linearSoftProjObjective H W w₀ alphaHat delta w =
      weightedNormSq W (w - w₀) + (alphaHat / delta) * (w ⬝ᵥ ((1 - softProj H delta) *ᵥ w)) := rfl

/-- For $\delta > 0$, $I - \tilde{P}_H = \delta (H H^\top + \delta I)^{-1}$ is symmetric positive
definite. -/
theorem posDef_one_sub_softProj (H : Matrix n D ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    (1 - softProj H delta).PosDef := by
  rw [one_sub_softProj_eq_smul_inv H hdelta]
  exact (posDef_mul_transpose_self_add_smul H hdelta).inv.smul hdelta

/-- **Trivial kernel of $I - \tilde{P}_H$** (Section IV, line 342): for $\delta > 0$,
$(I - \tilde{P}_H) w = 0$ holds if and only if $w = 0$, because $I - \tilde{P}_H \succ 0$. -/
theorem one_sub_softProj_mulVec_eq_zero_iff (H : Matrix n D ℝ) {delta : ℝ} (hdelta : 0 < delta)
    (w : n → ℝ) : (1 - softProj H delta) *ᵥ w = 0 ↔ w = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hw ↦ by rw [hw, mulVec_zero]⟩
  have hPD := posDef_one_sub_softProj H hdelta
  have hq : weightedNormSq (1 - softProj H delta) w = 0 := by
    rw [weightedNormSq_def, h0, dotProduct_zero]
  exact (weightedNormSq_eq_zero_iff_of_posDef hPD).mp hq

/-- For $W \succ 0$, $\hat{\alpha} \ge 0$, and $\delta > 0$, the Hessian matrix
$W + \frac{\hat{\alpha}}{\delta} (I - \tilde{P}_H)$ of formulation (9) is symmetric positive
definite (Section IV, line 390). -/
theorem posDef_weight_add_smul_one_sub_softProj (H : Matrix n D ℝ) {W : Matrix n n ℝ}
    {alphaHat delta : ℝ} (hW : W.PosDef) (halpha : 0 ≤ alphaHat) (hdelta : 0 < delta) :
    (W + (alphaHat / delta) • (1 - softProj H delta)).PosDef :=
  hW.add_posSemidef
    ((posDef_one_sub_softProj H hdelta).posSemidef.smul (div_nonneg halpha hdelta.le))

/-- For $W \succ 0$, $\hat{\alpha} \ge 0$, and $\delta > 0$,
$W + \frac{\hat{\alpha}}{\delta} (I - \tilde{P}_H)$ is invertible (`IsUnit`). -/
theorem isUnit_weight_add_smul_one_sub_softProj (H : Matrix n D ℝ) {W : Matrix n n ℝ}
    {alphaHat delta : ℝ} (hW : W.PosDef) (halpha : 0 ≤ alphaHat) (hdelta : 0 < delta) :
    IsUnit (W + (alphaHat / delta) • (1 - softProj H delta)) :=
  (posDef_weight_add_smul_one_sub_softProj H hW halpha hdelta).isUnit

/-- The unconstrained optimal trajectory of the linear soft-projection formulation (9)
(`eq:indicator_approx`, Section IV, lines 383–385):
$$w^\star_{(9)} := \left(W + \frac{\hat{\alpha}}{\delta} (I - \tilde{P}_H)\right)^{-1} W w_0.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearSoftProjOptTraj (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (w₀ : n → ℝ) (alphaHat delta : ℝ) : n → ℝ :=
  (W + (alphaHat / delta) • (1 - softProj H delta))⁻¹ *ᵥ (W *ᵥ w₀)

/-- Definitional expansion of `linearSoftProjOptTraj`. -/
theorem linearSoftProjOptTraj_def (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (w₀ : n → ℝ) (alphaHat delta : ℝ) :
    linearSoftProjOptTraj H W w₀ alphaHat delta =
      (W + (alphaHat / delta) • (1 - softProj H delta))⁻¹ *ᵥ (W *ᵥ w₀) := rfl

/-- **Reformulated closed-form solution of Problem (9)** (Section IV, lines 386–388): for
$\delta > 0$,
$$w^\star_{(9)} = \left(W + \hat{\alpha} (H H^\top + \delta I)^{-1}\right)^{-1} W w_0.$$ -/
theorem linearSoftProjOptTraj_eq_inv_add_inv (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (w₀ : n → ℝ) (alphaHat : ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    linearSoftProjOptTraj H W w₀ alphaHat delta =
      (W + alphaHat • (H * Hᵀ + delta • 1)⁻¹)⁻¹ *ᵥ (W *ᵥ w₀) := by
  have hscale : (alphaHat / delta) • (1 - softProj H delta) =
      alphaHat • (H * Hᵀ + delta • 1)⁻¹ := by
    rw [one_sub_softProj_eq_smul_inv H hdelta, smul_smul, div_mul_cancel₀ _ hdelta.ne']
  rw [linearSoftProjOptTraj_def, hscale]

/-- Completion of the square for the linear soft-projection objective (9): for $W \succ 0$,
$\hat{\alpha} \ge 0$, and $\delta > 0$,
$$J_{(9)}(w) = J_{(9)}(w^\star_{(9)}) +
  \|w - w^\star_{(9)}\|_{W + (\hat{\alpha}/\delta)(I - \tilde{P}_H)}^2.$$ -/
theorem linearSoftProjObjective_eq_add_weightedNormSq_sub (H : Matrix n D ℝ)
    {W : Matrix n n ℝ} (w₀ : n → ℝ) {alphaHat delta : ℝ}
    (hW : W.PosDef) (halpha : 0 ≤ alphaHat) (hdelta : 0 < delta) (w : n → ℝ) :
    linearSoftProjObjective H W w₀ alphaHat delta w =
      linearSoftProjObjective H W w₀ alphaHat delta
        (linearSoftProjOptTraj H W w₀ alphaHat delta) +
        weightedNormSq (W + (alphaHat / delta) • (1 - softProj H delta))
          (w - linearSoftProjOptTraj H W w₀ alphaHat delta) := by
  set Q := 1 - softProj H delta
  set A := W + (alphaHat / delta) • Q
  set wStar := linearSoftProjOptTraj H W w₀ alphaHat delta
  set d := w - wStar
  have hQ_symm : Q.IsSymm := by
    dsimp [Q]
    rw [IsSymm, transpose_sub, transpose_one, transpose_softProj]
  have hW_symm : W.IsSymm := by simpa [IsSymm] using hW.isHermitian
  have hdetA : IsUnit A.det :=
    (isUnit_iff_isUnit_det _).mp
      (isUnit_weight_add_smul_one_sub_softProj H hW halpha hdelta)
  have hnorm_eq : A *ᵥ wStar = W *ᵥ w₀ := by
    dsimp [wStar, linearSoftProjOptTraj, A, Q]
    rw [mulVec_mulVec, mul_nonsing_inv _ hdetA, one_mulVec]
  have hw : w = wStar + d := by dsimp [d]; abel
  have hterm1 : weightedNormSq W (w - w₀) =
      weightedNormSq W (wStar - w₀) + 2 * ((wStar - w₀) ⬝ᵥ (W *ᵥ d)) + weightedNormSq W d := by
    have hsplit : w - w₀ = (wStar - w₀) + d := by dsimp [d]; abel
    rw [hsplit, weightedNormSq_add hW_symm]
  have hterm2 : w ⬝ᵥ (Q *ᵥ w) =
      wStar ⬝ᵥ (Q *ᵥ wStar) + 2 * (wStar ⬝ᵥ (Q *ᵥ d)) + d ⬝ᵥ (Q *ᵥ d) := by
    rw [← weightedNormSq_def, ← weightedNormSq_def, ← weightedNormSq_def,
      hw, weightedNormSq_add hQ_symm]
  have hAd : weightedNormSq A d = weightedNormSq W d + (alphaHat / delta) * (d ⬝ᵥ (Q *ᵥ d)) := by
    rw [weightedNormSq_def, weightedNormSq_def]
    dsimp [A]
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hcross : (wStar - w₀) ⬝ᵥ (W *ᵥ d) + (alphaHat / delta) * (wStar ⬝ᵥ (Q *ᵥ d)) = 0 := by
    have hW_dot : (wStar - w₀) ⬝ᵥ (W *ᵥ d) = (W *ᵥ (wStar - w₀)) ⬝ᵥ d := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hW_symm.eq]
    have hQ_dot : wStar ⬝ᵥ (Q *ᵥ d) = (Q *ᵥ wStar) ⬝ᵥ d := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hQ_symm.eq]
    rw [hW_dot, hQ_dot, ← smul_eq_mul, ← smul_dotProduct, ← smul_mulVec, ← add_dotProduct]
    have hzero : W *ᵥ (wStar - w₀) + ((alphaHat / delta) • Q) *ᵥ wStar = 0 := by
      calc W *ᵥ (wStar - w₀) + ((alphaHat / delta) • Q) *ᵥ wStar
          = A *ᵥ wStar - W *ᵥ w₀ := by
            dsimp [A]; rw [mulVec_sub, add_mulVec]; abel
        _ = 0 := by rw [hnorm_eq, sub_self]
    rw [hzero, zero_dotProduct]
  calc linearSoftProjObjective H W w₀ alphaHat delta w
      = weightedNormSq W (w - w₀) + (alphaHat / delta) * (w ⬝ᵥ (Q *ᵥ w)) := rfl
    _ = (weightedNormSq W (wStar - w₀) + (alphaHat / delta) * (wStar ⬝ᵥ (Q *ᵥ wStar))) +
          (weightedNormSq W d + (alphaHat / delta) * (d ⬝ᵥ (Q *ᵥ d))) +
          2 * ((wStar - w₀) ⬝ᵥ (W *ᵥ d) + (alphaHat / delta) * (wStar ⬝ᵥ (Q *ᵥ d))) := by
        rw [hterm1, hterm2]; ring
    _ = linearSoftProjObjective H W w₀ alphaHat delta wStar + weightedNormSq A d := by
        rw [hcross, mul_zero, add_zero, ← hAd]; rfl

/-- **Unique unconstrained optimality for the linear soft-projection formulation (9)**:
when $W \succ 0$, $\hat{\alpha} \ge 0$, and $\delta > 0$, $w^\star_{(9)}$
(`linearSoftProjOptTraj`) is the unique global minimizer of Problem (9) over
$\mathcal{C} = \mathbb{R}^{qL}$. -/
theorem isMinOn_linearSoftProjObjective_iff (H : Matrix n D ℝ) {W : Matrix n n ℝ}
    (w₀ : n → ℝ) {alphaHat delta : ℝ}
    (hW : W.PosDef) (halpha : 0 ≤ alphaHat) (hdelta : 0 < delta) (w : n → ℝ) :
    IsMinOn (linearSoftProjObjective H W w₀ alphaHat delta) Set.univ w ↔
      w = linearSoftProjOptTraj H W w₀ alphaHat delta := by
  have hPD := posDef_weight_add_smul_one_sub_softProj H hW halpha hdelta
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle : linearSoftProjObjective H W w₀ alphaHat delta w ≤
        linearSoftProjObjective H W w₀ alphaHat delta
          (linearSoftProjOptTraj H W w₀ alphaHat delta) :=
      hmin trivial
    rw [linearSoftProjObjective_eq_add_weightedNormSq_sub H w₀ hW halpha hdelta w] at hle
    have hnonneg : 0 ≤ weightedNormSq (W + (alphaHat / delta) • (1 - softProj H delta))
        (w - linearSoftProjOptTraj H W w₀ alphaHat delta) :=
      weightedNormSq_nonneg_of_posSemidef hPD.posSemidef _
    have hzero : weightedNormSq (W + (alphaHat / delta) • (1 - softProj H delta))
        (w - linearSoftProjOptTraj H W w₀ alphaHat delta) = 0 := by linarith
    exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff_of_posDef hPD).mp hzero)
  · rintro rfl v _
    change linearSoftProjObjective H W w₀ alphaHat delta
        (linearSoftProjOptTraj H W w₀ alphaHat delta) ≤
      linearSoftProjObjective H W w₀ alphaHat delta v
    rw [linearSoftProjObjective_eq_add_weightedNormSq_sub H w₀ hW halpha hdelta v]
    linarith [weightedNormSq_nonneg_of_posSemidef hPD.posSemidef
      (v - linearSoftProjOptTraj H W w₀ alphaHat delta)]

omit [Fintype n] [DecidableEq n] [DecidableEq D] in
/-- When $H : \mathrm{Matrix}\ n\ D\ \mathbb{R}$ has full row rank (`Function.Surjective H.mulVec`),
$H H^\top$ is symmetric positive definite. -/
theorem posDef_mul_transpose_self_of_surjective [Finite n] {H : Matrix n D ℝ}
    (hH : Function.Surjective H.mulVec) : (H * Hᵀ).PosDef := by
  cases nonempty_fintype n
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact isHermitian_mul_conjTranspose_self H,
    fun x hx ↦ ?_⟩
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    ← vecL2NormSq_eq_dotProduct]
  refine lt_of_le_of_ne (vecL2NormSq_nonneg _) fun h0 ↦ hx ?_
  have hHtx : Hᵀ *ᵥ x = 0 := vecL2NormSq_eq_zero_iff.mp h0.symm
  obtain ⟨g, rfl⟩ := hH x
  apply vecL2NormSq_eq_zero_iff.mp
  rw [vecL2NormSq_eq_dotProduct, dotProduct_mulVec, ← mulVec_transpose, hHtx, zero_dotProduct]

omit [DecidableEq D] in
/-- When $H$ has full row rank (`Function.Surjective H.mulVec`), $H H^\top$ is invertible
(`IsUnit`). -/
theorem isUnit_mul_transpose_self_of_surjective {H : Matrix n D ℝ}
    (hH : Function.Surjective H.mulVec) : IsUnit (H * Hᵀ) :=
  (posDef_mul_transpose_self_of_surjective hH).isUnit

omit [DecidableEq D] in
/-- When $W \succ 0$, $H$ has full row rank, and $\lambda_g > 0$, the matrix
$W + \lambda_g (H H^\top)^{-1}$ appearing in the proof of Theorem 2 (line 376) is symmetric
positive definite. -/
theorem posDef_add_smul_inv_mul_transpose_self {H : Matrix n D ℝ} {W : Matrix n n ℝ}
    {lamG : ℝ} (hW : W.PosDef) (hH : Function.Surjective H.mulVec) (hlam : 0 < lamG) :
    (W + lamG • (H * Hᵀ)⁻¹).PosDef :=
  hW.add_posSemidef
    ((posDef_mul_transpose_self_of_surjective hH).inv.posSemidef.smul hlam.le)

omit [DecidableEq D] in
/-- When $W \succ 0$, $H$ has full row rank, and $\lambda_g > 0$,
$W + \lambda_g (H H^\top)^{-1}$ is invertible (`IsUnit`). -/
theorem isUnit_add_smul_inv_mul_transpose_self {H : Matrix n D ℝ} {W : Matrix n n ℝ}
    {lamG : ℝ} (hW : W.PosDef) (hH : Function.Surjective H.mulVec) (hlam : 0 < lamG) :
    IsUnit (W + lamG • (H * Hᵀ)⁻¹) :=
  (posDef_add_smul_inv_mul_transpose_self hW hH hlam).isUnit

/-- **Push-through reformulation of the weighted soft projector in Theorem 2**
(Section IV, proof of Theorem 2, lines 371–377): when $W \succ 0$, $H$ has full row rank
(`Function.Surjective H.mulVec`), and $\lambda_g > 0$,
$$H (H^\top W H + \lambda_g I)^{-1} H^\top = \left(W + \lambda_g (H H^\top)^{-1}\right)^{-1}.$$ -/
theorem weightedSoftProj_eq_inv_add_smul_inv_mul_transpose_self
    {H : Matrix n D ℝ} {W : Matrix n n ℝ} {lamG : ℝ}
    (hW : W.PosDef) (hH : Function.Surjective H.mulVec) (hlam : 0 < lamG) :
    weightedSoftProj H W lamG = (W + lamG • (H * Hᵀ)⁻¹)⁻¹ := by
  set M := Hᵀ * W * H + lamG • (1 : Matrix D D ℝ)
  set G := H * Hᵀ
  have hdetM : IsUnit M.det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_weight_mul_self_add_smul hW hlam)
  have hdetG : IsUnit G.det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_self_of_surjective hH)
  refine (Matrix.inv_eq_right_inv ?_).symm
  have h1 : W * (H * M⁻¹ * Hᵀ) = G⁻¹ * H * ((Hᵀ * W * H) * M⁻¹) * Hᵀ := by
    calc W * (H * M⁻¹ * Hᵀ)
        = (G⁻¹ * G) * (W * (H * M⁻¹ * Hᵀ)) := by
          rw [nonsing_inv_mul G hdetG, Matrix.one_mul]
      _ = G⁻¹ * H * ((Hᵀ * W * H) * M⁻¹) * Hᵀ := by
          simp only [G, Matrix.mul_assoc]
  have h2 : (lamG • G⁻¹) * (H * M⁻¹ * Hᵀ) =
      G⁻¹ * H * ((lamG • (1 : Matrix D D ℝ)) * M⁻¹) * Hᵀ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc]
  rw [weightedSoftProj_def, Matrix.add_mul, h1, h2]
  have h3 : G⁻¹ * H * ((Hᵀ * W * H) * M⁻¹) * Hᵀ +
      G⁻¹ * H * ((lamG • (1 : Matrix D D ℝ)) * M⁻¹) * Hᵀ =
      G⁻¹ * H * (M * M⁻¹) * Hᵀ := by
    simp only [M, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  rw [h3, mul_nonsing_inv M hdetM, Matrix.mul_one, Matrix.mul_assoc G⁻¹ H Hᵀ,
    nonsing_inv_mul G hdetG]

/-- **Reformulation of the unconstrained DeePC solution in the proof of Theorem 2**
(Section IV, lines 378–380): when $W \succ 0$, $H$ has full row rank, and $\lambda_g > 0$,
$$w^\star_{\mathrm{DeePC}} = \left(W + \lambda_g (H H^\top)^{-1}\right)^{-1} W w_0.$$ -/
theorem deePCOptTraj_eq_inv_add_smul_inv_mul_transpose_self
    {H : Matrix n D ℝ} {W : Matrix n n ℝ} (w₀ : n → ℝ) {lamG : ℝ}
    (hW : W.PosDef) (hH : Function.Surjective H.mulVec) (hlam : 0 < lamG) :
    deePCOptTraj H W w₀ lamG =
      (W + lamG • (H * Hᵀ)⁻¹)⁻¹ *ᵥ (W *ᵥ w₀) := by
  rw [deePCOptTraj_eq_weightedSoftProj_mul_weight_mulVec,
    weightedSoftProj_eq_inv_add_smul_inv_mul_transpose_self hW hH hlam,
    mulVec_mulVec]

private lemma continuousAt_matrix_inv_of_isUnit {A : Matrix n n ℝ} (hA : IsUnit A) :
    ContinuousAt (fun X : Matrix n n ℝ ↦ X⁻¹) A := by
  have hdetA : A.det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hA).ne_zero
  have hdet_cont : Continuous (fun X : Matrix n n ℝ ↦ X.det) := Continuous.matrix_det continuous_id
  have hadj_cont : Continuous (fun X : Matrix n n ℝ ↦ X.adjugate) :=
    Continuous.matrix_adjugate continuous_id
  have hinv_eq : (fun X : Matrix n n ℝ ↦ X⁻¹) =
      fun X : Matrix n n ℝ ↦ (X.det)⁻¹ • X.adjugate := by
    ext X i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hdet_cont.continuousAt.inv₀ hdetA).smul hadj_cont.continuousAt

/-- **Theorem 2 (`thm:generalizing_DeePC`, Section IV, lines 363–392)**:
Let $w^\star_{\mathrm{DeePC}}$ and $w^\star_{(9)}(\delta)$ be the unconstrained solutions to
DeePC Problem (4) and soft-projection Problem (9) (`eq:indicator_approx`), respectively, with
$\mathcal{C} = \mathbb{R}^{qL}$. Assume $W \succ 0$, $H$ has full row rank
(`Function.Surjective H.mulVec`), and $\lambda_g > 0$. If $\hat{\alpha} = \lambda_g$, then
$$w^\star_{(9)}(\delta) \to w^\star_{\mathrm{DeePC}} \quad \text{as } \delta \to 0^+.$$ -/
theorem thm_generalizing_DeePC {H : Matrix n D ℝ} {W : Matrix n n ℝ} (w₀ : n → ℝ)
    {lamG : ℝ} (hW : W.PosDef) (hH : Function.Surjective H.mulVec) (hlam : 0 < lamG) :
    Tendsto (fun delta : ℝ ↦ linearSoftProjOptTraj H W w₀ lamG delta)
      (𝓝[>] 0) (𝓝 (deePCOptTraj H W w₀ lamG)) := by
  have hEqOn : (fun delta : ℝ ↦ linearSoftProjOptTraj H W w₀ lamG delta) =ᶠ[𝓝[>] 0]
      fun delta : ℝ ↦ (W + lamG • (H * Hᵀ + delta • 1)⁻¹)⁻¹ *ᵥ (W *ᵥ w₀) :=
    eventually_nhdsWithin_of_forall fun delta (hdelta : 0 < delta) ↦
      linearSoftProjOptTraj_eq_inv_add_inv H W w₀ lamG hdelta
  rw [tendsto_congr' hEqOn,
    deePCOptTraj_eq_inv_add_smul_inv_mul_transpose_self w₀ hW hH hlam]
  have hunit_G0 : IsUnit (H * Hᵀ + (0 : ℝ) • (1 : Matrix n n ℝ)) := by
    simpa using isUnit_mul_transpose_self_of_surjective hH
  have hunit_A0 : IsUnit (W + lamG • (H * Hᵀ + (0 : ℝ) • (1 : Matrix n n ℝ))⁻¹) := by
    simpa using isUnit_add_smul_inv_mul_transpose_self hW hH hlam
  have hF1 : ContinuousAt (fun delta : ℝ ↦ H * Hᵀ + delta • (1 : Matrix n n ℝ)) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hF2 : ContinuousAt (fun delta : ℝ ↦ (H * Hᵀ + delta • (1 : Matrix n n ℝ))⁻¹) 0 :=
    ContinuousAt.comp (g := fun X : Matrix n n ℝ ↦ X⁻¹)
      (f := fun delta : ℝ ↦ H * Hᵀ + delta • (1 : Matrix n n ℝ))
      (continuousAt_matrix_inv_of_isUnit hunit_G0) hF1
  have hF3 : ContinuousAt
      (fun delta : ℝ ↦ W + lamG • (H * Hᵀ + delta • (1 : Matrix n n ℝ))⁻¹) 0 :=
    continuousAt_const.add (hF2.const_smul lamG)
  have hF4 : ContinuousAt
      (fun delta : ℝ ↦ (W + lamG • (H * Hᵀ + delta • (1 : Matrix n n ℝ))⁻¹)⁻¹) 0 :=
    ContinuousAt.comp (g := fun X : Matrix n n ℝ ↦ X⁻¹)
      (f := fun delta : ℝ ↦ W + lamG • (H * Hᵀ + delta • (1 : Matrix n n ℝ))⁻¹)
      (continuousAt_matrix_inv_of_isUnit hunit_A0) hF3
  let evalVec : Matrix n n ℝ →ₗ[ℝ] (n → ℝ) :=
    { toFun := fun X ↦ X *ᵥ (W *ᵥ w₀)
      map_add' := fun X Y ↦ add_mulVec X Y (W *ᵥ w₀)
      map_smul' := fun c X ↦ by simp [smul_mulVec] }
  have hF5 : ContinuousAt
      (fun delta : ℝ ↦ (W + lamG • (H * Hᵀ + delta • (1 : Matrix n n ℝ))⁻¹)⁻¹ *ᵥ (W *ᵥ w₀)) 0 :=
    ContinuousAt.comp (g := evalVec)
      (f := fun delta : ℝ ↦ (W + lamG • (H * Hᵀ + delta • (1 : Matrix n n ℝ))⁻¹)⁻¹)
      evalVec.continuous_of_finiteDimensional.continuousAt hF4
  have hval0 : (W + lamG • (H * Hᵀ + (0 : ℝ) • (1 : Matrix n n ℝ))⁻¹)⁻¹ *ᵥ (W *ᵥ w₀) =
      (W + lamG • (H * Hᵀ)⁻¹)⁻¹ *ᵥ (W *ᵥ w₀) := by simp
  simpa [hval0] using hF5.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Section IV.A: Comparison of the Proposed Control Formulations (Eigenvalue Filtering) -/

/-- The closed-form solution operator
$M_{(8)} := (I + \alpha \delta^2 (H H^\top + \delta I)^{-2})^{-1}$
mapping $w_0$ to the unconstrained solution of Problem (8) when $W = I$
(Section IV.A, line 420). -/
@[expose, nolint defsWithUnderscore]
noncomputable def solutionMapSquared (H : Matrix n D ℝ) (alpha delta : ℝ) :
    Matrix n n ℝ :=
  (1 + (alpha * delta ^ 2) • ((H * Hᵀ + delta • 1)⁻¹ * (H * Hᵀ + delta • 1)⁻¹))⁻¹

omit [DecidableEq D] in
/-- Definitional expansion of `solutionMapSquared`. -/
theorem solutionMapSquared_def (H : Matrix n D ℝ) (alpha delta : ℝ) :
    solutionMapSquared H alpha delta =
      (1 + (alpha * delta ^ 2) • ((H * Hᵀ + delta • 1)⁻¹ * (H * Hᵀ + delta • 1)⁻¹))⁻¹ := rfl

/-- When $W = I$ and $\delta > 0$, the unconstrained optimal trajectory of Problem (8) equals
$M_{(8)} w_0$ (Section IV.A, lines 414–420). -/
theorem squaredSoftProjOptTraj_one_eq_solutionMapSquared_mulVec (H : Matrix n D ℝ)
    (w₀ : n → ℝ) (alpha : ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    squaredSoftProjOptTraj H 1 w₀ alpha delta =
      solutionMapSquared H alpha delta *ᵥ w₀ := by
  rw [squaredSoftProjOptTraj_def, one_mulVec, one_sub_softProj_eq_smul_inv H hdelta,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_assoc, ← sq,
    solutionMapSquared_def]

/-- The closed-form solution operator
$M_{(9)} := (I + \hat{\alpha} (H H^\top + \delta I)^{-1})^{-1}$
mapping $w_0$ to the unconstrained solution of Problem (9) when $W = I$
(Section IV.A, line 421). -/
@[expose, nolint defsWithUnderscore]
noncomputable def solutionMapLinear (H : Matrix n D ℝ) (alphaHat delta : ℝ) :
    Matrix n n ℝ :=
  (1 + alphaHat • (H * Hᵀ + delta • 1)⁻¹)⁻¹

omit [DecidableEq D] in
/-- Definitional expansion of `solutionMapLinear`. -/
theorem solutionMapLinear_def (H : Matrix n D ℝ) (alphaHat delta : ℝ) :
    solutionMapLinear H alphaHat delta =
      (1 + alphaHat • (H * Hᵀ + delta • 1)⁻¹)⁻¹ := rfl

/-- When $W = I$ and $\delta > 0$, the unconstrained optimal trajectory of Problem (9) equals
$M_{(9)} w_0$ (Section IV.A, lines 414–421). -/
theorem linearSoftProjOptTraj_one_eq_solutionMapLinear_mulVec (H : Matrix n D ℝ)
    (w₀ : n → ℝ) (alphaHat : ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    linearSoftProjOptTraj H 1 w₀ alphaHat delta =
      solutionMapLinear H alphaHat delta *ᵥ w₀ := by
  rw [linearSoftProjOptTraj_eq_inv_add_inv H 1 w₀ alphaHat hdelta, one_mulVec,
    solutionMapLinear_def]

/-- The second-order eigenvalue filter function for $M_{(8)}$ (Section IV.A, line 425):
$$\lambda_i(M_{(8)}) =
  \frac{(\sigma_i^2 + \delta)^2}{(\sigma_i^2 + \delta)^2 + \alpha \delta^2}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def eigenvalueSquaredFilter (sigma alpha delta : ℝ) : ℝ :=
  (sigma ^ 2 + delta) ^ 2 / ((sigma ^ 2 + delta) ^ 2 + alpha * delta ^ 2)

/-- Definitional expansion of `eigenvalueSquaredFilter`. -/
theorem eigenvalueSquaredFilter_def (sigma alpha delta : ℝ) :
    eigenvalueSquaredFilter sigma alpha delta =
      (sigma ^ 2 + delta) ^ 2 / ((sigma ^ 2 + delta) ^ 2 + alpha * delta ^ 2) := rfl

/-- The first-order eigenvalue filter function for $M_{(9)}$ (Section IV.A, line 425):
$$\lambda_i(M_{(9)}) = \frac{\sigma_i^2 + \delta}{\sigma_i^2 + \delta + \hat{\alpha}}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def eigenvalueLinearFilter (sigma alphaHat delta : ℝ) : ℝ :=
  (sigma ^ 2 + delta) / (sigma ^ 2 + delta + alphaHat)

/-- Definitional expansion of `eigenvalueLinearFilter`. -/
theorem eigenvalueLinearFilter_def (sigma alphaHat delta : ℝ) :
    eigenvalueLinearFilter sigma alphaHat delta =
      (sigma ^ 2 + delta) / (sigma ^ 2 + delta + alphaHat) := rfl

omit [DecidableEq D] in
/-- **Eigenvalue equation for the second-order solution operator $M_{(8)}$**
(Section IV.A, line 425): if $v \in \mathbb{R}^{qL}$ is an eigenvector of $H H^\top$ with
eigenvalue $\sigma^2$, $\alpha \ge 0$, and $\delta > 0$, then $v$ is an eigenvector of
$M_{(8)}$ (`solutionMapSquared H alpha delta`) with eigenvalue
$\frac{(\sigma^2 + \delta)^2}{(\sigma^2 + \delta)^2 + \alpha \delta^2}$. -/
theorem solutionMapSquared_mulVec_of_mul_transpose_mulVec_eq (H : Matrix n D ℝ)
    {v : n → ℝ} {sigma alpha delta : ℝ} (halpha : 0 ≤ alpha) (hdelta : 0 < delta)
    (heig : (H * Hᵀ) *ᵥ v = (sigma ^ 2) • v) :
    solutionMapSquared H alpha delta *ᵥ v =
      eigenvalueSquaredFilter sigma alpha delta • v := by
  have hdenom1 : 0 < sigma ^ 2 + delta := by positivity
  have hdenom2 : 0 < (sigma ^ 2 + delta) ^ 2 + alpha * delta ^ 2 := by positivity
  have hdet1 : IsUnit (H * Hᵀ + delta • 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_self_add_smul H hdelta)
  have h1 : (H * Hᵀ + delta • 1) *ᵥ v = (sigma ^ 2 + delta) • v := by
    rw [add_mulVec, heig, smul_mulVec, one_mulVec, ← add_smul]
  have hinv_v : (H * Hᵀ + delta • 1)⁻¹ *ᵥ v = (sigma ^ 2 + delta)⁻¹ • v := by
    have h2 := congrArg ((H * Hᵀ + delta • 1)⁻¹ *ᵥ ·) h1
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet1, one_mulVec, mulVec_smul] at h2
    have h3 := congrArg ((sigma ^ 2 + delta)⁻¹ • ·) h2
    simpa [smul_smul, inv_mul_cancel₀ hdenom1.ne'] using h3.symm
  have hinv2_v : ((H * Hᵀ + delta • 1)⁻¹ * (H * Hᵀ + delta • 1)⁻¹) *ᵥ v =
      ((sigma ^ 2 + delta) ^ 2)⁻¹ • v := by
    rw [← mulVec_mulVec, hinv_v, mulVec_smul, hinv_v, smul_smul, ← mul_inv,
      ← sq (sigma ^ 2 + delta)]
  set K := 1 + (alpha * delta ^ 2) • ((H * Hᵀ + delta • 1)⁻¹ * (H * Hᵀ + delta • 1)⁻¹)
  have hK_PD : K.PosDef := by
    have hsymm : ((H * Hᵀ + delta • 1)⁻¹)ᵀ = (H * Hᵀ + delta • 1)⁻¹ := by
      have hHsymm : (H * Hᵀ + delta • (1 : Matrix n n ℝ)).IsSymm := by
        simp [IsSymm]
      rw [transpose_nonsing_inv, hHsymm.eq]
    have hPSD : ((H * Hᵀ + delta • 1)⁻¹ * (H * Hᵀ + delta • 1)⁻¹).PosSemidef := by
      have h := posSemidef_self_mul_conjTranspose (H * Hᵀ + delta • 1)⁻¹
      rwa [conjTranspose_eq_transpose_of_trivial, hsymm] at h
    exact Matrix.PosDef.one.add_posSemidef (hPSD.smul (by positivity))
  have hdetK : IsUnit K.det := (isUnit_iff_isUnit_det _).mp hK_PD.isUnit
  have hKv : K *ᵥ v = (eigenvalueSquaredFilter sigma alpha delta)⁻¹ • v := by
    dsimp [K]
    rw [add_mulVec, one_mulVec, smul_mulVec, hinv2_v, smul_smul]
    conv_lhs => arg 1; rw [← one_smul ℝ v]
    rw [← add_smul]
    congr 1
    rw [eigenvalueSquaredFilter_def]
    field_simp [hdenom1.ne', hdenom2.ne']
  have h4 := congrArg (K⁻¹ *ᵥ ·) hKv
  rw [mulVec_mulVec, nonsing_inv_mul K hdetK, one_mulVec, mulVec_smul] at h4
  have hpos_eig : 0 < eigenvalueSquaredFilter sigma alpha delta := by
    rw [eigenvalueSquaredFilter_def]; positivity
  have h5 := congrArg (eigenvalueSquaredFilter sigma alpha delta • ·) h4
  simpa [solutionMapSquared_def, K, smul_smul, mul_inv_cancel₀ hpos_eig.ne'] using h5.symm

omit [DecidableEq D] in
/-- **Eigenvalue equation for the first-order solution operator $M_{(9)}$**
(Section IV.A, line 425): if $v \in \mathbb{R}^{qL}$ is an eigenvector of $H H^\top$ with
eigenvalue $\sigma^2$, $\hat{\alpha} \ge 0$, and $\delta > 0$, then $v$ is an eigenvector of
$M_{(9)}$ (`solutionMapLinear H alphaHat delta`) with eigenvalue
$\frac{\sigma^2 + \delta}{\sigma^2 + \delta + \hat{\alpha}}$. -/
theorem solutionMapLinear_mulVec_of_mul_transpose_mulVec_eq (H : Matrix n D ℝ)
    {v : n → ℝ} {sigma alphaHat delta : ℝ} (halpha : 0 ≤ alphaHat) (hdelta : 0 < delta)
    (heig : (H * Hᵀ) *ᵥ v = (sigma ^ 2) • v) :
    solutionMapLinear H alphaHat delta *ᵥ v =
      eigenvalueLinearFilter sigma alphaHat delta • v := by
  have hdenom1 : 0 < sigma ^ 2 + delta := by positivity
  have hdenom2 : 0 < sigma ^ 2 + delta + alphaHat := by positivity
  have hdet1 : IsUnit (H * Hᵀ + delta • 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_mul_transpose_self_add_smul H hdelta)
  have h1 : (H * Hᵀ + delta • 1) *ᵥ v = (sigma ^ 2 + delta) • v := by
    rw [add_mulVec, heig, smul_mulVec, one_mulVec, ← add_smul]
  have hinv_v : (H * Hᵀ + delta • 1)⁻¹ *ᵥ v = (sigma ^ 2 + delta)⁻¹ • v := by
    have h2 := congrArg ((H * Hᵀ + delta • 1)⁻¹ *ᵥ ·) h1
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet1, one_mulVec, mulVec_smul] at h2
    have h3 := congrArg ((sigma ^ 2 + delta)⁻¹ • ·) h2
    simpa [smul_smul, inv_mul_cancel₀ hdenom1.ne'] using h3.symm
  set K := (1 : Matrix n n ℝ) + alphaHat • (H * Hᵀ + delta • 1)⁻¹
  have hK_PD : K.PosDef :=
    Matrix.PosDef.one.add_posSemidef
      ((posDef_mul_transpose_self_add_smul H hdelta).inv.posSemidef.smul halpha)
  have hdetK : IsUnit K.det := (isUnit_iff_isUnit_det _).mp hK_PD.isUnit
  have hKv : K *ᵥ v = (eigenvalueLinearFilter sigma alphaHat delta)⁻¹ • v := by
    dsimp [K]
    rw [add_mulVec, one_mulVec, smul_mulVec, hinv_v, smul_smul]
    conv_lhs => arg 1; rw [← one_smul ℝ v]
    rw [← add_smul]
    congr 1
    rw [eigenvalueLinearFilter_def]
    field_simp [hdenom1.ne', hdenom2.ne']
  have h4 := congrArg (K⁻¹ *ᵥ ·) hKv
  rw [mulVec_mulVec, nonsing_inv_mul K hdetK, one_mulVec, mulVec_smul] at h4
  have hpos_eig : 0 < eigenvalueLinearFilter sigma alphaHat delta := by
    rw [eigenvalueLinearFilter_def]; positivity
  have h5 := congrArg (eigenvalueLinearFilter sigma alphaHat delta • ·) h4
  simpa [solutionMapLinear_def, K, smul_smul, mul_inv_cancel₀ hpos_eig.ne'] using h5.symm

end NovelControlFormulations

/-! ### Section V: Online Data-Driven Control and Rank-One Soft-Projector Updates -/

section OnlineDataDrivenControl

variable {n D : Type*} [Fintype n] [DecidableEq n] [Fintype D] [DecidableEq D]

/-- Appending a new column trajectory $w^\mathrm{d}_{t-L,t} \in \mathbb{R}^{qL}$ to the previous
data matrix $H_{t-1} \in \mathbb{R}^{qL \times D}$ to form $H_t = [H_{t-1}\ w^\mathrm{d}_{t-L,t}]$
(Section V, lines 450–454). -/
@[expose, nolint defsWithUnderscore]
def appendCol (H : Matrix n D ℝ) (w : n → ℝ) : Matrix n (D ⊕ Unit) ℝ :=
  Matrix.of fun i ↦ Sum.elim (H i) (fun _ ↦ w i)

omit [Fintype n] [DecidableEq n] [Fintype D] [DecidableEq D] in
/-- Entrywise evaluation of `appendCol H w` on a left column index `Sum.inl j`. -/
@[simp, grind =]
theorem appendCol_inl (H : Matrix n D ℝ) (w : n → ℝ) (i : n) (j : D) :
    appendCol H w i (Sum.inl j) = H i j := rfl

omit [Fintype n] [DecidableEq n] [Fintype D] [DecidableEq D] in
/-- Entrywise evaluation of `appendCol H w` on the appended column index `Sum.inr u`. -/
@[simp, grind =]
theorem appendCol_inr (H : Matrix n D ℝ) (w : n → ℝ) (i : n) (u : Unit) :
    appendCol H w i (Sum.inr u) = w i := rfl

omit [Fintype n] [DecidableEq n] [DecidableEq D] in
/-- Rank-one outer-product update of the empirical Gram matrix $H_t H_t^\top$:
$$H_t H_t^\top = H_{t-1} H_{t-1}^\top + w w^\top.$$ -/
theorem appendCol_mul_transpose (H : Matrix n D ℝ) (w : n → ℝ) :
    appendCol H w * (appendCol H w)ᵀ = H * Hᵀ + vecMulVec w w := by
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply, vecMulVec_apply]

/-- The online residual vector $\tilde{w}_t := (I - \tilde{P}_{H_{t-1}}^W W) w^\mathrm{d}_{t-L,t}$
from **Proposition 1** (`prop:update`, line 470). -/
@[expose, nolint defsWithUnderscore]
noncomputable def onlineResidual (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (delta : ℝ) (w : n → ℝ) : n → ℝ :=
  (1 - weightedSoftProj H W delta * W) *ᵥ w

/-- Definitional expansion of `onlineResidual`. -/
theorem onlineResidual_def (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (delta : ℝ) (w : n → ℝ) :
    onlineResidual H W delta w = (1 - weightedSoftProj H W delta * W) *ᵥ w := rfl

/-- The normalization factor $\gamma_t := 1 + \frac{1}{\delta_{t-1}} \tilde{w}_t^\top W
w^\mathrm{d}_{t-L,t}$ from **Proposition 1** (`prop:update`, line 471). -/
@[expose, nolint defsWithUnderscore]
noncomputable def onlineGamma (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (delta : ℝ) (w : n → ℝ) : ℝ :=
  1 + (1 / delta) * (onlineResidual H W delta w ⬝ᵥ (W *ᵥ w))

/-- Definitional expansion of `onlineGamma`. -/
theorem onlineGamma_def (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (delta : ℝ) (w : n → ℝ) :
    onlineGamma H W delta w =
      1 + (1 / delta) * (onlineResidual H W delta w ⬝ᵥ (W *ᵥ w)) := rfl

/-- The rank-one soft-projector update formula on the right-hand side of Equation (10)
(`eq:req_formula_weighted`, **Proposition 1**, line 466):
$$\tilde{P}_{H_{t-1}}^W + \frac{1}{\gamma_t \delta_{t-1}} \tilde{w}_t \tilde{w}_t^\top.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def onlineSoftProjUpdate (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (delta : ℝ) (w : n → ℝ) : Matrix n n ℝ :=
  weightedSoftProj H W delta +
    (1 / (onlineGamma H W delta w * delta)) •
      vecMulVec (onlineResidual H W delta w) (onlineResidual H W delta w)

/-- Definitional expansion of `onlineSoftProjUpdate`. -/
theorem onlineSoftProjUpdate_def (H : Matrix n D ℝ) (W : Matrix n n ℝ)
    (delta : ℝ) (w : n → ℝ) :
    onlineSoftProjUpdate H W delta w =
      weightedSoftProj H W delta +
        (1 / (onlineGamma H W delta w * delta)) •
          vecMulVec (onlineResidual H W delta w) (onlineResidual H W delta w) := rfl

omit [DecidableEq n] [DecidableEq D] in
/-- The trace-based regularization parameter $\delta_t := \epsilon \cdot \mathrm{tr}(H_t H_t^\top)$
from **Proposition 1** (`prop:update`, line 472). -/
@[expose, nolint defsWithUnderscore]
def traceRegParam (eps : ℝ) (H : Matrix n D ℝ) : ℝ :=
  eps * (H * Hᵀ).trace

omit [DecidableEq n] [DecidableEq D] in
/-- Definitional expansion of `traceRegParam`. -/
theorem traceRegParam_def (eps : ℝ) (H : Matrix n D ℝ) :
    traceRegParam eps H = eps * (H * Hᵀ).trace := rfl

omit [DecidableEq n] [Fintype D] [DecidableEq D] in
/-- The recursive regularization parameter update $\delta_t = \delta_{t-1} + \epsilon \|w\|_2^2$
from **Proposition 1** (`prop:update`, line 472). -/
@[expose, nolint defsWithUnderscore]
noncomputable def onlineDeltaUpdate (deltaPrev eps : ℝ) (w : n → ℝ) : ℝ :=
  deltaPrev + eps * (w ⬝ᵥ w)

omit [DecidableEq n] [Fintype D] [DecidableEq D] in
/-- Definitional expansion of `onlineDeltaUpdate`. -/
theorem onlineDeltaUpdate_def (deltaPrev eps : ℝ) (w : n → ℝ) :
    onlineDeltaUpdate deltaPrev eps w = deltaPrev + eps * (w ⬝ᵥ w) := rfl

omit [DecidableEq n] [DecidableEq D] in
/-- **Proposition 1, trace regularization recursion (`prop:update`, line 472)**:
for $H_t = [H_{t-1}\ w]$,
$$\delta_t = \epsilon \cdot \mathrm{tr}(H_t H_t^\top) =
  \epsilon \cdot \mathrm{tr}(H_{t-1} H_{t-1}^\top) + \epsilon \|w\|_2^2.$$ -/
theorem prop_update_delta (eps : ℝ) (H : Matrix n D ℝ) (w : n → ℝ) :
    traceRegParam eps (appendCol H w) =
      onlineDeltaUpdate (traceRegParam eps H) eps w := by
  have htr : (vecMulVec w w).trace = w ⬝ᵥ w := by
    simp [Matrix.trace, diag, vecMulVec_apply, dotProduct]
  rw [traceRegParam_def, appendCol_mul_transpose, trace_add, htr,
    onlineDeltaUpdate_def, traceRegParam_def, mul_add]

/-- Covariance-inverse representation of the online residual vector: for $W \succ 0$ and
$\delta > 0$,
$$\tilde{w}_t = (I - \tilde{P}_{H_{t-1}}^W W) w =
  \left(\frac{1}{\delta} W H_{t-1} H_{t-1}^\top W + W\right)^{-1} (W w).$$ -/
theorem onlineResidual_eq_inv_mulVec (H : Matrix n D ℝ) {W : Matrix n n ℝ} {delta : ℝ}
    (hW : W.PosDef) (hdelta : 0 < delta) (w : n → ℝ) :
    onlineResidual H W delta w =
      ((1 / delta) • (W * (H * Hᵀ) * W) + W)⁻¹ *ᵥ (W *ᵥ w) := by
  have hdetW : IsUnit W.det := (isUnit_iff_isUnit_det _).mp hW.isUnit
  rw [onlineResidual_def, weightedSoftProj_eq_inv_sub_inv H hW hdelta,
    Matrix.sub_mul, nonsing_inv_mul W hdetW, sub_sub_cancel, mulVec_mulVec]

/-- For $W \succ 0$ and $\delta > 0$, the online normalization factor $\gamma_t$ satisfies
$\gamma_t \ge 1 > 0$. -/
theorem one_le_onlineGamma (H : Matrix n D ℝ) {W : Matrix n n ℝ} {delta : ℝ}
    (hW : W.PosDef) (hdelta : 0 < delta) (w : n → ℝ) :
    1 ≤ onlineGamma H W delta w := by
  rw [onlineGamma_def, onlineResidual_eq_inv_mulVec H hW hdelta w]
  have hPD : ((1 / delta) • (W * (H * Hᵀ) * W) + W)⁻¹.PosDef :=
    (posDef_smul_weight_mul_self_transpose_mul_weight_add H hW hdelta).inv
  have hdot_nonneg : 0 ≤ (((1 / delta) • (W * (H * Hᵀ) * W) + W)⁻¹ *ᵥ (W *ᵥ w)) ⬝ᵥ (W *ᵥ w) := by
    rw [dotProduct_comm]
    exact hPD.posSemidef.dotProduct_mulVec_nonneg (W *ᵥ w)
  have hprod_nonneg : 0 ≤ (1 / delta) *
      ((((1 / delta) • (W * (H * Hᵀ) * W) + W)⁻¹ *ᵥ (W *ᵥ w)) ⬝ᵥ (W *ᵥ w)) :=
    mul_nonneg (div_nonneg zero_le_one hdelta.le) hdot_nonneg
  linarith

/-- Positivity of `onlineGamma`: for $W \succ 0$ and $\delta > 0$, $0 < \gamma_t$. -/
theorem onlineGamma_pos (H : Matrix n D ℝ) {W : Matrix n n ℝ} {delta : ℝ}
    (hW : W.PosDef) (hdelta : 0 < delta) (w : n → ℝ) :
    0 < onlineGamma H W delta w :=
  lt_of_lt_of_le zero_lt_one (one_le_onlineGamma H hW hdelta w)

/-- **Proposition 1, rank-one soft-projector update (`prop:update`, Equation (10), lines 463–471)**:
for $W \succ 0$, $\delta > 0$, and $H_t = [H_{t-1}\ w^\mathrm{d}_{t-L,t}]$, the weighted soft
projector at regularization parameter $\delta = \delta_{t-1}$ satisfies the exact rank-one
update
$$\tilde{P}_{H_t}^W(\delta) = \tilde{P}_{H_{t-1}}^W(\delta) +
  \frac{1}{\gamma_t \delta} \tilde{w}_t \tilde{w}_t^\top.$$ -/
theorem prop_update_softProj (H : Matrix n D ℝ) {W : Matrix n n ℝ} {delta : ℝ}
    (hW : W.PosDef) (hdelta : 0 < delta) (w : n → ℝ) :
    weightedSoftProj (appendCol H w) W delta =
      onlineSoftProjUpdate H W delta w := by
  set K₀ := (1 / delta) • (W * (H * Hᵀ) * W) + W
  set K₁ := (1 / delta) • (W * (appendCol H w * (appendCol H w)ᵀ) * W) + W
  set u := W *ᵥ w
  set wTilde := onlineResidual H W delta w
  set gam := onlineGamma H W delta w
  have hK₀_PD : K₀.PosDef := posDef_smul_weight_mul_self_transpose_mul_weight_add H hW hdelta
  have hdetK₀ : IsUnit K₀.det := (isUnit_iff_isUnit_det _).mp hK₀_PD.isUnit
  have hW_symm : Wᵀ = W := by simpa [IsSymm] using hW.isHermitian
  have hK₀inv_symm : (K₀⁻¹)ᵀ = K₀⁻¹ := by simpa [IsSymm] using hK₀_PD.inv.isHermitian
  have hW_ij (a b : n) : W a b = W b a := by
    simpa [transpose_apply] using congrFun (congrFun hW_symm b) a
  have hK₀inv_ij (a b : n) : K₀⁻¹ a b = K₀⁻¹ b a := by
    simpa [transpose_apply] using congrFun (congrFun hK₀inv_symm b) a
  have hwTilde_eq : wTilde = K₀⁻¹ *ᵥ u := onlineResidual_eq_inv_mulVec H hW hdelta w
  have hgam_pos : 0 < gam := onlineGamma_pos H hW hdelta w
  have houter_W : W * vecMulVec w w * W = vecMulVec u u := by
    ext i j
    simp only [u, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hW_ij a j]
    ring
  have hK₁_eq : K₁ = K₀ + (1 / delta) • vecMulVec u u := by
    dsimp [K₁, K₀]
    rw [appendCol_mul_transpose, Matrix.mul_add, Matrix.add_mul, smul_add, houter_W]
    abel
  have houter_left : K₀ * vecMulVec wTilde wTilde = vecMulVec u wTilde := by
    have hKw : K₀ *ᵥ wTilde = u := by
      rw [hwTilde_eq, mulVec_mulVec, mul_nonsing_inv K₀ hdetK₀, one_mulVec]
    ext i j
    have hi := congrFun hKw i
    simp only [Matrix.mul_apply, vecMulVec_apply, ← hi, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have houter_right : vecMulVec u u * K₀⁻¹ = vecMulVec u wTilde := by
    have hKw : K₀⁻¹ *ᵥ u = wTilde := hwTilde_eq.symm
    ext i j
    have hj := congrFun hKw j
    simp only [Matrix.mul_apply, vecMulVec_apply, ← hj, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hK₀inv_ij k j]
    ring
  have houter_prod : vecMulVec u u * vecMulVec wTilde wTilde =
      (wTilde ⬝ᵥ u) • vecMulVec u wTilde := by
    ext i j
    change ∑ k, vecMulVec u u i k * vecMulVec wTilde wTilde k j =
      (wTilde ⬝ᵥ u) * vecMulVec u wTilde i j
    simp only [vecMulVec_apply, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hK₁_inv : K₁⁻¹ = K₀⁻¹ - (1 / (gam * delta)) • vecMulVec wTilde wTilde := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hK₁_eq]
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      mul_nonsing_inv K₀ hdetK₀, houter_left, houter_right, houter_prod]
    have hcoeff : (1 / delta) - (1 / (gam * delta)) -
        (1 / (gam * delta)) * ((1 / delta) * (wTilde ⬝ᵥ u)) = 0 := by
      have hdelta_ne : delta ≠ 0 := hdelta.ne'
      have hgam_ne : gam ≠ 0 := hgam_pos.ne'
      have hgam_eq : gam * delta = delta + wTilde ⬝ᵥ u := by
        change (1 + (1 / delta) * (wTilde ⬝ᵥ u)) * delta = delta + wTilde ⬝ᵥ u
        calc (1 + (1 / delta) * (wTilde ⬝ᵥ u)) * delta
            = delta + (1 / delta) * delta * (wTilde ⬝ᵥ u) := by ring
          _ = delta + wTilde ⬝ᵥ u := by rw [one_div_mul_cancel hdelta_ne, one_mul]
      field_simp [hdelta_ne, hgam_ne]
      linarith [hgam_eq]
    ext i j
    change ((1 : Matrix n n ℝ) i j + (1 / delta) * vecMulVec u wTilde i j) -
      (1 / (gam * delta)) * (vecMulVec u wTilde i j +
        (1 / delta) * ((wTilde ⬝ᵥ u) * vecMulVec u wTilde i j)) =
      (1 : Matrix n n ℝ) i j
    linear_combination vecMulVec u wTilde i j * hcoeff
  rw [weightedSoftProj_eq_inv_sub_inv (appendCol H w) hW hdelta,
    onlineSoftProjUpdate_def, weightedSoftProj_eq_inv_sub_inv H hW hdelta]
  change W⁻¹ - K₁⁻¹ =
    W⁻¹ - K₀⁻¹ + (1 / (gam * delta)) • vecMulVec wTilde wTilde
  rw [hK₁_inv]
  abel

/-- **Unweighted specialization of Proposition 1** (Section V, line 475): for $W = I$ and
$\delta > 0$,
$$\tilde{P}_{H_t}(\delta) = \tilde{P}_{H_{t-1}}(\delta) +
  \frac{1}{\gamma_t \delta} \tilde{w}_t \tilde{w}_t^\top,$$
where $\tilde{w}_t = (I - \tilde{P}_{H_{t-1}}) w$ and
$\gamma_t = 1 + \frac{1}{\delta} \tilde{w}_t^\top w$. -/
theorem prop_update_unweighted (H : Matrix n D ℝ) {delta : ℝ} (hdelta : 0 < delta)
    (w : n → ℝ) :
    softProj (appendCol H w) delta = onlineSoftProjUpdate H 1 delta w := by
  rw [softProj_def, prop_update_softProj H Matrix.PosDef.one hdelta w]

/-- **Universal non-equality in Equation (10) under time-varying $\delta_t \neq \delta_{t-1}$**
(**Proposition 1**, `prop:update`, lines 463–474): for any $W \succ 0$, any data matrix
$H \in \mathbb{R}^{qL \times D}$, any nonzero new trajectory $w \neq 0$, and any $\epsilon > 0$,
$\delta_{t-1} > 0$, updating $\delta_t = \delta_{t-1} + \epsilon \|w\|_2^2 > \delta_{t-1}$
strictly changes the soft projector $\tilde{P}_{H_t}^W(\delta_t)$ away from the rank-one update
right-hand side $\tilde{P}_{H_{t-1}}^W(\delta_{t-1}) + \frac{1}{\gamma_t \delta_{t-1}}
\tilde{w}_t \tilde{w}_t^\top = \tilde{P}_{H_t}^W(\delta_{t-1})$. -/
theorem prop_update_ne_of_time_varying_delta (H : Matrix n D ℝ) {W : Matrix n n ℝ}
    {deltaPrev eps : ℝ} (hW : W.PosDef) (hdelta : 0 < deltaPrev) (heps : 0 < eps)
    {w : n → ℝ} (hw : w ≠ 0) :
    weightedSoftProj (appendCol H w) W (onlineDeltaUpdate deltaPrev eps w) ≠
      onlineSoftProjUpdate H W deltaPrev w := by
  have hw_pos : 0 < w ⬝ᵥ w := by
    rw [← vecL2NormSq_eq_dotProduct]
    exact lt_of_le_of_ne (vecL2NormSq_nonneg w) fun h0 ↦ hw (vecL2NormSq_eq_zero_iff.mp h0.symm)
  set deltaNext := onlineDeltaUpdate deltaPrev eps w
  have hlt : deltaPrev < deltaNext := by
    dsimp [deltaNext, onlineDeltaUpdate]
    nlinarith
  have hdeltaNext : 0 < deltaNext := hdelta.trans hlt
  rw [← prop_update_softProj H hW hdelta w]
  intro hEq
  rw [weightedSoftProj_eq_inv_sub_inv (appendCol H w) hW hdeltaNext,
    weightedSoftProj_eq_inv_sub_inv (appendCol H w) hW hdelta] at hEq
  set G := appendCol H w * (appendCol H w)ᵀ
  set KNext := (1 / deltaNext) • (W * G * W) + W
  set KPrev := (1 / deltaPrev) • (W * G * W) + W
  have hKinv : KNext⁻¹ = KPrev⁻¹ := sub_right_inj.mp hEq
  have hKNext_u : IsUnit KNext :=
    isUnit_smul_weight_mul_self_transpose_mul_weight_add (appendCol H w) hW hdeltaNext
  have hKPrev_u : IsUnit KPrev :=
    isUnit_smul_weight_mul_self_transpose_mul_weight_add (appendCol H w) hW hdelta
  have hK : KNext = KPrev := by
    have h1 := congrArg (·⁻¹) hKinv
    rwa [nonsing_inv_nonsing_inv KNext ((isUnit_iff_isUnit_det _).mp hKNext_u),
      nonsing_inv_nonsing_inv KPrev ((isUnit_iff_isUnit_det _).mp hKPrev_u)] at h1
  have hsmul : (1 / deltaNext) • (W * G * W) = (1 / deltaPrev) • (W * G * W) :=
    add_right_cancel hK
  have hdiff_c : (1 / deltaNext - 1 / deltaPrev : ℝ) ≠ 0 := by
    refine sub_ne_zero.mpr (ne_of_lt ?_)
    exact one_div_lt_one_div_of_lt hdelta hlt
  have hWGW0 : W * G * W = 0 := by
    have hsub : (1 / deltaNext - 1 / deltaPrev) • (W * G * W) = 0 := by
      rw [sub_smul, hsmul, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left hdiff_c
  have hdetW : IsUnit W.det := (isUnit_iff_isUnit_det _).mp hW.isUnit
  have hG0 : G = 0 := by
    calc G = (W⁻¹ * W) * G * (W * W⁻¹) := by
          rw [nonsing_inv_mul W hdetW, mul_nonsing_inv W hdetW, Matrix.one_mul, Matrix.mul_one]
      _ = W⁻¹ * (W * G * W) * W⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hWGW0, Matrix.mul_zero, Matrix.zero_mul]
  have htr0 : G.trace = 0 := by rw [hG0, trace_zero]
  have htr_pos : 0 < G.trace := by
    have hH_nn : 0 ≤ (H * Hᵀ).trace := by
      rw [Matrix.trace]
      exact Finset.sum_nonneg fun i _ ↦ by
        simp only [diag, Matrix.mul_apply, transpose_apply]
        exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (H i j)
    have hww : (vecMulVec w w).trace = w ⬝ᵥ w := by
      simp [Matrix.trace, diag, vecMulVec_apply, dotProduct]
    dsimp [G]
    rw [appendCol_mul_transpose, trace_add, hww]
    linarith
  linarith

/-- **Counterexample to Equation (10) of Proposition 1 under time-varying $\delta_t \neq
\delta_{t-1}$**:
Let $n = \mathrm{Fin}\ 1$, $D = \mathrm{Fin}\ 1$, $W = I_1$, $H_{t-1} = [1]$, $w^\mathrm{d} = [1]$,
and $\epsilon = 1$. Then $\delta_{t-1} = \epsilon \mathrm{tr}(H_{t-1} H_{t-1}^\top) = 1 > 0$ and
$\delta_t = \epsilon \mathrm{tr}(H_t H_t^\top) = \delta_{t-1} + \epsilon \|w^\mathrm{d}\|_2^2 = 2$.
Evaluating the exact weighted soft projector $\tilde{P}_{H_t}^W(\delta_t)$ at the updated parameter
$\delta_t = 2$ gives $\frac{1}{2} I_1$, whereas the rank-one update on the right-hand side of
Equation (10) equals $\tilde{P}_{H_t}^W(\delta_{t-1}) = \frac{2}{3} I_1 \neq \frac{1}{2} I_1$. -/
theorem prop_update_counterexample_time_varying_delta :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let eps : ℝ := 1
    let deltaPrev : ℝ := traceRegParam eps H
    let deltaNext : ℝ := traceRegParam eps (appendCol H w)
    W.PosDef ∧ 0 < eps ∧ 0 < deltaPrev ∧
      deltaNext = onlineDeltaUpdate deltaPrev eps w ∧
      weightedSoftProj (appendCol H w) W deltaNext ≠
        onlineSoftProjUpdate H W deltaPrev w := by
  dsimp only
  have hdeltaPrev : traceRegParam 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    simp [traceRegParam, Matrix.trace]
  have hw_ne : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; norm_num at this
  refine ⟨Matrix.PosDef.one, zero_lt_one, by rw [hdeltaPrev]; exact zero_lt_one,
    prop_update_delta 1 1 (fun _ ↦ 1), ?_⟩
  rw [prop_update_delta]
  exact prop_update_ne_of_time_varying_delta (1 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosDef.one
    (by rw [hdeltaPrev]; exact zero_lt_one) zero_lt_one hw_ne

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- **Joint intended-domain non-vacuity witness**:
an explicit non-degenerate LTI behavioral data-driven control instance with ambient trajectory
space $\mathbb{R}^2$ (`Fin 2`), 1-dimensional restricted behavior $\mathcal{B}_L = \mathrm{col}(B)$
spanned by the orthonormal basis $B = [1, 0]^\top$ ($B^\top B = I_1$), strictly wide data matrix
dimension $D = 3 > qL = 2 > d = 1$, persistently exciting signal matrix $S = [1, 1, 0]$ of full
row rank, non-identity symmetric positive definite weight matrix $W = \mathrm{diag}(2, 1) \neq I_2$,
nonzero measurement noise $E$, noisy full-row-rank data matrix $H = B S + E$, nonzero reference
vector $w_0 = [1, 2]^\top$, and regularization parameters $\delta = \lambda_g = 1 > 0$,
$\epsilon = 1/2 > 0$, simultaneously satisfying all hypotheses of Lemma 1, Theorem 1, Corollary 1,
Remark 1, Remark 2, Theorem 2, and Proposition 1 (including the time-varying-$\delta$ non-equality
theorem). -/
theorem intended_domain_nonvacuity_witness :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ)
      (B : Matrix (Fin 2) (Fin 1) ℝ)
      (S : Matrix (Fin 1) (Fin 3) ℝ)
      (E H : Matrix (Fin 2) (Fin 3) ℝ)
      (w₀ : Fin 2 → ℝ)
      (delta eps : ℝ),
      W.PosDef ∧
      W ≠ 1 ∧
      Bᵀ * B = 1 ∧
      Function.Injective B.mulVec ∧
      Function.Surjective S.mulVec ∧
      Function.Surjective H.mulVec ∧
      H = B * S + E ∧
      E ≠ 0 ∧
      w₀ ≠ 0 ∧
      0 < delta ∧
      0 < eps ∧
      ‖weightedSoftProj H W delta - weightedProj B W‖ ≤
        softProjErrorBound W B S E H delta ∧
      ‖WithLp.toLp 2 (deePCOptTraj H W w₀ delta - behavioralOptTraj B W w₀)‖ ≤
        softProjErrorBound W B S E H delta * ‖WithLp.toLp 2 (W *ᵥ w₀)‖ ∧
      ‖softProj H delta - orthProj B‖ ≤
        unweightedSoftProjErrorBound S E H delta ∧
      Tendsto (fun d : ℝ ↦ linearSoftProjOptTraj H W w₀ delta d)
        (𝓝[>] 0) (𝓝 (deePCOptTraj H W w₀ delta)) ∧
      weightedSoftProj (appendCol H w₀) W delta =
        onlineSoftProjUpdate H W delta w₀ ∧
      weightedSoftProj (appendCol H w₀) W (onlineDeltaUpdate delta eps w₀) ≠
        onlineSoftProjUpdate H W delta w₀ := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let S : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 0]]
  let E : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 0, 1], ![0, 1, 0]]
  let H : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![0, 1, 0]]
  let w₀ : Fin 2 → ℝ := ![1, 2]
  have hW : W.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hW_ne : W ≠ 1 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0
    norm_num [W] at h00
  have hB : Bᵀ * B = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [B, Matrix.mul_apply]
  have hB_inj : Function.Injective B.mulVec := fun x y hxy ↦ by
    have h := congrArg (Bᵀ *ᵥ ·) hxy
    simpa [mulVec_mulVec, hB] using h
  have hS_surj : Function.Surjective S.mulVec := fun y ↦
    ⟨![y 0, 0, 0], by
      ext i; fin_cases i
      simp [S, mulVec, dotProduct, Fin.sum_univ_three]⟩
  have hH_surj : Function.Surjective H.mulVec := fun y ↦
    ⟨![y 0 - y 1, y 1, 0], by
      ext i; fin_cases i <;>
        simp [H, mulVec, dotProduct, Fin.sum_univ_three]⟩
  have hH_eq : H = B * S + E := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [H, B, S, E, Matrix.mul_apply]
  have hE_ne : E ≠ 0 := fun h0 ↦ by
    have h11 := congrFun (congrFun h0 1) 1
    simp [E] at h11
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    have h0' := congrFun h0 0
    simp [w₀] at h0'
  have heps : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨W, B, S, E, H, w₀, 1, 1 / 2,
    hW, hW_ne, hB, hB_inj, hS_surj, hH_surj, hH_eq, hE_ne, hw₀_ne, zero_lt_one, heps,
    thm_bound S E H hW hB hH_eq zero_lt_one,
    cor_deePC_traj_error_bound S E H hW hB hH_eq zero_lt_one w₀,
    rmk_unweighted_bound S E H hB hH_eq zero_lt_one,
    thm_generalizing_DeePC w₀ hW hH_surj zero_lt_one,
    prop_update_softProj H hW zero_lt_one w₀,
    prop_update_ne_of_time_varying_delta H hW zero_lt_one heps hw₀_ne⟩

end OnlineDataDrivenControl

end Papers.arxiv_2604_00900
