module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihao Zhou, "Tight Stochastic Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax
Optimization", arXiv:2609.30877 (v1), https://arxiv.org/abs/2609.30877. Original paper copyright
(c) 2026 Qihao Zhou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/


public import Papers.arxiv_2609_30877.SapdPlusAlg

/-!
# Proximal Subproblem Geometry and Inner SAPD Lyapunov Contraction

Formalizes the proximal subproblem convexity/concavity geometry, saddle-point gap bounds, and
deterministic inner SAPD telescoping Lyapunov bound from Qihao Zhou, "Tight Stochastic
Condition-Number Dependence in Nonconvex-Strongly-Concave Minimax Optimization"
(`arXiv:2609.30877v1`):

1. **Proximal subproblem geometry**: `proxSubObj`, primal strong convexity and smoothness
   inequalities (`proxSubObj_strongConvex_ineq`, `proxSubObj_smooth_ineq`), saddle-point optimality
   and quadratic growth (`saddle_primal_gap_ge`, `saddle_dual_gap_ge`), proximal-point descent and
   perturbation bounds (`primalFun_sub_moreauEnvPhi_ge`, `proxPhi_dist_sq_le`,
   `dualMaximizer_proxPhi_dist_sq_le`), and slice convexity/concavity (`proxSubObj_convexOn`,
   `proxSubObj_concaveOn`).
2. **Inner SAPD Lyapunov bound**: one-step primal and dual descent inequalities
   (`sapd_primal_step`, `sapd_dual_step`), virtual projected noise sequence bound, and the
   telescoping average saddle-gap bound `sapd_inner_loop_bound`.

## Main declarations

* `Papers.arxiv_2609_30877.proxSubObj`
* `Papers.arxiv_2609_30877.saddle_primal_gap_ge`,
  `Papers.arxiv_2609_30877.saddle_dual_gap_ge`,
  `Papers.arxiv_2609_30877.primalFun_sub_moreauEnvPhi_ge`,
  `Papers.arxiv_2609_30877.proxPhi_dist_sq_le`,
  `Papers.arxiv_2609_30877.dualMaximizer_proxPhi_dist_sq_le`
* `Papers.arxiv_2609_30877.sapd_inner_loop_bound`

## Source correspondence

* `\label{app:sapd-specialization}`: `proxSubObj`, `saddle_primal_gap_ge`,
  `saddle_dual_gap_ge`, `proxPhi_dist_sq_le`, `dualMaximizer_proxPhi_dist_sq_le`,
  `sapd_inner_loop_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2609_30877

/-! ### 1. Proximal Subproblem Geometry and Outer Descent Bounds -/

section ProxSubproblem

/-- Quadratically regularized proximal subproblem objective `f(x, y) + L * ‖x - xk‖ ^ 2`. -/
def proxSubObj {dx dy : ℕ} (P : MinimaxProblem dx dy) (L : ℝ)
    (xk x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin dy)) : ℝ :=
  P.f x y + L * ‖x - xk‖ ^ 2

/-- Definitional unfolding of `proxSubObj`. -/
theorem proxSubObj_def {dx dy : ℕ} (P : MinimaxProblem dx dy) (L : ℝ)
    (xk x : EuclideanSpace ℝ (Fin dx)) (y : EuclideanSpace ℝ (Fin dy)) :
    proxSubObj P L xk x y = P.f x y + L * ‖x - xk‖ ^ 2 := rfl

private lemma abs_sub_gradX_inner_le {dx dy : ℕ} {P : MinimaxProblem dx dy} {L : ℝ}
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (x x' : EuclideanSpace ℝ (Fin dx))
    {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ P.Y) :
    |P.f x' y - P.f x y - ⟪gradX P.f x y, x' - x⟫_ℝ| ≤ (L / 2) * ‖x' - x‖ ^ 2 := by
  have hgrad : ∀ w, HasGradientAt (fun z ↦ P.f z y) (gradX P.f w y) w :=
    fun w ↦ hasGradientAt_gradX_of_isJointlySmoothOn hsmooth w hy
  have hlip : ∀ w₁ w₂, ‖gradX P.f w₁ y - gradX P.f w₂ y‖ ≤ L * ‖w₁ - w₂‖ :=
    fun w₁ w₂ ↦ norm_gradX_sub_le_of_isJointlySmoothOn hsmooth w₁ w₂ hy
  set φ : ℝ → ℝ := fun t ↦ P.f (x + t • (x' - x)) y
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (x' - x)) (x' - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x' - x)).const_add x
  have hφ : HasDerivAt φ ⟪gradX P.f x y, x' - x⟫_ℝ 0 := by
    have hg0 : HasFDerivAt (fun z ↦ P.f z y) (innerSL ℝ (gradX P.f x y))
        (x + (0 : ℝ) • (x' - x)) := by
      simpa using Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgrad x)
    simpa [φ, Function.comp_def] using hg0.comp_hasDerivAt (0 : ℝ) hpath
  have hslope_tend : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪gradX P.f x y, x' - x⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hφ.hasDerivWithinAt
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      |(P.f x' y - P.f x y) - slope φ 0 t| ≤ (L / 2) * (1 - t) * ‖x' - x‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hsec := NonsmoothOptimization.abs_combo_sub_le_of_lipschitz_grad hgrad hlip
      x x' (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • x' = x + t • (x' - x) by
      simp only [sub_smul, one_smul, smul_sub]; abel, norm_sub_rev x x'] at hsec
    have hid : (1 - t) * P.f x y + t * P.f x' y - φ t =
        t * ((P.f x' y - P.f x y) - slope φ 0 t) := by
      simp only [slope_def_field, φ, sub_zero, zero_smul, add_zero]
      have htne : t ≠ 0 := ht.1.ne'; field_simp; ring
    change |(1 - t) * P.f x y + t * P.f x' y - φ t| ≤ _ at hsec
    rw [hid, abs_mul, abs_of_pos ht.1] at hsec
    exact le_of_mul_le_mul_left (hsec.trans_eq (by ring)) ht.1
  have hlim : Tendsto (fun t : ℝ ↦ |(P.f x' y - P.f x y) - slope φ 0 t|) (𝓝[>] 0)
      (𝓝 |(P.f x' y - P.f x y) - ⟪gradX P.f x y, x' - x⟫_ℝ|) :=
    (continuous_abs.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp
      hslope_tend
  have hrhs : Tendsto (fun t : ℝ ↦ (L / 2) * (1 - t) * ‖x' - x‖ ^ 2) (𝓝[>] 0)
      (𝓝 ((L / 2) * (1 - 0) * ‖x' - x‖ ^ 2)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto_of_tendsto hlim hrhs hbound

/-- Primal `L`-strong convexity inequality for `proxSubObj P L xk · y`. -/
theorem proxSubObj_strongConvex_ineq {dx dy : ℕ} {P : MinimaxProblem dx dy} {L : ℝ}
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (xk x x' : EuclideanSpace ℝ (Fin dx))
    {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ P.Y) :
    proxSubObj P L xk x y + ⟪gradX P.f x y + (2 * L) • (x - xk), x' - x⟫_ℝ +
        (L / 2) * ‖x' - x‖ ^ 2 ≤ proxSubObj P L xk x' y := by
  have hf := (abs_le.mp (abs_sub_gradX_inner_le hsmooth x x' hy)).1
  have hq : ‖x' - xk‖ ^ 2 = ‖x - xk‖ ^ 2 + 2 * ⟪x - xk, x' - x⟫_ℝ + ‖x' - x‖ ^ 2 := by
    rw [show x' - xk = (x - xk) + (x' - x) by abel, norm_add_sq_real]
  simp only [proxSubObj, inner_add_left, real_inner_smul_left, hq]
  linarith

/-- Primal `(3L)`-smoothness upper inequality for `proxSubObj P L xk · y`. -/
theorem proxSubObj_smooth_ineq {dx dy : ℕ} {P : MinimaxProblem dx dy} {L : ℝ}
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (xk x x' : EuclideanSpace ℝ (Fin dx))
    {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ P.Y) :
    proxSubObj P L xk x' y ≤
      proxSubObj P L xk x y + ⟪gradX P.f x y + (2 * L) • (x - xk), x' - x⟫_ℝ +
        (3 * L / 2) * ‖x' - x‖ ^ 2 := by
  have hf := (abs_le.mp (abs_sub_gradX_inner_le hsmooth x x' hy)).2
  have hq : ‖x' - xk‖ ^ 2 = ‖x - xk‖ ^ 2 + 2 * ⟪x - xk, x' - x⟫_ℝ + ‖x' - x‖ ^ 2 := by
    rw [show x' - xk = (x - xk) + (x' - x) by abel, norm_add_sq_real]
  simp only [proxSubObj, inner_add_left, real_inner_smul_left, hq]
  linarith

/-- Primal stationarity of `proxSubObj P L xk` at `(proxPhi P L xk, y^*(proxPhi P L xk))`. -/
theorem gradX_proxSubObj_saddle_eq_zero {dx dy : ℕ} {P : MinimaxProblem dx dy} {L μ : ℝ}
    (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (xk : EuclideanSpace ℝ (Fin dx)) :
    gradX P.f (proxPhi P L xk) (dualMaximizer P.f P.Y (proxPhi P L xk)) +
      (2 * L) • (proxPhi P L xk - xk) = 0 := by
  rw [← gradient_primalFun hdom hsmooth hconc,
    gradient_primalFun_proxPhi hL hdom hsmooth hconc xk,
    gradient_moreauEnvPhi hL hdom hsmooth hconc xk,
    show xk - proxPhi P L xk = -(proxPhi P L xk - xk) by abel, smul_neg, neg_add_cancel]

/-- Quadratic primal gap growth at the saddle point `(proxPhi P L xk, dualMaximizer ...)`. -/
theorem saddle_primal_gap_ge {dx dy : ℕ} {P : MinimaxProblem dx dy} {L μ : ℝ}
    (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (xk x : EuclideanSpace ℝ (Fin dx)) :
    (L / 2) * ‖x - proxPhi P L xk‖ ^ 2 ≤
      proxSubObj P L xk x (dualMaximizer P.f P.Y (proxPhi P L xk)) -
        proxSubObj P L xk (proxPhi P L xk) (dualMaximizer P.f P.Y (proxPhi P L xk)) := by
  have hsc := proxSubObj_strongConvex_ineq hsmooth xk (proxPhi P L xk) x
    (dualMaximizer_mem hdom hsmooth hconc (proxPhi P L xk))
  rw [gradX_proxSubObj_saddle_eq_zero hL hdom hsmooth hconc xk, inner_zero_left, add_zero] at hsc
  linarith

/-- Quadratic dual gap growth at the saddle point `(proxPhi P L xk, dualMaximizer ...)`. -/
theorem saddle_dual_gap_ge {dx dy : ℕ} {P : MinimaxProblem dx dy} {L μ : ℝ}
    (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (xk : EuclideanSpace ℝ (Fin dx)) {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ P.Y) :
    (μ / 2) * ‖y - dualMaximizer P.f P.Y (proxPhi P L xk)‖ ^ 2 ≤
      proxSubObj P L xk (proxPhi P L xk) (dualMaximizer P.f P.Y (proxPhi P L xk)) -
        proxSubObj P L xk (proxPhi P L xk) y := by
  set xStar := proxPhi P L xk
  set yStar := dualMaximizer P.f P.Y xStar
  have hyStar : yStar ∈ P.Y := dualMaximizer_mem hdom hsmooth hconc xStar
  have hconc_ineq := le_add_inner_gradY_sub_half_norm_sq hsmooth hconc xStar hy hyStar
  have hvi : ⟪gradY P.f xStar yStar, y - yStar⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_nonpos_of_isMaxOn hdom.convex
      (isMaxOn_dualMaximizer hdom hsmooth hconc xStar) hyStar
      (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hasGradientAt_gradY_of_isJointlySmoothOn hsmooth xStar hyStar)) y hy
  simp only [proxSubObj]; linarith

/-- Joint primal-dual proximal descent bound `Φ(x) - Φ(proxPhi P L x) ≥ (3L/2) ‖x - x*‖^2 + ...`. -/
theorem primalFun_sub_prox_ge {dx dy : ℕ} {P : MinimaxProblem dx dy} {L μ : ℝ}
    (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (xk : EuclideanSpace ℝ (Fin dx)) :
    (μ / 2) * ‖dualMaximizer P.f P.Y xk - dualMaximizer P.f P.Y (proxPhi P L xk)‖ ^ 2 +
        (3 * L / 2) * ‖xk - proxPhi P L xk‖ ^ 2 ≤
      primalFun P.f P.Y xk - primalFun P.f P.Y (proxPhi P L xk) := by
  set xStar := proxPhi P L xk
  set yStar := dualMaximizer P.f P.Y xStar
  have hyStar : yStar ∈ P.Y := dualMaximizer_mem hdom hsmooth hconc xStar
  have h1 : (μ / 2) * ‖dualMaximizer P.f P.Y xk - yStar‖ ^ 2 ≤
      primalFun P.f P.Y xk - P.f xk yStar := by
    rw [primalFun_eq_eval_dualMaximizer hdom hsmooth hconc xk, norm_sub_rev]
    exact Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
      (hconc.2 xk) (isMaxOn_dualMaximizer hdom hsmooth hconc xk)
      (dualMaximizer_mem hdom hsmooth hconc xk) hyStar
  have h2 : (3 * L / 2) * ‖xk - xStar‖ ^ 2 ≤ P.f xk yStar - P.f xStar yStar := by
    have habs := abs_sub_gradX_inner_le hsmooth xStar xk hyStar
    have hg : gradX P.f xStar yStar = (2 * L) • (xk - xStar) := by
      have h0 := gradX_proxSubObj_saddle_eq_zero hL hdom hsmooth hconc xk
      rw [show xStar - xk = -(xk - xStar) by abel, smul_neg] at h0
      exact eq_of_sub_eq_zero h0
    rw [hg, real_inner_smul_left, real_inner_self_eq_norm_sq] at habs
    linarith [(abs_le.mp habs).1]
  rw [primalFun_eq_eval_dualMaximizer hdom hsmooth hconc xStar]; linarith

/-- Quadratic lower bound `(L / 2) * ‖xk - proxPhi P L xk‖ ^ 2 ≤ Φ(xk) - Φ_{1/(2L)}(xk)`. -/
theorem primalFun_sub_moreauEnvPhi_ge {dx dy : ℕ} {P : MinimaxProblem dx dy} {L μ : ℝ}
    (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (xk : EuclideanSpace ℝ (Fin dx)) :
    (L / 2) * ‖xk - proxPhi P L xk‖ ^ 2 ≤ primalFun P.f P.Y xk - moreauEnvPhi P L xk := by
  have h1 := primalFun_sub_prox_ge hL hdom hsmooth hconc xk
  have h2 := moreauEnvPhi_eq hL hdom hsmooth hconc xk
  have hnonneg : 0 ≤ (μ / 2) *
      ‖dualMaximizer P.f P.Y xk - dualMaximizer P.f P.Y (proxPhi P L xk)‖ ^ 2 := by
    have := hconc.pos; positivity
  linarith

/-- Global primal convexity of `x ↦ proxSubObj P L xk x y` for every `y ∈ P.Y`. -/
theorem proxSubObj_convexOn {dx dy : ℕ} {P : MinimaxProblem dx dy} {L : ℝ}
    (hL : 0 < L) (hsmooth : IsJointlySmoothOn P.f P.Y L)
    (xk : EuclideanSpace ℝ (Fin dx)) {y : EuclideanSpace ℝ (Fin dy)} (hy : y ∈ P.Y) :
    ConvexOn ℝ Set.univ (fun x ↦ proxSubObj P L xk x y) := by
  have hwc := NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad
    (fun w ↦ hasGradientAt_gradX_of_isJointlySmoothOn hsmooth w hy)
    (fun w₁ w₂ ↦ norm_gradX_sub_le_of_isJointlySmoothOn hsmooth w₁ w₂ hy)
  refine ⟨convex_univ, fun x _ x' _ a b ha hb hab ↦ ?_⟩
  have hw := hwc.2 (Set.mem_univ x) (Set.mem_univ x') ha hb hab
  have hnorm_combo : ∀ u v : EuclideanSpace ℝ (Fin dx),
      ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
    intro u v
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    have ha2 : a ^ 2 = a * (1 - b) := by nlinarith
    have hb2 : b ^ 2 = b * (1 - a) := by nlinarith
    nlinarith
  have hxk : ‖a • x + b • x' - xk‖ ^ 2 =
      a * ‖x - xk‖ ^ 2 + b * ‖x' - xk‖ ^ 2 - a * b * ‖x - x'‖ ^ 2 := by
    rw [show a • x + b • x' - xk = a • (x - xk) + b • (x' - xk) by
      calc a • x + b • x' - xk = a • x + b • x' - (a + b) • xk := by rw [hab, one_smul]
        _ = a • (x - xk) + b • (x' - xk) := by module,
      hnorm_combo, show (x - xk) - (x' - xk) = x - x' by abel]
  have hdrop : 0 ≤ (L / 2) * (a * b * ‖x - x'‖ ^ 2) := by positivity
  simp only [proxSubObj, smul_eq_mul] at hw ⊢
  rw [hnorm_combo x x'] at hw
  rw [hxk]
  linarith

private lemma quad_four_point_id {d : ℕ} (z0 z1 x0 x1 : EuclideanSpace ℝ (Fin d)) :
    ‖z1 - x0‖ ^ 2 - ‖x1 - z1‖ ^ 2 + ‖z0 - x1‖ ^ 2 - ‖z0 - x0‖ ^ 2 =
      2 * ⟪z1 - z0, x1 - x0⟫_ℝ := by
  have e1 : z1 - x0 = (z1 - z0) + (z0 - x0) := by abel
  have e2 : x1 - z1 = (x1 - x0) - ((z1 - z0) + (z0 - x0)) := by abel
  have e3 : z0 - x1 = (z0 - x0) - (x1 - x0) := by abel
  rw [e1, e2, e3]
  simp only [norm_add_sq_real, norm_sub_sq_real, inner_add_right,
    inner_sub_left, inner_sub_right]
  rw [real_inner_comm x0 z0, real_inner_comm x0 x1, real_inner_comm z0 z1,
    real_inner_comm x1 z1, real_inner_comm x0 z1]
  ring

/-- `4`-Lipschitz continuity of the proximal point mapping `proxPhi P L`. -/
theorem proxPhi_dist_sq_le {dx dy : ℕ} {P : MinimaxProblem dx dy} {L μ : ℝ}
    (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (x0 x1 : EuclideanSpace ℝ (Fin dx)) :
    ‖proxPhi P L x1 - proxPhi P L x0‖ ^ 2 ≤ 16 * ‖x1 - x0‖ ^ 2 := by
  set z0 := proxPhi P L x0
  set z1 := proxPhi P L x1
  have hg0 := saddle_primal_gap_ge hL hdom hsmooth hconc x0 z1
  have hle1 : primalFun P.f P.Y z1 + L * ‖x1 - z1‖ ^ 2 ≤
      primalFun P.f P.Y z0 + L * ‖z0 - x1‖ ^ 2 := by
    rw [← moreauEnvPhi_eq hL hdom hsmooth hconc x1]
    exact moreauEnvPhi_le hL hdom hsmooth hconc x1 z0
  have h1 : proxSubObj P L x0 z1 (dualMaximizer P.f P.Y z0) ≤
      primalFun P.f P.Y z1 + L * ‖z1 - x0‖ ^ 2 := by
    simp only [proxSubObj]
    linarith [le_primalFun_of_mem hsmooth hconc z1 (dualMaximizer_mem hdom hsmooth hconc z0)]
  have h0 : proxSubObj P L x0 z0 (dualMaximizer P.f P.Y z0) =
      primalFun P.f P.Y z0 + L * ‖z0 - x0‖ ^ 2 := by
    simp only [proxSubObj, primalFun_eq_eval_dualMaximizer hdom hsmooth hconc z0]
  have hdiff : (L / 2) * ‖z1 - z0‖ ^ 2 ≤
      L * (‖z1 - x0‖ ^ 2 - ‖x1 - z1‖ ^ 2 + ‖z0 - x1‖ ^ 2 - ‖z0 - x0‖ ^ 2) := by linarith
  have hcs : ⟪z1 - z0, x1 - x0⟫_ℝ ≤ ‖z1 - z0‖ * ‖x1 - x0‖ :=
    (abs_le.mp (abs_real_inner_le_norm _ _)).2
  rw [quad_four_point_id] at hdiff
  have hsq_nonneg : 0 ≤ (‖z1 - z0‖ - 4 * ‖x1 - x0‖) ^ 2 := sq_nonneg _
  nlinarith

/-- Perturbation bound on `dualMaximizer P.f P.Y x1 - dualMaximizer P.f P.Y (proxPhi P L x0)`
avoiding `κ^2` blowup across outer stages. -/
theorem dualMaximizer_proxPhi_dist_sq_le {dx dy : ℕ} {P : MinimaxProblem dx dy} {L μ : ℝ}
    (hL : 0 < L) (hdom : IsAdmissibleDomain P.Y)
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (x0 x1 : EuclideanSpace ℝ (Fin dx)) :
    (μ / 2) * ‖dualMaximizer P.f P.Y x1 - dualMaximizer P.f P.Y (proxPhi P L x0)‖ ^ 2 ≤
      primalFun P.f P.Y x1 - primalFun P.f P.Y (proxPhi P L x0) +
        L * ‖x0 - proxPhi P L x0‖ ^ 2 + (3 * L / 2) * ‖x1 - proxPhi P L x0‖ ^ 2 := by
  set xStar := proxPhi P L x0
  set yStar := dualMaximizer P.f P.Y xStar
  set y1 := dualMaximizer P.f P.Y x1
  have hyStar : yStar ∈ P.Y := dualMaximizer_mem hdom hsmooth hconc xStar
  have hy1 : y1 ∈ P.Y := dualMaximizer_mem hdom hsmooth hconc x1
  have hconc1 : (μ / 2) * ‖y1 - yStar‖ ^ 2 ≤ primalFun P.f P.Y x1 - P.f x1 yStar := by
    rw [primalFun_eq_eval_dualMaximizer hdom hsmooth hconc x1, norm_sub_rev]
    exact Optimization.half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn
      (hconc.2 x1) (isMaxOn_dualMaximizer hdom hsmooth hconc x1) hy1 hyStar
  have habs := abs_sub_gradX_inner_le hsmooth xStar x1 hyStar
  have hg : gradX P.f xStar yStar = (2 * L) • (x0 - xStar) := by
    have h0 := gradX_proxSubObj_saddle_eq_zero hL hdom hsmooth hconc x0
    rw [show xStar - x0 = -(x0 - xStar) by abel, smul_neg] at h0
    exact eq_of_sub_eq_zero h0
  have hinner_bd : -⟪gradX P.f xStar yStar, x1 - xStar⟫_ℝ ≤
      L * ‖x0 - xStar‖ ^ 2 + L * ‖x1 - xStar‖ ^ 2 := by
    rw [hg, real_inner_smul_left]
    have hcs : |⟪x0 - xStar, x1 - xStar⟫_ℝ| ≤ ‖x0 - xStar‖ * ‖x1 - xStar‖ :=
      abs_real_inner_le_norm _ _
    nlinarith [(abs_le.mp hcs).1, sq_nonneg (‖x0 - xStar‖ - ‖x1 - xStar‖)]
  rw [primalFun_eq_eval_dualMaximizer hdom hsmooth hconc xStar]
  linarith [(abs_le.mp habs).1]

end ProxSubproblem

/-! ### 2. Inner SAPD Lyapunov Contraction and Ergodic Saddle-Point Gap -/

section SapdLyapunov

private lemma inner_sub_identity {d : ℕ} (a b c : EuclideanSpace ℝ (Fin d)) :
    2 * ⟪a - b, b - c⟫_ℝ = ‖a - c‖ ^ 2 - ‖b - c‖ ^ 2 - ‖b - a‖ ^ 2 := by
  rw [show a - c = (a - b) + (b - c) by abel, show b - a = -(a - b) by abel,
    norm_add_sq_real, norm_neg]; ring

private lemma young_inner_le {d : ℕ} {α : ℝ} (hα : 0 < α) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ ≤ α * ‖u‖ ^ 2 + (1 / (4 * α)) * ‖v‖ ^ 2 := by
  have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := (abs_le.mp (abs_real_inner_le_norm u v)).2
  have h1 : (4 * α) * ((1 / (4 * α)) * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by field_simp
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 * α)
  nlinarith [sq_nonneg (2 * α * ‖u‖ - ‖v‖)]

private lemma sapd_primal_step_algebra {L τ_x f1 f0 fp g_step g_x d0 d1 ds n_x n_y n_d : ℝ}
    (hopt : g_step - g_x + L * (ds + d1 - d0) - n_y - n_x =
      (1 / (2 * τ_x)) * (d0 - d1 - ds))
    (hsc : f0 + g_x + (L / 2) * d0 ≤ fp)
    (hsm : f1 ≤ f0 + g_step + (3 * L / 2) * ds)
    (hyoung : n_x ≤ τ_x * n_d + (1 / (4 * τ_x)) * ds)
    (hmargin : (3 * L / 2) * ds ≤ (1 / (4 * τ_x) - L / 2) * ds)
    (hnn : 0 ≤ (L / 2) * d1) :
    f1 - fp ≤ ((1 / (2 * τ_x)) + L / 2) * (d0 - d1) - (3 * L / 2) * ds + τ_x * n_d + n_y := by
  have hexp : L * (ds + d1 - d0) - (1 / (2 * τ_x)) * (d0 - d1 - ds) =
      2 * ((L / 2) * ds) + 2 * ((L / 2) * d1) - 2 * ((L / 2) * d0) -
        2 * ((1 / (4 * τ_x)) * d0) + 2 * ((1 / (4 * τ_x)) * d1) + 2 * ((1 / (4 * τ_x)) * ds) := by
    ring
  have hrhs : ((1 / (2 * τ_x)) + L / 2) * (d0 - d1) - (3 * L / 2) * ds =
      2 * ((1 / (4 * τ_x)) * d0) - 2 * ((1 / (4 * τ_x)) * d1) +
        (L / 2) * d0 - (L / 2) * d1 - (3 * L / 2) * ds := by
    ring
  have hm2 : (1 / (4 * τ_x) - L / 2) * ds = (1 / (4 * τ_x)) * ds - (L / 2) * ds := by ring
  linarith

private lemma sapd_primal_step {dx dy : ℕ} {P : MinimaxProblem dx dy} {L τ_x : ℝ}
    (hL : 0 < L) (htx_pos : 0 < τ_x) (htx_le : τ_x ≤ 1 / (8 * L))
    (hsmooth : IsJointlySmoothOn P.f P.Y L)
    (xk x₀ x' gx₀ : EuclideanSpace ℝ (Fin dx))
    {y₁ : EuclideanSpace ℝ (Fin dy)} (hy₁ : y₁ ∈ P.Y) :
    let x₁ := (1 / (1 + 2 * L * τ_x)) • (x₀ - τ_x • gx₀ + (2 * L * τ_x) • xk)
    let δx₀ := gx₀ - gradX P.f x₀ y₁
    proxSubObj P L xk x₁ y₁ - proxSubObj P L xk x' y₁ ≤
      ((1 / (2 * τ_x)) + L / 2) * (‖x₀ - x'‖ ^ 2 - ‖x₁ - x'‖ ^ 2) -
        (3 * L / 2) * ‖x₁ - x₀‖ ^ 2 + τ_x * ‖δx₀‖ ^ 2 + ⟪δx₀, x' - x₀⟫_ℝ := by
  intro x₁ δx₀
  have hden : 0 < 1 + 2 * L * τ_x := by positivity
  have hx_eq : gx₀ + (2 * L) • (x₁ - xk) = (1 / τ_x) • (x₀ - x₁) := by
    have hmul : (1 + 2 * L * τ_x) • x₁ = x₀ - τ_x • gx₀ + (2 * L * τ_x) • xk := by
      dsimp only [x₁]; rw [smul_smul, mul_one_div_cancel hden.ne', one_smul]
    have htau : τ_x • (gx₀ + (2 * L) • (x₁ - xk)) = x₀ - x₁ := by
      calc τ_x • (gx₀ + (2 * L) • (x₁ - xk))
          = (x₀ + (2 * L * τ_x) • xk) - (x₀ - τ_x • gx₀ + (2 * L * τ_x) • xk) +
              (2 * L * τ_x) • x₁ - (2 * L * τ_x) • xk := by module
        _ = (x₀ + (2 * L * τ_x) • xk) - (1 + 2 * L * τ_x) • x₁ +
              (2 * L * τ_x) • x₁ - (2 * L * τ_x) • xk := by rw [hmul]
        _ = x₀ - x₁ := by module
    rw [← htau, smul_smul, one_div_mul_cancel htx_pos.ne', one_smul]
  have hopt : ⟪gx₀ + (2 * L) • (x₁ - xk), x₁ - x'⟫_ℝ =
      (1 / (2 * τ_x)) * (‖x₀ - x'‖ ^ 2 - ‖x₁ - x'‖ ^ 2 - ‖x₁ - x₀‖ ^ 2) := by
    rw [hx_eq, real_inner_smul_left, ← inner_sub_identity x₀ x₁ x']; ring
  have hdecomp : gx₀ + (2 * L) • (x₁ - xk) =
      (gradX P.f x₀ y₁ + (2 * L) • (x₀ - xk)) + (2 * L) • (x₁ - x₀) + δx₀ := by
    dsimp only [δx₀]; module
  clear_value x₁ δx₀
  have hsc := proxSubObj_strongConvex_ineq hsmooth xk x₀ x' hy₁
  rw [norm_sub_rev x' x₀] at hsc
  have hsm := proxSubObj_smooth_ineq hsmooth xk x₀ x₁ hy₁
  have hgrad_split : ⟪gradX P.f x₀ y₁ + (2 * L) • (x₀ - xk), x₁ - x'⟫_ℝ =
      ⟪gradX P.f x₀ y₁ + (2 * L) • (x₀ - xk), x₁ - x₀⟫_ℝ -
        ⟪gradX P.f x₀ y₁ + (2 * L) • (x₀ - xk), x' - x₀⟫_ℝ := by
    rw [show x₁ - x' = (x₁ - x₀) - (x' - x₀) by abel, inner_sub_right]
  have hquad_cross : ⟪(2 * L) • (x₁ - x₀), x₁ - x'⟫_ℝ =
      L * (‖x₁ - x₀‖ ^ 2 + ‖x₁ - x'‖ ^ 2 - ‖x₀ - x'‖ ^ 2) := by
    rw [real_inner_smul_left, show ⟪x₁ - x₀, x₁ - x'⟫_ℝ = -⟪x₀ - x₁, x₁ - x'⟫_ℝ by
      rw [← inner_neg_left]; congr 1; abel,
      show (2 * L) * -⟪x₀ - x₁, x₁ - x'⟫_ℝ = -L * (2 * ⟪x₀ - x₁, x₁ - x'⟫_ℝ) by ring,
      inner_sub_identity x₀ x₁ x']; ring
  have hnoise_split : ⟪δx₀, x₁ - x'⟫_ℝ = -⟪δx₀, x' - x₀⟫_ℝ - ⟪-δx₀, x₁ - x₀⟫_ℝ := by
    rw [show x₁ - x' = -(x' - x₀) + (x₁ - x₀) by abel, inner_add_right, inner_neg_right,
      show ⟪δx₀, x₁ - x₀⟫_ℝ = -⟪-δx₀, x₁ - x₀⟫_ℝ by rw [inner_neg_left, neg_neg],
      ← sub_eq_add_neg]
  have hyoung := young_inner_le htx_pos (-δx₀) (x₁ - x₀)
  rw [norm_neg] at hyoung
  have htx_margin : (3 * L / 2) ≤ 1 / (4 * τ_x) - L / 2 := by
    have hinv : 2 * L ≤ 1 / (4 * τ_x) := by
      rw [le_div_iff₀ (by positivity)]
      calc (2 * L) * (4 * τ_x) = 8 * (L * τ_x) := by ring
        _ ≤ 8 * (L * (1 / (8 * L))) := by gcongr
        _ = 1 := by field_simp
    linarith
  have hmargin_sq := mul_le_mul_of_nonneg_right htx_margin (sq_nonneg ‖x₁ - x₀‖)
  have h_assoc : ∀ a b c : ℝ, a + (-b - c) = a - b - c := fun _ _ _ ↦ by ring
  rw [hdecomp, inner_add_left, inner_add_left, hgrad_split, hquad_cross, hnoise_split,
    h_assoc] at hopt
  exact sapd_primal_step_algebra hopt hsc hsm hyoung hmargin_sq (by positivity)

private lemma proj_vi_bound {dy : ℕ} {lE uE : Fin dy → EReal}
    (hbox : BoxProjection.IsExtendedBox lE uE)
    {y' : EuclideanSpace ℝ (Fin dy)} (hy' : y' ∈ BoxProjection.extendedBox lE uE)
    {α : ℝ} (hα : 0 < α) (y₀ v : EuclideanSpace ℝ (Fin dy)) :
    let y₁ := BoxProjection.extendedEuclideanBoxProj lE uE (y₀ + α • v)
    ⟪v, y' - y₁⟫_ℝ ≤ (1 / (2 * α)) * (‖y₀ - y'‖ ^ 2 - ‖y₁ - y'‖ ^ 2 - ‖y₁ - y₀‖ ^ 2) := by
  intro y₁
  have hvi := (BoxProjection.isVariationalInequalitySol_extendedEuclideanBoxProj hbox
    (y₀ + α • v)).2 y' hy'
  change 0 ≤ ⟪y₁ - (y₀ + α • v), y' - y₁⟫_ℝ at hvi
  clear_value y₁
  have h1 : ⟪y₁ - (y₀ + α • v), y' - y₁⟫_ℝ = ⟪y₁ - y₀, y' - y₁⟫_ℝ - α * ⟪v, y' - y₁⟫_ℝ := by
    rw [show y₁ - (y₀ + α • v) = (y₁ - y₀) - α • v by module, inner_sub_left, real_inner_smul_left]
  have h2 : ⟪y₁ - y₀, y' - y₁⟫_ℝ =
      (1 / 2) * (‖y₀ - y'‖ ^ 2 - ‖y₁ - y'‖ ^ 2 - ‖y₁ - y₀‖ ^ 2) := by
    rw [show ⟪y₁ - y₀, y' - y₁⟫_ℝ = ⟪y₀ - y₁, y₁ - y'⟫_ℝ by
      rw [show y₀ - y₁ = -(y₁ - y₀) by abel, show y₁ - y' = -(y' - y₁) by abel,
        inner_neg_left, inner_neg_right, neg_neg], ← inner_sub_identity y₀ y₁ y']; ring
  rw [h1, h2] at hvi
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

/-- Dual concavity of `y ↦ proxSubObj P L xk x y` on `P.Y`. -/
theorem proxSubObj_concaveOn {dx dy : ℕ} {P : MinimaxProblem dx dy} {L μ : ℝ}
    (hdom : IsAdmissibleDomain P.Y) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    (xk x : EuclideanSpace ℝ (Fin dx)) :
    ConcaveOn ℝ P.Y (fun y ↦ proxSubObj P L xk x y) := by
  refine ⟨hdom.convex, fun y hy y' hy' a b ha hb hab ↦ ?_⟩
  have hc := (hconc.2 x).2 hy hy' ha hb hab
  have hnonneg : 0 ≤ (μ / 2) * (a * b * ‖y - y'‖ ^ 2) := by
    have := hconc.pos; positivity
  have hconst : a * (L * ‖x - xk‖ ^ 2) + b * (L * ‖x - xk‖ ^ 2) = L * ‖x - xk‖ ^ 2 := by
    linear_combination (L * ‖x - xk‖ ^ 2) * hab
  simp only [proxSubObj, smul_eq_mul] at hc ⊢
  linarith

private lemma sapd_dual_step_algebra
    {L μ τ_y f_diff g_y dg0 dg_prev dg_cross dy0 dy_prev dy_c1 dy_c2 : ℝ}
    {d0 d1 ds dx_p dy_p nd0 nd_prev : ℝ}
    (hobj : f_diff ≤ g_y - (μ / 2) * d1)
    (hproj : g_y + ((dg0 - dg_prev) + dg_cross) + (2 * dy0 - dy_prev + dy_c1 + dy_c2) ≤
      (1 / (2 * τ_y)) * (d0 - d1 - ds))
    (hy1 : -dg_cross ≤ (L / 8) * (dx_p + dy_p) + (1 / (4 * τ_y)) * ds)
    (hy2 : -dy_c1 ≤ 4 * τ_y * nd_prev + (1 / (16 * τ_y)) * dy_p)
    (hy3 : -dy_c2 ≤ 32 * τ_y * nd0 + 8 * τ_y * nd_prev + (1 / (16 * τ_y)) * ds)
    (hmargin : (L / 8 + 2 / (16 * τ_y)) * ds ≤
      (1 / (2 * τ_y) - (1 / (4 * τ_y) + 1 / (16 * τ_y))) * ds) :
    f_diff ≤
      (1 / (2 * τ_y)) * (d0 - d1) - (μ / 2) * d1 - (dg0 - dg_prev) +
        (L / 8) * dx_p + (L / 8 + 1 / (16 * τ_y)) * dy_p -
        (L / 8 + 2 / (16 * τ_y)) * ds +
        32 * τ_y * nd0 + 12 * τ_y * nd_prev - 2 * dy0 + dy_prev := by
  linarith

private lemma sapd_dual_step {dx dy : ℕ} {P : MinimaxProblem dx dy} {L μ τ_y : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hty_pos : 0 < τ_y) (hty_le : τ_y ≤ 1 / (8 * L))
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (hconc : IsStronglyConcaveInY P.f P.Y μ)
    {lE uE : Fin dy → EReal}
    (hY_eq : P.Y = BoxProjection.extendedBox lE uE)
    (hbox : BoxProjection.IsExtendedBox lE uE)
    (xk x_prev x₀ x₁ : EuclideanSpace ℝ (Fin dx))
    (y_prev y₀ y' gy_prev gy₀ : EuclideanSpace ℝ (Fin dy))
    (hy_prev : y_prev ∈ P.Y) (hy₀ : y₀ ∈ P.Y) (hy' : y' ∈ P.Y) :
    let y₁ := BoxProjection.extendedEuclideanBoxProj lE uE (y₀ + τ_y • (2 • gy₀ - gy_prev))
    let δy₀ := gy₀ - gradY P.f x₀ y₀
    let δy_prev := gy_prev - gradY P.f x_prev y_prev
    let Δg₀ := gradY P.f x₀ y₀ - gradY P.f x₁ y₁
    let Δg_prev := gradY P.f x_prev y_prev - gradY P.f x₀ y₀
    proxSubObj P L xk x₁ y' - proxSubObj P L xk x₁ y₁ ≤
      (1 / (2 * τ_y)) * (‖y₀ - y'‖ ^ 2 - ‖y₁ - y'‖ ^ 2) - (μ / 2) * ‖y₁ - y'‖ ^ 2 -
        (⟪Δg₀, y' - y₁⟫_ℝ - ⟪Δg_prev, y' - y₀⟫_ℝ) +
        (L / 8) * ‖x₀ - x_prev‖ ^ 2 + (L / 8 + 1 / (16 * τ_y)) * ‖y₀ - y_prev‖ ^ 2 -
        (L / 8 + 2 / (16 * τ_y)) * ‖y₁ - y₀‖ ^ 2 +
        32 * τ_y * ‖δy₀‖ ^ 2 + 12 * τ_y * ‖δy_prev‖ ^ 2 -
        2 * ⟪δy₀, y' - y₀⟫_ℝ + ⟪δy_prev, y' - y_prev⟫_ℝ := by
  intro y₁ δy₀ δy_prev Δg₀ Δg_prev
  have hL : 0 < L := hμ.trans_le hμL
  have hy₁ : y₁ ∈ P.Y := by rw [hY_eq]; exact BoxProjection.extendedEuclideanBoxProj_mem hbox _
  have hproj := proj_vi_bound hbox (hY_eq ▸ hy') hty_pos y₀ (2 • gy₀ - gy_prev)
  change ⟪2 • gy₀ - gy_prev, y' - y₁⟫_ℝ ≤
    (1 / (2 * τ_y)) * (‖y₀ - y'‖ ^ 2 - ‖y₁ - y'‖ ^ 2 - ‖y₁ - y₀‖ ^ 2) at hproj
  have hs_decomp : 2 • gy₀ - gy_prev =
      gradY P.f x₁ y₁ + (Δg₀ - Δg_prev) + (2 • δy₀ - δy_prev) := by
    dsimp only [Δg₀, Δg_prev, δy₀, δy_prev]; module
  have hlip_prev : ‖Δg_prev‖ ^ 2 ≤ L ^ 2 * (‖x₀ - x_prev‖ ^ 2 + ‖y₀ - y_prev‖ ^ 2) := by
    have hsm := hsmooth.2.2 x_prev x₀ y_prev hy_prev y₀ hy₀
    have hsq1 : ‖Δg_prev‖ ^ 2 ≤
        ‖WithLp.toLp 2 (gradX P.f x_prev y_prev - gradX P.f x₀ y₀, Δg_prev)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) ((le_of_sq_le_sq hsq1 (norm_nonneg _)).trans hsm) 2
    simp only [mul_pow, WithLp.prod_norm_sq_eq_of_L2] at hsq
    change ‖Δg_prev‖ ^ 2 ≤ L ^ 2 * (‖x_prev - x₀‖ ^ 2 + ‖y_prev - y₀‖ ^ 2) at hsq
    rwa [norm_sub_rev x_prev x₀, norm_sub_rev y_prev y₀] at hsq
  clear_value y₁ δy₀ δy_prev Δg₀ Δg_prev
  have hconc_ineq := le_add_inner_gradY_sub_half_norm_sq hsmooth hconc x₁ hy' hy₁
  rw [norm_sub_rev y' y₁] at hconc_ineq
  have hobj : proxSubObj P L xk x₁ y' - proxSubObj P L xk x₁ y₁ ≤
      ⟪gradY P.f x₁ y₁, y' - y₁⟫_ℝ - (μ / 2) * ‖y₁ - y'‖ ^ 2 := by simp only [proxSubObj]; linarith
  have hΔg_split : ⟪Δg₀ - Δg_prev, y' - y₁⟫_ℝ =
      (⟪Δg₀, y' - y₁⟫_ℝ - ⟪Δg_prev, y' - y₀⟫_ℝ) + ⟪Δg_prev, y₁ - y₀⟫_ℝ := by
    rw [show y' - y₁ = (y' - y₀) - (y₁ - y₀) by abel]
    simp only [inner_sub_left, inner_sub_right]; ring
  have hδ_split : ⟪2 • δy₀ - δy_prev, y' - y₁⟫_ℝ =
      2 * ⟪δy₀, y' - y₀⟫_ℝ - ⟪δy_prev, y' - y_prev⟫_ℝ +
        ⟪δy_prev, y₀ - y_prev⟫_ℝ + ⟪2 • δy₀ - δy_prev, y₀ - y₁⟫_ℝ := by
    rw [show y' - y₁ = (y' - y₀) + (y₀ - y₁) by abel,
      show y' - y₀ = (y' - y_prev) - (y₀ - y_prev) by abel]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, two_nsmul]; ring
  have hy1_bd : -⟪Δg_prev, y₁ - y₀⟫_ℝ ≤
      (L / 8) * (‖x₀ - x_prev‖ ^ 2 + ‖y₀ - y_prev‖ ^ 2) + (1 / (4 * τ_y)) * ‖y₁ - y₀‖ ^ 2 := by
    have hy1 := young_inner_le hty_pos (-Δg_prev) (y₁ - y₀)
    rw [inner_neg_left, norm_neg] at hy1
    have hL2ty : τ_y * L ^ 2 ≤ L / 8 := by
      have : L * τ_y ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hty_le hL.le).trans_eq (by field_simp)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hlip_prev hty_pos.le,
      mul_le_mul_of_nonneg_right hL2ty (by positivity : 0 ≤ ‖x₀ - x_prev‖ ^ 2 + ‖y₀ - y_prev‖ ^ 2)]
  have hy2_bd : -⟪δy_prev, y₀ - y_prev⟫_ℝ ≤
      4 * τ_y * ‖δy_prev‖ ^ 2 + (1 / (16 * τ_y)) * ‖y₀ - y_prev‖ ^ 2 := by
    have hy2 := young_inner_le (by positivity : 0 < 4 * τ_y) (-δy_prev) (y₀ - y_prev)
    rwa [inner_neg_left, norm_neg, show (1 : ℝ) / (4 * (4 * τ_y)) = 1 / (16 * τ_y) by ring] at hy2
  have hy3_bd : -⟪2 • δy₀ - δy_prev, y₀ - y₁⟫_ℝ ≤
      32 * τ_y * ‖δy₀‖ ^ 2 + 8 * τ_y * ‖δy_prev‖ ^ 2 + (1 / (16 * τ_y)) * ‖y₁ - y₀‖ ^ 2 := by
    have hy3 := young_inner_le (by positivity : 0 < 4 * τ_y) (-(2 • δy₀ - δy_prev)) (y₀ - y₁)
    have hy3_norm : ‖2 • δy₀ - δy_prev‖ ^ 2 ≤ 8 * ‖δy₀‖ ^ 2 + 2 * ‖δy_prev‖ ^ 2 := by
      rw [two_nsmul]
      have htri := (norm_sub_le (δy₀ + δy₀) δy_prev).trans (add_le_add (norm_add_le δy₀ δy₀) le_rfl)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (2 * ‖δy₀‖ - ‖δy_prev‖)]
    rw [inner_neg_left, norm_neg, show (1 : ℝ) / (4 * (4 * τ_y)) = 1 / (16 * τ_y) by ring,
      norm_sub_rev y₀ y₁] at hy3
    nlinarith
  have hty_margin : L / 8 + 2 / (16 * τ_y) ≤
      1 / (2 * τ_y) - (1 / (4 * τ_y) + 1 / (16 * τ_y)) := by
    have hinv : L ≤ 1 / (8 * τ_y) := by
      rw [le_div_iff₀ (by positivity)]
      calc L * (8 * τ_y) = 8 * (L * τ_y) := by ring
        _ ≤ 8 * (L * (1 / (8 * L))) := by gcongr
        _ = 1 := by field_simp
    have h64 : 0 < 1 / (64 * τ_y) := by positivity
    have h3 : (1 / (8 * τ_y)) / 8 + 2 / (16 * τ_y) ≤ 3 / (16 * τ_y) := by
      rw [show (1 / (8 * τ_y)) / 8 = 1 / (64 * τ_y) by ring,
        show (2 : ℝ) / (16 * τ_y) = 8 * (1 / (64 * τ_y)) by ring,
        show (3 : ℝ) / (16 * τ_y) = 12 * (1 / (64 * τ_y)) by ring]; linarith
    have hrem : 1 / (2 * τ_y) - (1 / (4 * τ_y) + 1 / (16 * τ_y)) = 3 / (16 * τ_y) := by
      field_simp; ring
    linarith
  have hmargin_sq := mul_le_mul_of_nonneg_right hty_margin (sq_nonneg ‖y₁ - y₀‖)
  rw [hs_decomp, inner_add_left, inner_add_left, hΔg_split, hδ_split] at hproj
  exact sapd_dual_step_algebra hobj hproj hy1_bd hy2_bd hy3_bd hmargin_sq

private lemma sapd_virtual_shadow_step {dy : ℕ} {lE uE : Fin dy → EReal}
    (hbox : BoxProjection.IsExtendedBox lE uE)
    {y' : EuclideanSpace ℝ (Fin dy)} (hy' : y' ∈ BoxProjection.extendedBox lE uE)
    {α : ℝ} (hα : 0 < α) (yt₀ v : EuclideanSpace ℝ (Fin dy)) :
    let yt₁ := BoxProjection.extendedEuclideanBoxProj lE uE (yt₀ + α • v)
    ⟪v, y' - yt₀⟫_ℝ ≤ (1 / (2 * α)) * (‖yt₀ - y'‖ ^ 2 - ‖yt₁ - y'‖ ^ 2) + (α / 2) * ‖v‖ ^ 2 := by
  intro yt₁
  have hproj := proj_vi_bound hbox hy' hα yt₀ v
  change ⟪v, y' - yt₁⟫_ℝ ≤
    (1 / (2 * α)) * (‖yt₀ - y'‖ ^ 2 - ‖yt₁ - y'‖ ^ 2 - ‖yt₁ - yt₀‖ ^ 2) at hproj
  clear_value yt₁
  have hsplit : ⟪v, y' - yt₀⟫_ℝ = ⟪v, y' - yt₁⟫_ℝ + ⟪v, yt₁ - yt₀⟫_ℝ := by
    rw [show y' - yt₀ = (y' - yt₁) + (yt₁ - yt₀) by abel, inner_add_right]
  have hyoung := young_inner_le (by positivity : 0 < α / 2) v (yt₁ - yt₀)
  rw [show (1 : ℝ) / (4 * (α / 2)) = 1 / (2 * α) by ring] at hyoung
  rw [show (1 / (2 * α)) * (‖yt₀ - y'‖ ^ 2 - ‖yt₁ - y'‖ ^ 2 - ‖yt₁ - yt₀‖ ^ 2) =
      (1 / (2 * α)) * (‖yt₀ - y'‖ ^ 2 - ‖yt₁ - y'‖ ^ 2) - (1 / (2 * α)) * ‖yt₁ - yt₀‖ ^ 2
    by ring] at hproj
  linarith

private lemma sum_range_pred_le_of_zero {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf : ∀ t, 0 ≤ f t) (M : ℕ) :
    (∑ t ∈ Finset.range (M + 1), f (t - 1)) ≤ ∑ t ∈ Finset.range (M + 1), f t := by
  let g : ℕ → ℝ := fun | 0 => 0 | s + 1 => f s
  have hg : ∀ t, f (t - 1) = g t := fun t ↦ by cases t <;> simp [g, hf0]
  have htel : (∑ t ∈ Finset.range (M + 1), (g t - g (t + 1))) = g 0 - g (M + 1) :=
    Finset.sum_range_sub' g (M + 1)
  have hsub : (∑ t ∈ Finset.range (M + 1), f (t - 1)) - ∑ t ∈ Finset.range (M + 1), f t =
      -f M := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hg]; change (∑ t ∈ Finset.range (M + 1), (g t - g (t + 1))) = -f M
    rw [htel]; simp [g]
  linarith [hf M]

private lemma sum_range_pred_le_two_mul {f : ℕ → ℝ} (hf : ∀ t, 0 ≤ f t) (M : ℕ) :
    (∑ t ∈ Finset.range (M + 1), f (t - 1)) ≤ 2 * ∑ t ∈ Finset.range (M + 1), f t := by
  let g : ℕ → ℝ := fun | 0 => 0 | s + 1 => f s
  have hpt : ∀ t, f (t - 1) ≤ g t + (if t = 0 then f 0 else 0) := fun t ↦ by
    cases t <;> simp [g]
  have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (M + 1)) ↦ hpt t
  rw [Finset.sum_add_distrib] at h1
  have h0_sum : (∑ t ∈ Finset.range (M + 1), (if t = 0 then f 0 else 0)) = f 0 := by
    simp [Finset.sum_ite_eq']
  have h0_le : f 0 ≤ ∑ t ∈ Finset.range (M + 1), f t :=
    Finset.single_le_sum (fun t _ ↦ hf t) (Finset.mem_range.mpr (Nat.succ_pos M))
  have htel : (∑ t ∈ Finset.range (M + 1), (g t - g (t + 1))) = g 0 - g (M + 1) :=
    Finset.sum_range_sub' g (M + 1)
  have hg_le : (∑ t ∈ Finset.range (M + 1), g t) ≤ ∑ t ∈ Finset.range (M + 1), f t := by
    have : (∑ t ∈ Finset.range (M + 1), g t) - ∑ t ∈ Finset.range (M + 1), f t = -f M := by
      rw [← Finset.sum_sub_distrib]
      change (∑ t ∈ Finset.range (M + 1), (g t - g (t + 1))) = -f M
      rw [htel]; simp [g]
    linarith [hf M]
  linarith

private lemma sapd_shadow_single {dy : ℕ} {lE uE : Fin dy → EReal}
    (hbox : BoxProjection.IsExtendedBox lE uE)
    {y' : EuclideanSpace ℝ (Fin dy)} (hy' : y' ∈ BoxProjection.extendedBox lE uE)
    {τ_y : ℝ} (hty : 0 < τ_y) (y_init v : EuclideanSpace ℝ (Fin dy)) :
    ⟪v, y' - y_init⟫_ℝ ≤ (1 / (2 * τ_y)) * ‖y_init - y'‖ ^ 2 + (τ_y / 2) * ‖v‖ ^ 2 := by
  have h1 := sapd_virtual_shadow_step hbox hy' hty y_init v
  have hnn : 0 ≤ (1 / (2 * τ_y)) *
      ‖BoxProjection.extendedEuclideanBoxProj lE uE (y_init + τ_y • v) - y'‖ ^ 2 := by positivity
  linarith

private lemma sapd_lip_gradY_sq {dx dy : ℕ} {P : MinimaxProblem dx dy} {L : ℝ}
    (hsmooth : IsJointlySmoothOn P.f P.Y L) (x₀ x₁ : EuclideanSpace ℝ (Fin dx))
    {y₀ y₁ : EuclideanSpace ℝ (Fin dy)} (hy₀ : y₀ ∈ P.Y) (hy₁ : y₁ ∈ P.Y) :
    ‖gradY P.f x₀ y₀ - gradY P.f x₁ y₁‖ ^ 2 ≤ L ^ 2 * (‖x₁ - x₀‖ ^ 2 + ‖y₁ - y₀‖ ^ 2) := by
  have hsm := hsmooth.2.2 x₀ x₁ y₀ hy₀ y₁ hy₁
  have hsq1 : ‖gradY P.f x₀ y₀ - gradY P.f x₁ y₁‖ ^ 2 ≤
      ‖WithLp.toLp 2 (gradX P.f x₀ y₀ - gradX P.f x₁ y₁,
        gradY P.f x₀ y₀ - gradY P.f x₁ y₁)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    ((le_of_sq_le_sq hsq1 (norm_nonneg _)).trans hsm) 2
  simp only [mul_pow, WithLp.prod_norm_sq_eq_of_L2] at hsq
  change ‖gradY P.f x₀ y₀ - gradY P.f x₁ y₁‖ ^ 2 ≤ L ^ 2 * (‖x₀ - x₁‖ ^ 2 + ‖y₀ - y₁‖ ^ 2) at hsq
  rwa [norm_sub_rev x₀ x₁, norm_sub_rev y₀ y₁] at hsq

private lemma sapd_inner_step_combine {L μ τ_x τ_y a1 a2 b dx0 dx1 dy0 dy1 dym : ℝ}
    {sx1 sx0 sy1 sy0 nx ny nyp ix iy idy : ℝ}
    (hp : b - a2 ≤ ((1 / (2 * τ_x)) + L / 2) * (dx0 - dx1) - (3 * L / 2) * sx1 + τ_x * nx + ix)
    (hd : a1 - b ≤ (1 / (2 * τ_y)) * (dy0 - dy1) - (μ / 2) * dy1 - dym +
      (L / 8) * sx0 + (L / 8 + 1 / (16 * τ_y)) * sy0 -
      (L / 8 + 2 / (16 * τ_y)) * sy1 + 32 * τ_y * ny + 12 * τ_y * nyp - (iy + idy))
    (hnn : 0 ≤ (μ / 2) * dy1) :
    a1 - a2 ≤ ((1 / (2 * τ_x)) + L / 2) * (dx0 - dx1) + (1 / (2 * τ_y)) * (dy0 - dy1) -
      dym - (3 * L / 2) * sx1 + (L / 8) * sx0 +
      ((L / 8 + 1 / (16 * τ_y)) * sy0 - (L / 8 + 2 / (16 * τ_y)) * sy1) +
      τ_x * nx + 32 * τ_y * ny + 12 * τ_y * nyp + ix - iy - idy := by
  linarith

private lemma sapd_inner_tot_algebra
    {L τ_x τ_y dx0 dxM dy0 dyM crossM sx_sum sx_pred sy_sum sy_pred sxM syM : ℝ}
    {nx_sum ny_sum ny_pred ix_sum iy_sum idy0 idyM sh_sum sh_m1 sh_m2 : ℝ}
    (hx_mv : (L / 8) * sx_pred ≤ (L / 8) * sx_sum)
    (hy_mv : (L / 8 + 1 / (16 * τ_y)) * sy_pred ≤ (L / 8 + 1 / (16 * τ_y)) * sy_sum)
    (hδy_pred : (12 * τ_y) * ny_pred ≤ (12 * τ_y) * (2 * ny_sum))
    (hbd_cross : -crossM ≤ (L / 4) * (sxM + syM) + (1 / (8 * τ_y)) * dyM)
    (hmv_drop : (L / 4) * (sxM + syM) ≤ (11 * L / 8) * sx_sum + (1 / (16 * τ_y)) * sy_sum)
    (hshadow : -iy_sum - (idyM - idy0) ≤
      (3 / (2 * τ_y)) * dy0 + (3 * τ_y / 2) * ny_sum + sh_sum + sh_m1 + sh_m2)
    (hnn_xM : 0 ≤ ((1 / (2 * τ_x)) + L / 2) * dxM)
    (hnn_yM : 0 ≤ (1 / (2 * τ_y) - 1 / (8 * τ_y)) * dyM)
    (hnn_δy : 0 ≤ (1 / 2 : ℝ) * τ_y * ny_sum) :
    ((1 / (2 * τ_x)) + L / 2) * (dx0 - dxM) + (1 / (2 * τ_y)) * (dy0 - dyM) -
      crossM - (3 * L / 2) * sx_sum + (L / 8) * sx_pred +
      ((L / 8 + 1 / (16 * τ_y)) * sy_pred - (L / 8 + 2 / (16 * τ_y)) * sy_sum) +
      τ_x * nx_sum + 32 * τ_y * ny_sum + 12 * τ_y * ny_pred +
      ix_sum - iy_sum - (idyM - idy0) ≤
      ((1 / (2 * τ_x)) + L / 2) * dx0 + (2 / τ_y) * dy0 +
        τ_x * nx_sum + 58 * τ_y * ny_sum + ix_sum + sh_sum + sh_m1 + sh_m2 := by
  have h1 : ((1 / (2 * τ_x)) + L / 2) * (dx0 - dxM) =
      ((1 / (2 * τ_x)) + L / 2) * dx0 - ((1 / (2 * τ_x)) + L / 2) * dxM := by ring
  have h2 : (1 / (2 * τ_y)) * (dy0 - dyM) + (1 / (8 * τ_y)) * dyM + (3 / (2 * τ_y)) * dy0 =
      (2 / τ_y) * dy0 - (1 / (2 * τ_y) - 1 / (8 * τ_y)) * dyM := by ring
  have h3 : -(3 * L / 2) * sx_sum + (L / 8) * sx_sum + (11 * L / 8) * sx_sum = 0 := by ring
  have h4 : ((L / 8 + 1 / (16 * τ_y)) * sy_sum - (L / 8 + 2 / (16 * τ_y)) * sy_sum) +
      (1 / (16 * τ_y)) * sy_sum = 0 := by ring
  have h5 : 32 * τ_y * ny_sum + (12 * τ_y) * (2 * ny_sum) + (3 * τ_y / 2) * ny_sum +
      (1 / 2 : ℝ) * τ_y * ny_sum = 58 * τ_y * ny_sum := by ring
  linarith

/-- **Deterministic inner SAPD ergodic saddle-point bound**: across `M + 1` inner iterations
(`θ = 1`), the uniform average `(xBar, yBar)` satisfies the explicit primal-dual gap bound in
terms of the initial distance and martingale noise terms. -/
theorem sapd_inner_loop_bound {dx dy : ℕ} {P : MinimaxProblem dx dy} {L μ τ_x τ_y : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (htx_pos : 0 < τ_x) (hty_pos : 0 < τ_y)
    (htx_le : τ_x ≤ 1 / (8 * L)) (hty_le : τ_y ≤ 1 / (8 * L))
    (hdom : IsAdmissibleDomain P.Y) (hsmooth : IsJointlySmoothOn P.f P.Y L)
    (hconc : IsStronglyConcaveInY P.f P.Y μ)
    {lE uE : Fin dy → EReal} (hY_eq : P.Y = BoxProjection.extendedBox lE uE)
    (hbox : BoxProjection.IsExtendedBox lE uE) (M : ℕ)
    (xk x_init : EuclideanSpace ℝ (Fin dx)) {y_init : EuclideanSpace ℝ (Fin dy)}
    (hy_init : y_init ∈ P.Y)
    (g_anchor : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    (g_mid g_end : ℕ → EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))
    {x' : EuclideanSpace ℝ (Fin dx)} {y' : EuclideanSpace ℝ (Fin dy)} (hy' : y' ∈ P.Y) :
    let x_seq := sapdInnerX L τ_x xk x_init g_mid
    let y_seq := sapdInnerY τ_y lE uE y_init g_anchor g_end
    let δx := fun t ↦ (g_mid t).1 - gradX P.f (x_seq t) (y_seq (t + 1))
    let δy := fun t ↦ sapdInnerGy g_anchor g_end t - gradY P.f (x_seq t) (y_seq t)
    let yv := sapdShadowY τ_y lE uE y_init (fun t ↦ -δy t)
    let xBar := (1 / (M + 1 : ℝ)) • ∑ t ∈ Finset.range (M + 1), x_seq (t + 1)
    let yBar := (1 / (M + 1 : ℝ)) • ∑ t ∈ Finset.range (M + 1), y_seq (t + 1)
    proxSubObj P L xk xBar y' - proxSubObj P L xk x' yBar ≤
      (1 / (M + 1 : ℝ)) *
        (((1 / (2 * τ_x)) + L / 2) * ‖x_init - x'‖ ^ 2 + (2 / τ_y) * ‖y_init - y'‖ ^ 2 +
          τ_x * (∑ t ∈ Finset.range (M + 1), ‖δx t‖ ^ 2) +
          58 * τ_y * (∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2) +
          (∑ t ∈ Finset.range (M + 1), ⟪δx t, x' - x_seq t⟫_ℝ) +
          (∑ t ∈ Finset.range (M + 1), ⟪-δy t, yv t - y_seq t⟫_ℝ) +
          ⟪-δy M, y_init - y_seq M⟫_ℝ) := by
  intro x_seq y_seq δx δy yv xBar yBar
  have hL : 0 < L := hμ.trans_le hμL
  have hy_mem : ∀ t, y_seq t ∈ P.Y := fun t ↦ by
    cases t with
    | zero => exact hy_init
    | succ s => rw [hY_eq]; exact BoxProjection.extendedEuclideanBoxProj_mem hbox _
  have hM1_pos : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hjensen_x : proxSubObj P L xk xBar y' ≤
      (1 / (M + 1 : ℝ)) * ∑ t ∈ Finset.range (M + 1), proxSubObj P L xk (x_seq (t + 1)) y' := by
    have hc := (proxSubObj_convexOn hL hsmooth xk hy').map_sum_le
      (t := Finset.range (M + 1)) (w := fun _ ↦ (1 / (M + 1 : ℝ))) (p := fun t ↦ x_seq (t + 1))
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, mul_inv_cancel₀ hM1_pos.ne']) (fun _ _ ↦ Set.mem_univ _)
    simpa [xBar, Finset.smul_sum, smul_eq_mul, Finset.mul_sum] using hc
  have hjensen_y : (1 / (M + 1 : ℝ)) *
      ∑ t ∈ Finset.range (M + 1), proxSubObj P L xk x' (y_seq (t + 1)) ≤
      proxSubObj P L xk x' yBar := by
    have hc := (@proxSubObj_concaveOn dx dy P L μ hdom hconc xk x').neg.map_sum_le
      (t := Finset.range (M + 1)) (w := fun _ ↦ (1 / (M + 1 : ℝ))) (p := fun t ↦ y_seq (t + 1))
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, mul_inv_cancel₀ hM1_pos.ne']) (fun t _ ↦ hy_mem (t + 1))
    simpa [yBar, Finset.smul_sum, smul_eq_mul, Finset.mul_sum, neg_mul, neg_le_neg_iff] using hc
  let Δg := fun s ↦ gradY P.f (x_seq s) (y_seq s) - gradY P.f (x_seq (s + 1)) (y_seq (s + 1))
  let A_Δg : ℕ → ℝ := fun | 0 => 0 | s + 1 => ⟪Δg s, y' - y_seq (s + 1)⟫_ℝ
  let A_δy : ℕ → ℝ := fun s ↦ ⟪δy (s - 1), y' - y_seq (s - 1)⟫_ℝ
  have hstep : ∀ t, proxSubObj P L xk (x_seq (t + 1)) y' - proxSubObj P L xk x' (y_seq (t + 1)) ≤
      ((1 / (2 * τ_x)) + L / 2) * (‖x_seq t - x'‖ ^ 2 - ‖x_seq (t + 1) - x'‖ ^ 2) +
        (1 / (2 * τ_y)) * (‖y_seq t - y'‖ ^ 2 - ‖y_seq (t + 1) - y'‖ ^ 2) -
        (A_Δg (t + 1) - A_Δg t) -
        (3 * L / 2) * ‖x_seq (t + 1) - x_seq t‖ ^ 2 + (L / 8) * ‖x_seq t - x_seq (t - 1)‖ ^ 2 +
        ((L / 8 + 1 / (16 * τ_y)) * ‖y_seq t - y_seq (t - 1)‖ ^ 2 -
          (L / 8 + 2 / (16 * τ_y)) * ‖y_seq (t + 1) - y_seq t‖ ^ 2) +
        τ_x * ‖δx t‖ ^ 2 + 32 * τ_y * ‖δy t‖ ^ 2 + 12 * τ_y * ‖δy (t - 1)‖ ^ 2 +
        ⟪δx t, x' - x_seq t⟫_ℝ - ⟪δy t, y' - y_seq t⟫_ℝ - (A_δy (t + 1) - A_δy t) := by
    intro t
    have hp := sapd_primal_step hL htx_pos htx_le hsmooth xk (x_seq t) x' (g_mid t).1
      (hy_mem (t + 1))
    have hd := sapd_dual_step hμ hμL hty_pos hty_le hsmooth hconc hY_eq hbox xk
      (x_seq (t - 1)) (x_seq t) (x_seq (t + 1)) (y_seq (t - 1)) (y_seq t) y'
      (sapdInnerGy g_anchor g_end (t - 1)) (sapdInnerGy g_anchor g_end t)
      (hy_mem (t - 1)) (hy_mem t) hy'
    have hΔg_eq : ⟪gradY P.f (x_seq t) (y_seq t) - gradY P.f (x_seq (t + 1)) (y_seq (t + 1)),
          y' - y_seq (t + 1)⟫_ℝ -
        ⟪gradY P.f (x_seq (t - 1)) (y_seq (t - 1)) - gradY P.f (x_seq t) (y_seq t),
          y' - y_seq t⟫_ℝ = A_Δg (t + 1) - A_Δg t := by cases t <;> simp [A_Δg, Δg]
    have hδy_eq : 2 * ⟪δy t, y' - y_seq t⟫_ℝ - ⟪δy (t - 1), y' - y_seq (t - 1)⟫_ℝ =
        ⟪δy t, y' - y_seq t⟫_ℝ + (A_δy (t + 1) - A_δy t) := by dsimp [A_δy]; ring
    change proxSubObj P L xk (x_seq (t + 1)) (y_seq (t + 1)) -
        proxSubObj P L xk x' (y_seq (t + 1)) ≤
        ((1 / (2 * τ_x)) + L / 2) * (‖x_seq t - x'‖ ^ 2 - ‖x_seq (t + 1) - x'‖ ^ 2) -
          (3 * L / 2) * ‖x_seq (t + 1) - x_seq t‖ ^ 2 + τ_x * ‖δx t‖ ^ 2 +
          ⟪δx t, x' - x_seq t⟫_ℝ at hp
    change proxSubObj P L xk (x_seq (t + 1)) y' -
        proxSubObj P L xk (x_seq (t + 1)) (y_seq (t + 1)) ≤
        (1 / (2 * τ_y)) * (‖y_seq t - y'‖ ^ 2 - ‖y_seq (t + 1) - y'‖ ^ 2) -
          (μ / 2) * ‖y_seq (t + 1) - y'‖ ^ 2 -
          (⟪gradY P.f (x_seq t) (y_seq t) - gradY P.f (x_seq (t + 1)) (y_seq (t + 1)),
              y' - y_seq (t + 1)⟫_ℝ -
            ⟪gradY P.f (x_seq (t - 1)) (y_seq (t - 1)) - gradY P.f (x_seq t) (y_seq t),
              y' - y_seq t⟫_ℝ) +
          (L / 8) * ‖x_seq t - x_seq (t - 1)‖ ^ 2 +
          (L / 8 + 1 / (16 * τ_y)) * ‖y_seq t - y_seq (t - 1)‖ ^ 2 -
          (L / 8 + 2 / (16 * τ_y)) * ‖y_seq (t + 1) - y_seq t‖ ^ 2 +
          32 * τ_y * ‖δy t‖ ^ 2 + 12 * τ_y * ‖δy (t - 1)‖ ^ 2 -
          2 * ⟪δy t, y' - y_seq t⟫_ℝ + ⟪δy (t - 1), y' - y_seq (t - 1)⟫_ℝ at hd
    rw [hΔg_eq] at hd
    have hd' : proxSubObj P L xk (x_seq (t + 1)) y' -
        proxSubObj P L xk (x_seq (t + 1)) (y_seq (t + 1)) ≤
        (1 / (2 * τ_y)) * (‖y_seq t - y'‖ ^ 2 - ‖y_seq (t + 1) - y'‖ ^ 2) -
          (μ / 2) * ‖y_seq (t + 1) - y'‖ ^ 2 - (A_Δg (t + 1) - A_Δg t) +
          (L / 8) * ‖x_seq t - x_seq (t - 1)‖ ^ 2 +
          (L / 8 + 1 / (16 * τ_y)) * ‖y_seq t - y_seq (t - 1)‖ ^ 2 -
          (L / 8 + 2 / (16 * τ_y)) * ‖y_seq (t + 1) - y_seq t‖ ^ 2 +
          32 * τ_y * ‖δy t‖ ^ 2 + 12 * τ_y * ‖δy (t - 1)‖ ^ 2 -
          (⟪δy t, y' - y_seq t⟫_ℝ + (A_δy (t + 1) - A_δy t)) := by
      linarith [hδy_eq]
    exact sapd_inner_step_combine hp hd' (mul_nonneg (half_pos hμ).le (sq_nonneg _))
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (M + 1)) ↦ hstep t
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have htel_x : (∑ s ∈ Finset.range (M + 1), ‖x_seq s - x'‖ ^ 2) -
      (∑ s ∈ Finset.range (M + 1), ‖x_seq (s + 1) - x'‖ ^ 2) =
      ‖x_seq 0 - x'‖ ^ 2 - ‖x_seq (M + 1) - x'‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' (fun s ↦ ‖x_seq s - x'‖ ^ 2) (M + 1)
  have htel_y : (∑ s ∈ Finset.range (M + 1), ‖y_seq s - y'‖ ^ 2) -
      (∑ s ∈ Finset.range (M + 1), ‖y_seq (s + 1) - y'‖ ^ 2) =
      ‖y_seq 0 - y'‖ ^ 2 - ‖y_seq (M + 1) - y'‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' (fun s ↦ ‖y_seq s - y'‖ ^ 2) (M + 1)
  have htel_Δg : (∑ s ∈ Finset.range (M + 1), A_Δg (s + 1)) -
      (∑ s ∈ Finset.range (M + 1), A_Δg s) = A_Δg (M + 1) - A_Δg 0 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub A_Δg (M + 1)
  have htel_δy : (∑ s ∈ Finset.range (M + 1), A_δy (s + 1)) -
      (∑ s ∈ Finset.range (M + 1), A_δy s) = A_δy (M + 1) - A_δy 0 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub A_δy (M + 1)
  rw [htel_x, htel_y, htel_Δg, htel_δy] at hsum
  have hx_mv : (L / 8) * ∑ t ∈ Finset.range (M + 1), ‖x_seq t - x_seq (t - 1)‖ ^ 2 ≤
      (L / 8) * ∑ t ∈ Finset.range (M + 1), ‖x_seq (t + 1) - x_seq t‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_range_succ']
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Nat.add_sub_cancel]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ M))
      (fun _ _ _ ↦ sq_nonneg _)
  have hy_mv : (L / 8 + 1 / (16 * τ_y)) *
      ∑ t ∈ Finset.range (M + 1), ‖y_seq t - y_seq (t - 1)‖ ^ 2 ≤
      (L / 8 + 1 / (16 * τ_y)) *
        ∑ t ∈ Finset.range (M + 1), ‖y_seq (t + 1) - y_seq t‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.sum_range_succ']
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, Nat.add_sub_cancel]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ M))
      (fun _ _ _ ↦ sq_nonneg _)
  have hδy_pred := mul_le_mul_of_nonneg_left
    (sum_range_pred_le_two_mul (f := fun s ↦ ‖δy s‖ ^ 2) (fun _ ↦ sq_nonneg _) M)
    (by positivity : 0 ≤ 12 * τ_y)
  have hbd_cross : -⟪Δg M, y' - y_seq (M + 1)⟫_ℝ ≤
      (L / 4) * (‖x_seq (M + 1) - x_seq M‖ ^ 2 + ‖y_seq (M + 1) - y_seq M‖ ^ 2) +
        (1 / (8 * τ_y)) * ‖y_seq (M + 1) - y'‖ ^ 2 := by
    have hyoung := young_inner_le (by positivity : 0 < 2 * τ_y) (-Δg M) (y' - y_seq (M + 1))
    rw [inner_neg_left, norm_neg, norm_sub_rev y' _,
      show (1 : ℝ) / (4 * (2 * τ_y)) = 1 / (8 * τ_y) by ring] at hyoung
    have hlip := sapd_lip_gradY_sq hsmooth (x_seq M) (x_seq (M + 1)) (hy_mem M) (hy_mem (M + 1))
    have h2L2 : 2 * τ_y * L ^ 2 ≤ L / 4 := by
      have : L * τ_y ≤ 1 / 8 := (mul_le_mul_of_nonneg_left hty_le hL.le).trans_eq (by field_simp)
      nlinarith
    have h1 := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ 2 * τ_y)
    have h2 := mul_le_mul_of_nonneg_right h2L2
      (by positivity : 0 ≤ ‖x_seq (M + 1) - x_seq M‖ ^ 2 + ‖y_seq (M + 1) - y_seq M‖ ^ 2)
    linarith
  have hmv_drop : (L / 4) * (‖x_seq (M + 1) - x_seq M‖ ^ 2 + ‖y_seq (M + 1) - y_seq M‖ ^ 2) ≤
      (11 * L / 8) * (∑ t ∈ Finset.range (M + 1), ‖x_seq (t + 1) - x_seq t‖ ^ 2) +
        (1 / (16 * τ_y)) * (∑ t ∈ Finset.range (M + 1), ‖y_seq (t + 1) - y_seq t‖ ^ 2) := by
    have hx1 := Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.self_mem_range_succ M)
      (f := fun t ↦ ‖x_seq (t + 1) - x_seq t‖ ^ 2)
    have hy1 := Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.self_mem_range_succ M)
      (f := fun t ↦ ‖y_seq (t + 1) - y_seq t‖ ^ 2)
    have h1 := mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ L / 4)
    have h2 := mul_le_mul_of_nonneg_left hy1 (by positivity : 0 ≤ L / 4)
    have hLty_inv : L / 4 ≤ 1 / (16 * τ_y) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc L * (16 * τ_y) = 16 * (L * τ_y) := by ring
        _ ≤ 16 * (L * (1 / (8 * L))) := by gcongr
        _ ≤ 1 * 4 := by field_simp; norm_num
    have h3 := mul_le_mul_of_nonneg_right hLty_inv
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ :
        0 ≤ ∑ t ∈ Finset.range (M + 1), ‖y_seq (t + 1) - y_seq t‖ ^ 2)
    have h4 : (L / 4) * (∑ t ∈ Finset.range (M + 1), ‖x_seq (t + 1) - x_seq t‖ ^ 2) ≤
        (11 * L / 8) * (∑ t ∈ Finset.range (M + 1), ‖x_seq (t + 1) - x_seq t‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hshadow_sum : -(∑ t ∈ Finset.range (M + 1), ⟪δy t, y' - y_seq t⟫_ℝ) -
      (⟪δy M, y' - y_seq M⟫_ℝ - ⟪δy 0, y' - y_seq 0⟫_ℝ) ≤
      (3 / (2 * τ_y)) * ‖y_init - y'‖ ^ 2 +
        (3 * τ_y / 2) * (∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2) +
        (∑ t ∈ Finset.range (M + 1), ⟪-δy t, yv t - y_seq t⟫_ℝ) +
        ⟪-δy M, y_init - y_seq M⟫_ℝ + 0 := by
    have hA : (∑ t ∈ Finset.range (M + 1), ⟪-δy t, y' - yv t⟫_ℝ) ≤
        (1 / (2 * τ_y)) * ‖y_init - y'‖ ^ 2 +
          (τ_y / 2) * ∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2 := by
      have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range (M + 1)) ↦
        sapd_virtual_shadow_step hbox (hY_eq ▸ hy') hty_pos (yv t) (-δy t)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, norm_neg] at h1
      change (∑ t ∈ Finset.range (M + 1), ⟪-δy t, y' - yv t⟫_ℝ) ≤
        (1 / (2 * τ_y)) * ∑ t ∈ Finset.range (M + 1), (‖yv t - y'‖ ^ 2 - ‖yv (t + 1) - y'‖ ^ 2) +
          (τ_y / 2) * ∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2 at h1
      rw [Finset.sum_range_sub' (fun t ↦ ‖yv t - y'‖ ^ 2)] at h1
      change (∑ t ∈ Finset.range (M + 1), ⟪-δy t, y' - yv t⟫_ℝ) ≤
        (1 / (2 * τ_y)) * (‖y_init - y'‖ ^ 2 - ‖yv (M + 1) - y'‖ ^ 2) +
          (τ_y / 2) * ∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2 at h1
      have hnn : 0 ≤ (1 / (2 * τ_y)) * ‖yv (M + 1) - y'‖ ^ 2 := by positivity
      linarith
    have hB := sapd_shadow_single hbox (hY_eq ▸ hy') hty_pos y_init (-δy M)
    rw [norm_neg] at hB
    have hC := sapd_shadow_single hbox (hY_eq ▸ hy') hty_pos y_init (δy 0)
    have hleM := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.self_mem_range_succ M)
        (f := fun t ↦ ‖δy t‖ ^ 2)) (by positivity : 0 ≤ τ_y / 2)
    have hle0 : (τ_y / 2) * ‖δy 0‖ ^ 2 ≤
        (τ_y / 2) * ∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos M))
          (f := fun t ↦ ‖δy t‖ ^ 2)) (by positivity : 0 ≤ τ_y / 2)
    have hs : -(∑ t ∈ Finset.range (M + 1), ⟪δy t, y' - y_seq t⟫_ℝ) =
        (∑ t ∈ Finset.range (M + 1), ⟪-δy t, y' - yv t⟫_ℝ) +
          ∑ t ∈ Finset.range (M + 1), ⟪-δy t, yv t - y_seq t⟫_ℝ := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← inner_add_right, show (y' - yv t) + (yv t - y_seq t) = y' - y_seq t by abel,
        inner_neg_left]
    have hm : -(⟪δy M, y' - y_seq M⟫_ℝ - ⟪δy 0, y' - y_seq 0⟫_ℝ) =
        ⟪-δy M, y' - y_init⟫_ℝ + ⟪-δy M, y_init - y_seq M⟫_ℝ + ⟪δy 0, y' - y_init⟫_ℝ := by
      have hm1 : -⟪δy M, y' - y_seq M⟫_ℝ =
          ⟪-δy M, y' - y_init⟫_ℝ + ⟪-δy M, y_init - y_seq M⟫_ℝ := by
        rw [← inner_add_right, show (y' - y_init) + (y_init - y_seq M) = y' - y_seq M by abel,
          inner_neg_left]
      have h0 : ⟪δy 0, y' - y_seq 0⟫_ℝ = ⟪δy 0, y' - y_init⟫_ℝ := rfl
      linarith
    have h3a : 3 * ((1 / (2 * τ_y)) * ‖y_init - y'‖ ^ 2) = (3 / (2 * τ_y)) * ‖y_init - y'‖ ^ 2 := by
      ring
    have h3b : 3 * ((τ_y / 2) * ∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2) =
        (3 * τ_y / 2) * ∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2 := by
      ring
    rw [hs, sub_eq_add_neg, hm]
    linarith
  have hnn_xM : 0 ≤ ((1 / (2 * τ_x)) + L / 2) * ‖x_seq (M + 1) - x'‖ ^ 2 := by positivity
  have hnn_yM : 0 ≤ (1 / (2 * τ_y) - 1 / (8 * τ_y)) * ‖y_seq (M + 1) - y'‖ ^ 2 := by
    have : 1 / (8 * τ_y) ≤ 1 / (2 * τ_y) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    positivity
  have hnn_δy : 0 ≤ (1 / 2 : ℝ) * τ_y * ∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2 := by
    have : 0 ≤ ∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have hA0 : A_Δg 0 = 0 := rfl
  have hAM : A_Δg (M + 1) = ⟪Δg M, y' - y_seq (M + 1)⟫_ℝ := rfl
  have hδ0 : A_δy 0 = ⟪δy 0, y' - y_seq 0⟫_ℝ := rfl
  have hδM : A_δy (M + 1) = ⟪δy M, y' - y_seq M⟫_ℝ := rfl
  rw [hA0, hAM, hδ0, hδM, sub_zero] at hsum
  have htot_raw := sapd_inner_tot_algebra
    (dx0 := ‖x_seq 0 - x'‖ ^ 2)
    (nx_sum := ∑ t ∈ Finset.range (M + 1), ‖δx t‖ ^ 2)
    (ix_sum := ∑ t ∈ Finset.range (M + 1), ⟪δx t, x' - x_seq t⟫_ℝ)
    hx_mv hy_mv hδy_pred hbd_cross hmv_drop hshadow_sum hnn_xM hnn_yM hnn_δy
  rw [add_zero] at htot_raw
  have htot : (∑ t ∈ Finset.range (M + 1),
      (proxSubObj P L xk (x_seq (t + 1)) y' - proxSubObj P L xk x' (y_seq (t + 1)))) ≤
      ((1 / (2 * τ_x)) + L / 2) * ‖x_init - x'‖ ^ 2 + (2 / τ_y) * ‖y_init - y'‖ ^ 2 +
        τ_x * (∑ t ∈ Finset.range (M + 1), ‖δx t‖ ^ 2) +
        58 * τ_y * (∑ t ∈ Finset.range (M + 1), ‖δy t‖ ^ 2) +
        (∑ t ∈ Finset.range (M + 1), ⟪δx t, x' - x_seq t⟫_ℝ) +
        (∑ t ∈ Finset.range (M + 1), ⟪-δy t, yv t - y_seq t⟫_ℝ) +
        ⟪-δy M, y_init - y_seq M⟫_ℝ := by
    rw [Finset.sum_sub_distrib]
    exact hsum.trans htot_raw
  have hj_diff : proxSubObj P L xk xBar y' - proxSubObj P L xk x' yBar ≤
      (1 / (M + 1 : ℝ)) * ∑ t ∈ Finset.range (M + 1),
        (proxSubObj P L xk (x_seq (t + 1)) y' - proxSubObj P L xk x' (y_seq (t + 1))) := by
    rw [Finset.sum_sub_distrib, mul_sub]; exact sub_le_sub hjensen_x hjensen_y
  exact hj_diff.trans (mul_le_mul_of_nonneg_left htot (by positivity))

end SapdLyapunov

end Papers.arxiv_2609_30877

end

end
