module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meixia Lin, Ziyang Zeng, Yangjing Zhang,
   "Graph-Guided Fused Regularization for Single- and Multi-Task Regression on Spatiotemporal Data",
   arXiv:2602.14480 (2026-02-16), https://arxiv.org/abs/2602.14480v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2602_14480/README.md.
-/

public import Papers.arxiv_2602_14480.ScoreCLT

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# MultiGGFL Estimator Continuity, Norm Directional Derivatives, and Limit Argmin

This module formalizes the measurable estimator `ggflEstimator`, directional derivatives
`ϕ_{α, v}(h)` (`lpNormDirDeriv`), and the limiting objective `F_∞` (`limitObj`) and
unique minimizer `limitArgmin` from Section 3 (`\label{sec: consistency}`, lines 340–452 of
`GGFL_arxiv.tex`) of `arXiv:2602.14480v1`.

## Main declarations

* **Measurable MultiGGFL estimator**: `ggflEstimator`, `ggflEstimator_isMinOn`,
  `ggflEstimator_eq_of_isMinOn`, `isCompact_closedBall_multiTensor`,
  `continuous_ggflEstimator`, `measurable_ggflEstimator`.
* **Directional derivatives & linear block maps**: `lpNormDirDeriv`,
  `lpNormDirDeriv_tendsto`, `lpNormDirDeriv_tendsto_mul`, `lpNormDirDeriv_one`,
  `lpNormDirDeriv_two`, `convexOn_lpNormDirDeriv`, `lpNormDirDeriv_sub_abs_le`,
  `lipschitzWith_lpNormDirDeriv`, `tempDiffLin`, `spatialDiffLin`,
  `tubeLin`, `norm_tempDiffLin_le`, `norm_spatialDiffLin_le`,
  `norm_tubeLin_le`, `norm_toLp_le_card_mul_norm`.
* **Limit objective & argmin**: `limitObj`, `limitObj_at_zero`,
  `continuous_limitObj`, `limitObj_quad_growth`, `convexOn_limitObj`,
  `existsUnique_isMinOn_limitObj`, `limitArgmin`, `limitArgmin_isMinOn`,
  `limitArgmin_eq_of_isMinOn`, `lipschitzWith_limitArgmin`,
  `continuous_limitArgmin`, `measurable_limitArgmin`, `limitArgmin_zero`.

## Source correspondence

Corresponds to `GGFL_arxiv.tex`, Section `\label{sec: consistency}`:
* Estimator `\widehat{\Theta}_n`: `ggflEstimator`, `continuous_ggflEstimator`,
  `measurable_ggflEstimator`.
* Directional derivatives `\phi_{\alpha, v}`: `lpNormDirDeriv`,
  `lpNormDirDeriv_one`, `lpNormDirDeriv_two`, `convexOn_lpNormDirDeriv`.
* Limiting objective `F_\infty` and `\arg\min F_\infty`: `limitObj`, `limitArgmin`,
  `limitArgmin_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_14480

open scoped Matrix.Norms.Frobenius Papers.arxiv_2602_14480 ENNReal NNReal InnerProductSpace
  Topology
open Filter

/-! ### 1. Canonical Measurable MultiGGFL Estimator -/

/-- Canonical MultiGGFL estimator `Θ̂_n`: returns the unique global minimizer of
`multiGgflObj` whenever `predOp X` is injective and parameters/weights are nonnegative. -/
noncomputable def ggflEstimator {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) : MultiTensor t s m := by
  classical
  exact if h : Function.Injective (predOp X) ∧ 0 ≤ lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ lamt ∧ 0 ≤ lamg ∧
      ∀ e, 0 ≤ w e then
    Classical.choose (existsUnique_isMinOn_multiGgflObj p q G w X h.1 y
      h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).exists
  else 0

/-- Definitional expansion of `ggflEstimator`. -/
theorem ggflEstimator_def {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) :
    ggflEstimator p q G w X y lam1 lam2 lamt lamg = by
      classical
      exact if h : Function.Injective (predOp X) ∧ 0 ≤ lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ lamt ∧ 0 ≤ lamg ∧
          ∀ e, 0 ≤ w e then
        Classical.choose (existsUnique_isMinOn_multiGgflObj p q G w X h.1 y
          h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).exists
      else 0 := rfl

/-- Optimality of `ggflEstimator` on `Set.univ`. -/
theorem ggflEstimator_isMinOn {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (hX : Function.Injective (predOp X))
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) :
    IsMinOn (multiGgflObj p q G w X y lam1 lam2 lamt lamg) Set.univ
      (ggflEstimator p q G w X y lam1 lam2 lamt lamg) := by
  classical
  rw [ggflEstimator_def]; split_ifs with h
  · exact Classical.choose_spec (existsUnique_isMinOn_multiGgflObj p q G w X h.1 y
      h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).exists
  · exact absurd ⟨hX, hlam1, hlam2, hlamt, hlamg, hw⟩ h

/-- Any global minimizer of `multiGgflObj` equals `ggflEstimator`. -/
theorem ggflEstimator_eq_of_isMinOn {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (hX : Function.Injective (predOp X))
    (y : Fin m → EuclideanSpace ℝ (Fin n)) {lam1 lam2 lamt lamg : ℝ}
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) {Θ₀ : MultiTensor t s m}
    (hΘ₀ : IsMinOn (multiGgflObj p q G w X y lam1 lam2 lamt lamg) Set.univ Θ₀) :
    ggflEstimator p q G w X y lam1 lam2 lamt lamg = Θ₀ := by
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_isMinOn_multiGgflObj p q G w X hX y hlam1 hlam2 hlamt hlamg hw
  exact (huniq _ (ggflEstimator_isMinOn p q G w X hX y hlam1 hlam2 hlamt hlamg hw)).trans
    (huniq _ hΘ₀).symm

/-- Closed norm balls in `MultiTensor t s m` are compact. -/
theorem isCompact_closedBall_multiTensor {t s m : ℕ} (R : ℝ) :
    IsCompact (Metric.closedBall (0 : MultiTensor t s m) R) := by
  let e := tensorVecEquiv t s m
  have himg : Metric.closedBall (0 : MultiTensor t s m) R =
      e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m × Fin t × Fin s)) R := by
    ext Θ; simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_image]
    refine ⟨fun h ↦ ⟨e Θ, by simpa [e.norm_map] using h, e.symm_apply_apply Θ⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩; simpa [e.symm.norm_map] using hv
  rw [himg]; exact (isCompact_closedBall _ R).image e.symm.continuous

private lemma multiGgflObj_quad_coercive_local {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y : Fin m → EuclideanSpace ℝ (Fin n))
    {lam1 lam2 lamt lamg c : ℝ}
    (hX : ∀ θ : Matrix (Fin t) (Fin s) ℝ, c * ‖θ‖ ^ 2 ≤ ‖predOp X θ‖ ^ 2)
    (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2) (hlamt : 0 ≤ lamt) (hlamg : 0 ≤ lamg)
    (hw : ∀ e, 0 ≤ w e) (Θ : MultiTensor t s m) :
    (c / 4) * ‖Θ‖ ^ 2 - ∑ r : Fin m, 1 / 2 * ‖y r‖ ^ 2 ≤
      multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ := by
  have hsingle (r : Fin m) : (c / 4) * ‖Θ r‖ ^ 2 - 1 / 2 * ‖y r‖ ^ 2 ≤
      ggflObj p q G w X (y r) lam1 lamt lamg (Θ r) := by
    have htri : ‖predOp X (Θ r)‖ ≤ ‖y r - predOp X (Θ r)‖ + ‖y r‖ := by
      calc ‖predOp X (Θ r)‖ = ‖y r - (y r - predOp X (Θ r))‖ := by abel_nf
        _ ≤ ‖y r‖ + ‖y r - predOp X (Θ r)‖ := norm_sub_le _ _
        _ = ‖y r - predOp X (Θ r)‖ + ‖y r‖ := add_comm _ _
    have hsq : ‖predOp X (Θ r)‖ ^ 2 ≤ 2 * ‖y r - predOp X (Θ r)‖ ^ 2 + 2 * ‖y r‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by
        nlinarith [sq_nonneg (‖y r - predOp X (Θ r)‖ - ‖y r‖)])
    have hl1 : 0 ≤ lam1 * ∑ i : Fin t, ∑ j : Fin s, |Θ r i j| :=
      mul_nonneg hlam1 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have ht : 0 ≤ lamt * ∑ i : Fin (t - 1),
        ‖(WithLp.toLp p (tempDiffRow (Θ r) i) : PiLp p (fun _ : Fin s ↦ ℝ))‖ :=
      mul_nonneg hlamt (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hg : 0 ≤ lamg * ∑ e : SpatialEdge G,
        w e * ‖(WithLp.toLp q (spatialDiffCol (Θ r) e.1.1 e.1.2) : PiLp q (fun _ : Fin t ↦ ℝ))‖ :=
      mul_nonneg hlamg (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e) (norm_nonneg _))
    rw [ggflObj_def]; linarith [hX (Θ r)]
  have hsum : (c / 4) * ‖Θ‖ ^ 2 - ∑ r : Fin m, 1 / 2 * ‖y r‖ ^ 2 ≤
      ∑ r : Fin m, ggflObj p q G w X (y r) lam1 lamt lamg (Θ r) := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun r _ ↦ hsingle r
  have hl2 : 0 ≤ lam2 * ∑ i : Fin t, ∑ j : Fin s, ‖taskTube Θ i j‖ :=
    mul_nonneg hlam2 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [multiGgflObj_def]; linarith

private lemma multiGgflObj_sub_y_abs_le {t s m n : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (y y₀ : Fin m → EuclideanSpace ℝ (Fin n))
    (lam1 lam2 lamt lamg : ℝ) {R : ℝ} (h1 : ∀ r, dist (y r) (y₀ r) < 1)
    {Θ : MultiTensor t s m} (hΘ : ‖Θ‖ ≤ R) :
    |multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ -
        multiGgflObj p q G w X y₀ lam1 lam2 lamt lamg Θ| ≤
      ∑ r : Fin m, dist (y r) (y₀ r) * (‖y₀ r‖ + 1 + (∑ k : Fin n, ‖X k‖) * R) := by
  have hsub : multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ -
      multiGgflObj p q G w X y₀ lam1 lam2 lamt lamg Θ =
      ∑ r : Fin m, (1 / 2 * ‖y r - predOp X (Θ r)‖ ^ 2 - 1 / 2 * ‖y₀ r - predOp X (Θ r)‖ ^ 2) := by
    simp only [multiGgflObj_def, ggflObj_def]
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  have hdiff : |‖y r - predOp X (Θ r)‖ - ‖y₀ r - predOp X (Θ r)‖| ≤ dist (y r) (y₀ r) := by
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using
      abs_norm_sub_norm_le (y r - predOp X (Θ r)) (y₀ r - predOp X (Θ r))
  have hpred : ‖predOp X (Θ r)‖ ≤ (∑ k : Fin n, ‖X k‖) * ‖Θ r‖ := by
    have hnn : 0 ≤ (∑ k : Fin n, ‖X k‖) * ‖Θ r‖ :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
    refine (sq_le_sq₀ (norm_nonneg _) hnn).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [predOp_apply, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hXΘ : ‖predOp X (Θ r)‖ ≤ (∑ k : Fin n, ‖X k‖) * R := hpred.trans
    (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le Θ r).trans hΘ)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hyr : ‖y r‖ ≤ ‖y₀ r‖ + 1 := by
    have hd : ‖y r - y₀ r‖ < 1 := by simpa [dist_eq_norm] using h1 r
    calc ‖y r‖ = ‖(y r - y₀ r) + y₀ r‖ := by abel_nf
      _ ≤ ‖y r - y₀ r‖ + ‖y₀ r‖ := norm_add_le _ _
      _ ≤ ‖y₀ r‖ + 1 := by linarith
  have hsum : ‖y r - predOp X (Θ r)‖ + ‖y₀ r - predOp X (Θ r)‖ ≤
      2 * (‖y₀ r‖ + 1 + (∑ k : Fin n, ‖X k‖) * R) := by
    linarith [norm_sub_le (y r) (predOp X (Θ r)), norm_sub_le (y₀ r) (predOp X (Θ r))]
  have hfac : 1 / 2 * ‖y r - predOp X (Θ r)‖ ^ 2 - 1 / 2 * ‖y₀ r - predOp X (Θ r)‖ ^ 2 =
      1 / 2 * ((‖y r - predOp X (Θ r)‖ - ‖y₀ r - predOp X (Θ r)‖) *
        (‖y r - predOp X (Θ r)‖ + ‖y₀ r - predOp X (Θ r)‖)) := by ring
  rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc 1 / 2 * (|‖y r - predOp X (Θ r)‖ - ‖y₀ r - predOp X (Θ r)‖| *
        (‖y r - predOp X (Θ r)‖ + ‖y₀ r - predOp X (Θ r)‖))
      ≤ 1 / 2 * (dist (y r) (y₀ r) * (2 * (‖y₀ r‖ + 1 + (∑ k : Fin n, ‖X k‖) * R))) := by gcongr
    _ = dist (y r) (y₀ r) * (‖y₀ r‖ + 1 + (∑ k : Fin n, ‖X k‖) * R) := by ring

/-- Continuity of `ggflEstimator` as a function of the response vectors `y`. -/
@[continuity, fun_prop] theorem continuous_ggflEstimator {t s m n : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (lam1 lam2 lamt lamg : ℝ) :
    Continuous (fun y : Fin m → EuclideanSpace ℝ (Fin n) ↦
      ggflEstimator p q G w X y lam1 lam2 lamt lamg) := by
  classical
  by_cases hcond : Function.Injective (predOp X) ∧ 0 ≤ lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ lamt ∧
      0 ≤ lamg ∧ ∀ e, 0 ≤ w e
  · rcases hcond with ⟨hX, hlam1, hlam2, hlamt, hlamg, hw⟩
    obtain ⟨c, hc_pos, hbound⟩ := exists_pos_mul_norm_sq_le_predOp_sq_of_injective X hX
    rw [continuous_iff_continuousAt]; intro y₀
    let est : (Fin m → EuclideanSpace ℝ (Fin n)) → MultiTensor t s m :=
      fun y ↦ ggflEstimator p q G w X y lam1 lam2 lamt lamg
    let Θ₀ : MultiTensor t s m := est y₀
    let R : ℝ := max ‖Θ₀‖ (√((4 / c) * ∑ r : Fin m, (‖y₀ r‖ + 1) ^ 2)) + 1
    have hR_nn : 0 ≤ R := (norm_nonneg Θ₀).trans ((le_max_left _ _).trans (by linarith))
    have hball_mem : ∀ y, (∀ r : Fin m, dist (y r) (y₀ r) < 1) →
        est y ∈ Metric.closedBall (0 : MultiTensor t s m) R := fun y hy ↦ by
      have hle0 :=
        (ggflEstimator_isMinOn p q G w X hX y hlam1 hlam2 hlamt hlamg hw) (Set.mem_univ 0)
      have h0 :
          multiGgflObj p q G w X y lam1 lam2 lamt lamg 0 = ∑ r : Fin m, 1 / 2 * ‖y r‖ ^ 2 := by
        rw [multiGgflObj_eq_combined]
        have hz : (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) = 0 := rfl
        simp only [PiLp.zero_apply, map_zero, sub_zero, tempDiffRow_zero, spatialDiffCol_zero,
          taskTube_zero, hz, WithLp.toLp_zero, norm_zero, mul_zero, Finset.sum_const_zero, add_zero]
      have hcoerc := multiGgflObj_quad_coercive_local p q G w X y hbound
        hlam1 hlam2 hlamt hlamg hw (est y)
      change multiGgflObj p q G w X y lam1 lam2 lamt lamg (est y) ≤
        multiGgflObj p q G w X y lam1 lam2 lamt lamg 0 at hle0
      rw [h0] at hle0
      have hsq_est : (c / 4) * ‖est y‖ ^ 2 ≤ ∑ r : Fin m, ‖y r‖ ^ 2 := by
        have h1 : (c / 4) * ‖est y‖ ^ 2 ≤
            ∑ r : Fin m, (1 / 2 * ‖y r‖ ^ 2 + 1 / 2 * ‖y r‖ ^ 2) := by
          rw [Finset.sum_add_distrib]; linarith
        have h2 : (∑ r : Fin m, (1 / 2 * ‖y r‖ ^ 2 + 1 / 2 * ‖y r‖ ^ 2)) =
            ∑ r : Fin m, ‖y r‖ ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      have hnorm_sum : (∑ r : Fin m, ‖y r‖ ^ 2) ≤ ∑ r : Fin m, (‖y₀ r‖ + 1) ^ 2 := by
        refine Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        have hd : ‖y r - y₀ r‖ < 1 := by simpa [dist_eq_norm] using hy r
        calc ‖y r‖ = ‖(y r - y₀ r) + y₀ r‖ := by abel_nf
          _ ≤ ‖y r - y₀ r‖ + ‖y₀ r‖ := norm_add_le _ _
          _ ≤ ‖y₀ r‖ + 1 := by linarith
      have hnorm_sq : ‖est y‖ ^ 2 ≤ (4 / c) * ∑ r : Fin m, (‖y₀ r‖ + 1) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left (hsq_est.trans hnorm_sum) (by positivity : 0 ≤ 4 / c)
        have hcancel : 4 / c * ((c / 4) * ‖est y‖ ^ 2) = ‖est y‖ ^ 2 := by field_simp [hc_pos.ne']
        exact hcancel ▸ hmul
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Real.le_sqrt_of_sq_le hnorm_sq).trans ((le_max_right _ _).trans (by linarith))
    have hΘ₀_mem : Θ₀ ∈ Metric.closedBall (0 : MultiTensor t s m) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (le_max_left _ _).trans (by linarith)
    have hnhds_ball (η : ℝ) (hη : 0 < η) :
        {y : Fin m → EuclideanSpace ℝ (Fin n) | ∀ r : Fin m, dist (y r) (y₀ r) < η} ∈ 𝓝 y₀ := by
      rw [show {y : Fin m → EuclideanSpace ℝ (Fin n) | ∀ r : Fin m, dist (y r) (y₀ r) < η} =
        ⋂ r : Fin m, {y | dist (y r) (y₀ r) < η} by ext; simp]
      exact (isOpen_iInter_of_finite fun r ↦ isOpen_lt ((continuous_apply r).dist continuous_const)
        continuous_const).mem_nhds (Set.mem_iInter.mpr fun _ ↦ by simpa [dist_self] using hη)
    have hnorm_tend : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 y₀, ‖est y - Θ₀‖ < ε := fun ε hε ↦ by
      let K : Set (MultiTensor t s m) :=
        Metric.closedBall (0 : MultiTensor t s m) R ∩ {Θ | ε ≤ dist Θ Θ₀}
      have hK_cpct : IsCompact K := (isCompact_closedBall_multiTensor R).of_isClosed_subset
        (Metric.isClosed_closedBall.inter (isClosed_le continuous_const
          (continuous_id.dist continuous_const))) Set.inter_subset_left
      by_cases hKne : K.Nonempty
      · obtain ⟨Θ₁, hΘ₁K, hΘ₁_min⟩ := hK_cpct.exists_isMinOn hKne
          (continuous_multiGgflObj p q G w X y₀ lam1 lam2 lamt lamg).continuousOn
        have hΘ₁_ne : Θ₁ ≠ Θ₀ := fun heq ↦ by
          have hge : ε ≤ dist Θ₁ Θ₀ := hΘ₁K.2; rw [heq, dist_self] at hge; linarith
        have hstrict : multiGgflObj p q G w X y₀ lam1 lam2 lamt lamg Θ₀ <
            multiGgflObj p q G w X y₀ lam1 lam2 lamt lamg Θ₁ := by
          obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_multiGgflObj p q G w X hX y₀
            hlam1 hlam2 hlamt hlamg hw
          have hmin₀ := ggflEstimator_isMinOn p q G w X hX y₀ hlam1 hlam2 hlamt hlamg hw
          exact lt_of_le_of_ne (hmin₀ (Set.mem_univ Θ₁)) fun heq ↦ hΘ₁_ne
            ((huniq Θ₁ (fun Θ hΘ ↦ heq ▸ hmin₀ hΘ)).trans (huniq Θ₀ hmin₀).symm)
        let δ : ℝ := (multiGgflObj p q G w X y₀ lam1 lam2 lamt lamg Θ₁ -
          multiGgflObj p q G w X y₀ lam1 lam2 lamt lamg Θ₀) / 2
        have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hstrict)
        let B : ℝ := ∑ r : Fin m, (‖y₀ r‖ + 1 + (∑ k : Fin n, ‖X k‖) * R) + 1
        have hB_pos : 0 < B := by
          have : 0 ≤ ∑ r : Fin m, (‖y₀ r‖ + 1 + (∑ k : Fin n, ‖X k‖) * R) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith
        filter_upwards [hnhds_ball (min 1 (δ / (2 * B))) (lt_min zero_lt_one (by positivity))]
          with y hy
        have hy_1 : ∀ r, dist (y r) (y₀ r) < 1 := fun r ↦ (hy r).trans_le (min_le_left _ _)
        have hdiff_obj (Θ : MultiTensor t s m)
            (hΘ : Θ ∈ Metric.closedBall (0 : MultiTensor t s m) R) :
            |multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ -
              multiGgflObj p q G w X y₀ lam1 lam2 lamt lamg Θ| < δ / 2 := by
          refine (multiGgflObj_sub_y_abs_le p q G w X y y₀ lam1 lam2 lamt lamg hy_1
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hΘ)).trans_lt ?_
          have hsum_le : ∑ r : Fin m, dist (y r) (y₀ r) *
                (‖y₀ r‖ + 1 + (∑ k : Fin n, ‖X k‖) * R) ≤
              (δ / (2 * B)) * ∑ r : Fin m, (‖y₀ r‖ + 1 + (∑ k : Fin n, ‖X k‖) * R) :=
            (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right
              ((hy r).trans_le (min_le_right _ _)).le (by positivity)).trans_eq
              (Finset.mul_sum _ _ _).symm
          calc _ ≤ _ := hsum_le
            _ < (δ / (2 * B)) * B := mul_lt_mul_of_pos_left (by dsimp [B]; linarith) (by positivity)
            _ = δ / 2 := by field_simp [hB_pos.ne']
        have hest_mem := hball_mem y hy_1
        by_contra hnot
        have hmin_y :=
          (ggflEstimator_isMinOn p q G w X hX y hlam1 hlam2 hlamt hlamg hw) (Set.mem_univ Θ₀)
        have hmin_K := hΘ₁_min ⟨hest_mem, by simpa [dist_eq_norm, not_lt] using hnot⟩
        have hd1 := (abs_lt.mp (hdiff_obj (est y) hest_mem)).1
        have hd0 := (abs_lt.mp (hdiff_obj Θ₀ hΘ₀_mem)).2
        change multiGgflObj p q G w X y lam1 lam2 lamt lamg (est y) ≤
          multiGgflObj p q G w X y lam1 lam2 lamt lamg Θ₀ at hmin_y
        change multiGgflObj p q G w X y₀ lam1 lam2 lamt lamg Θ₁ ≤
          multiGgflObj p q G w X y₀ lam1 lam2 lamt lamg (est y) at hmin_K
        dsimp only [δ] at hd1 hd0; linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        filter_upwards [hnhds_ball 1 zero_lt_one] with y hy
        by_contra hnot
        have hest_K : est y ∈ K := ⟨hball_mem y hy, by simpa [dist_eq_norm, not_lt] using hnot⟩
        rw [hKne] at hest_K; exact hest_K
    have hcoord : Tendsto (fun y (r : Fin m) (i : Fin t) (j : Fin s) ↦ (est y).ofLp r i j)
        (𝓝 y₀) (𝓝 (fun r i j ↦ Θ₀.ofLp r i j)) := by
      rw [tendsto_pi_nhds]; intro r; rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hnorm_tend ε hε] with y hy
      rw [Real.dist_eq]
      have h1 : |(est y).ofLp r i j - Θ₀.ofLp r i j| ≤ ‖(est y).ofLp r - Θ₀.ofLp r‖ := by
        simpa [Matrix.sub_apply] using
          Matrix.norm_apply_le_frobenius_norm ((est y).ofLp r - Θ₀.ofLp r) i j
      exact h1.trans_lt ((PiLp.norm_apply_le (est y - Θ₀) r).trans_lt hy)
    have h_to_mt : Continuous (fun f : Fin m → Fin t → Fin s → ℝ ↦
        (WithLp.toLp 2 (fun r ↦ Matrix.of (f r)) : MultiTensor t s m)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ Matrix (Fin t) (Fin s) ℝ)).comp ?_
      rw [continuous_pi_iff]; intro r
      change Continuous (fun f : Fin m → Fin t → Fin s → ℝ ↦ (f r : Fin t → Fin s → ℝ))
      exact continuous_apply r
    exact (h_to_mt.tendsto _).comp hcoord
  · have hconst : (fun y : Fin m → EuclideanSpace ℝ (Fin n) ↦
        ggflEstimator p q G w X y lam1 lam2 lamt lamg) = fun _ ↦ 0 :=
      funext fun y ↦ by rw [ggflEstimator_def]; exact dite_eq_right hcond
    rw [hconst]; exact continuous_const

/-- Unconditional Borel measurability of `ggflEstimator` as a function of `y`. -/
theorem measurable_ggflEstimator {t s m n : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (X : Fin n → Matrix (Fin t) (Fin s) ℝ) (lam1 lam2 lamt lamg : ℝ) :
    Measurable (fun y : Fin m → EuclideanSpace ℝ (Fin n) ↦
      ggflEstimator p q G w X y lam1 lam2 lamt lamg) :=
  (continuous_ggflEstimator p q G w X lam1 lam2 lamt lamg).measurable

/-- Directional derivative of `v ↦ ‖WithLp.toLp α v‖` at `v` in direction `h`, `ϕ_{α, v}(h)`. -/
noncomputable def lpNormDirDeriv {ι : Type*} [Fintype ι] (α : ℝ≥0∞)
    (v h : ι → ℝ) : ℝ :=
  sInf ((fun t : ℝ ↦ (‖WithLp.toLp α (v + t • h)‖ - ‖WithLp.toLp α v‖) / t) '' Set.Ioi 0)

/-- Definitional expansion of `lpNormDirDeriv`. -/
theorem lpNormDirDeriv_def {ι : Type*} [Fintype ι] (α : ℝ≥0∞)
    (v h : ι → ℝ) :
    lpNormDirDeriv α v h =
      sInf ((fun t : ℝ ↦
        (‖WithLp.toLp α (v + t • h)‖ - ‖WithLp.toLp α v‖) / t) '' Set.Ioi 0) := rfl

private lemma lpNormDirDeriv_ratio_monotoneOn {ι : Type*} [Fintype ι] (α : ℝ≥0∞) [Fact (1 ≤ α)]
    (v h : ι → ℝ) :
    MonotoneOn (fun t : ℝ ↦ (‖WithLp.toLp α (v + t • h)‖ - ‖WithLp.toLp α v‖) / t)
      (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁_pos : 0 < t₁ := ht₁; have ht₂_pos : 0 < t₂ := ht₂
  let u : ℝ := t₁ / t₂
  have hu_pos : 0 < u := div_pos ht₁_pos ht₂_pos
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr ((div_le_one ht₂_pos).mpr hle)
  have hdecomp : WithLp.toLp α (v + t₁ • h) =
      (1 - u) • WithLp.toLp α v + u • WithLp.toLp α (v + t₂ • h) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, u]
    have : t₁ / t₂ * (v i + t₂ * h i) = t₁ / t₂ * v i + t₁ * h i := by field_simp [ht₂_pos.ne']
    linarith
  have hconv : ‖WithLp.toLp α (v + t₁ • h)‖ ≤
      (1 - u) * ‖WithLp.toLp α v‖ + u * ‖WithLp.toLp α (v + t₂ • h)‖ := by
    rw [hdecomp]
    calc ‖(1 - u) • WithLp.toLp α v + u • WithLp.toLp α (v + t₂ • h)‖
        ≤ ‖(1 - u) • WithLp.toLp α v‖ + ‖u • WithLp.toLp α (v + t₂ • h)‖ := norm_add_le _ _
      _ = (1 - u) * ‖WithLp.toLp α v‖ + u * ‖WithLp.toLp α (v + t₂ • h)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1u, Real.norm_of_nonneg hu_pos.le]
  calc (‖WithLp.toLp α (v + t₁ • h)‖ - ‖WithLp.toLp α v‖) / t₁
      ≤ (u * (‖WithLp.toLp α (v + t₂ • h)‖ - ‖WithLp.toLp α v‖)) / t₁ :=
        div_le_div_of_nonneg_right (by linarith) ht₁_pos.le
    _ = (‖WithLp.toLp α (v + t₂ • h)‖ - ‖WithLp.toLp α v‖) / t₂ := by
        dsimp only [u]; field_simp [ht₁_pos.ne', ht₂_pos.ne']

private lemma lpNormDirDeriv_ratio_bddBelow {ι : Type*} [Fintype ι] (α : ℝ≥0∞) [Fact (1 ≤ α)]
    (v h : ι → ℝ) :
    BddBelow ((fun t : ℝ ↦ (‖WithLp.toLp α (v + t • h)‖ - ‖WithLp.toLp α v‖) / t) ''
      Set.Ioi 0) := by
  refine ⟨-‖WithLp.toLp α h‖, ?_⟩; rintro y ⟨t, ht, rfl⟩
  have ht_pos : 0 < t := ht
  have heq : WithLp.toLp α (v + t • h) - WithLp.toLp α v = t • WithLp.toLp α h := by ext i; simp
  have htri : ‖WithLp.toLp α v‖ - ‖WithLp.toLp α (v + t • h)‖ ≤ t * ‖WithLp.toLp α h‖ :=
    ((norm_sub_rev (WithLp.toLp α (v + t • h)) (WithLp.toLp α v)) ▸
      norm_sub_norm_le (WithLp.toLp α v) (WithLp.toLp α (v + t • h))).trans_eq
      (by rw [heq, norm_smul, Real.norm_of_nonneg ht_pos.le])
  rw [le_div_iff₀ ht_pos]; linarith

/-- Evaluating `lpNormDirDeriv α v` at `0` yields `0`. -/
@[simp] theorem lpNormDirDeriv_zero {ι : Type*} [Fintype ι] (α : ℝ≥0∞) (v : ι → ℝ) :
    lpNormDirDeriv α v 0 = 0 := by
  rw [lpNormDirDeriv_def]
  have himg : ((fun t : ℝ ↦ (‖WithLp.toLp α (v + t • (0 : ι → ℝ))‖ - ‖WithLp.toLp α v‖) / t) ''
      Set.Ioi 0) = {0} := by
    ext y; simp only [smul_zero, add_zero, sub_self, zero_div, Set.mem_image, Set.mem_Ioi,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨1, zero_lt_one, hy.symm⟩⟩
  rw [himg, csInf_singleton]

/-- Right-hand difference quotient limit `Tendsto` for `lpNormDirDeriv`. -/
theorem lpNormDirDeriv_tendsto {ι : Type*} [Fintype ι] (α : ℝ≥0∞) [Fact (1 ≤ α)] (v h : ι → ℝ) :
    Tendsto (fun t : ℝ ↦ (‖WithLp.toLp α (v + t • h)‖ - ‖WithLp.toLp α v‖) / t)
      (𝓝[>] 0) (𝓝 (lpNormDirDeriv α v h)) := by
  let g : ℝ → ℝ := fun t ↦ (‖WithLp.toLp α (v + t • h)‖ - ‖WithLp.toLp α v‖) / t
  have hmono := lpNormDirDeriv_ratio_monotoneOn α v h
  have hbdd := lpNormDirDeriv_ratio_bddBelow α v h
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans_le ((lpNormDirDeriv_def α v h).symm ▸ csInf_le hbdd ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hyb⟩ := (csInf_lt_iff hbdd ⟨g 1, 1, zero_lt_one, rfl⟩).mp hb
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    exact (hmono ht.1 ht₀ ht.2.le).trans_lt hyb

/-- Sequence-rate limit `r i * (‖v + (r i)⁻¹ • h‖_α - ‖v‖_α) → lpNormDirDeriv α v h` whenever
`r i → +∞`. -/
theorem lpNormDirDeriv_tendsto_mul {ι J : Type*} [Fintype ι] (α : ℝ≥0∞) [Fact (1 ≤ α)]
    {l : Filter J} {r : J → ℝ} (hr : Tendsto r l atTop) (v h : ι → ℝ) :
    Tendsto (fun i ↦ r i * (‖WithLp.toLp α (v + (r i)⁻¹ • h)‖ - ‖WithLp.toLp α v‖)) l
      (𝓝 (lpNormDirDeriv α v h)) := by
  have hinv : Tendsto (fun i ↦ (r i)⁻¹) l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp hr, (hr.eventually (eventually_gt_atTop 0)).mono fun _ hi ↦
      inv_pos.mpr hi⟩
  refine ((lpNormDirDeriv_tendsto α v h).comp hinv).congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i _
  simp only [Function.comp_def, div_inv_eq_mul, mul_comm]

/-- Explicit closed form `\label{eq: phi1}` for `lpNormDirDeriv 1`. -/
theorem lpNormDirDeriv_one {ι : Type*} [Fintype ι] (v h : ι → ℝ) :
    lpNormDirDeriv 1 v h =
      (∑ k ∈ Finset.univ.filter (fun k ↦ v k ≠ 0), Real.sign (v k) * h k) +
        ∑ k ∈ Finset.univ.filter (fun k ↦ v k = 0), |h k| := by
  classical
  let target : ℝ := (∑ k ∈ Finset.univ.filter (fun k ↦ v k ≠ 0), Real.sign (v k) * h k) +
    ∑ k ∈ Finset.univ.filter (fun k ↦ v k = 0), |h k|
  have htarget_ite : target = ∑ k : ι, if v k ≠ 0 then Real.sign (v k) * h k else |h k| := by
    dsimp only [target]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ v k ≠ 0)
      (fun k ↦ if v k ≠ 0 then Real.sign (v k) * h k else |h k|)]
    congr 1
    · exact Finset.sum_congr rfl fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
    · exact Finset.sum_congr (by ext k; simp) fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
  let s : Finset ℝ := insert 1
    (Finset.univ.image fun k : ι ↦ if v k = 0 then 1 else |v k| / (2 * (|h k| + 1)))
  let ε₀ : ℝ := s.min' (Finset.insert_nonempty _ _)
  have hε₀_pos : 0 < ε₀ := (Finset.lt_min'_iff _ _).mpr fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hy' with ⟨k, _, rfl⟩
      by_cases hvk : v k = 0 <;> [simp [hvk];
        exact by simp only [hvk, ↓reduceIte]; exact div_pos (abs_pos.mpr hvk) (by positivity)]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (‖WithLp.toLp 1 (v + t • h)‖ - ‖WithLp.toLp 1 v‖) / t = target := by
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with t ht
    have ht_pos : 0 < t := ht.1
    rw [htarget_ite, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hvk : v k = 0
    · simp [hvk, abs_mul, abs_of_pos ht_pos, mul_div_cancel_left₀ _ ht_pos.ne']
    · have hk_le : ε₀ ≤ |v k| / (2 * (|h k| + 1)) := Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by simp [hvk]⟩))
      have hth : t * |h k| < |v k| := by
        have h1 : t * (2 * (|h k| + 1)) < |v k| :=
          (lt_div_iff₀ (by positivity : 0 < 2 * (|h k| + 1))).mp (ht.2.trans_le hk_le)
        nlinarith [abs_nonneg (h k)]
      rcases lt_or_gt_of_ne hvk with hv_neg | hv_pos
      · have hth' : t * h k ≤ t * |h k| := mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
        have hneg : v k + t * h k < 0 := by rw [abs_of_neg hv_neg] at hth; linarith
        rw [abs_of_neg hneg, abs_of_neg hv_neg, Real.sign_of_neg hv_neg]
        simp only [hvk, ne_eq, not_false_eq_true, ↓reduceIte]; field_simp [ht_pos.ne']; ring
      · have hth' : -(t * |h k|) ≤ t * h k := by have := neg_abs_le (h k); nlinarith
        have hpos : 0 < v k + t * h k := by rw [abs_of_pos hv_pos] at hth; linarith
        rw [abs_of_pos hpos, abs_of_pos hv_pos, Real.sign_of_pos hv_pos]
        simp only [hvk, ne_eq, not_false_eq_true, ↓reduceIte]; field_simp [ht_pos.ne']; ring
  exact tendsto_nhds_unique (lpNormDirDeriv_tendsto 1 v h)
    (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))

/-- Explicit closed form `\label{eq: phi2}` for `lpNormDirDeriv 2`. -/
theorem lpNormDirDeriv_two {ι : Type*} [Fintype ι] (v h : ι → ℝ) :
    lpNormDirDeriv 2 v h =
      if v = 0 then ‖WithLp.toLp 2 h‖ else (v ⬝ᵥ h) / ‖WithLp.toLp 2 v‖ := by
  by_cases hv : v = 0
  · subst hv; simp only [↓reduceIte]
    refine tendsto_nhds_unique (lpNormDirDeriv_tendsto 2 0 h)
      (tendsto_const_nhds.congr' (Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_))
    have heq : WithLp.toLp 2 ((0 : ι → ℝ) + t • h) = t • WithLp.toLp 2 h := by ext i; simp
    dsimp only
    rw [heq, show WithLp.toLp 2 (0 : ι → ℝ) = 0 by ext i; simp, norm_zero, sub_zero,
      norm_smul, Real.norm_of_nonneg ht.le, mul_div_cancel_left₀ _ ht.ne']
  · simp only [hv, ↓reduceIte]
    let v₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 v; let h₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 h
    have hv₂_ne : v₂ ≠ 0 :=
      fun h0 ↦ hv (by ext i; exact congrArg (fun z : EuclideanSpace ℝ ι ↦ z i) h0)
    have hline : HasDerivAt (fun t : ℝ ↦ v₂ + t • h₂) h₂ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h₂).const_add v₂
    have hsqrt := hline.norm_sq.sqrt
      (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₂_ne))
    have hfun : (fun t : ℝ ↦ √(‖v₂ + t • h₂‖ ^ 2)) = fun t : ℝ ↦ ‖WithLp.toLp 2 (v + t • h)‖ := by
      ext t; rw [Real.sqrt_sq (norm_nonneg _)]; rfl
    rw [hfun] at hsqrt
    have hderiv : HasDerivAt (fun t : ℝ ↦ ‖WithLp.toLp 2 (v + t • h)‖)
        ((v ⬝ᵥ h) / ‖WithLp.toLp 2 v‖) 0 := by
      convert hsqrt using 1
      simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)]
      have hdot : ⟪v₂, h₂⟫_ℝ = v ⬝ᵥ h := by simp [v₂, h₂, PiLp.inner_apply, dotProduct, mul_comm]
      rw [hdot]; change (v ⬝ᵥ h) / ‖v₂‖ = 2 * (v ⬝ᵥ h) / (2 * ‖v₂‖)
      field_simp [norm_ne_zero_iff.mpr hv₂_ne]
    have hslope := hderiv.tendsto_slope_zero_right
    have hslope_eq : (fun t : ℝ ↦ t⁻¹ • (‖WithLp.toLp 2 (v + (0 + t) • h)‖ -
          ‖WithLp.toLp 2 (v + (0 : ℝ) • h)‖)) =
        fun t : ℝ ↦ (‖WithLp.toLp 2 (v + t • h)‖ - ‖WithLp.toLp 2 v‖) / t := by
      ext t; simp [smul_eq_mul]; ring
    rw [hslope_eq] at hslope; exact tendsto_nhds_unique (lpNormDirDeriv_tendsto 2 v h) hslope

/-- Convexity of `h ↦ lpNormDirDeriv α v h` on `ι → ℝ`. -/
theorem convexOn_lpNormDirDeriv {ι : Type*} [Fintype ι] (α : ℝ≥0∞) [Fact (1 ≤ α)]
    (v : ι → ℝ) : ConvexOn ℝ Set.univ (lpNormDirDeriv α v) := by
  refine ⟨convex_univ, fun h₁ _ h₂ _ a b ha hb hab ↦ ?_⟩
  refine le_of_tendsto_of_tendsto (lpNormDirDeriv_tendsto α v (a • h₁ + b • h₂))
    (((lpNormDirDeriv_tendsto α v h₁).const_mul a).add
      ((lpNormDirDeriv_tendsto α v h₂).const_mul b))
    (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_)
  have heq : WithLp.toLp α (v + t • (a • h₁ + b • h₂)) =
      a • WithLp.toLp α (v + t • h₁) + b • WithLp.toLp α (v + t • h₂) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    calc v i + t * (a * h₁ i + b * h₂ i) = (a + b) * v i + t * (a * h₁ i + b * h₂ i) := by
          rw [hab, one_mul]
      _ = a * (v i + t * h₁ i) + b * (v i + t * h₂ i) := by ring
  have hnorm := convexOn_univ_norm.2 (Set.mem_univ (WithLp.toLp α (v + t • h₁)))
    (Set.mem_univ (WithLp.toLp α (v + t • h₂))) ha hb hab
  dsimp only
  rw [heq]; simp only [smul_eq_mul] at hnorm ⊢
  have hsub : ‖a • WithLp.toLp α (v + t • h₁) + b • WithLp.toLp α (v + t • h₂)‖ -
        ‖WithLp.toLp α v‖ ≤
      a * (‖WithLp.toLp α (v + t • h₁)‖ - ‖WithLp.toLp α v‖) +
        b * (‖WithLp.toLp α (v + t • h₂)‖ - ‖WithLp.toLp α v‖) := by
    have hv_eq : (a + b) * ‖WithLp.toLp α v‖ = ‖WithLp.toLp α v‖ := by rw [hab, one_mul]
    linarith
  calc (‖a • WithLp.toLp α (v + t • h₁) + b • WithLp.toLp α (v + t • h₂)‖ -
          ‖WithLp.toLp α v‖) / t
      ≤ (a * (‖WithLp.toLp α (v + t • h₁)‖ - ‖WithLp.toLp α v‖) +
          b * (‖WithLp.toLp α (v + t • h₂)‖ - ‖WithLp.toLp α v‖)) / t :=
        div_le_div_of_nonneg_right hsub ht.le
    _ = a * ((‖WithLp.toLp α (v + t • h₁)‖ - ‖WithLp.toLp α v‖) / t) +
        b * ((‖WithLp.toLp α (v + t • h₂)‖ - ‖WithLp.toLp α v‖) / t) := by ring

/-- Directional-derivative Lipschitz bound via `‖WithLp.toLp α (h₁ - h₂)‖`. -/
theorem lpNormDirDeriv_sub_abs_le {ι : Type*} [Fintype ι] (α : ℝ≥0∞) [Fact (1 ≤ α)]
    (v h₁ h₂ : ι → ℝ) :
    |lpNormDirDeriv α v h₁ - lpNormDirDeriv α v h₂| ≤ ‖WithLp.toLp α (h₁ - h₂)‖ := by
  refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
    ((lpNormDirDeriv_tendsto α v h₁).sub (lpNormDirDeriv_tendsto α v h₂))) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have heq : WithLp.toLp α (v + t • h₁) - WithLp.toLp α (v + t • h₂) =
      t • WithLp.toLp α (h₁ - h₂) := by
    ext i; simp only [PiLp.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      PiLp.smul_apply, Pi.sub_apply]; ring
  dsimp only [Function.comp_def]
  rw [show (‖WithLp.toLp α (v + t • h₁)‖ - ‖WithLp.toLp α v‖) / t -
      (‖WithLp.toLp α (v + t • h₂)‖ - ‖WithLp.toLp α v‖) / t =
      (‖WithLp.toLp α (v + t • h₁)‖ - ‖WithLp.toLp α (v + t • h₂)‖) / t by ring,
    abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact (abs_norm_sub_norm_le _ _).trans_eq
    (by rw [heq, norm_smul, Real.norm_of_nonneg ht.le, mul_comm])

/-- Global Lipschitz continuity of `lpNormDirDeriv α v` on `ι → ℝ`. -/
theorem lipschitzWith_lpNormDirDeriv {ι : Type*} [Fintype ι] (α : ℝ≥0∞) [Fact (1 ≤ α)]
    (v : ι → ℝ) :
    LipschitzWith ((Fintype.card ι : ℝ≥0) ^ (1 / α).toReal) (lpNormDirDeriv α v) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro h₁ h₂; rw [Real.dist_eq]
  refine (lpNormDirDeriv_sub_abs_le α v h₁ h₂).trans ?_
  simpa [dist_eq_norm, WithLp.toLp_sub] using
    (PiLp.lipschitzWith_toLp α (fun _ : ι ↦ ℝ)).dist_le_mul h₁ h₂

/-- Limiting asymptotic objective `F_∞(ζ)` in Theorem 1 (lines 359–364 of `GGFL_arxiv.tex`). -/
noncomputable def limitObj {t s m : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ)
    (Θ : MultiTensor t s m) (lam10 lam20 lamt0 lamg0 : ℝ) (ξ ζ : MultiTensor t s m) : ℝ :=
  (∑ r : Fin m, 1 / 2 * (⟪ζ r, M (ζ r)⟫_ℝ - 2 * ⟪ζ r, ξ r⟫_ℝ)) +
    lamt0 * ∑ r : Fin m, ∑ i : Fin (t - 1),
      lpNormDirDeriv p (tempDiffRow (Θ r) i) (tempDiffRow (ζ r) i) +
    lamg0 * ∑ r : Fin m, ∑ e : SpatialEdge G,
      w e * lpNormDirDeriv q (spatialDiffCol (Θ r) e.1.1 e.1.2)
        (spatialDiffCol (ζ r) e.1.1 e.1.2) +
    lam10 * ∑ i : Fin t, ∑ j : Fin s,
      lpNormDirDeriv 1 (taskTube Θ i j).ofLp (taskTube ζ i j).ofLp +
    lam20 * ∑ i : Fin t, ∑ j : Fin s,
      lpNormDirDeriv 2 (taskTube Θ i j).ofLp (taskTube ζ i j).ofLp

/-- Definitional expansion of `limitObj`. -/
theorem limitObj_def {t s m : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ)
    (Θ : MultiTensor t s m) (lam10 lam20 lamt0 lamg0 : ℝ) (ξ ζ : MultiTensor t s m) :
    limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ ζ =
      (∑ r : Fin m, 1 / 2 * (⟪ζ r, M (ζ r)⟫_ℝ - 2 * ⟪ζ r, ξ r⟫_ℝ)) +
        lamt0 * ∑ r : Fin m, ∑ i : Fin (t - 1),
          lpNormDirDeriv p (tempDiffRow (Θ r) i) (tempDiffRow (ζ r) i) +
        lamg0 * ∑ r : Fin m, ∑ e : SpatialEdge G,
          w e * lpNormDirDeriv q (spatialDiffCol (Θ r) e.1.1 e.1.2)
            (spatialDiffCol (ζ r) e.1.1 e.1.2) +
        lam10 * ∑ i : Fin t, ∑ j : Fin s,
          lpNormDirDeriv 1 (taskTube Θ i j).ofLp (taskTube ζ i j).ofLp +
        lam20 * ∑ i : Fin t, ∑ j : Fin s,
          lpNormDirDeriv 2 (taskTube Θ i j).ofLp (taskTube ζ i j).ofLp := rfl

/-- Evaluating `limitObj` at `ζ = 0` yields `0`. -/
@[simp] theorem limitObj_at_zero {t s m : ℕ} (p q : ℝ≥0∞)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ)
    (Θ : MultiTensor t s m) (lam10 lam20 lamt0 lamg0 : ℝ) (ξ : MultiTensor t s m) :
    limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ 0 = 0 := by
  rw [limitObj_def]
  have h0 : (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) = 0 := rfl
  simp only [PiLp.zero_apply, map_zero, inner_zero_left, sub_zero, mul_zero, tempDiffRow_zero,
    spatialDiffCol_zero, taskTube_zero, h0, lpNormDirDeriv_zero, Finset.sum_const_zero, add_zero]

/-- Linear map extracting all slicewise temporal difference rows of `ζ`. -/
noncomputable def tempDiffLin (t s m : ℕ) :
    MultiTensor t s m →ₗ[ℝ] (Fin m × Fin (t - 1) → Fin s → ℝ) where
  toFun ζ := fun p ↦ tempDiffRow (ζ p.1) p.2
  map_add' _ _ := by ext p j; simp [PiLp.add_apply, tempDiffRow_apply]; ring
  map_smul' _ _ := by ext p j; simp [PiLp.smul_apply, tempDiffRow_apply]; ring

/-- Linear map extracting all slicewise spatial edge difference columns of `ζ`. -/
noncomputable def spatialDiffLin {s : ℕ} (t m : ℕ) (G : SimpleGraph (Fin s)) :
    MultiTensor t s m →ₗ[ℝ] (Fin m × SpatialEdge G → Fin t → ℝ) where
  toFun ζ := fun p ↦ spatialDiffCol (ζ p.1) p.2.1.1 p.2.1.2
  map_add' _ _ := by ext p i; simp [PiLp.add_apply, spatialDiffCol_apply]; ring
  map_smul' _ _ := by ext p i; simp [PiLp.smul_apply, spatialDiffCol_apply]; ring

/-- Linear map extracting all cross-task tubes of `ζ`. -/
noncomputable def tubeLin (t s m : ℕ) :
    MultiTensor t s m →ₗ[ℝ] (Fin t × Fin s → Fin m → ℝ) where
  toFun ζ := fun p ↦ (taskTube ζ p.1 p.2).ofLp
  map_add' _ _ := by ext p r; simp [taskTube_add]
  map_smul' _ _ := by ext p r; simp [taskTube_smul]

/-- Definitional expansion of `tempDiffLin`. -/
theorem tempDiffLin_def (t s m : ℕ) (ζ : MultiTensor t s m) :
    tempDiffLin t s m ζ = fun p ↦ tempDiffRow (ζ p.1) p.2 := rfl

/-- Coordinate evaluation of `tempDiffLin`. -/
@[simp, grind =] theorem tempDiffLin_apply (t s m : ℕ) (ζ : MultiTensor t s m)
    (p : Fin m × Fin (t - 1)) : tempDiffLin t s m ζ p = tempDiffRow (ζ p.1) p.2 := rfl

/-- Coordinatewise sup-norm bound for `tempDiffLin`. -/
theorem norm_tempDiffLin_le {t s m : ℕ} (ζ : MultiTensor t s m)
    (k : Fin m × Fin (t - 1)) : ‖tempDiffLin t s m ζ k‖ ≤ 2 * ‖ζ‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
  have h1 := (Matrix.norm_apply_le_frobenius_norm (ζ k.1) ⟨k.2.1, by omega⟩ j).trans
    (PiLp.norm_apply_le ζ k.1)
  have h2 := (Matrix.norm_apply_le_frobenius_norm (ζ k.1) ⟨k.2.1 + 1, by omega⟩ j).trans
    (PiLp.norm_apply_le ζ k.1)
  rw [Real.norm_eq_abs] at h1 h2
  simpa [tempDiffLin, tempDiffRow_apply, Real.norm_eq_abs] using (abs_sub _ _).trans (by linarith)

/-- Definitional expansion of `spatialDiffLin`. -/
theorem spatialDiffLin_def {s : ℕ} (t m : ℕ) (G : SimpleGraph (Fin s))
    (ζ : MultiTensor t s m) :
    spatialDiffLin t m G ζ = fun p ↦ spatialDiffCol (ζ p.1) p.2.1.1 p.2.1.2 := rfl

/-- Coordinate evaluation of `spatialDiffLin`. -/
@[simp, grind =] theorem spatialDiffLin_apply {s : ℕ} (t m : ℕ) (G : SimpleGraph (Fin s))
    (ζ : MultiTensor t s m) (p : Fin m × SpatialEdge G) :
    spatialDiffLin t m G ζ p = spatialDiffCol (ζ p.1) p.2.1.1 p.2.1.2 := rfl

/-- Coordinatewise sup-norm bound for `spatialDiffLin`. -/
theorem norm_spatialDiffLin_le {t s m : ℕ} {G : SimpleGraph (Fin s)}
    (ζ : MultiTensor t s m) (k : Fin m × SpatialEdge G) :
    ‖spatialDiffLin t m G ζ k‖ ≤ 2 * ‖ζ‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  have h1 := (Matrix.norm_apply_le_frobenius_norm (ζ k.1) i k.2.1.1).trans
    (PiLp.norm_apply_le ζ k.1)
  have h2 := (Matrix.norm_apply_le_frobenius_norm (ζ k.1) i k.2.1.2).trans
    (PiLp.norm_apply_le ζ k.1)
  rw [Real.norm_eq_abs] at h1 h2
  simpa [spatialDiffLin, spatialDiffCol_apply, Real.norm_eq_abs] using
    (abs_sub _ _).trans (by linarith)

/-- Definitional expansion of `tubeLin`. -/
theorem tubeLin_def (t s m : ℕ) (ζ : MultiTensor t s m) :
    tubeLin t s m ζ = fun p ↦ (taskTube ζ p.1 p.2).ofLp := rfl

/-- Coordinate evaluation of `tubeLin`. -/
@[simp, grind =] theorem tubeLin_apply (t s m : ℕ) (ζ : MultiTensor t s m)
    (p : Fin t × Fin s) : tubeLin t s m ζ p = (taskTube ζ p.1 p.2).ofLp := rfl

/-- Coordinatewise sup-norm bound for `tubeLin`. -/
theorem norm_tubeLin_le {t s m : ℕ} (ζ : MultiTensor t s m) (k : Fin t × Fin s) :
    ‖tubeLin t s m ζ k‖ ≤ 1 * ‖ζ‖ := by
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro r
  exact (Matrix.norm_apply_le_frobenius_norm (ζ r) k.1 k.2).trans (PiLp.norm_apply_le ζ r)

/-- Comparison bound `‖WithLp.toLp α h‖ ≤ |ι| * ‖h‖` for `1 ≤ α`. -/
theorem norm_toLp_le_card_mul_norm {ι : Type*} [Fintype ι] (α : ℝ≥0∞) [Fact (1 ≤ α)]
    (h : ι → ℝ) : ‖WithLp.toLp α h‖ ≤ (Fintype.card ι : ℝ) * ‖h‖ := by
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hh : h = 0 := funext fun i ↦ False.elim (IsEmpty.false i)
    simp [hh]
  · have h1 : ‖WithLp.toLp α h‖ ≤ ((Fintype.card ι : ℝ) ^ (1 / α).toReal) * ‖h‖ := by
      simpa only [WithLp.toLp_zero, dist_zero_right, NNReal.coe_rpow, NNReal.coe_natCast] using
        (PiLp.lipschitzWith_toLp α (fun _ : ι ↦ ℝ)).dist_le_mul h 0
    have hc1 : (1 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hcard)
    have hle1 : (1 / α).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
        (ENNReal.div_le_of_le_mul (by simpa using (Fact.out : (1 : ℝ≥0∞) ≤ α)))
    exact h1.trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hc1 hle1) (norm_nonneg _))

private lemma convexOn_weighted_lpNormDirDeriv {t s m : ℕ} {κ ι : Type*} [Fintype κ]
    [Fintype ι] (α : ℝ≥0∞) [Fact (1 ≤ α)]
    (L : MultiTensor t s m →ₗ[ℝ] (κ → ι → ℝ)) (wt : κ → ℝ) (hwt : ∀ k, 0 ≤ wt k)
    (Θ : MultiTensor t s m) :
    ConvexOn ℝ Set.univ (fun ζ : MultiTensor t s m ↦
      ∑ k : κ, wt k * lpNormDirDeriv α (L Θ k) (L ζ k)) := by
  refine ⟨convex_univ, fun ζ₁ _ ζ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hlin : L (a • ζ₁ + b • ζ₂) k = a • L ζ₁ k + b • L ζ₂ k := by
    rw [map_add, map_smul, map_smul]; rfl
  rw [hlin]
  have hc := mul_le_mul_of_nonneg_left ((convexOn_lpNormDirDeriv α (L Θ k)).2
    (Set.mem_univ (L ζ₁ k)) (Set.mem_univ (L ζ₂ k)) ha hb hab) (hwt k)
  simp only [smul_eq_mul] at hc; linarith

private lemma abs_weighted_lpNormDirDeriv_le {t s m : ℕ} {κ ι : Type*} [Fintype κ] [Fintype ι]
    (α : ℝ≥0∞) [Fact (1 ≤ α)] (L : MultiTensor t s m →ₗ[ℝ] (κ → ι → ℝ))
    {C_L : ℝ} (hL : ∀ ζ k, ‖L ζ k‖ ≤ C_L * ‖ζ‖) (wt : κ → ℝ) (Θ ζ : MultiTensor t s m) :
    |∑ k : κ, wt k * lpNormDirDeriv α (L Θ k) (L ζ k)| ≤
      (∑ k : κ, |wt k|) * ((Fintype.card ι : ℝ) * C_L) * ‖ζ‖ := by
  have hterm (k : κ) : |wt k * lpNormDirDeriv α (L Θ k) (L ζ k)| ≤
      |wt k| * ((Fintype.card ι : ℝ) * C_L * ‖ζ‖) := by
    rw [abs_mul]
    have h0 := lpNormDirDeriv_sub_abs_le α (L Θ k) (L ζ k) 0
    rw [lpNormDirDeriv_zero, sub_zero, sub_zero] at h0
    refine mul_le_mul_of_nonneg_left (h0.trans ((norm_toLp_le_card_mul_norm α (L ζ k)).trans ?_))
      (abs_nonneg _)
    calc (Fintype.card ι : ℝ) * ‖L ζ k‖ ≤ (Fintype.card ι : ℝ) * (C_L * ‖ζ‖) :=
          mul_le_mul_of_nonneg_left (hL ζ k) (Nat.cast_nonneg _)
      _ = (Fintype.card ι : ℝ) * C_L * ‖ζ‖ := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_)
  rw [← Finset.sum_mul]; ring

/-- Continuity of `ζ ↦ limitObj ... ξ ζ`. -/
@[continuity, fun_prop] theorem continuous_limitObj {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ)
    (Θ : MultiTensor t s m) (lam10 lam20 lamt0 lamg0 : ℝ) (ξ : MultiTensor t s m) :
    Continuous (limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ) := by
  rw [show limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ = fun ζ ↦
      (∑ r : Fin m, 1 / 2 * (⟪ζ r, M (ζ r)⟫_ℝ - 2 * ⟪ζ r, ξ r⟫_ℝ)) +
        lamt0 * ∑ r : Fin m, ∑ i : Fin (t - 1),
          lpNormDirDeriv p (tempDiffRow (Θ r) i) (tempDiffRow (ζ r) i) +
        lamg0 * ∑ r : Fin m, ∑ e : SpatialEdge G,
          w e * lpNormDirDeriv q (spatialDiffCol (Θ r) e.1.1 e.1.2)
            (spatialDiffCol (ζ r) e.1.1 e.1.2) +
        lam10 * ∑ i : Fin t, ∑ j : Fin s,
          lpNormDirDeriv 1 (taskTube Θ i j).ofLp (taskTube ζ i j).ofLp +
        lam20 * ∑ i : Fin t, ∑ j : Fin s,
          lpNormDirDeriv 2 (taskTube Θ i j).ofLp (taskTube ζ i j).ofLp
      from funext fun ζ ↦ limitObj_def p q G w M Θ lam10 lam20 lamt0 lamg0 ξ ζ]
  have hcont_t : ∀ r i, Continuous fun ζ : MultiTensor t s m ↦ tempDiffRow (ζ r) i := fun r i ↦
    continuous_pi fun j ↦
      ((PiLp.continuous_apply 2 _ r).matrix_elem (⟨i.1, by omega⟩ : Fin t) j).sub
        ((PiLp.continuous_apply 2 _ r).matrix_elem (⟨i.1 + 1, by omega⟩ : Fin t) j)
  have hcont_g : ∀ r j j', Continuous fun ζ : MultiTensor t s m ↦ spatialDiffCol (ζ r) j j' :=
    fun r j j' ↦ continuous_pi fun i ↦
      ((PiLp.continuous_apply 2 _ r).matrix_elem i j).sub
        ((PiLp.continuous_apply 2 _ r).matrix_elem i j')
  have hcont_k : ∀ i j, Continuous fun ζ : MultiTensor t s m ↦ (taskTube ζ i j).ofLp := fun i j ↦
    continuous_pi fun r ↦ (PiLp.continuous_apply 2 _ r).matrix_elem i j
  refine ((((continuous_finsetSum Finset.univ fun r _ ↦
    continuous_const.mul ((Continuous.inner (𝕜 := ℝ) (PiLp.continuous_apply 2 _ r)
      (M.continuous.comp (PiLp.continuous_apply 2 _ r))).sub (continuous_const.mul
        (Continuous.inner (𝕜 := ℝ) (PiLp.continuous_apply 2 _ r) continuous_const)))).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦
        continuous_finsetSum Finset.univ fun i _ ↦
          (lipschitzWith_lpNormDirDeriv p _).continuous.comp (hcont_t r i)))).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦
        continuous_finsetSum Finset.univ fun e _ ↦ continuous_const.mul
          ((lipschitzWith_lpNormDirDeriv q _).continuous.comp (hcont_g r e.1.1 e.1.2))))).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
          (lipschitzWith_lpNormDirDeriv 1 _).continuous.comp (hcont_k i j)))).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
          (lipschitzWith_lpNormDirDeriv 2 _).continuous.comp (hcont_k i j)))

private lemma limitObj_strong_convex_ineq {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hM : IsPosDefSelfAdjOp M) (Θ : MultiTensor t s m) {lam10 lam20 lamt0 lamg0 c : ℝ}
    (hbound : ∀ θ : Matrix (Fin t) (Fin s) ℝ, c * ‖θ‖ ^ 2 ≤ ⟪θ, M θ⟫_ℝ)
    (hlam10 : 0 ≤ lam10) (hlam20 : 0 ≤ lam20) (hlamt0 : 0 ≤ lamt0) (hlamg0 : 0 ≤ lamg0)
    (hw : ∀ e, 0 ≤ w e) (ξ ζ₁ ζ₂ : MultiTensor t s m) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ ((1 - u) • ζ₁ + u • ζ₂) ≤
      (1 - u) * limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ ζ₁ +
        u * limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ ζ₂ -
        (c / 2) * u * (1 - u) * ‖ζ₁ - ζ₂‖ ^ 2 := by
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hsum_eq : (1 - u) + u = 1 := by ring
  have hct := mul_le_mul_of_nonneg_left ((convexOn_weighted_lpNormDirDeriv p (tempDiffLin t s m)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) Θ).2 (Set.mem_univ ζ₁) (Set.mem_univ ζ₂) h1u hu0 hsum_eq)
    hlamt0
  have hcg := mul_le_mul_of_nonneg_left ((convexOn_weighted_lpNormDirDeriv q (spatialDiffLin t m G)
    (fun k ↦ w k.2) (fun k ↦ hw k.2) Θ).2 (Set.mem_univ ζ₁) (Set.mem_univ ζ₂) h1u hu0 hsum_eq)
    hlamg0
  have hc1 := mul_le_mul_of_nonneg_left ((convexOn_weighted_lpNormDirDeriv 1 (tubeLin t s m)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) Θ).2 (Set.mem_univ ζ₁) (Set.mem_univ ζ₂) h1u hu0 hsum_eq)
    hlam10
  have hc2 := mul_le_mul_of_nonneg_left ((convexOn_weighted_lpNormDirDeriv 2 (tubeLin t s m)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) Θ).2 (Set.mem_univ ζ₁) (Set.mem_univ ζ₂) h1u hu0 hsum_eq)
    hlam20
  simp only [smul_eq_mul, one_mul, Fintype.sum_prod_type] at hct hcg hc1 hc2
  simp only [tempDiffLin, spatialDiffLin, tubeLin, LinearMap.coe_mk,
    AddHom.coe_mk] at hct hcg hc1 hc2
  have hquad_slice (r : Fin m) :
      1 / 2 * (⟪((1 - u) • ζ₁ + u • ζ₂) r, M (((1 - u) • ζ₁ + u • ζ₂) r)⟫_ℝ -
        2 * ⟪((1 - u) • ζ₁ + u • ζ₂) r, ξ r⟫_ℝ) =
      (1 - u) * (1 / 2 * (⟪ζ₁ r, M (ζ₁ r)⟫_ℝ - 2 * ⟪ζ₁ r, ξ r⟫_ℝ)) +
        u * (1 / 2 * (⟪ζ₂ r, M (ζ₂ r)⟫_ℝ - 2 * ⟪ζ₂ r, ξ r⟫_ℝ)) -
        u * (1 - u) / 2 * ⟪ζ₁ r - ζ₂ r, M (ζ₁ r - ζ₂ r)⟫_ℝ := by
    have hsym : ⟪ζ₂ r, M (ζ₁ r)⟫_ℝ = ⟪ζ₁ r, M (ζ₂ r)⟫_ℝ := by
      rw [real_inner_comm]; exact (isPosDefSelfAdjOp_iff.mp hM).1 (ζ₁ r) (ζ₂ r)
    simp only [PiLp.add_apply, PiLp.smul_apply, map_add, map_smul, map_sub,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hsym]; ring
  have hquad_sum :
      (∑ r : Fin m, 1 / 2 * (⟪((1 - u) • ζ₁ + u • ζ₂) r, M (((1 - u) • ζ₁ + u • ζ₂) r)⟫_ℝ -
          2 * ⟪((1 - u) • ζ₁ + u • ζ₂) r, ξ r⟫_ℝ)) ≤
        (1 - u) * (∑ r : Fin m, 1 / 2 * (⟪ζ₁ r, M (ζ₁ r)⟫_ℝ - 2 * ⟪ζ₁ r, ξ r⟫_ℝ)) +
          u * (∑ r : Fin m, 1 / 2 * (⟪ζ₂ r, M (ζ₂ r)⟫_ℝ - 2 * ⟪ζ₂ r, ξ r⟫_ℝ)) -
          (c / 2) * u * (1 - u) * ‖ζ₁ - ζ₂‖ ^ 2 := by
    simp_rw [hquad_slice, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlb : (c / 2) * u * (1 - u) * ‖ζ₁ - ζ₂‖ ^ 2 ≤
        u * (1 - u) / 2 * ∑ r : Fin m, ⟪ζ₁ r - ζ₂ r, M (ζ₁ r - ζ₂ r)⟫_ℝ := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc (c / 2) * u * (1 - u) * ∑ r : Fin m, ‖(ζ₁ - ζ₂) r‖ ^ 2
          = u * (1 - u) / 2 * ∑ r : Fin m, c * ‖ζ₁ r - ζ₂ r‖ ^ 2 := by
            simp only [PiLp.sub_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ u * (1 - u) / 2 * ∑ r : Fin m, ⟪ζ₁ r - ζ₂ r, M (ζ₁ r - ζ₂ r)⟫_ℝ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hbound _) (by nlinarith)
    linarith
  simp only [limitObj_def]; linarith

/-- Quadratic growth of `limitObj` around any global minimizer `ζ₀`. -/
theorem limitObj_quad_growth {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hM : IsPosDefSelfAdjOp M) (Θ : MultiTensor t s m) {lam10 lam20 lamt0 lamg0 c : ℝ}
    (hbound : ∀ θ : Matrix (Fin t) (Fin s) ℝ, c * ‖θ‖ ^ 2 ≤ ⟪θ, M θ⟫_ℝ)
    (hlam10 : 0 ≤ lam10) (hlam20 : 0 ≤ lam20) (hlamt0 : 0 ≤ lamt0) (hlamg0 : 0 ≤ lamg0)
    (hw : ∀ e, 0 ≤ w e) {ξ ζ₀ : MultiTensor t s m}
    (hmin : IsMinOn (limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ) Set.univ ζ₀)
    (ζ : MultiTensor t s m) :
    (c / 2) * ‖ζ - ζ₀‖ ^ 2 ≤
      limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ ζ -
        limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ ζ₀ := by
  refine le_of_tendsto (show Tendsto (fun u : ℝ ↦ (c / 2) * (1 - u) * ‖ζ - ζ₀‖ ^ 2)
      (𝓝[>] 0) (𝓝 ((c / 2) * ‖ζ - ζ₀‖ ^ 2)) from
    (show (c / 2) * (1 - (0 : ℝ)) * ‖ζ - ζ₀‖ ^ 2 = (c / 2) * ‖ζ - ζ₀‖ ^ 2 by ring) ▸
      ((continuous_const.mul (continuous_const.sub continuous_id)).mul
        continuous_const).continuousWithinAt.tendsto) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  have hsc := limitObj_strong_convex_ineq p q G w hM Θ hbound hlam10 hlam20 hlamt0 hlamg0 hw
    ξ ζ₀ ζ hu.1.le hu.2.le
  have hle : limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ ζ₀ ≤
      limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ ((1 - u) • ζ₀ + u • ζ) := hmin (Set.mem_univ _)
  rw [norm_sub_rev] at hsc
  exact (mul_le_mul_iff_right₀ hu.1).mp (by linarith)

/-- Convexity of `ζ ↦ limitObj ... ξ ζ`. -/
theorem convexOn_limitObj {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hM : IsPosDefSelfAdjOp M) (Θ : MultiTensor t s m) {lam10 lam20 lamt0 lamg0 : ℝ}
    (hlam10 : 0 ≤ lam10) (hlam20 : 0 ≤ lam20) (hlamt0 : 0 ≤ lamt0) (hlamg0 : 0 ≤ lamg0)
    (hw : ∀ e, 0 ≤ w e) (ξ : MultiTensor t s m) :
    ConvexOn ℝ Set.univ (limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ) := by
  obtain ⟨c, hc_pos, hbound⟩ := exists_pos_mul_norm_sq_le_inner_of_isPosDef hM
  refine ⟨convex_univ, fun ζ₁ _ ζ₂ _ a b ha hb hab ↦ ?_⟩
  have h1a : a = 1 - b := by linarith
  subst h1a
  have hsc := limitObj_strong_convex_ineq p q G w hM Θ hbound hlam10 hlam20 hlamt0 hlamg0 hw
    ξ ζ₁ ζ₂ hb (by linarith)
  have hnn : 0 ≤ (c / 2) * b * (1 - b) * ‖ζ₁ - ζ₂‖ ^ 2 := by
    have : 0 ≤ 1 - b := by linarith
    positivity
  simp only [smul_eq_mul]; linarith

/-- Existence and uniqueness of the global minimizer of `limitObj`. -/
theorem existsUnique_isMinOn_limitObj {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hM : IsPosDefSelfAdjOp M) (Θ : MultiTensor t s m) {lam10 lam20 lamt0 lamg0 : ℝ}
    (hlam10 : 0 ≤ lam10) (hlam20 : 0 ≤ lam20) (hlamt0 : 0 ≤ lamt0) (hlamg0 : 0 ≤ lamg0)
    (hw : ∀ e, 0 ≤ w e) (ξ : MultiTensor t s m) :
    ∃! ζ₀ : MultiTensor t s m,
      IsMinOn (limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ) Set.univ ζ₀ := by
  obtain ⟨c, hc_pos, hbound⟩ := exists_pos_mul_norm_sq_le_inner_of_isPosDef hM
  let L_pen : ℝ :=
    |lamt0| * ((∑ _ : Fin m × Fin (t - 1), (1 : ℝ)) * ((Fintype.card (Fin s) : ℝ) * 2)) +
    |lamg0| * ((∑ k : Fin m × SpatialEdge G, |w k.2|) * ((Fintype.card (Fin t) : ℝ) * 2)) +
    |lam10| * ((∑ _ : Fin t × Fin s, (1 : ℝ)) * ((Fintype.card (Fin m) : ℝ) * 1)) +
    |lam20| * ((∑ _ : Fin t × Fin s, (1 : ℝ)) * ((Fintype.card (Fin m) : ℝ) * 1)) + ‖ξ‖
  have hcoerc (ζ : MultiTensor t s m) :
      (c / 2) * ‖ζ‖ ^ 2 - L_pen * ‖ζ‖ ≤ limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ ζ := by
    have hinner : |∑ r : Fin m, ⟪ζ r, ξ r⟫_ℝ| ≤ ‖ζ‖ * ‖ξ‖ := by
      have heq : (∑ r : Fin m, ⟪ζ r, ξ r⟫_ℝ) = ⟪ζ, ξ⟫_ℝ := (PiLp.inner_apply ζ ξ).symm
      rw [heq]; exact abs_real_inner_le_norm ζ ξ
    have hquad : (c / 2) * ‖ζ‖ ^ 2 ≤ ∑ r : Fin m, 1 / 2 * ⟪ζ r, M (ζ r)⟫_ℝ := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ ↦ by linarith [hbound (ζ r)]
    have ht : |lamt0 * ∑ k : Fin m × Fin (t - 1), lpNormDirDeriv p (tempDiffLin t s m Θ k)
        (tempDiffLin t s m ζ k)| ≤ |lamt0| * ((∑ _ : Fin m × Fin (t - 1), (1 : ℝ)) *
        ((Fintype.card (Fin s) : ℝ) * 2)) * ‖ζ‖ := by
      have h0 : |∑ k : Fin m × Fin (t - 1), lpNormDirDeriv p (tempDiffLin t s m Θ k)
          (tempDiffLin t s m ζ k)| ≤ (∑ _ : Fin m × Fin (t - 1), (1 : ℝ)) *
          ((Fintype.card (Fin s) : ℝ) * 2) * ‖ζ‖ := by
        simpa only [one_mul, abs_one] using abs_weighted_lpNormDirDeriv_le p (tempDiffLin t s m)
          norm_tempDiffLin_le (fun _ ↦ 1) Θ ζ
      calc |lamt0 * _| = |lamt0| * |_| := abs_mul _ _
        _ ≤ |lamt0| * ((∑ _ : Fin m × Fin (t - 1), (1 : ℝ)) *
            ((Fintype.card (Fin s) : ℝ) * 2) * ‖ζ‖) := mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
        _ = _ := by ring
    have hg : |lamg0 * ∑ k : Fin m × SpatialEdge G, w k.2 * lpNormDirDeriv q
        (spatialDiffLin t m G Θ k) (spatialDiffLin t m G ζ k)| ≤
        |lamg0| * ((∑ k : Fin m × SpatialEdge G, |w k.2|) *
        ((Fintype.card (Fin t) : ℝ) * 2)) * ‖ζ‖ := by
      have h0 := abs_weighted_lpNormDirDeriv_le q (spatialDiffLin t m G) norm_spatialDiffLin_le
        (fun k ↦ w k.2) Θ ζ
      calc |lamg0 * _| = |lamg0| * |_| := abs_mul _ _
        _ ≤ |lamg0| * ((∑ k : Fin m × SpatialEdge G, |w k.2|) *
            ((Fintype.card (Fin t) : ℝ) * 2) * ‖ζ‖) := mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
        _ = _ := by ring
    have h1 : |lam10 * ∑ k : Fin t × Fin s, lpNormDirDeriv 1 (tubeLin t s m Θ k)
        (tubeLin t s m ζ k)| ≤ |lam10| * ((∑ _ : Fin t × Fin s, (1 : ℝ)) *
        ((Fintype.card (Fin m) : ℝ) * 1)) * ‖ζ‖ := by
      have h0 : |∑ k : Fin t × Fin s, lpNormDirDeriv 1 (tubeLin t s m Θ k)
          (tubeLin t s m ζ k)| ≤ (∑ _ : Fin t × Fin s, (1 : ℝ)) *
          ((Fintype.card (Fin m) : ℝ) * 1) * ‖ζ‖ := by
        simpa only [one_mul, abs_one] using abs_weighted_lpNormDirDeriv_le 1 (tubeLin t s m)
          norm_tubeLin_le (fun _ ↦ 1) Θ ζ
      calc |lam10 * _| = |lam10| * |_| := abs_mul _ _
        _ ≤ |lam10| * ((∑ _ : Fin t × Fin s, (1 : ℝ)) *
            ((Fintype.card (Fin m) : ℝ) * 1) * ‖ζ‖) := mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
        _ = _ := by ring
    have h2 : |lam20 * ∑ k : Fin t × Fin s, lpNormDirDeriv 2 (tubeLin t s m Θ k)
        (tubeLin t s m ζ k)| ≤ |lam20| * ((∑ _ : Fin t × Fin s, (1 : ℝ)) *
        ((Fintype.card (Fin m) : ℝ) * 1)) * ‖ζ‖ := by
      have h0 : |∑ k : Fin t × Fin s, lpNormDirDeriv 2 (tubeLin t s m Θ k)
          (tubeLin t s m ζ k)| ≤ (∑ _ : Fin t × Fin s, (1 : ℝ)) *
          ((Fintype.card (Fin m) : ℝ) * 1) * ‖ζ‖ := by
        simpa only [one_mul, abs_one] using abs_weighted_lpNormDirDeriv_le 2 (tubeLin t s m)
          norm_tubeLin_le (fun _ ↦ 1) Θ ζ
      calc |lam20 * _| = |lam20| * |_| := abs_mul _ _
        _ ≤ |lam20| * ((∑ _ : Fin t × Fin s, (1 : ℝ)) *
            ((Fintype.card (Fin m) : ℝ) * 1) * ‖ζ‖) := mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
        _ = _ := by ring
    simp only [tempDiffLin, spatialDiffLin, tubeLin, LinearMap.coe_mk,
      AddHom.coe_mk] at ht hg h1 h2
    have hq_sub : (∑ r : Fin m, 1 / 2 * (⟪ζ r, M (ζ r)⟫_ℝ - 2 * ⟪ζ r, ξ r⟫_ℝ)) =
        (∑ r : Fin m, 1 / 2 * ⟪ζ r, M (ζ r)⟫_ℝ) - ∑ r : Fin m, ⟪ζ r, ξ r⟫_ℝ := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change (c / 2) * ‖ζ‖ ^ 2 - L_pen * ‖ζ‖ ≤
      (∑ r : Fin m, 1 / 2 * (⟪ζ r, M (ζ r)⟫_ℝ - 2 * ⟪ζ r, ξ r⟫_ℝ)) + _ + _ + _ + _
    rw [hq_sub,
      ← Fintype.sum_prod_type (f := fun k : Fin m × Fin (t - 1) ↦
        lpNormDirDeriv p (tempDiffRow (Θ k.1) k.2) (tempDiffRow (ζ k.1) k.2)),
      ← Fintype.sum_prod_type (f := fun k : Fin m × SpatialEdge G ↦
        w k.2 * lpNormDirDeriv q (spatialDiffCol (Θ k.1) k.2.1.1 k.2.1.2)
          (spatialDiffCol (ζ k.1) k.2.1.1 k.2.1.2)),
      ← Fintype.sum_prod_type (f := fun k : Fin t × Fin s ↦
        lpNormDirDeriv 1 (taskTube Θ k.1 k.2).ofLp (taskTube ζ k.1 k.2).ofLp),
      ← Fintype.sum_prod_type (f := fun k : Fin t × Fin s ↦
        lpNormDirDeriv 2 (taskTube Θ k.1 k.2).ofLp (taskTube ζ k.1 k.2).ofLp)]
    dsimp only [L_pen]
    linarith [hquad, (abs_le.mp hinner).2, (abs_le.mp ht).1, (abs_le.mp hg).1,
      (abs_le.mp h1).1, (abs_le.mp h2).1]
  let R : ℝ := 2 * L_pen / c + 1
  have hL_nn : 0 ≤ L_pen := by positivity
  have hR_pos : 0 < R := by positivity
  obtain ⟨ζ₀, _, hζ₀_min⟩ := (isCompact_closedBall_multiTensor R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
    (continuous_limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ).continuousOn
  have hglobal : IsMinOn (limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ) Set.univ ζ₀ := by
    intro ζ _
    by_cases hζ : ζ ∈ Metric.closedBall (0 : MultiTensor t s m) R
    · exact hζ₀_min hζ
    · have hgt : R < ‖ζ‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hζ
      have h1 : L_pen < (c / 2) * ‖ζ‖ := by
        calc L_pen = (c / 2) * (2 * L_pen / c) := by field_simp [hc_pos.ne']
          _ < (c / 2) * ‖ζ‖ := mul_lt_mul_of_pos_left (by linarith) (half_pos hc_pos)
      have h2 : 0 < (c / 2) * ‖ζ‖ ^ 2 - L_pen * ‖ζ‖ := by
        nlinarith [hR_pos.trans hgt, sub_pos.mpr h1]
      exact ((hζ₀_min (Metric.mem_closedBall_self hR_pos.le)).trans_eq
        (limitObj_at_zero p q G w M Θ lam10 lam20 lamt0 lamg0 ξ)).trans (h2.trans_le (hcoerc ζ)).le
  refine ⟨ζ₀, hglobal, fun ζ₁ hζ₁ ↦ ?_⟩
  have hq := limitObj_quad_growth p q G w hM Θ hbound hlam10 hlam20 hlamt0 hlamg0 hw hglobal ζ₁
  have hle : limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ ζ₁ ≤
      limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ ζ₀ := hζ₁ (Set.mem_univ ζ₀)
  have hsq : (c / 2) * ‖ζ₁ - ζ₀‖ ^ 2 ≤ 0 := hq.trans (sub_nonpos.mpr hle)
  have hle0 : ‖ζ₁ - ζ₀‖ ^ 2 ≤ 0 := by nlinarith [hc_pos]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))))

/-- Canonical unique global minimizer `arg min_ζ F_∞(ζ)` in Theorem 1. -/
noncomputable def limitArgmin {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ)
    (Θ : MultiTensor t s m) (lam10 lam20 lamt0 lamg0 : ℝ) (ξ : MultiTensor t s m) :
    MultiTensor t s m := by
  classical
  exact if h : IsPosDefSelfAdjOp M ∧ 0 ≤ lam10 ∧ 0 ≤ lam20 ∧ 0 ≤ lamt0 ∧ 0 ≤ lamg0 ∧
      ∀ e, 0 ≤ w e then
    Classical.choose (existsUnique_isMinOn_limitObj p q G w h.1 Θ
      h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ξ).exists
  else 0

/-- Definitional expansion of `limitArgmin`. -/
theorem limitArgmin_def {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ)
    (Θ : MultiTensor t s m) (lam10 lam20 lamt0 lamg0 : ℝ) (ξ : MultiTensor t s m) :
    limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 ξ = by
      classical
      exact if h : IsPosDefSelfAdjOp M ∧ 0 ≤ lam10 ∧ 0 ≤ lam20 ∧ 0 ≤ lamt0 ∧ 0 ≤ lamg0 ∧
          ∀ e, 0 ≤ w e then
        Classical.choose (existsUnique_isMinOn_limitObj p q G w h.1 Θ
          h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ξ).exists
      else 0 := rfl

/-- Optimality of `limitArgmin` on `Set.univ`. -/
theorem limitArgmin_isMinOn {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hM : IsPosDefSelfAdjOp M) (Θ : MultiTensor t s m) {lam10 lam20 lamt0 lamg0 : ℝ}
    (hlam10 : 0 ≤ lam10) (hlam20 : 0 ≤ lam20) (hlamt0 : 0 ≤ lamt0) (hlamg0 : 0 ≤ lamg0)
    (hw : ∀ e, 0 ≤ w e) (ξ : MultiTensor t s m) :
    IsMinOn (limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ) Set.univ
      (limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 ξ) := by
  classical
  rw [limitArgmin_def]; split_ifs with h
  · exact Classical.choose_spec (existsUnique_isMinOn_limitObj p q G w h.1 Θ
      h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 ξ).exists
  · exact absurd ⟨hM, hlam10, hlam20, hlamt0, hlamg0, hw⟩ h

/-- Any global minimizer of `limitObj` equals `limitArgmin`. -/
theorem limitArgmin_eq_of_isMinOn {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hM : IsPosDefSelfAdjOp M) (Θ : MultiTensor t s m) {lam10 lam20 lamt0 lamg0 : ℝ}
    (hlam10 : 0 ≤ lam10) (hlam20 : 0 ≤ lam20) (hlamt0 : 0 ≤ lamt0) (hlamg0 : 0 ≤ lamg0)
    (hw : ∀ e, 0 ≤ w e) {ξ ζ₀ : MultiTensor t s m}
    (hζ₀ : IsMinOn (limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ) Set.univ ζ₀) :
    limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 ξ = ζ₀ := by
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_isMinOn_limitObj p q G w hM Θ hlam10 hlam20 hlamt0 hlamg0 hw ξ
  exact (huniq _ (limitArgmin_isMinOn p q G w hM Θ hlam10 hlam20 hlamt0 hlamg0 hw ξ)).trans
    (huniq _ hζ₀).symm

/-- Global `c⁻¹`-Lipschitz continuity of `ξ ↦ limitArgmin ... ξ`. -/
theorem lipschitzWith_limitArgmin {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hM : IsPosDefSelfAdjOp M) (Θ : MultiTensor t s m) {lam10 lam20 lamt0 lamg0 c : ℝ}
    (hc : 0 < c) (hbound : ∀ θ : Matrix (Fin t) (Fin s) ℝ, c * ‖θ‖ ^ 2 ≤ ⟪θ, M θ⟫_ℝ)
    (hlam10 : 0 ≤ lam10) (hlam20 : 0 ≤ lam20) (hlamt0 : 0 ≤ lamt0) (hlamg0 : 0 ≤ lamg0)
    (hw : ∀ e, 0 ≤ w e) :
    LipschitzWith (NNReal.mk c⁻¹ (inv_nonneg.mpr hc.le))
      (limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro ξ₁ ξ₂
  let ζ₁ := limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 ξ₁
  let ζ₂ := limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 ξ₂
  have hq1 := limitObj_quad_growth p q G w hM Θ hbound hlam10 hlam20 hlamt0 hlamg0 hw
    (limitArgmin_isMinOn p q G w hM Θ hlam10 hlam20 hlamt0 hlamg0 hw ξ₁) ζ₂
  have hq2 := limitObj_quad_growth p q G w hM Θ hbound hlam10 hlam20 hlamt0 hlamg0 hw
    (limitArgmin_isMinOn p q G w hM Θ hlam10 hlam20 hlamt0 hlamg0 hw ξ₂) ζ₁
  have hadd_cancel :
      (limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ₁ ζ₂ -
        limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ₁ ζ₁) +
      (limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ₂ ζ₁ -
        limitObj p q G w M Θ lam10 lam20 lamt0 lamg0 ξ₂ ζ₂) = ⟪ζ₁ - ζ₂, ξ₁ - ξ₂⟫_ℝ := by
    have hinner_eq : (∑ r : Fin m, (⟪ζ₁ r, ξ₁ r⟫_ℝ - ⟪ζ₂ r, ξ₁ r⟫_ℝ +
        (⟪ζ₂ r, ξ₂ r⟫_ℝ - ⟪ζ₁ r, ξ₂ r⟫_ℝ))) = ⟪ζ₁ - ζ₂, ξ₁ - ξ₂⟫_ℝ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [PiLp.sub_apply, inner_sub_left, inner_sub_right]; ring
    simp only [limitObj_def] at *
    have hsum_eq : (∑ r : Fin m, 1 / 2 * (⟪ζ₂ r, M (ζ₂ r)⟫_ℝ - 2 * ⟪ζ₂ r, ξ₁ r⟫_ℝ)) -
        (∑ r : Fin m, 1 / 2 * (⟪ζ₁ r, M (ζ₁ r)⟫_ℝ - 2 * ⟪ζ₁ r, ξ₁ r⟫_ℝ)) +
        ((∑ r : Fin m, 1 / 2 * (⟪ζ₁ r, M (ζ₁ r)⟫_ℝ - 2 * ⟪ζ₁ r, ξ₂ r⟫_ℝ)) -
        (∑ r : Fin m, 1 / 2 * (⟪ζ₂ r, M (ζ₂ r)⟫_ℝ - 2 * ⟪ζ₂ r, ξ₂ r⟫_ℝ))) =
        ∑ r : Fin m, (⟪ζ₁ r, ξ₁ r⟫_ℝ - ⟪ζ₂ r, ξ₁ r⟫_ℝ + (⟪ζ₂ r, ξ₂ r⟫_ℝ - ⟪ζ₁ r, ξ₂ r⟫_ℝ)) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hinner_eq, hsum_eq]
  rw [norm_sub_rev ζ₂ ζ₁] at hq1
  have hcs : c * ‖ζ₁ - ζ₂‖ ^ 2 ≤ ‖ζ₁ - ζ₂‖ * ‖ξ₁ - ξ₂‖ := by
    have := (add_le_add hq1 hq2).trans_eq hadd_cancel
    linarith [abs_real_inner_le_norm (ζ₁ - ζ₂) (ξ₁ - ξ₂), le_abs_self ⟪ζ₁ - ζ₂, ξ₁ - ξ₂⟫_ℝ]
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
  by_cases h0 : ‖ζ₁ - ζ₂‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖ζ₁ - ζ₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : c * ‖ζ₁ - ζ₂‖ ≤ ‖ξ₁ - ξ₂‖ := by
      nlinarith [sq_nonneg ‖ζ₁ - ζ₂‖, show c * ‖ζ₁ - ζ₂‖ * ‖ζ₁ - ζ₂‖ = c * ‖ζ₁ - ζ₂‖ ^ 2 by ring]
    calc ‖ζ₁ - ζ₂‖ = c⁻¹ * (c * ‖ζ₁ - ζ₂‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖ξ₁ - ξ₂‖ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc.le)

/-- Unconditional continuity of `ξ ↦ limitArgmin ... ξ`. -/
@[continuity, fun_prop] theorem continuous_limitArgmin {t s m : ℕ} (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (G : SimpleGraph (Fin s)) [DecidableRel G.Adj]
    (w : SpatialEdge G → ℝ) (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ)
    (Θ : MultiTensor t s m) (lam10 lam20 lamt0 lamg0 : ℝ) :
    Continuous (limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0) := by
  classical
  by_cases hcond : IsPosDefSelfAdjOp M ∧ 0 ≤ lam10 ∧ 0 ≤ lam20 ∧ 0 ≤ lamt0 ∧
      0 ≤ lamg0 ∧ ∀ e, 0 ≤ w e
  · rcases hcond with ⟨hM, h1, h2, ht, hg, hw⟩
    obtain ⟨c, hc_pos, hbound⟩ := exists_pos_mul_norm_sq_le_inner_of_isPosDef hM
    exact (lipschitzWith_limitArgmin p q G w hM Θ hc_pos hbound h1 h2 ht hg hw).continuous
  · have hconst : limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0 = fun _ ↦ 0 :=
      funext fun ξ ↦ by rw [limitArgmin_def]; exact dite_eq_right hcond
    rw [hconst]; exact continuous_const

/-- Unconditional Borel measurability of `ξ ↦ limitArgmin ... ξ`. -/
theorem measurable_limitArgmin {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    (M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ)
    (Θ : MultiTensor t s m) (lam10 lam20 lamt0 lamg0 : ℝ) :
    Measurable (limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0) :=
  (continuous_limitArgmin p q G w M Θ lam10 lam20 lamt0 lamg0).measurable

/-- Exact `o(√n)` formula: when `lam10 = lam20 = lamt0 = lamg0 = 0`, `limitArgmin` reduces
slice-by-slice to `ζ^{(r)} = M⁻¹(ξ^{(r)})`. -/
theorem limitArgmin_zero {t s m : ℕ} (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (w : SpatialEdge G → ℝ)
    {M : Matrix (Fin t) (Fin s) ℝ →L[ℝ] Matrix (Fin t) (Fin s) ℝ}
    (hM : IsPosDefSelfAdjOp M) (Θ : MultiTensor t s m) (hw : ∀ e, 0 ≤ w e)
    (ξ : MultiTensor t s m) :
    limitArgmin p q G w M Θ 0 0 0 0 ξ =
      WithLp.toLp 2 (fun r : Fin m ↦ (posDefEquiv hM).symm (ξ r)) := by
  let ζ_bar : MultiTensor t s m := WithLp.toLp 2 fun r : Fin m ↦ (posDefEquiv hM).symm (ξ r)
  refine limitArgmin_eq_of_isMinOn p q G w hM Θ le_rfl le_rfl le_rfl le_rfl hw fun ζ _ ↦ ?_
  change limitObj p q G w M Θ 0 0 0 0 ξ ζ_bar ≤ limitObj p q G w M Θ 0 0 0 0 ξ ζ
  simp only [limitObj_def, zero_mul, add_zero]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hMbar : M (ζ_bar r) = ξ r := apply_posDefEquiv_symm hM (ξ r)
  have hsym : ⟪ζ r, M (ζ_bar r)⟫_ℝ = ⟪ζ_bar r, M (ζ r)⟫_ℝ := by
    rw [real_inner_comm]; exact (isPosDefSelfAdjOp_iff.mp hM).1 (ζ_bar r) (ζ r)
  have hdiff : ⟪ζ r - ζ_bar r, M (ζ r - ζ_bar r)⟫_ℝ =
      ⟪ζ r, M (ζ r)⟫_ℝ - 2 * ⟪ζ r, ξ r⟫_ℝ + ⟪ζ_bar r, M (ζ_bar r)⟫_ℝ := by
    rw [← hMbar]; simp only [map_sub, inner_sub_left, inner_sub_right]; linarith [hsym]
  have hnonneg : 0 ≤ ⟪ζ r - ζ_bar r, M (ζ r - ζ_bar r)⟫_ℝ := by
    by_cases h0 : ζ r - ζ_bar r = 0 <;> [simp [h0]; exact ((isPosDefSelfAdjOp_iff.mp hM).2 _ h0).le]
  linarith [show ⟪ζ_bar r, M (ζ_bar r)⟫_ℝ - 2 * ⟪ζ_bar r, ξ r⟫_ℝ = -⟪ζ_bar r, M (ζ_bar r)⟫_ℝ by
    rw [← hMbar]; ring]


end Papers.arxiv_2602_14480
