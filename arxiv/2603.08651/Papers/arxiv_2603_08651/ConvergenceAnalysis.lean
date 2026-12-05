module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cichocki, Piergiulio Tempesta,
   "Group Entropies and Mirror Duality: A Class of Flexible Mirror Descent Updates for Machine
   Learning", arXiv:2603.08651 (v2), https://arxiv.org/abs/2603.08651. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08651.CurvatureScaling

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Sublinear Convergence, Truncated-Simplex Conditioning, and SCQP Optimality

This module formalizes Section 6.4 and the mathematical optimality certificates of Section 5 of
Andrzej Cichocki and Piergiulio Tempesta, *Group Entropies and Mirror Duality: A Class of
Flexible Mirror Descent Updates for Machine Learning* (`arXiv:2603.08651v2`), under standard Lean
axioms.

## Main declarations

- DMD optimal $O(1/\sqrt{T})$ sublinear ergodic convergence rate and concrete proximal trajectory:
  `norm_sub_sq_le_two_of_mem_stdSimplex`, `bregmanDivergence_dmdPotential_le_dmdSmoothness`,
  `bregmanDivergence_dmdPotential_le_exp_one`, `existsUnique_dmdProxStep`, `ergodicAvg`,
  `ergodicAvg_def`, `ergodicAvg_mem_stdSimplex`, `dmd_ergodic_suboptimality_le_bregman`,
  `dmd_ergodic_suboptimality_le_smoothness`, `dmd_ergodic_rate_adaptive_stepsize`,
  `dmd_ergodic_rate_of_hasFDerivWithinAt`, `dmdProxTrajectory`, `dmdProxTrajectory_zero`,
  `dmdProxTrajectory_succ`, `dmdProxTrajectory_mem_stdSimplex`, `dmdProxTrajectory_ergodic_rate`.
- GEG truncated-simplex conditioning and canonical box-simplex equivalence:
  `truncatedSimplex_eq_uniformBoxSimplexSet`, `truncatedSimplex_nonempty_iff`,
  `exists_ne_mem_truncatedSimplex`, `gegCurvature_mem_Icc_of_mem_Icc`,
  `gegTruncatedStrongConvexity_eq_one`, `gegTruncatedSmoothness_eq`,
  `gegTruncatedConditionNumber_eq`, `tendsto_gegTruncatedConditionNumber_nhdsGT_zero`,
  `strongConvexOn_truncatedSimplex_gegPotential`,
  `bregmanDivergence_gegPotential_truncatedSimplex_le`.
- Section 5 SCQP KKT optimality, Frank–Wolfe duality gap, and joint non-vacuity witness:
  `hasFDerivAt_scqpObj`, `convexOn_scqpObj`, `isMinOn_scqpObj_of_plantedSparseKKT`,
  `frankWolfeGap_nonneg`, `sub_frankWolfeGap_le_of_convexOn`,
  `exists_scqp_dmd_convergence_witness`.

## Source correspondence

In `Cichocki_Tempesta_MD_Group_entropies_arXiv_v2_29_may_2026.tex` (`arXiv:2603.08651v2`):
- Section 5 (`\label{Sec5}`): `\label{eq:SCQP}`, planted-sparse KKT construction, and
  `\label{eq:FWgap}`.
- Section 6 (`\label{Sec6}`): `\label{thm:DMD_conv}` and `\label{thm:GEG_conv}`.
-/

public section

noncomputable section

open scoped BigOperators RealInnerProductSpace Topology
open Filter Finset Optimization Set

namespace Papers.arxiv_2603_08651

/-! ### 1. DMD Optimal $O(1/\sqrt{T})$ Sublinear Ergodic Convergence Rate -/

private lemma mem_Icc_zero_one_of_mem_stdSimplex {n : ℕ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ Optimization.stdSimplex (Fin n)) (i : Fin n) :
    w i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Optimization.mem_stdSimplex_iff.mp hw with ⟨h0, hsum⟩
  exact ⟨h0 i, (Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)).trans_eq hsum⟩

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  simpa only [abs_of_nonneg ha, abs_of_nonneg hb] using sq_le_sq.mp h

private lemma norm_sq_le_one_of_mem_stdSimplex {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Optimization.stdSimplex (Fin n)) : ‖u‖ ^ 2 ≤ 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rcases Optimization.mem_stdSimplex_iff.mp hu with ⟨h0, hsum⟩
  exact (Finset.sum_le_sum fun i _ ↦ by
    nlinarith [h0 i, (mem_Icc_zero_one_of_mem_stdSimplex hu i).2]).trans_eq hsum

/-- Squared $\ell_2$-diameter bound $\|u - w\|_2^2 \le 2$ across the probability simplex
$\Delta_n$. -/
theorem norm_sub_sq_le_two_of_mem_stdSimplex {n : ℕ} {u w : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Optimization.stdSimplex (Fin n)) (hw : w ∈ Optimization.stdSimplex (Fin n)) :
    ‖u - w‖ ^ 2 ≤ 2 := by
  have hinner : 0 ≤ ⟪u, w⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    exact mul_nonneg ((Optimization.mem_stdSimplex_iff.mp hw).1 i)
      ((Optimization.mem_stdSimplex_iff.mp hu).1 i)
  rw [norm_sub_sq_real]
  linarith [norm_sq_le_one_of_mem_stdSimplex hu, norm_sq_le_one_of_mem_stdSimplex hw]

/-- Uniform Bregman divergence bound $D_{F_{\mathrm{DMD}, q}}(u \| w) \le L_F$ on $\Delta_n$. -/
theorem bregmanDivergence_dmdPotential_le_dmdSmoothness {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Optimization.stdSimplex (Fin n))
    (hw : w ∈ Optimization.stdSimplex (Fin n)) :
    bregmanDivergence (dmdPotential q) u w ≤ dmdSmoothness q := by
  nlinarith [bregmanDivergence_dmdPotential_le_half_norm_sq hq hu hw,
    norm_sub_sq_le_two_of_mem_stdSimplex hu hw, (dmdSmoothness_pos hq).le]

/-- Parameter-uniform Bregman divergence bound $D_{F_{\mathrm{DMD}, q}}(u \| w) \le e$ on
$\Delta_n$. -/
theorem bregmanDivergence_dmdPotential_le_exp_one {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Optimization.stdSimplex (Fin n))
    (hw : w ∈ Optimization.stdSimplex (Fin n)) :
    bregmanDivergence (dmdPotential q) u w ≤ Real.exp 1 :=
  (bregmanDivergence_dmdPotential_le_dmdSmoothness hq hu hw).trans (dmdSmoothness_le_exp_one hq)

/-- Existence and uniqueness of the constrained DMD Bregman proximal iterate on $\Delta_{n+1}$. -/
theorem existsUnique_dmdProxStep {n : ℕ} {q η : ℝ} (hq : q ∈ Set.Ioo 0 1) (hη : 0 < η)
    (w g : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃! wNext : EuclideanSpace ℝ (Fin (n + 1)),
      wNext ∈ Optimization.stdSimplex (Fin (n + 1)) ∧
        IsMinOn (Optimization.bregmanProxObj (dmdPotential q) (innerSL ℝ g) η⁻¹ w)
          (Optimization.stdSimplex (Fin (n + 1))) wNext :=
  Optimization.existsUnique_isMinOn_bregmanProxObj (innerSL ℝ g) w
    Optimization.isCompact_stdSimplex Optimization.stdSimplex_nonempty
    (continuous_dmdPotential hq).continuousOn (strongConvexOn_dmdPotential hq) zero_lt_one
    (inv_pos.mpr hη)

/-- Ergodic (Cesàro) iterate average $\bar{w}_T = \frac{1}{T} \sum_{t=0}^{T-1} w_t$. -/
def ergodicAvg {n : ℕ} (w : ℕ → EuclideanSpace ℝ (Fin n)) (T : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, w t

lemma ergodicAvg_def {n : ℕ} (w : ℕ → EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    ergodicAvg w T = (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, w t := by rfl

/-- The ergodic average $\bar{w}_T$ of simplex iterates lies in $\Delta_n$ for every $T > 0$. -/
theorem ergodicAvg_mem_stdSimplex {n : ℕ} {w : ℕ → EuclideanSpace ℝ (Fin n)} {T : ℕ} (hT : 0 < T)
    (hw : ∀ t < T, w t ∈ Optimization.stdSimplex (Fin n)) :
    ergodicAvg w T ∈ Optimization.stdSimplex (Fin n) := by
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [ergodicAvg_def, Finset.smul_sum]
  exact Convex.sum_mem Optimization.convex_stdSimplex (fun _ _ ↦ inv_nonneg.mpr hT_pos.le)
    (by simp [hT_pos.ne']) (fun t ht ↦ hw t (Finset.mem_range.mp ht))

/-- Beck–Teboulle ergodic mirror-descent suboptimality bound for DMD on $\Delta_{n+1}$:
$L(\bar{w}_T) - L(w^\star) \le D_{F_{\mathrm{DMD}, q}}(w^\star \| w_0) / (\eta T) + \eta G^2 / 2$.
-/
theorem dmd_ergodic_suboptimality_le_bregman {n : ℕ} {q G η : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hL : ConvexOn ℝ (Optimization.stdSimplex (Fin (n + 1))) L) (hη : 0 < η)
    {w g : ℕ → EuclideanSpace ℝ (Fin (n + 1))}
    (hw0 : w 0 ∈ Optimization.stdSimplex (Fin (n + 1)))
    (hsub : ∀ t, ∀ u ∈ Optimization.stdSimplex (Fin (n + 1)), L (w t) + ⟪g t, u - w t⟫ ≤ L u)
    (hgrad : ∀ t, ‖g t‖ ≤ G)
    (hw_mem : ∀ t, w (t + 1) ∈ Optimization.stdSimplex (Fin (n + 1)))
    (hprox : ∀ t, IsMinOn
      (Optimization.bregmanProxObj (dmdPotential q) (innerSL ℝ (g t)) η⁻¹ (w t))
      (Optimization.stdSimplex (Fin (n + 1))) (w (t + 1)))
    {wStar : EuclideanSpace ℝ (Fin (n + 1))}
    (hwStar : wStar ∈ Optimization.stdSimplex (Fin (n + 1))) {T : ℕ} (hT : 0 < T) :
    L (ergodicAvg w T) - L wStar ≤
      bregmanDivergence (dmdPotential q) wStar (w 0) / (η * T) + η * G ^ 2 / 2 := by
  have hw_all : ∀ t, w t ∈ Optimization.stdSimplex (Fin (n + 1)) :=
    Nat.rec hw0 fun k _ ↦ hw_mem k
  have hstep : ∀ t, L (w t) - L wStar ≤
      η⁻¹ * (bregmanDivergence (dmdPotential q) wStar (w t) -
        bregmanDivergence (dmdPotential q) wStar (w (t + 1))) + η * G ^ 2 / 2 := fun t ↦ by
    have hm := Optimization.bregman_prox_mirror_step_le (strongConvexOn_dmdPotential hq)
      zero_lt_one (inv_pos.mpr hη) (hw_all (t + 1)) (hw_all t) hwStar (hprox t)
      (hasFDerivAt_dmdPotential_of_mem_stdSimplex hq (hw_all (t + 1))).differentiableAt
      (hasFDerivAt_dmdPotential_of_mem_stdSimplex hq (hw_all t)).differentiableAt
    have hlin : L (w t) - L wStar ≤ (innerSL ℝ (g t)) (w t - wStar) := by
      have hneg : ⟪g t, wStar - w t⟫ = -⟪g t, w t - wStar⟫ := by rw [← inner_neg_right, neg_sub]
      simp only [innerSL_apply_apply]; linarith [hsub t wStar hwStar]
    have hnorm_sq : ‖innerSL ℝ (g t)‖ ^ 2 ≤ G ^ 2 := by
      rw [innerSL_apply_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hgrad t) 2
    have hdiv : ‖innerSL ℝ (g t)‖ ^ 2 / (2 * 1 * η⁻¹) ≤ η * G ^ 2 / 2 := by
      rw [show ‖innerSL ℝ (g t)‖ ^ 2 / (2 * 1 * η⁻¹) =
        η * ‖innerSL ℝ (g t)‖ ^ 2 / 2 by field_simp]
      nlinarith
    linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun t ↦ bregmanDivergence (dmdPotential q) wStar (w t)) T] at hsum
  have hDT_nn : 0 ≤ bregmanDivergence (dmdPotential q) wStar (w T) :=
    (by positivity : (0 : ℝ) ≤ (1 / 2) * ‖wStar - w T‖ ^ 2).trans
      (bregmanDivergence_dmdPotential_ge_half_norm_sq hq hwStar (hw_all T))
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hjensen : L (ergodicAvg w T) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, L (w t) := by
    rw [ergodicAvg_def, Finset.smul_sum]
    simpa [smul_eq_mul, Finset.mul_sum] using
      hL.map_sum_le (t := Finset.range T) (w := fun _ ↦ (T : ℝ)⁻¹) (p := w)
        (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) (by simp [hT_pos.ne']) (fun t _ ↦ hw_all t)
  have htele : (∑ t ∈ Finset.range T, L (w t)) - (T : ℝ) * L wStar ≤
      η⁻¹ * bregmanDivergence (dmdPotential q) wStar (w 0) + (T : ℝ) * (η * G ^ 2 / 2) := by
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith : bregmanDivergence (dmdPotential q) wStar (w 0) -
        bregmanDivergence (dmdPotential q) wStar (w T) ≤
        bregmanDivergence (dmdPotential q) wStar (w 0)) (inv_nonneg.mpr hη.le)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum ⊢
    linarith
  have hdivT := mul_le_mul_of_nonneg_left htele (inv_nonneg.mpr hT_pos.le)
  rw [show (T : ℝ)⁻¹ * ((∑ t ∈ Finset.range T, L (w t)) - (T : ℝ) * L wStar) =
      (T : ℝ)⁻¹ * (∑ t ∈ Finset.range T, L (w t)) - L wStar by field_simp,
    show (T : ℝ)⁻¹ * (η⁻¹ * bregmanDivergence (dmdPotential q) wStar (w 0) +
      (T : ℝ) * (η * G ^ 2 / 2)) =
      bregmanDivergence (dmdPotential q) wStar (w 0) / (η * T) + η * G ^ 2 / 2 by field_simp]
    at hdivT
  linarith

/-- Smoothness-uniform DMD ergodic convergence bound
$L(\bar{w}_T) - L(w^\star) \le L_F / (\eta T) + \eta G^2 / 2$. -/
theorem dmd_ergodic_suboptimality_le_smoothness {n : ℕ} {q G η : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hL : ConvexOn ℝ (Optimization.stdSimplex (Fin (n + 1))) L) (hη : 0 < η)
    {w g : ℕ → EuclideanSpace ℝ (Fin (n + 1))}
    (hw0 : w 0 ∈ Optimization.stdSimplex (Fin (n + 1)))
    (hsub : ∀ t, ∀ u ∈ Optimization.stdSimplex (Fin (n + 1)), L (w t) + ⟪g t, u - w t⟫ ≤ L u)
    (hgrad : ∀ t, ‖g t‖ ≤ G)
    (hw_mem : ∀ t, w (t + 1) ∈ Optimization.stdSimplex (Fin (n + 1)))
    (hprox : ∀ t, IsMinOn
      (Optimization.bregmanProxObj (dmdPotential q) (innerSL ℝ (g t)) η⁻¹ (w t))
      (Optimization.stdSimplex (Fin (n + 1))) (w (t + 1)))
    {wStar : EuclideanSpace ℝ (Fin (n + 1))}
    (hwStar : wStar ∈ Optimization.stdSimplex (Fin (n + 1))) {T : ℕ} (hT : 0 < T) :
    L (ergodicAvg w T) - L wStar ≤ dmdSmoothness q / (η * T) + η * G ^ 2 / 2 := by
  have hb := dmd_ergodic_suboptimality_le_bregman hq hL hη hw0 hsub hgrad hw_mem hprox hwStar hT
  have hd := div_le_div_of_nonneg_right
    (bregmanDivergence_dmdPotential_le_dmdSmoothness hq hwStar hw0)
    (mul_pos hη (Nat.cast_pos.mpr hT)).le
  linarith

/-- Optimal $O(1/\sqrt{T})$ dimension-free sublinear convergence rate of DMD with adaptive step
size $\eta = \sqrt{2 L_F / (G^2 T)}$. -/
theorem dmd_ergodic_rate_adaptive_stepsize {n : ℕ} {q G : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hL : ConvexOn ℝ (Optimization.stdSimplex (Fin (n + 1))) L) (hG : 0 < G) {T : ℕ} (hT : 0 < T)
    {w g : ℕ → EuclideanSpace ℝ (Fin (n + 1))}
    (hw0 : w 0 ∈ Optimization.stdSimplex (Fin (n + 1)))
    (hsub : ∀ t, ∀ u ∈ Optimization.stdSimplex (Fin (n + 1)), L (w t) + ⟪g t, u - w t⟫ ≤ L u)
    (hgrad : ∀ t, ‖g t‖ ≤ G)
    (hw_mem : ∀ t, w (t + 1) ∈ Optimization.stdSimplex (Fin (n + 1)))
    (hprox : ∀ t, IsMinOn
      (Optimization.bregmanProxObj (dmdPotential q) (innerSL ℝ (g t))
        (Real.sqrt (2 * dmdSmoothness q / (G ^ 2 * T)))⁻¹ (w t))
      (Optimization.stdSimplex (Fin (n + 1))) (w (t + 1)))
    {wStar : EuclideanSpace ℝ (Fin (n + 1))}
    (hwStar : wStar ∈ Optimization.stdSimplex (Fin (n + 1))) :
    L (ergodicAvg w T) - L wStar ≤ G * Real.sqrt (2 * dmdSmoothness q / T) ∧
      L (ergodicAvg w T) - L wStar ≤ G * Real.sqrt (2 * Real.exp 1 / T) := by
  set η := Real.sqrt (2 * dmdSmoothness q / (G ^ 2 * T))
  have hLF_pos : 0 < dmdSmoothness q := dmdSmoothness_pos hq
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have harg_pos : 0 < 2 * dmdSmoothness q / (G ^ 2 * T) := by positivity
  have hη_pos : 0 < η := Real.sqrt_pos.mpr harg_pos
  have hη_sq : η ^ 2 = 2 * dmdSmoothness q / (G ^ 2 * T) := Real.sq_sqrt harg_pos.le
  have hbase := dmd_ergodic_suboptimality_le_smoothness hq hL hη_pos hw0 hsub hgrad hw_mem
    hprox hwStar hT
  have hηG : η * G = Real.sqrt (2 * dmdSmoothness q / T) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ η * G), mul_pow, hη_sq]
    congr 1; field_simp
  have hrel : dmdSmoothness q = η ^ 2 * G ^ 2 * T / 2 := by rw [hη_sq]; field_simp
  have hopt : dmdSmoothness q / (η * T) + η * G ^ 2 / 2 =
      G * Real.sqrt (2 * dmdSmoothness q / T) :=
    calc
      dmdSmoothness q / (η * T) + η * G ^ 2 / 2
          = (η ^ 2 * G ^ 2 * T / 2) / (η * T) + η * G ^ 2 / 2 := by rw [hrel]
      _ = G * (η * G) := by field_simp; ring
      _ = G * Real.sqrt (2 * dmdSmoothness q / T) := by rw [hηG]
  have h1 : L (ergodicAvg w T) - L wStar ≤ G * Real.sqrt (2 * dmdSmoothness q / T) := by linarith
  refine ⟨h1, h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hG.le)⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (dmdSmoothness_le_exp_one hq) zero_le_two) hT_pos.le

/-- Differentiable-objective specialization of the DMD $O(1/\sqrt{T})$ convergence theorem,
deriving the first-order subgradient inequality directly from `HasFDerivWithinAt`. -/
theorem dmd_ergodic_rate_of_hasFDerivWithinAt {n : ℕ} {q G : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hL : ConvexOn ℝ (Optimization.stdSimplex (Fin (n + 1))) L)
    (hderiv : ∀ x ∈ Optimization.stdSimplex (Fin (n + 1)),
      HasFDerivWithinAt L (innerSL ℝ (gradL x)) (Optimization.stdSimplex (Fin (n + 1))) x)
    (hG : 0 < G) (hgrad : ∀ x ∈ Optimization.stdSimplex (Fin (n + 1)), ‖gradL x‖ ≤ G)
    {T : ℕ} (hT : 0 < T) {w : ℕ → EuclideanSpace ℝ (Fin (n + 1))}
    (hw0 : w 0 ∈ Optimization.stdSimplex (Fin (n + 1)))
    (hw_mem : ∀ t, w (t + 1) ∈ Optimization.stdSimplex (Fin (n + 1)))
    (hprox : ∀ t, IsMinOn
      (Optimization.bregmanProxObj (dmdPotential q) (innerSL ℝ (gradL (w t)))
        (Real.sqrt (2 * dmdSmoothness q / (G ^ 2 * T)))⁻¹ (w t))
      (Optimization.stdSimplex (Fin (n + 1))) (w (t + 1)))
    {wStar : EuclideanSpace ℝ (Fin (n + 1))}
    (hwStar : wStar ∈ Optimization.stdSimplex (Fin (n + 1))) :
    L (ergodicAvg w T) - L wStar ≤ G * Real.sqrt (2 * dmdSmoothness q / T) ∧
      L (ergodicAvg w T) - L wStar ≤ G * Real.sqrt (2 * Real.exp 1 / T) := by
  have hw_all : ∀ t, w t ∈ Optimization.stdSimplex (Fin (n + 1)) :=
    Nat.rec hw0 fun k _ ↦ hw_mem k
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt Optimization.convex_stdSimplex
    hderiv).mp hL
  exact dmd_ergodic_rate_adaptive_stepsize hq hL hG hT hw0
    (fun t u hu ↦ htan u hu (w t) (hw_all t)) (fun t ↦ hgrad (w t) (hw_all t)) hw_mem hprox hwStar

/-- Concrete DMD Bregman proximal iterate trajectory on $\Delta_{n+1}$ generated recursively from
initial point $w_0$ with step size $\eta$ and gradient map `gradL`:
$w_{t+1} = \mathrm{prox}^{\mathrm{Breg}}_{\Delta_{n+1}, F_{\mathrm{DMD}, q}}(\eta^{-1}, w_t,
\nabla L(w_t))$. -/
def dmdProxTrajectory {n : ℕ} (q η : ℝ)
    (gradL : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (w0 : EuclideanSpace ℝ (Fin (n + 1))) : ℕ → EuclideanSpace ℝ (Fin (n + 1))
  | 0 => w0
  | t + 1 =>
    Optimization.bregmanProx (Optimization.stdSimplex (Fin (n + 1))) (dmdPotential q)
      (innerSL ℝ (gradL (dmdProxTrajectory q η gradL w0 t))) η⁻¹
      (dmdProxTrajectory q η gradL w0 t)

@[simp, grind =]
lemma dmdProxTrajectory_zero {n : ℕ} (q η : ℝ)
    (gradL : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (w0 : EuclideanSpace ℝ (Fin (n + 1))) :
    dmdProxTrajectory q η gradL w0 0 = w0 := by rfl

@[simp, grind =]
lemma dmdProxTrajectory_succ {n : ℕ} (q η : ℝ)
    (gradL : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (w0 : EuclideanSpace ℝ (Fin (n + 1))) (t : ℕ) :
    dmdProxTrajectory q η gradL w0 (t + 1) =
      Optimization.bregmanProx (Optimization.stdSimplex (Fin (n + 1))) (dmdPotential q)
        (innerSL ℝ (gradL (dmdProxTrajectory q η gradL w0 t))) η⁻¹
        (dmdProxTrajectory q η gradL w0 t) := by rfl

/-- Every iterate of `dmdProxTrajectory` lies in $\Delta_{n+1}$ whenever $q \in (0, 1)$ and
$w_0 \in \Delta_{n+1}$. -/
theorem dmdProxTrajectory_mem_stdSimplex {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (η : ℝ)
    (gradL : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    {w0 : EuclideanSpace ℝ (Fin (n + 1))} (hw0 : w0 ∈ Optimization.stdSimplex (Fin (n + 1)))
    (t : ℕ) :
    dmdProxTrajectory q η gradL w0 t ∈ Optimization.stdSimplex (Fin (n + 1)) := by
  cases t with
  | zero => simpa using hw0
  | succ k =>
    rw [dmdProxTrajectory_succ]
    exact Optimization.bregmanProx_mem _ _ _ Optimization.isCompact_stdSimplex
      Optimization.stdSimplex_nonempty (continuous_dmdPotential hq).continuousOn

private lemma isMinOn_dmdProxTrajectory_succ {n : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (η : ℝ)
    (gradL : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (w0 : EuclideanSpace ℝ (Fin (n + 1))) (t : ℕ) :
    IsMinOn (Optimization.bregmanProxObj (dmdPotential q)
      (innerSL ℝ (gradL (dmdProxTrajectory q η gradL w0 t))) η⁻¹
      (dmdProxTrajectory q η gradL w0 t))
      (Optimization.stdSimplex (Fin (n + 1)))
      (dmdProxTrajectory q η gradL w0 (t + 1)) := by
  rw [dmdProxTrajectory_succ]
  exact Optimization.isMinOn_bregmanProx _ _ _ Optimization.isCompact_stdSimplex
    Optimization.stdSimplex_nonempty (continuous_dmdPotential hq).continuousOn

/-- Concrete $O(1/\sqrt{T})$ sublinear ergodic convergence rate of the canonical DMD Bregman
proximal trajectory `dmdProxTrajectory` on $\Delta_{n+1}$ with adaptive step size
$\eta = \sqrt{2 L_F / (G^2 T)}$. -/
theorem dmdProxTrajectory_ergodic_rate {n : ℕ} {q G : ℝ} (hq : q ∈ Set.Ioo 0 1)
    {L : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hL : ConvexOn ℝ (Optimization.stdSimplex (Fin (n + 1))) L)
    (hderiv : ∀ x ∈ Optimization.stdSimplex (Fin (n + 1)),
      HasFDerivWithinAt L (innerSL ℝ (gradL x)) (Optimization.stdSimplex (Fin (n + 1))) x)
    (hG : 0 < G) (hgrad : ∀ x ∈ Optimization.stdSimplex (Fin (n + 1)), ‖gradL x‖ ≤ G)
    {T : ℕ} (hT : 0 < T) {w0 wStar : EuclideanSpace ℝ (Fin (n + 1))}
    (hw0 : w0 ∈ Optimization.stdSimplex (Fin (n + 1)))
    (hwStar : wStar ∈ Optimization.stdSimplex (Fin (n + 1))) :
    L (ergodicAvg
        (dmdProxTrajectory q (Real.sqrt (2 * dmdSmoothness q / (G ^ 2 * T))) gradL w0) T) -
      L wStar ≤ G * Real.sqrt (2 * dmdSmoothness q / T) ∧
    L (ergodicAvg
        (dmdProxTrajectory q (Real.sqrt (2 * dmdSmoothness q / (G ^ 2 * T))) gradL w0) T) -
      L wStar ≤ G * Real.sqrt (2 * Real.exp 1 / T) :=
  dmd_ergodic_rate_of_hasFDerivWithinAt hq hL hderiv hG hgrad hT
    (by simpa using hw0)
    (fun t ↦ dmdProxTrajectory_mem_stdSimplex hq _ gradL hw0 (t + 1))
    (fun t ↦ isMinOn_dmdProxTrajectory_succ hq _ gradL w0 t) hwStar

/-! ### 2. GEG Truncated-Simplex Conditioning -/

/-- For $\delta \ge 0$, the truncated simplex $\Delta_n^\delta$ coincides with the canonical
uniform box-simplex carrier `BoxProjection.uniformBoxSimplexSet δ 1 1`. -/
theorem truncatedSimplex_eq_uniformBoxSimplexSet {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    truncatedSimplex n δ = BoxProjection.uniformBoxSimplexSet (ι := Fin n) δ 1 1 := by
  ext w
  rw [mem_truncatedSimplex_iff, Optimization.mem_stdSimplex_iff,
    BoxProjection.mem_uniformBoxSimplexSet_iff, BoxProjection.isUniformBoxSimplexFeasible_iff]
  refine ⟨fun ⟨⟨h0, hsum⟩, hlow⟩ ↦ ⟨fun i ↦ ⟨hlow i,
    (Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)).trans_eq hsum⟩, hsum⟩,
    fun ⟨hbox, hsum⟩ ↦ ⟨⟨fun i ↦ hδ.trans (hbox i).1, hsum⟩, fun i ↦ (hbox i).1⟩⟩

/-- Exact non-vacuity characterization of the truncated simplex: for $\delta \ge 0$,
$\Delta_n^\delta$ is nonempty if and only if $n > 0$ and $\delta \le 1/n$. -/
theorem truncatedSimplex_nonempty_iff {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    (truncatedSimplex n δ).Nonempty ↔ 0 < n ∧ δ ≤ (n : ℝ)⁻¹ := by
  cases n with
  | zero => simp [truncatedSimplex_def, Optimization.mem_stdSimplex_iff]
  | succ m =>
    rw [truncatedSimplex_eq_uniformBoxSimplexSet hδ,
      BoxProjection.uniformBoxSimplexSet_nonempty_iff, Fintype.card_fin]
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hm_ge_one : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    refine ⟨fun ⟨_, hmul, _⟩ ↦ ⟨Nat.succ_pos m, ?_⟩, fun ⟨_, hle⟩ ↦ ?_⟩
    · have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hm_pos.le)
      rwa [inv_mul_cancel_left₀ hm_pos.ne', mul_one] at hinv
    · have hmul : ((m + 1 : ℕ) : ℝ) * δ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hle hm_pos.le
        rwa [mul_inv_cancel₀ hm_pos.ne'] at this
      exact ⟨(by linarith : δ ≤ 1 * δ).trans
        ((mul_le_mul_of_nonneg_right hm_ge_one hδ).trans hmul), hmul, by linarith⟩

/-- Non-singleton pair witness inside the truncated simplex $\Delta_2^{1/4}$. -/
theorem exists_ne_mem_truncatedSimplex :
    ∃ u w : EuclideanSpace ℝ (Fin 2),
      u ∈ truncatedSimplex 2 (1 / 4) ∧ w ∈ truncatedSimplex 2 (1 / 4) ∧ u ≠ w := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 / 4 else 3 / 4
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 3 / 4 else 1 / 4
  refine ⟨u, w, ?_, ?_, fun heq ↦ ?_⟩
  · rw [mem_truncatedSimplex_iff, Optimization.mem_stdSimplex_iff]
    refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
    · (by_cases hi : i = 0 <;> simp [u, hi]); norm_num
    · rw [Fin.sum_univ_two]; simp [u]; norm_num
    · (by_cases hi : i = 0 <;> simp [u, hi]); norm_num
  · rw [mem_truncatedSimplex_iff, Optimization.mem_stdSimplex_iff]
    refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
    · (by_cases hi : i = 0 <;> simp [w, hi]); norm_num
    · rw [Fin.sum_univ_two]; simp [w]; norm_num
    · (by_cases hi : i = 0 <;> simp [w, hi]); norm_num
  · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    simp [u, w] at h0; norm_num at h0

private lemma gegCurvature_one (q : ℝ) : gegCurvature q 1 = 1 := by simp [gegCurvature_def]

/-- Two-sided GEG scalar curvature bounds $1 \le w^{-q} \le \delta^{-q}$ across $[\delta, 1]$. -/
theorem gegCurvature_mem_Icc_of_mem_Icc {q δ w : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hδ : δ ∈ Set.Ioo 0 1) (hw : w ∈ Set.Icc δ 1) :
    1 ≤ gegCurvature q w ∧ gegCurvature q w ≤ δ ^ (-q) := by
  have hw_pos : 0 < w := hδ.1.trans_le hw.1
  constructor
  · rw [← gegCurvature_one q]
    exact (strictAntiOn_gegCurvature hq).antitoneOn hw_pos zero_lt_one hw.2
  · rw [← gegCurvature_def q δ]
    exact (strictAntiOn_gegCurvature hq).antitoneOn hδ.1 hw_pos hw.1

/-- On $[\delta, 1]$ with $\delta \in (0, 1)$, the GEG strong convexity modulus equals $1$. -/
theorem gegTruncatedStrongConvexity_eq_one {q δ : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hδ : δ ∈ Set.Ioo 0 1) :
    gegTruncatedStrongConvexity q δ = 1 := by
  rw [gegTruncatedStrongConvexity_def]
  refine IsLeast.csInf_eq ⟨⟨1, ⟨hδ.2.le, le_rfl⟩, gegCurvature_one q⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (gegCurvature_mem_Icc_of_mem_Icc hq hδ hw).1

/-- On $[\delta, 1]$ with $\delta \in (0, 1)$, the GEG smoothness constant equals
$L_F(\delta) = \delta^{-q}$. -/
theorem gegTruncatedSmoothness_eq {q δ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1) :
    gegTruncatedSmoothness q δ = δ ^ (-q) := by
  rw [gegTruncatedSmoothness_def]
  refine IsGreatest.csSup_eq ⟨⟨δ, ⟨le_rfl, hδ.2.le⟩, gegCurvature_def q δ⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (gegCurvature_mem_Icc_of_mem_Icc hq hδ hw).2

/-- On $[\delta, 1]$ with $\delta \in (0, 1)$, the GEG condition number equals
$\kappa_F(\delta) = \delta^{-q}$. -/
theorem gegTruncatedConditionNumber_eq {q δ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1) :
    gegTruncatedConditionNumber q δ = δ ^ (-q) := by
  rw [gegTruncatedConditionNumber_def, gegTruncatedSmoothness_eq hq hδ,
    gegTruncatedStrongConvexity_eq_one hq hδ, div_one]

/-- Divergence of the truncated GEG condition number $\kappa_F(\delta) \to +\infty$ as
$\delta \to 0^+$. -/
theorem tendsto_gegTruncatedConditionNumber_nhdsGT_zero {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    Filter.Tendsto (gegTruncatedConditionNumber q) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine (tendsto_gegCurvature_nhdsGT_zero hq).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
  rw [gegTruncatedConditionNumber_eq hq hδ, gegCurvature_def]

private lemma convex_truncatedSimplex (n : ℕ) (δ : ℝ) : Convex ℝ (truncatedSimplex n δ) := by
  refine fun x hx y hy a b ha hb hab ↦ ?_
  rw [mem_truncatedSimplex_iff] at hx hy ⊢
  refine ⟨Optimization.convex_stdSimplex hx.1 hy.1 ha hb hab, fun i ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    δ = (a + b) * δ := by rw [hab, one_mul]
    _ = a * δ + b * δ := add_mul a b δ
    _ ≤ a * x i + b * y i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha) (mul_le_mul_of_nonneg_left (hy.2 i) hb)

/-- Multivariate $1$-strong convexity of the GEG potential on the truncated simplex
$\Delta_n^\delta$. -/
theorem strongConvexOn_truncatedSimplex_gegPotential {n : ℕ} {q δ : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    StrongConvexOn (truncatedSimplex n δ) 1 (gegPotential q) :=
  ⟨convex_truncatedSimplex n δ, fun _ hx _ hy _ _ ha hb hab ↦
    (strongConvexOn_gegPotential hq).2 (mem_truncatedSimplex_iff.mp hx).1
      (mem_truncatedSimplex_iff.mp hy).1 ha hb hab⟩

private lemma abs_sub_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {l u M : ℝ}
    (hd : ∀ z ∈ Set.Icc l u, HasDerivAt f (f' z) z) (hb : ∀ z ∈ Set.Icc l u, |f' z| ≤ M)
    {x y : ℝ} (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) :
    |f x - f y| ≤ M * |x - y| := by
  have haux : ∀ {a b : ℝ}, a ∈ Set.Icc l u → b ∈ Set.Icc l u → a < b →
      |f b - f a| ≤ M * (b - a) := fun ha hb' hab ↦ by
    have hsub : Set.Icc _ _ ⊆ Set.Icc l u := fun z hz ↦ ⟨ha.1.trans hz.1, hz.2.trans hb'.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
      (fun z hz ↦ (hd z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hd z (hsub (Set.Ioo_subset_Icc_self hz)))
    rw [(div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hslope.symm, abs_mul,
      abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (hb c (hsub (Set.Ioo_subset_Icc_self hc)))
      (sub_nonneg.mpr hab.le)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · rw [abs_sub_comm x y, abs_of_pos (sub_pos.mpr hxy), abs_sub_comm (f x) (f y)]
    exact haux hx hy hxy
  · simp
  · rw [abs_of_pos (sub_pos.mpr hyx)]
    exact haux hy hx hyx

private lemma norm_vecLink_sub_le_of_coord_lipschitz {n : ℕ} {f : ℝ → ℝ} {I : Set ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hlip : ∀ a ∈ I, ∀ b ∈ I, |f a - f b| ≤ M * |a - b|)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ∈ I) (hw : ∀ i, w i ∈ I) :
    ‖vecLink f u - vecLink f w‖ ≤ M * ‖u - w‖ := by
  refine le_of_sq_le_sq_of_nonneg (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) ?_
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [mul_pow, sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (hlip (u i) (hu i) (w i) (hw i)) 2

/-- Quadratic Bregman smoothness bound
$D_{F_{\mathrm{GEG}, q}}(u \| w) \le \frac{1}{2} \delta^{-q} \|u - w\|_2^2$ on the truncated
simplex $\Delta_n^\delta$. -/
theorem bregmanDivergence_gegPotential_truncatedSimplex_le {n : ℕ} {q δ : ℝ}
    (hq : q ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioo 0 1)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : u ∈ truncatedSimplex n δ)
    (hw : w ∈ truncatedSimplex n δ) :
    bregmanDivergence (gegPotential q) u w ≤ (δ ^ (-q) / 2) * ‖u - w‖ ^ 2 := by
  have hcoord : ∀ z ∈ truncatedSimplex n δ, ∀ i : Fin n, z i ∈ Set.Icc δ 1 := fun z hz i ↦
    ⟨(mem_truncatedSimplex_iff.mp hz).2 i,
      (mem_Icc_zero_one_of_mem_stdSimplex (mem_truncatedSimplex_iff.mp hz).1 i).2⟩
  have hpos_L : 0 ≤ δ ^ (-q) := (Real.rpow_pos_of_pos hδ.1 (-q)).le
  have hfd : ∀ z ∈ truncatedSimplex n δ,
      HasFDerivAt (gegPotential q) (innerSL ℝ (gegLink q z)) z :=
    fun z hz ↦ hasFDerivAt_gegPotential_of_pos hq fun i ↦ hδ.1.trans_le (hcoord z hz i).1
  have hdesc := le_add_fderiv_add_div_two (convex_truncatedSimplex n δ)
    (f := gegPotential q) (f' := fun z ↦ innerSL ℝ (gegLink q z))
    (fun z hz ↦ (hfd z hz).hasFDerivWithinAt)
    (fun x hx y hy ↦ by
      rw [← map_sub, innerSL_apply_norm, gegLink_def, gegLink_def]
      exact norm_vecLink_sub_le_of_coord_lipschitz hpos_L
        (fun a ha b hb ↦ abs_sub_le_of_hasDerivAt_le
          (fun z hz ↦ hasDerivAt_tsallisLog_gegCurvature hq (hδ.1.trans_le hz.1))
          (fun z hz ↦ by
            have hbnd := gegCurvature_mem_Icc_of_mem_Icc hq hδ hz
            rw [abs_of_pos (by linarith : 0 < gegCurvature q z)]
            exact hbnd.2) ha hb) (hcoord x hx) (hcoord y hy)) hu hw
  rw [(hfd w hw).bregmanDivergence_eq]
  linarith

/-! ### 3. Section 5 SCQP Optimality Certificates, Frank–Wolfe Gap, and Joint Witness -/

/-- Fréchet derivative $\nabla L(w) = Q w + c$ of the SCQP objective for symmetric $Q$. -/
theorem hasFDerivAt_scqpObj {n : ℕ} {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hSymm : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫) (c w : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (scqpObj Q c) (innerSL ℝ (Q w + c)) w := by
  have hquad := ((hasFDerivAt_id w).inner ℝ Q.hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hsum := hquad.fun_add (innerSL ℝ c).hasFDerivAt
  rw [show (fun z ↦ (1 / 2 : ℝ) * ⟪id z, Q z⟫ + (innerSL ℝ c) z) = scqpObj Q c
    by ext z; simp [scqpObj_def]] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    innerSL_apply_apply, id_eq, smul_eq_mul, inner_add_left]
  have h1 : ⟪w, Q v⟫ = ⟪Q w, v⟫ := by rw [real_inner_comm, hSymm w v, real_inner_comm]
  have h2 : ⟪v, Q w⟫ = ⟪Q w, v⟫ := real_inner_comm (Q w) v
  linarith

/-- Convexity of the SCQP objective on $\mathbb{R}^n$ for symmetric positive semidefinite $Q$. -/
theorem convexOn_scqpObj {n : ℕ} {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hSymm : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hPSD : ∀ u, 0 ≤ ⟪u, Q u⟫)
    (c : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (scqpObj Q c) := by
  rw [convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ
    (f' := fun z ↦ innerSL ℝ (Q z + c))
    (fun z _ ↦ (hasFDerivAt_scqpObj hSymm c z).hasFDerivWithinAt)]
  intro u _ v _
  simp only [sub_apply, innerSL_apply_apply]
  have hsub : ⟪Q u + c, u - v⟫ - ⟪Q v + c, u - v⟫ = ⟪u - v, Q (u - v)⟫ := by
    rw [← inner_sub_left, add_sub_add_right_eq_sub, ← map_sub, hSymm (u - v) (u - v)]
  rw [hsub]
  exact hPSD (u - v)

/-- Planted-sparse KKT optimality certificate for SCQP: if $w^\star \in \Delta_n$, $Q$ is
symmetric positive semidefinite, $c_i = -(Q w^\star)_i$ on $\{i \mid w^\star_i > 0\}$, and
$c_i \ge -(Q w^\star)_i + \delta$ ($\delta \ge 0$) off $\{i \mid w^\star_i > 0\}$, then $w^\star$
globally minimizes `scqpObj Q c` over $\Delta_n$. -/
theorem isMinOn_scqpObj_of_plantedSparseKKT {n : ℕ}
    {Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hSymm : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hPSD : ∀ u, 0 ≤ ⟪u, Q u⟫)
    {c wStar : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hwStar : wStar ∈ Optimization.stdSimplex (Fin n))
    (hδ : 0 ≤ δ) (hact : ∀ i, 0 < wStar i → c i = -(Q wStar i))
    (hinact : ∀ i, ¬ 0 < wStar i → -(Q wStar i) + δ ≤ c i) :
    IsMinOn (scqpObj Q c) (Optimization.stdSimplex (Fin n)) wStar := by
  intro u hu
  have hconv : ConvexOn ℝ (Optimization.stdSimplex (Fin n)) (scqpObj Q c) :=
    (convexOn_scqpObj hSymm hPSD c).subset (Set.subset_univ _) Optimization.convex_stdSimplex
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt Optimization.convex_stdSimplex
    (fun z _ ↦ (hasFDerivAt_scqpObj hSymm c z).hasFDerivWithinAt)).mp hconv u hu wStar hwStar
  simp only [innerSL_apply_apply] at htan
  have hvi : 0 ≤ ⟪Q wStar + c, u - wStar⟫ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.sub_apply]
    by_cases hpos : 0 < wStar i
    · rw [hact i hpos]; ring_nf; exact le_rfl
    · have hw0 : wStar i = 0 :=
        le_antisymm (not_lt.mp hpos) ((Optimization.mem_stdSimplex_iff.mp hwStar).1 i)
      rw [hw0, sub_zero]
      exact mul_nonneg ((Optimization.mem_stdSimplex_iff.mp hu).1 i)
        (by linarith [hinact i hpos])
  change scqpObj Q c wStar ≤ scqpObj Q c u
  linarith

private lemma inf_le_inner_of_mem_stdSimplex {n : ℕ}
    {w g : EuclideanSpace ℝ (Fin (n + 1))} (hw : w ∈ Optimization.stdSimplex (Fin (n + 1))) :
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ g i) ≤ ⟪w, g⟫ := by
  set m := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (n + 1) ↦ g i)
  rcases Optimization.mem_stdSimplex_iff.mp hw with ⟨h0, hsum⟩
  rw [PiLp.inner_apply]
  calc
    m = (∑ i : Fin (n + 1), w i) * m := by rw [hsum, one_mul]
    _ = ∑ i : Fin (n + 1), w i * m := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin (n + 1), ⟪w i, g i⟫ := Finset.sum_le_sum fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]
      nlinarith [h0 i, Finset.inf'_le (fun j ↦ g j) (Finset.mem_univ i)]

/-- Nonnegativity $g_{\mathrm{FW}}(w) \ge 0$ of the Frank–Wolfe duality gap on $\Delta_{n+1}$. -/
theorem frankWolfeGap_nonneg {n : ℕ} {w g : EuclideanSpace ℝ (Fin (n + 1))}
    (hw : w ∈ Optimization.stdSimplex (Fin (n + 1))) :
    0 ≤ frankWolfeGap w g := by
  rw [frankWolfeGap_def, sub_nonneg]
  exact inf_le_inner_of_mem_stdSimplex hw

/-- Frank–Wolfe duality gap optimality certificate: for any convex objective $L$ on
$\Delta_{n+1}$ with gradient $g = \nabla L(w)$, $L(w) - g_{\mathrm{FW}}(w) \le L(w^\star)$ for all
$w^\star \in \Delta_{n+1}$. -/
theorem sub_frankWolfeGap_le_of_convexOn {n : ℕ} {L : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {w wStar g : EuclideanSpace ℝ (Fin (n + 1))}
    (hL : ConvexOn ℝ (Optimization.stdSimplex (Fin (n + 1))) L)
    (hw : w ∈ Optimization.stdSimplex (Fin (n + 1)))
    (hwStar : wStar ∈ Optimization.stdSimplex (Fin (n + 1)))
    (hderiv : HasFDerivWithinAt L (innerSL ℝ g) (Optimization.stdSimplex (Fin (n + 1))) w) :
    L w - frankWolfeGap w g ≤ L wStar := by
  have htan := (strongConvexOn_zero.mpr hL).add_add_le_of_hasFDerivWithinAt hw hwStar hderiv
  simp only [innerSL_apply_apply, zero_div, zero_mul, add_zero] at htan
  have hsub : ⟪g, wStar - w⟫ = ⟪wStar, g⟫ - ⟪w, g⟫ := by
    rw [inner_sub_right, real_inner_comm g wStar, real_inner_comm g w]
  rw [frankWolfeGap_def]
  linarith [inf_le_inner_of_mem_stdSimplex (w := wStar) (g := g) hwStar]

/-- Intended-domain joint non-vacuity witness on $\Delta_2$: instantiates the canonical
zero-callback DMD proximal trajectory theorem `dmdProxTrajectory_ergodic_rate` at $q = 1/4$ on a
planted-sparse SCQP problem with distinct initial and optimal points $w_0 \neq w^\star$. -/
theorem exists_scqp_dmd_convergence_witness :
    ∃ (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (c wStar w0 : EuclideanSpace ℝ (Fin 2)),
      wStar ∈ Optimization.stdSimplex (Fin 2) ∧
      w0 ∈ Optimization.stdSimplex (Fin 2) ∧
      w0 ≠ wStar ∧
      IsMinOn (scqpObj Q c) (Optimization.stdSimplex (Fin 2)) wStar ∧
      ∀ T : ℕ, 0 < T →
        ∃ w : ℕ → EuclideanSpace ℝ (Fin 2),
          w 0 = w0 ∧
          (∀ t, w t ∈ Optimization.stdSimplex (Fin 2)) ∧
          0 ≤ scqpObj Q c (ergodicAvg w T) - scqpObj Q c wStar ∧
          scqpObj Q c (ergodicAvg w T) - scqpObj Q c wStar ≤
            3 * Real.sqrt (2 * dmdSmoothness (1 / 4) / T) := by
  let Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  let wStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
  let w0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 1 / 2
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then -1 else 1 / 2
  have hwStar : wStar ∈ Optimization.stdSimplex (Fin 2) := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = 0 <;> simp [wStar, hi]
    · rw [Fin.sum_univ_two]; simp [wStar]
  have hw0 : w0 ∈ Optimization.stdSimplex (Fin 2) := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun _ ↦ by simp [w0], ?_⟩
    rw [Fin.sum_univ_two]; simp [w0]; norm_num
  have hne : w0 ≠ wStar := fun heq ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    simp [w0, wStar] at h0
  have hSymm : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪Q u, v⟫ = ⟪u, Q v⟫ := fun _ _ ↦ rfl
  have hPSD : ∀ u : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪u, Q u⟫ := fun _ ↦ real_inner_self_nonneg
  have hmin : IsMinOn (scqpObj Q c) (Optimization.stdSimplex (Fin 2)) wStar :=
    isMinOn_scqpObj_of_plantedSparseKKT hSymm hPSD hwStar (δ := 1 / 2) (by norm_num)
      (fun i hi ↦ by
        by_cases h0 : i = 0
        · subst h0; simp [c, Q, wStar]
        · simp [wStar, h0] at hi)
      (fun i hi ↦ by
        by_cases h0 : i = 0
        · subst h0; simp [wStar] at hi
        · simp [c, Q, wStar, h0])
  have hq : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hgrad_le : ∀ x ∈ Optimization.stdSimplex (Fin 2), ‖Q x + c‖ ≤ 3 := fun x hx ↦ by
    have hx1 : ‖x‖ ≤ 1 := by nlinarith [norm_sq_le_one_of_mem_stdSimplex hx, norm_nonneg x]
    have hc2 : ‖c‖ ≤ 2 := le_of_sq_le_sq_of_nonneg (norm_nonneg c) zero_le_two (by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [c]; norm_num)
    exact (norm_add_le x c).trans (by linarith)
  have hconv : ConvexOn ℝ (Optimization.stdSimplex (Fin 2)) (scqpObj Q c) :=
    (convexOn_scqpObj hSymm hPSD c).subset (Set.subset_univ _) Optimization.convex_stdSimplex
  refine ⟨Q, c, wStar, w0, hwStar, hw0, hne, hmin, fun T hT ↦ ?_⟩
  let η := Real.sqrt (2 * dmdSmoothness (1 / 4) / ((3 : ℝ) ^ 2 * T))
  let w := dmdProxTrajectory (1 / 4) η (fun z ↦ Q z + c) w0
  have hw_all : ∀ t, w t ∈ Optimization.stdSimplex (Fin 2) :=
    dmdProxTrajectory_mem_stdSimplex hq η (fun z ↦ Q z + c) hw0
  have hrate := dmdProxTrajectory_ergodic_rate hq hconv (gradL := fun z ↦ Q z + c)
    (fun z _ ↦ (hasFDerivAt_scqpObj hSymm c z).hasFDerivWithinAt) (by norm_num : (0 : ℝ) < 3)
    hgrad_le hT hw0 hwStar
  exact ⟨w, rfl, hw_all, sub_nonneg.mpr (hmin (ergodicAvg_mem_stdSimplex hT fun t _ ↦ hw_all t)),
    hrate.1⟩

end Papers.arxiv_2603_08651
