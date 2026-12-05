module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import Papers.arxiv_2608_17830.CentralPath
public import Papers.arxiv_2608_17830.IPMAlgorithm

import PaperLib.Optimization.InteriorPoint.InfeasibleComplexity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local Convergence of the Infeasible IPM for Coupled Constraints (`A_I ≠ 0`)

Formalization of Section 3.3.2 and Appendix D of Stefano Cipolla, Oliver Stein, and Alain Zemkoho,
*A single loop method for quadratic minmax optimization* (`arXiv:2608.17830`,
`MinMax.tex:1675-1903, 2570-2611`):

- **Lemmas 3.9–3.10**: `fullNewton_bounds_near_centralPath` and
  `dampedNewton_bounds_near_centralPath`.
- **Theorem 3.11**: `coupledStep_well_defined_of_sigma_lt`,
  `isAdmissibleAlphaCoupled_maxAlphaCoupled_of_ne_zero`, and
  `coupledWellDef_sigmaMax_counterexample` (showing `σ = σ_max` permits `Δzᵀ Δs > 0` where Armijo
  fails for all `α > 0`).
- **Corollary 3.12 & Theorem 3.13**: `uniformBoundedness_coupled_newtonRhs`,
  `coupled_newtonStep_uniformBound`,
  `coupled_maxAlpha_lowerBound_of_ge`, `IsAlg1StepCoupledWithSigmaBound`, and
  `localConvergence_coupled` (`\label{th:convergence}`, with `σ_k ≤ σ_mid < σ_max`,
  `σ_mid μ₀ < μ*`).

(The Section 4.4 / Appendix E min-cost flow adversarial attack recast lives in
`Papers.arxiv_2608_17830.MinCostFlow`.)
-/

@[expose] public section

open Matrix Set
open scoped Topology BigOperators

namespace Papers.arxiv_2608_17830

namespace QuadraticMinMaxProblem

/-! ### 1. Full and Damped Newton Step Bounds Near the Central Path (Lemmas 3.9–3.10) -/

section NewtonNearCentralPath

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma norm_ipmHatFVec_sub_taylor_le_of_lip {vStar : IPMVec n m p q} {δ₁ L : ℝ}
    (hLip : ∀ u ∈ Metric.closedBall vStar δ₁, ∀ u' ∈ Metric.closedBall vStar δ₁,
      ‖P.dHatFLin (ipmZ u) (ipmS u) - P.dHatFLin (ipmZ u') (ipmS u')‖ ≤ L * ‖u - u'‖)
    {v w : IPMVec n m p q} (hv : v ∈ Metric.closedBall vStar δ₁)
    (hw : w ∈ Metric.closedBall vStar δ₁) :
    ‖P.ipmHatFVec w - P.ipmHatFVec v - P.dHatFLin (ipmZ v) (ipmS v) (w - v)‖ ≤
      (L / 2) * ‖w - v‖ ^ 2 := by
  let d := w - v
  let mid := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w
  have hmid_mem : mid ∈ Metric.closedBall vStar δ₁ :=
    convex_closedBall vStar δ₁ hv hw (by norm_num) (by norm_num) (by norm_num)
  have hmid_sub : mid - v = (1 / 2 : ℝ) • d := by simp only [mid, d]; module
  have hrem_eq : P.ipmHatFVec w - P.ipmHatFVec v - P.dHatFLin (ipmZ v) (ipmS v) d =
      (P.dHatFLin (ipmZ mid) (ipmS mid) - P.dHatFLin (ipmZ v) (ipmS v)) d := by
    rw [P.ipmHatFVec_sub_taylor_eq]
    ext (k | j | k)
    · change ipmZ (packIPM 0 0 (ipmZ (w - v) * ipmS (w - v))) k =
        ipmZ (P.dHatFLin (ipmZ mid) (ipmS mid) d) k - ipmZ (P.dHatFLin (ipmZ v) (ipmS v) d) k
      rw [ipmZ_packIPM, ipmZ_dHatFLin, ipmZ_dHatFLin, Pi.zero_apply, sub_self]
    · change ipmLam (packIPM 0 0 (ipmZ (w - v) * ipmS (w - v))) j =
        ipmLam (P.dHatFLin (ipmZ mid) (ipmS mid) d) j -
          ipmLam (P.dHatFLin (ipmZ v) (ipmS v) d) j
      rw [ipmLam_packIPM, ipmLam_dHatFLin, ipmLam_dHatFLin, Pi.zero_apply, sub_self]
    · change ipmS (packIPM 0 0 (ipmZ (w - v) * ipmS (w - v))) k =
        ipmS (P.dHatFLin (ipmZ mid) (ipmS mid) d) k - ipmS (P.dHatFLin (ipmZ v) (ipmS v) d) k
      rw [ipmS_packIPM, ipmS_dHatFLin, ipmS_dHatFLin]
      have hmz : ipmZ mid k = (1 / 2 : ℝ) * ipmZ v k + (1 / 2 : ℝ) * ipmZ w k := rfl
      have hms : ipmS mid k = (1 / 2 : ℝ) * ipmS v k + (1 / 2 : ℝ) * ipmS w k := rfl
      simp only [d, ipmZ_sub, ipmS_sub, Pi.mul_apply, Pi.sub_apply, hmz, hms]; ring
  calc ‖P.ipmHatFVec w - P.ipmHatFVec v - P.dHatFLin (ipmZ v) (ipmS v) d‖
      = ‖(P.dHatFLin (ipmZ mid) (ipmS mid) - P.dHatFLin (ipmZ v) (ipmS v)) d‖ := by rw [hrem_eq]
    _ ≤ ‖P.dHatFLin (ipmZ mid) (ipmS mid) - P.dHatFLin (ipmZ v) (ipmS v)‖ * ‖d‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (L * ‖mid - v‖) * ‖d‖ := mul_le_mul_of_nonneg_right (hLip _ hmid_mem _ hv) (norm_nonneg d)
    _ = (L / 2) * ‖w - v‖ ^ 2 := by
        rw [hmid_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring

/-- **Lemma 3.9 (`lem:original-lemma3`)**: under nonsingularity at `v*`, local Lipschitz constant
`L` and inverse norm bound `K` on `closedBall vStar δ₁`, and central-path curve `g` with Lipschitz
constant `C` on `ball 0 μBar`, any full Newton iterate `vPlus` from `v ∈ B(v*, δ*)` toward
`μPlus ∈ [0, μ*)` satisfies `‖vPlus - g μPlus‖ ≤ (K * L / 2) * ‖v - g μPlus‖ ^ 2`,
`‖vPlus - vStar‖ ≤ (1 / 2) * ‖v - vStar‖ + (μPlus / muStar) * (deltaStar / 2)`, and
`vPlus ∈ B(v*, δ*)`. -/
theorem fullNewton_bounds_near_centralPath {vStar : IPMVec n m p q}
    {g : ℝ → IPMVec n m p q} {μBar C δ δ₁ L K : ℝ}
    (hμBar : 0 < μBar) (hC : 0 < C) (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hL : 0 < L) (hK : 0 < K)
    (hInv : ∀ u ∈ Metric.closedBall vStar δ₁,
      IsUnit (P.dHatF (ipmZ u) (ipmS u)) ∧ ‖(P.dHatFLin (ipmZ u) (ipmS u)).inverse‖ ≤ K)
    (hLip : ∀ u ∈ Metric.closedBall vStar δ₁, ∀ u' ∈ Metric.closedBall vStar δ₁,
      ‖P.dHatFLin (ipmZ u) (ipmS u) - P.dHatFLin (ipmZ u') (ipmS u')‖ ≤ L * ‖u - u'‖)
    (hg0 : g 0 = vStar)
    (hg_H : ∀ μ ∈ Metric.ball 0 μBar, P.ipmH (g μ) μ = 0)
    (hg_lip : ∀ μ₁ ∈ Metric.ball 0 μBar, ∀ μ₂ ∈ Metric.ball 0 μBar,
      ‖g μ₁ - g μ₂‖ ≤ C * |μ₁ - μ₂|)
    {v : IPMVec n m p q} (hv : v ∈ Metric.ball vStar (deltaStar δ δ₁ L K))
    {μPlus : ℝ} (hμ : μPlus ∈ Set.Ico 0 (muStar μBar C δ δ₁ L K)) :
    let vPlus := v - (P.dHatFLin (ipmZ v) (ipmS v)).inverse (P.ipmH v μPlus)
    ‖vPlus - g μPlus‖ ≤ (K * L / 2) * ‖v - g μPlus‖ ^ 2 ∧
      ‖vPlus - vStar‖ ≤ (1 / 2 : ℝ) * ‖v - vStar‖ +
        (μPlus / muStar μBar C δ δ₁ L K) * (deltaStar δ δ₁ L K / 2) ∧
      vPlus ∈ Metric.ball vStar (deltaStar δ δ₁ L K) := by
  intro vPlus
  set dStar := deltaStar δ δ₁ L K; set mStar := muStar μBar C δ δ₁ L K
  have hdStar_pos : 0 < dStar := deltaStar_pos hδ hδ₁ hL hK
  have hmStar_pos : 0 < mStar := muStar_pos hμBar hC hδ hδ₁ hL hK
  have hv_norm : ‖v - vStar‖ < dStar := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hv_cb : v ∈ Metric.closedBall vStar δ₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hv_norm.le.trans (deltaStar_le_delta1 δ δ₁ L K)
  have hμ_ball : μPlus ∈ Metric.ball 0 μBar := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hμ.1]
    exact hμ.2.trans_le (muStar_le_muBar μBar C δ δ₁ L K)
  have hg_dist : ‖g μPlus - vStar‖ ≤ C * μPlus := by
    simpa [hg0, abs_of_nonneg hμ.1] using
      hg_lip μPlus hμ_ball 0 (by simpa [Metric.mem_ball] using hμBar)
  have hmStar_quad := mul_sq_add_le_half_deltaStar hC hδ hδ₁ hL hK hmStar_pos.le le_rfl
  have hμ_quad : K * L * (C * μPlus) ^ 2 + C * μPlus ≤ (μPlus / mStar) * (dStar / 2) := by
    let r := μPlus / mStar
    have hr0 : 0 ≤ r := div_nonneg hμ.1 hmStar_pos.le
    have hr_sq : r ^ 2 ≤ r := by nlinarith [(div_le_one hmStar_pos).mpr hμ.2.le]
    have hμ_eq : μPlus = r * mStar := by have hne := hmStar_pos.ne'; simp only [r]; field_simp
    calc K * L * (C * μPlus) ^ 2 + C * μPlus
        = r ^ 2 * (K * L * (C * mStar) ^ 2) + r * (C * mStar) := by rw [hμ_eq]; ring
      _ ≤ r * (K * L * (C * mStar) ^ 2 + C * mStar) := by
          have : r ^ 2 * (K * L * (C * mStar) ^ 2) ≤ r * (K * L * (C * mStar) ^ 2) := by gcongr
          linarith
      _ ≤ r * (dStar / 2) := mul_le_mul_of_nonneg_left hmStar_quad hr0
  have hg_cb : g μPlus ∈ Metric.closedBall vStar δ₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : C * μPlus ≤ (μPlus / mStar) * (dStar / 2) := by
      nlinarith [mul_pos hK hL, sq_nonneg (C * μPlus)]
    have h2 : (μPlus / mStar) * (dStar / 2) ≤ 1 * (dStar / 2) :=
      mul_le_mul_of_nonneg_right ((div_le_one hmStar_pos).mpr hμ.2.le) (by positivity)
    linarith [deltaStar_le_delta1 δ δ₁ L K]
  obtain ⟨hUnit, hJnorm⟩ := hInv v hv_cb
  have hJinv := (P.isInvertible_dHatFLin_iff_isUnit_dHatF (ipmZ v) (ipmS v)).mpr hUnit
  let J := P.dHatFLin (ipmZ v) (ipmS v)
  have hH_diff : P.ipmH v μPlus = P.ipmHatFVec v - P.ipmHatFVec (g μPlus) := by
    have hgH := hg_H μPlus hμ_ball; rw [ipmH_def, sub_eq_zero] at hgH; rw [ipmH_def, hgH]
  have hvPlus_eq : vPlus - g μPlus =
      J.inverse (P.ipmHatFVec (g μPlus) - P.ipmHatFVec v - J (g μPlus - v)) := by
    have hid : J.inverse (J (v - g μPlus)) = v - g μPlus := hJinv.inverse_apply_self _
    have hJneg : J (g μPlus - v) = -(J (v - g μPlus)) := by rw [← map_neg]; congr 1; abel
    calc vPlus - g μPlus
        = J.inverse (J (v - g μPlus)) - J.inverse (P.ipmHatFVec v - P.ipmHatFVec (g μPlus)) := by
          rw [hid]; simp only [vPlus, J, hH_diff]; abel
      _ = J.inverse (P.ipmHatFVec (g μPlus) - P.ipmHatFVec v - J (g μPlus - v)) := by
          rw [← map_sub]; congr 1; rw [hJneg]; abel
  have hquad : ‖vPlus - g μPlus‖ ≤ (K * L / 2) * ‖v - g μPlus‖ ^ 2 := by
    have htay := P.norm_ipmHatFVec_sub_taylor_le_of_lip hLip hv_cb hg_cb
    rw [norm_sub_rev (g μPlus) v] at htay
    calc ‖vPlus - g μPlus‖
        ≤ ‖J.inverse‖ * ‖P.ipmHatFVec (g μPlus) - P.ipmHatFVec v - J (g μPlus - v)‖ := by
          rw [hvPlus_eq]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ((L / 2) * ‖v - g μPlus‖ ^ 2) := mul_le_mul hJnorm htay (norm_nonneg _) hK.le
      _ = (K * L / 2) * ‖v - g μPlus‖ ^ 2 := by ring
  have hdist_star :
      ‖vPlus - vStar‖ ≤ (1 / 2 : ℝ) * ‖v - vStar‖ + (μPlus / mStar) * (dStar / 2) := by
    have htri : ‖v - g μPlus‖ ≤ ‖v - vStar‖ + C * μPlus :=
      (norm_sub_le_norm_sub_add_norm_sub v vStar (g μPlus)).trans
        (add_le_add le_rfl (by simpa only [norm_sub_rev] using hg_dist))
    have hsq_le : ‖v - g μPlus‖ ^ 2 ≤ 2 * ‖v - vStar‖ ^ 2 + 2 * (C * μPlus) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      linarith [sq_nonneg (‖v - vStar‖ - C * μPlus)]
    have hKLv : K * L * ‖v - vStar‖ ≤ 1 / 2 := calc
      K * L * ‖v - vStar‖ ≤ K * L * dStar := mul_le_mul_of_nonneg_left hv_norm.le (by positivity)
      _ ≤ K * L * (1 / (2 * K * L)) :=
          mul_le_mul_of_nonneg_left (deltaStar_le_inv δ δ₁ L K) (by positivity)
      _ = 1 / 2 := by field_simp
    have hlin_v : K * L * ‖v - vStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖v - vStar‖ := by
      nlinarith [norm_nonneg (v - vStar)]
    have hq1 : (K * L / 2) * ‖v - g μPlus‖ ^ 2 ≤
        K * L * ‖v - vStar‖ ^ 2 + K * L * (C * μPlus) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ K * L / 2 by positivity); linarith
    have htri2 := norm_add_le (vPlus - g μPlus) (g μPlus - vStar)
    rw [sub_add_sub_cancel] at htri2; linarith
  have hvPlus_ball : vPlus ∈ Metric.ball vStar dStar := by
    rw [Metric.mem_ball, dist_eq_norm]
    have := mul_lt_mul_of_pos_right ((div_lt_one hmStar_pos).mpr hμ.2)
      (show 0 < dStar / 2 by positivity)
    linarith
  exact ⟨hquad, hdist_star, hvPlus_ball⟩

/-- **Lemma 3.10 (`lem:damped-lemma3`, App. D)**: for any `α ∈ [0, 1]`, the damped Newton iterate
`vAlpha = v + α • (vPlus - v)` satisfies `(3.18)`, `(3.19)`, and `vAlpha ∈ B(v*, δ*)`. -/
theorem dampedNewton_bounds_near_centralPath {vStar : IPMVec n m p q}
    {g : ℝ → IPMVec n m p q} {μBar C δ δ₁ L K : ℝ}
    (hμBar : 0 < μBar) (hC : 0 < C) (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hL : 0 < L) (hK : 0 < K)
    (hInv : ∀ u ∈ Metric.closedBall vStar δ₁,
      IsUnit (P.dHatF (ipmZ u) (ipmS u)) ∧ ‖(P.dHatFLin (ipmZ u) (ipmS u)).inverse‖ ≤ K)
    (hLip : ∀ u ∈ Metric.closedBall vStar δ₁, ∀ u' ∈ Metric.closedBall vStar δ₁,
      ‖P.dHatFLin (ipmZ u) (ipmS u) - P.dHatFLin (ipmZ u') (ipmS u')‖ ≤ L * ‖u - u'‖)
    (hg0 : g 0 = vStar)
    (hg_H : ∀ μ ∈ Metric.ball 0 μBar, P.ipmH (g μ) μ = 0)
    (hg_lip : ∀ μ₁ ∈ Metric.ball 0 μBar, ∀ μ₂ ∈ Metric.ball 0 μBar,
      ‖g μ₁ - g μ₂‖ ≤ C * |μ₁ - μ₂|)
    {v : IPMVec n m p q} (hv : v ∈ Metric.ball vStar (deltaStar δ δ₁ L K))
    {μPlus : ℝ} (hμ : μPlus ∈ Set.Ico 0 (muStar μBar C δ δ₁ L K))
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    let vPlus := v - (P.dHatFLin (ipmZ v) (ipmS v)).inverse (P.ipmH v μPlus)
    let vAlpha := v + α • (vPlus - v)
    ‖vAlpha - g μPlus‖ ≤ (1 - α) * ‖v - g μPlus‖ + α * ((K * L / 2) * ‖v - g μPlus‖ ^ 2) ∧
      ‖vAlpha - vStar‖ ≤ (1 - α / 2) * ‖v - vStar‖ +
        α * ((μPlus / muStar μBar C δ δ₁ L K) * (deltaStar δ δ₁ L K / 2)) ∧
      vAlpha ∈ Metric.ball vStar (deltaStar δ δ₁ L K) := by
  intro vPlus vAlpha
  obtain ⟨hquad, hdist, _⟩ := P.fullNewton_bounds_near_centralPath
    hμBar hC hδ hδ₁ hL hK hInv hLip hg0 hg_H hg_lip hv hμ
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hnorm_combo : ∀ u : IPMVec n m p q,
      ‖(1 - α) • (v - u) + α • (vPlus - u)‖ ≤ (1 - α) * ‖v - u‖ + α * ‖vPlus - u‖ := fun u ↦
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1α, Real.norm_of_nonneg hα.1])
  have hcent : ‖vAlpha - g μPlus‖ ≤
      (1 - α) * ‖v - g μPlus‖ + α * ((K * L / 2) * ‖v - g μPlus‖ ^ 2) := by
    have heq : vAlpha - g μPlus = (1 - α) • (v - g μPlus) + α • (vPlus - g μPlus) := by
      simp only [vAlpha]; module
    rw [heq]; exact (hnorm_combo (g μPlus)).trans (by gcongr; exact hα.1)
  have hstar : ‖vAlpha - vStar‖ ≤ (1 - α / 2) * ‖v - vStar‖ +
      α * ((μPlus / muStar μBar C δ δ₁ L K) * (deltaStar δ δ₁ L K / 2)) := by
    have heq : vAlpha - vStar = (1 - α) • (v - vStar) + α • (vPlus - vStar) := by
      simp only [vAlpha]; module
    rw [heq]; refine (hnorm_combo vStar).trans ?_
    calc (1 - α) * ‖v - vStar‖ + α * ‖vPlus - vStar‖
        ≤ (1 - α) * ‖v - vStar‖ + α * ((1 / 2 : ℝ) * ‖v - vStar‖ +
            (μPlus / muStar μBar C δ δ₁ L K) * (deltaStar δ δ₁ L K / 2)) := by
          gcongr; exact hα.1
      _ = (1 - α / 2) * ‖v - vStar‖ +
          α * ((μPlus / muStar μBar C δ δ₁ L K) * (deltaStar δ δ₁ L K / 2)) := by ring
  have hvAlpha_ball : vAlpha ∈ Metric.ball vStar (deltaStar δ δ₁ L K) := by
    rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
    set dStar := deltaStar δ δ₁ L K; set mStar := muStar μBar C δ δ₁ L K
    have hmStar_pos := muStar_pos hμBar hC hδ hδ₁ hL hK
    have hdStar_pos := deltaStar_pos hδ hδ₁ hL hK
    have h2 : α * ((μPlus / mStar) * (dStar / 2)) ≤ α * (dStar / 2) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
        ((div_le_one hmStar_pos).mpr hμ.2.le)) hα.1
    have hlt_v := mul_lt_mul_of_pos_left hv (show 0 < 1 - α / 2 by linarith)
    linarith
  exact ⟨hcent, hstar, hvAlpha_ball⟩

end NewtonNearCentralPath

/-! ### 2. Coupled-Neighborhood Well-Definedness & Edge-Case Counterexample (Theorem 3.11) -/

section CoupledWellDefinedness

variable {n m p q : ℕ}

/-- Primal boundary stepsize `α_p* = sup {α ∈ [0, 1] | z + α • dz ≥ 0}`. -/
noncomputable def alphaPrimalMax (z dz : Fin n ⊕ Fin m → ℝ) : ℝ :=
  sSup {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ z i + α * dz i}

/-- Dual boundary stepsize `α_d* = sup {α ∈ [0, 1] | s + α • ds ≥ 0}`. -/
noncomputable def alphaDualMax (s ds : Fin n ⊕ Fin m → ℝ) : ℝ :=
  sSup {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ s i + α * ds i}

/-- Joint boundary stepsize `α* = min α_p* α_d*`. -/
noncomputable def alphaBoundaryMax (z s dz ds : Fin n ⊕ Fin m → ℝ) : ℝ :=
  min (alphaPrimalMax z dz) (alphaDualMax s ds)

private lemma alphaRay_nonempty (u du : Fin n ⊕ Fin m → ℝ) (hu : ∀ i, 0 < u i) :
    {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i}.Nonempty :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, fun i ↦ by simpa using (hu i).le⟩

private lemma alphaRay_bddAbove (u du : Fin n ⊕ Fin m → ℝ) :
    BddAbove {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i} := ⟨1, fun _ h ↦ h.1.2⟩

private lemma alphaRay_sSup_mem (u du : Fin n ⊕ Fin m → ℝ) (hu : ∀ i, 0 < u i) :
    sSup {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i} ∈
      {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i} := by
  have hcl : IsClosed {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i} := by
    rw [show {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i} =
        Set.Icc 0 1 ∩ ⋂ i : Fin n ⊕ Fin m, {α : ℝ | 0 ≤ u i + α * du i} by ext α; simp]
    exact isClosed_Icc.inter (isClosed_iInter fun i ↦
      isClosed_Ici.preimage (continuous_const.add (continuous_id.mul continuous_const)))
  exact hcl.csSup_mem (alphaRay_nonempty u du hu) (alphaRay_bddAbove u du)

private lemma exists_ray_step_pos [Nonempty (Fin n ⊕ Fin m)] {u du : Fin n ⊕ Fin m → ℝ}
    (hu : ∀ i, 0 < u i) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ α ∈ Set.Icc (0 : ℝ) δ, ∀ i, 0 ≤ u i + α * du i := by
  have hev : ∀ i, ∃ δi : ℝ, 0 < δi ∧ ∀ α ∈ Set.Icc 0 δi, 0 ≤ u i + α * du i := fun i ↦ by
    by_cases hdi : 0 ≤ du i
    · exact ⟨1, zero_lt_one, fun α hα ↦ add_nonneg (hu i).le (mul_nonneg hα.1 hdi)⟩
    · push Not at hdi
      refine ⟨-u i / du i, div_pos_of_neg_of_neg (neg_lt_zero.mpr (hu i)) hdi, fun α hα ↦ ?_⟩
      have hle := (le_div_iff₀ (neg_pos.mpr hdi)).mp (by simpa [neg_div, div_neg] using hα.2)
      linarith
  choose δi hδi_pos hδi using hev
  let δ := min 1 (Finset.univ.inf' Finset.univ_nonempty δi)
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (by rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hδi_pos i)
  exact ⟨δ, hδ_pos, min_le_left _ _, fun α hα i ↦ hδi i α
    ⟨hα.1, hα.2.trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i)))⟩⟩

private lemma alphaRay_sSup_pos [Nonempty (Fin n ⊕ Fin m)] (u du : Fin n ⊕ Fin m → ℝ)
    (hu : ∀ i, 0 < u i) :
    0 < sSup {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i} := by
  obtain ⟨δ, hδ_pos, hδ1, hδ⟩ := exists_ray_step_pos hu
  exact lt_of_lt_of_le hδ_pos
    (le_csSup (alphaRay_bddAbove u du) ⟨⟨hδ_pos.le, hδ1⟩, hδ δ ⟨hδ_pos.le, le_rfl⟩⟩)

private lemma alphaRay_convex_split {u du : Fin n ⊕ Fin m → ℝ} {α αMax : ℝ} (hpos : 0 < αMax)
    (i : Fin n ⊕ Fin m) :
    u i + α * du i = (1 - α / αMax) * u i + (α / αMax) * (u i + αMax * du i) := by
  have hne : αMax ≠ 0 := hpos.ne'; field_simp; ring

private lemma add_smul_pos_of_lt_sSup [Nonempty (Fin n ⊕ Fin m)] {u du : Fin n ⊕ Fin m → ℝ}
    (hu : ∀ i, 0 < u i) {α : ℝ} (hα0 : 0 ≤ α)
    (hα_lt : α < sSup {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i}) (i : Fin n ⊕ Fin m) :
    0 < u i + α * du i := by
  let αMax := sSup {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i}
  have hmem := alphaRay_sSup_mem u du hu; have hαMax_pos : 0 < αMax := alphaRay_sSup_pos u du hu
  rw [alphaRay_convex_split hαMax_pos]
  have h1 : 0 < (1 - α / αMax) * u i :=
    mul_pos (sub_pos.mpr ((div_lt_one hαMax_pos).mpr hα_lt)) (hu i)
  linarith [mul_nonneg (div_nonneg hα0 hαMax_pos.le) (hmem.2 i)]

private lemma add_smul_nonneg_of_le_sSup [Nonempty (Fin n ⊕ Fin m)] {u du : Fin n ⊕ Fin m → ℝ}
    (hu : ∀ i, 0 < u i) {α : ℝ} (hα0 : 0 ≤ α)
    (hα_le : α ≤ sSup {t ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + t * du i}) (i : Fin n ⊕ Fin m) :
    0 ≤ u i + α * du i := by
  set αMax := sSup {t ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + t * du i}
  have hmem := alphaRay_sSup_mem u du hu; have hαMax_pos : 0 < αMax := alphaRay_sSup_pos u du hu
  rw [alphaRay_convex_split hαMax_pos]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hαMax_pos).mpr hα_le)) (hu i).le)
    (mul_nonneg (div_nonneg hα0 hαMax_pos.le) (hmem.2 i))

private lemma exists_zero_at_sSup_of_lt_one [Nonempty (Fin n ⊕ Fin m)] {u du : Fin n ⊕ Fin m → ℝ}
    (hu : ∀ i, 0 < u i)
    (hlt : sSup {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i} < 1) :
    ∃ i, u i + sSup {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i} * du i = 0 := by
  let αMax := sSup {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i}
  have hmem := alphaRay_sSup_mem u du hu
  by_contra hnone; push Not at hnone
  obtain ⟨δ, hδ_pos, _, hδ⟩ :=
    exists_ray_step_pos (du := du) fun i ↦ lt_of_le_of_ne (hmem.2 i) (Ne.symm (hnone i))
  let ε := min δ (1 - αMax)
  have hε_pos : 0 < ε := lt_min hδ_pos (sub_pos.mpr hlt)
  have hmem' : αMax + ε ∈ {α ∈ Set.Icc (0 : ℝ) 1 | ∀ i, 0 ≤ u i + α * du i} :=
    ⟨⟨by linarith [hmem.1.1], by linarith [min_le_right δ (1 - αMax)]⟩,
      fun i ↦ by have h := hδ ε ⟨hε_pos.le, min_le_left _ _⟩ i; linarith⟩
  linarith [le_csSup (alphaRay_bddAbove u du) hmem']

private lemma alphaBoundaryMax_pos [Nonempty (Fin n ⊕ Fin m)] {z s dz ds : Fin n ⊕ Fin m → ℝ}
    (hz : ∀ i, 0 < z i) (hs : ∀ i, 0 < s i) : 0 < alphaBoundaryMax z s dz ds :=
  lt_min (alphaRay_sSup_pos z dz hz) (alphaRay_sSup_pos s ds hs)

private lemma alphaBoundaryMax_le_one {z s dz ds : Fin n ⊕ Fin m → ℝ} (hz : ∀ i, 0 < z i) :
    alphaBoundaryMax z s dz ds ≤ 1 :=
  (min_le_left _ _).trans (alphaRay_sSup_mem z dz hz).1.2

private lemma add_smul_nonneg_at_alphaBoundaryMax [Nonempty (Fin n ⊕ Fin m)]
    {z s dz ds : Fin n ⊕ Fin m → ℝ} (hz : ∀ i, 0 < z i) (hs : ∀ i, 0 < s i)
    (i : Fin n ⊕ Fin m) :
    0 ≤ (z + alphaBoundaryMax z s dz ds • dz) i ∧
      0 ≤ (s + alphaBoundaryMax z s dz ds • ds) i :=
  have hα0 := (alphaBoundaryMax_pos (dz := dz) (ds := ds) hz hs).le
  ⟨add_smul_nonneg_of_le_sSup hz hα0 (min_le_left _ _) i,
    add_smul_nonneg_of_le_sSup hs hα0 (min_le_right _ _) i⟩

private lemma add_smul_pos_of_lt_alphaBoundaryMax [Nonempty (Fin n ⊕ Fin m)]
    {z s dz ds : Fin n ⊕ Fin m → ℝ} (hz : ∀ i, 0 < z i) (hs : ∀ i, 0 < s i)
    {α : ℝ} (hα0 : 0 ≤ α) (hα_lt : α < alphaBoundaryMax z s dz ds) (i : Fin n ⊕ Fin m) :
    0 < (z + α • dz) i ∧ 0 < (s + α • ds) i :=
  ⟨add_smul_pos_of_lt_sSup hz hα0 (hα_lt.trans_le (min_le_left _ _)) i,
    add_smul_pos_of_lt_sSup hs hα0 (hα_lt.trans_le (min_le_right _ _)) i⟩

private lemma exists_zero_prod_at_alphaBoundaryMax_of_lt_one [Nonempty (Fin n ⊕ Fin m)]
    {z s dz ds : Fin n ⊕ Fin m → ℝ} (hz : ∀ i, 0 < z i) (hs : ∀ i, 0 < s i)
    (hlt : alphaBoundaryMax z s dz ds < 1) :
    ∃ i, (z + alphaBoundaryMax z s dz ds • dz) i *
        (s + alphaBoundaryMax z s dz ds • ds) i = 0 := by
  rcases le_total (alphaPrimalMax z dz) (alphaDualMax s ds) with hpd | hdp
  · have heq : alphaBoundaryMax z s dz ds = alphaPrimalMax z dz := min_eq_left hpd
    obtain ⟨i, hi⟩ := exists_zero_at_sSup_of_lt_one hz (heq ▸ hlt)
    change z i + alphaPrimalMax z dz * dz i = 0 at hi
    exact ⟨i, by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq, hi, zero_mul]⟩
  · have heq : alphaBoundaryMax z s dz ds = alphaDualMax s ds := min_eq_right hdp
    obtain ⟨i, hi⟩ := exists_zero_at_sSup_of_lt_one hs (heq ▸ hlt)
    change s i + alphaDualMax s ds * ds i = 0 at hi
    exact ⟨i, by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq, hi, mul_zero]⟩

private lemma exists_pos_quad_nonneg (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ ∀ α ∈ Set.Icc (0 : ℝ) t, 0 ≤ a * α ^ 2 + b * α := by
  let t := min (1 / 2 : ℝ) (b / (2 * (|a| + 1)))
  refine ⟨t, lt_min (by norm_num) (div_pos hb (by positivity)), min_le_left _ _, fun α hα ↦ ?_⟩
  have h1 : α * |a| ≤ b / 2 := by
    have h2 := (le_div_iff₀ (show 0 < 2 * (|a| + 1) by positivity)).mp
      (hα.2.trans (min_le_right _ _))
    nlinarith [hα.1, abs_nonneg a]
  have hmid : 0 ≤ α * (b + α * a) := mul_nonneg hα.1 (by nlinarith [hα.1, neg_abs_le a])
  linarith [show a * α ^ 2 + b * α = α * (b + α * a) by ring]

private lemma coupled_step_identities (P : QuadraticMinMaxProblem n m p q)
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {sigma : ℝ} {dz : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds) (α : ℝ) :
    (∀ gammaUnder i,
      (z + α • dz) i * (s + α • ds) i -
          gammaUnder * dualityMeasure (z + α • dz) (s + α • ds) =
        (1 - α) * (z i * s i - gammaUnder * dualityMeasure z s) +
          α ^ 2 * (dz i * ds i - gammaUnder * ((dz ⬝ᵥ ds) / ((n + m : ℕ) : ℝ))) +
          α * sigma * (1 - gammaUnder) * ((z ⬝ᵥ s) / ((n + m : ℕ) : ℝ))) ∧
    (∀ gammaOver i,
      gammaOver * dualityMeasure (z + α • dz) (s + α • ds) -
          (z + α • dz) i * (s + α • ds) i =
        (1 - α) * (gammaOver * dualityMeasure z s - z i * s i) +
          α ^ 2 * (gammaOver * ((dz ⬝ᵥ ds) / ((n + m : ℕ) : ℝ)) - dz i * ds i) +
          α * sigma * (gammaOver - 1) * ((z ⬝ᵥ s) / ((n + m : ℕ) : ℝ))) ∧
    (∀ sigmaMax,
      (1 - (1 - sigmaMax) * α) * dualityMeasure z s -
          dualityMeasure (z + α • dz) (s + α • ds) =
        ((z ⬝ᵥ s) * (sigmaMax - sigma) * α - α ^ 2 * (dz ⬝ᵥ ds)) / ((n + m : ℕ) : ℝ)) ∧
    (∀ gammaD, 0 ≤ 1 - α →
      (z + α • dz) ⬝ᵥ (s + α • ds) -
          gammaD * Optimization.InteriorPoint.vecNorm
            (P.residualC (z + α • dz) (lam + α • dlam) (s + α • ds)) =
        (1 - α) * (z ⬝ᵥ s - gammaD * Optimization.InteriorPoint.vecNorm (P.residualC z lam s)) +
          α * sigma * (z ⬝ᵥ s) + α ^ 2 * (dz ⬝ᵥ ds)) ∧
    (∀ gammaP, 0 ≤ 1 - α →
      (z + α • dz) ⬝ᵥ (s + α • ds) -
          gammaP * Optimization.InteriorPoint.vecNorm (P.residualB (z + α • dz)) =
        (1 - α) * (z ⬝ᵥ s - gammaP * Optimization.InteriorPoint.vecNorm (P.residualB z)) +
          α * sigma * (z ⬝ᵥ s) + α ^ 2 * (dz ⬝ᵥ ds)) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hcomp := fun i ↦ P.compl_prod_step hstep α i
  have hmu := P.dualityMeasure_step hstep α
  have hdot := P.dotProduct_step hstep α
  have hmudiv : dualityMeasure z s = (z ⬝ᵥ s) / ((n + m : ℕ) : ℝ) := dualityMeasure_eq_div z s
  refine ⟨fun gU i ↦ ?_, fun gO i ↦ ?_, fun sM ↦ ?_, fun gD h1α ↦ ?_, fun gP h1α ↦ ?_⟩
  · rw [hcomp i, hmu, hmudiv]; ring
  · rw [hcomp i, hmu, hmudiv]; ring
  · rw [hmu, hmudiv]; ring
  · rw [P.residualC_step hstep α, Optimization.InteriorPoint.vecNorm_smul,
      abs_of_nonneg h1α, hdot]; ring
  · rw [P.residualB_step hstep α, Optimization.InteriorPoint.vecNorm_smul,
      abs_of_nonneg h1α, hdot]; ring

private lemma continuous_nonneg_at_sSup {S : Set ℝ} (hS : S.Nonempty) (hBdd : BddAbove S)
    {g : ℝ → ℝ} (hg : Continuous g) (hge : ∀ α ∈ S, 0 ≤ g α) : 0 ≤ g (sSup S) := by
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg.continuousAt (-(g (sSup S)))
    (neg_pos.mpr hlt)
  obtain ⟨α, hαS, hα_gt⟩ := exists_lt_of_lt_csSup hS (sub_lt_self (sSup S) hδ_pos)
  have hdist : dist α (sSup S) < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hBdd hαS))]; linarith
  have hg_lt := hδ hdist; rw [Real.dist_eq, abs_lt] at hg_lt; linarith [hge α hαS]

private lemma coupled_boundary_contradiction (P : QuadraticMinMaxProblem n m p q)
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {dz : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    {gammaUnder gammaP gammaD α : ℝ} (hgU : 0 < gammaUnder) (hgP : 0 < gammaP) (hgD : 0 < gammaD)
    (hz_nn : ∀ i, 0 ≤ (z + α • dz) i) (hs_nn : ∀ i, 0 ≤ (s + α • ds) i)
    (hl : ∃ l, (z + α • dz) l * (s + α • ds) l = 0)
    (hf : ∀ l, 0 ≤ (z + α • dz) l * (s + α • ds) l -
      gammaUnder * dualityMeasure (z + α • dz) (s + α • ds))
    (hgd : 0 ≤ (z + α • dz) ⬝ᵥ (s + α • ds) -
      gammaD * Optimization.InteriorPoint.vecNorm
        (P.residualC (z + α • dz) (lam + α • dlam) (s + α • ds)))
    (hgp : 0 ≤ (z + α • dz) ⬝ᵥ (s + α • ds) -
      gammaP * Optimization.InteriorPoint.vecNorm (P.residualB (z + α • dz))) :
    P.ipmHatF (z + α • dz) (lam + α • dlam) (s + α • ds) = 0 := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  obtain ⟨l, hl0⟩ := hl
  have hfl := hf l; rw [hl0, zero_sub] at hfl
  have hmu_eq : dualityMeasure (z + α • dz) (s + α • ds) = 0 := by
    nlinarith [dualityMeasure_nonneg hz_nn hs_nn]
  have hdot_eq : (z + α • dz) ⬝ᵥ (s + α • ds) = 0 := by
    rw [dualityMeasure_eq_div] at hmu_eq
    have hnm : ((n + m : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt P.p_lt_n) (Nat.le_add_right n m)).ne'
    exact (div_eq_zero_iff.mp hmu_eq).resolve_right hnm
  have hprod0 : ∀ i, (z + α • dz) i * (s + α • ds) i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hz_nn k) (hs_nn k)).mp
      hdot_eq i (Finset.mem_univ i)
  have hrc0 : P.residualC (z + α • dz) (lam + α • dlam) (s + α • ds) = 0 := by
    rw [hdot_eq, zero_sub] at hgd
    exact Optimization.InteriorPoint.vecNorm_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith) hgD) (Optimization.InteriorPoint.vecNorm_nonneg _))
  have hrb0 : P.residualB (z + α • dz) = 0 := by
    rw [hdot_eq, zero_sub] at hgp
    exact Optimization.InteriorPoint.vecNorm_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith) hgP) (Optimization.InteriorPoint.vecNorm_nonneg _))
  ext (i | j | i)
  · have hi := congrFun hrc0 i
    simp only [ipmHatF_def, Sum.elim_inl, Pi.zero_apply]
    simp only [residualC_def, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi ⊢; linarith
  · simpa [ipmHatF_def, residualB_def] using congrFun hrb0 j
  · simpa [ipmHatF_def, Pi.mul_apply] using hprod0 i

variable (P : QuadraticMinMaxProblem n m p q)

/-- **Theorem 3.11 (`th:IPM_well_definitness`)**: from any point `(z, λ, s)` in the coupled
neighborhood `𝒩(γ̄, γ̲, γ_p, γ_d)` with `zᵀ s > 0` and `0 < σ < σMax`, if the boundary point
at `α* = min α_p* α_d*` does not solve `\hat{F} = 0`, then there exists `0 < αHat < α*` such
that `InCoupledNbhd` and `IsArmijoStep` hold for all `α ∈ [0, αHat]`. -/
theorem coupledStep_well_defined_of_sigma_lt {gammaOver gammaUnder gammaP gammaD sigma sigmaMax : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {dz : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hNbhd : P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD z lam s)
    (hzs_pos : 0 < z ⬝ᵥ s) (hgU0 : 0 < gammaUnder) (hgU1 : gammaUnder < 1) (hgO1 : 1 < gammaOver)
    (hgP : 0 < gammaP) (hgD : 0 < gammaD) (hσ0 : 0 < sigma) (hσMax : sigma < sigmaMax)
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds)
    (hNotSol : let αStar := alphaBoundaryMax z s dz ds
      P.ipmHatF (z + αStar • dz) (lam + αStar • dlam) (s + αStar • ds) ≠ 0) :
    ∃ αHat, 0 < αHat ∧ αHat < alphaBoundaryMax z s dz ds ∧
      ∀ α ∈ Set.Icc 0 αHat,
        P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD
          (z + α • dz) (lam + α • dlam) (s + α • ds) ∧
        IsArmijoStep sigmaMax z s dz ds α := by
  classical
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt P.p_lt_n) (Nat.le_add_right n m))
  have hNbhd' := P.inCoupledNbhd_iff.mp hNbhd
  have hid := P.coupled_step_identities hstep
  have hf_ex : ∀ i, ∃ ti : ℝ, 0 < ti ∧ ti ≤ 1 / 2 ∧ ∀ α ∈ Set.Icc 0 ti,
      gammaUnder * dualityMeasure (z + α • dz) (s + α • ds) ≤
        (z + α • dz) i * (s + α • ds) i := fun i ↦ by
    obtain ⟨ti, hp, hh, ht⟩ := exists_pos_quad_nonneg
      (dz i * ds i - gammaUnder * ((dz ⬝ᵥ ds) / ((n + m : ℕ) : ℝ)))
      (show 0 < sigma * (1 - gammaUnder) * ((z ⬝ᵥ s) / ((n + m : ℕ) : ℝ)) by
        have := sub_pos.mpr hgU1; positivity)
    exact ⟨ti, hp, hh, fun α hα ↦ by
      have h0 := mul_nonneg (show (0 : ℝ) ≤ 1 - α by linarith [hα.2])
        (sub_nonneg.mpr (hNbhd'.2.2.1 i).1)
      linarith [ht α hα, (hid α).1 gammaUnder i]⟩
  choose tUnder htU_pos _ htU using hf_ex
  have hfbar_ex : ∀ i, ∃ ti : ℝ, 0 < ti ∧ ti ≤ 1 / 2 ∧ ∀ α ∈ Set.Icc 0 ti,
      (z + α • dz) i * (s + α • ds) i ≤
        gammaOver * dualityMeasure (z + α • dz) (s + α • ds) := fun i ↦ by
    obtain ⟨ti, hp, hh, ht⟩ := exists_pos_quad_nonneg
      (gammaOver * ((dz ⬝ᵥ ds) / ((n + m : ℕ) : ℝ)) - dz i * ds i)
      (show 0 < sigma * (gammaOver - 1) * ((z ⬝ᵥ s) / ((n + m : ℕ) : ℝ)) by
        have := sub_pos.mpr hgO1; positivity)
    exact ⟨ti, hp, hh, fun α hα ↦ by
      have h0 := mul_nonneg (show (0 : ℝ) ≤ 1 - α by linarith [hα.2])
        (sub_nonneg.mpr (hNbhd'.2.2.1 i).2)
      linarith [ht α hα, (hid α).2.1 gammaOver i]⟩
  choose tOver htO_pos _ htO using hfbar_ex
  obtain ⟨th, hth_pos, _, hth⟩ :=
    exists_pos_quad_nonneg (-(dz ⬝ᵥ ds)) (mul_pos hzs_pos (sub_pos.mpr hσMax))
  obtain ⟨tgd, htgd_pos, _, htgd⟩ := exists_pos_quad_nonneg (dz ⬝ᵥ ds) (mul_pos hσ0 hzs_pos)
  let αHat : ℝ := min (Finset.univ.inf' Finset.univ_nonempty tUnder)
    (min (Finset.univ.inf' Finset.univ_nonempty tOver) (min th (min tgd (1 / 2))))
  have hαHat_pos : 0 < αHat := lt_min (by rw [Finset.lt_inf'_iff]; exact fun i _ ↦ htU_pos i)
    (lt_min (by rw [Finset.lt_inf'_iff]; exact fun i _ ↦ htO_pos i)
      (lt_min hth_pos (lt_min htgd_pos (by norm_num))))
  have hαHat_half : αHat ≤ 1 / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h_ineq : ∀ α ∈ Set.Icc 0 αHat,
      (∀ i, gammaUnder * dualityMeasure (z + α • dz) (s + α • ds) ≤
          (z + α • dz) i * (s + α • ds) i ∧
        (z + α • dz) i * (s + α • ds) i ≤
          gammaOver * dualityMeasure (z + α • dz) (s + α • ds)) ∧
      gammaP * Optimization.InteriorPoint.vecNorm (P.residualB (z + α • dz)) ≤
        (z + α • dz) ⬝ᵥ (s + α • ds) ∧
      gammaD * Optimization.InteriorPoint.vecNorm
          (P.residualC (z + α • dz) (lam + α • dlam) (s + α • ds)) ≤
        (z + α • dz) ⬝ᵥ (s + α • ds) ∧
      IsArmijoStep sigmaMax z s dz ds α := fun α hα ↦ by
    have h1α : 0 ≤ 1 - α := by linarith [hα.2, hαHat_half]
    have hq_gd := htgd α ⟨hα.1, hα.2.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))⟩
    have hq_h := hth α ⟨hα.1, hα.2.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))⟩
    have h0d := mul_nonneg h1α (sub_nonneg.mpr hNbhd'.2.2.2.2)
    have h0p := mul_nonneg h1α (sub_nonneg.mpr hNbhd'.2.2.2.1)
    refine ⟨fun i ↦ ⟨htU i α ⟨hα.1, hα.2.trans ((min_le_left _ _).trans
        (Finset.inf'_le _ (Finset.mem_univ i)))⟩,
      htO i α ⟨hα.1, hα.2.trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))))⟩⟩,
      by linarith [(hid α).2.2.2.2 gammaP h1α], by linarith [(hid α).2.2.2.1 gammaD h1α], ?_⟩
    rw [isArmijoStep_iff, ← sub_nonneg, (hid α).2.2.1 sigmaMax]
    exact div_nonneg (by linarith) hnm_pos.le
  have hαHat_lt : αHat < alphaBoundaryMax z s dz ds := by
    let αStar := alphaBoundaryMax z s dz ds
    by_contra hle; push Not at hle
    by_cases hlt1 : αStar < 1
    · obtain ⟨l, hl⟩ := exists_zero_prod_at_alphaBoundaryMax_of_lt_one hNbhd'.1 hNbhd'.2.1 hlt1
      have hAt := h_ineq αStar ⟨(alphaBoundaryMax_pos hNbhd'.1 hNbhd'.2.1).le, hle⟩
      have hnn := fun i ↦
        add_smul_nonneg_at_alphaBoundaryMax (dz := dz) (ds := ds) hNbhd'.1 hNbhd'.2.1 i
      exact hNotSol (P.coupled_boundary_contradiction hgU0 hgP hgD (fun i ↦ (hnn i).1)
        (fun i ↦ (hnn i).2) ⟨l, hl⟩ (fun i ↦ sub_nonneg.mpr (hAt.1 i).1)
        (sub_nonneg.mpr hAt.2.2.1) (sub_nonneg.mpr hAt.2.1))
    · linarith [hαHat_half, le_of_not_gt hlt1]
  refine ⟨αHat, hαHat_pos, hαHat_lt, fun α hα ↦ ?_⟩
  have hpos := fun i ↦
    add_smul_pos_of_lt_alphaBoundaryMax hNbhd'.1 hNbhd'.2.1 hα.1 (hα.2.trans_lt hαHat_lt) i
  have hAt := h_ineq α hα
  exact ⟨P.inCoupledNbhd_iff.mpr ⟨fun i ↦ (hpos i).1, fun i ↦ (hpos i).2, hAt.1, hAt.2.1,
    hAt.2.2.1⟩, hAt.2.2.2⟩

private lemma continuous_residualB_vecNorm (P : QuadraticMinMaxProblem n m p q)
    (z dz : Fin n ⊕ Fin m → ℝ) :
    Continuous fun α : ℝ ↦ Optimization.InteriorPoint.vecNorm (P.residualB (z + α • dz)) := by
  simp_rw [Optimization.InteriorPoint.vecNorm_def, dotProduct]
  refine (continuous_finsetSum Finset.univ fun j _ ↦ ?_).sqrt
  have hj : Continuous fun α : ℝ ↦ P.residualB (z + α • dz) j := by
    simp only [residualB_def, Pi.sub_apply, mulVec, dotProduct]
    exact (continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
      (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const
  exact hj.mul hj

private lemma continuous_residualC_vecNorm (P : QuadraticMinMaxProblem n m p q)
    (z dz : Fin n ⊕ Fin m → ℝ) (lam dlam : Fin p ⊕ Fin q → ℝ) (s ds : Fin n ⊕ Fin m → ℝ) :
    Continuous fun α : ℝ ↦ Optimization.InteriorPoint.vecNorm
      (P.residualC (z + α • dz) (lam + α • dlam) (s + α • ds)) := by
  simp_rw [Optimization.InteriorPoint.vecNorm_def, dotProduct]
  refine (continuous_finsetSum Finset.univ fun k _ ↦ ?_).sqrt
  have hk : Continuous fun α : ℝ ↦ P.residualC (z + α • dz) (lam + α • dlam) (s + α • ds) k := by
    simp only [residualC_def, Pi.sub_apply, Pi.add_apply, mulVec, dotProduct]
    refine (((continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
      (continuous_const.add (continuous_id.mul continuous_const))).add
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul
        (continuous_const.add (continuous_id.mul continuous_const)))).add
      continuous_const).sub (continuous_const.add (continuous_id.mul continuous_const))
  exact hk.mul hk

private lemma maxAlphaCoupled_le_alphaBoundaryMax {gammaOver gammaUnder gammaP gammaD sigmaMax : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    (dz : Fin n ⊕ Fin m → ℝ) (dlam : Fin p ⊕ Fin q → ℝ) (ds : Fin n ⊕ Fin m → ℝ)
    (hNbhd : P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD z lam s) :
    P.maxAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax z lam s dz dlam ds ≤
      alphaBoundaryMax z s dz ds :=
  csSup_le ⟨0, P.isAdmissibleAlphaCoupled_zero (sigmaMax := sigmaMax) dz dlam ds hNbhd⟩
    fun _ hα ↦ le_min
      (le_csSup (alphaRay_bddAbove z dz) ⟨hα.1, fun i ↦ by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          ((P.inCoupledNbhd_iff.mp hα.2.1).1 i).le⟩)
      (le_csSup (alphaRay_bddAbove s ds) ⟨hα.1, fun i ↦ by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          ((P.inCoupledNbhd_iff.mp hα.2.1).2.1 i).le⟩)

/-- Under the hypotheses of Theorem 3.11 (`coupledStep_well_defined_of_sigma_lt`), the maximal
stepsize `maxAlphaCoupled` is strictly positive and itself satisfies `IsAdmissibleAlphaCoupled`. -/
theorem isAdmissibleAlphaCoupled_maxAlphaCoupled_of_ne_zero
    {gammaOver gammaUnder gammaP gammaD sigma sigmaMax : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {dz : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hNbhd : P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD z lam s)
    (hzs_pos : 0 < z ⬝ᵥ s) (hgU0 : 0 < gammaUnder) (hgU1 : gammaUnder < 1) (hgO1 : 1 < gammaOver)
    (hgP : 0 < gammaP) (hgD : 0 < gammaD) (hσ0 : 0 < sigma) (hσMax : sigma < sigmaMax)
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds)
    (hNotSol : let αStar := alphaBoundaryMax z s dz ds
      P.ipmHatF (z + αStar • dz) (lam + αStar • dlam) (s + αStar • ds) ≠ 0) :
    let αMax := P.maxAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax z lam s dz dlam ds
    0 < αMax ∧ P.IsAdmissibleAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax
      z lam s dz dlam ds αMax := by
  intro αMax
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  let S := {α | P.IsAdmissibleAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax
    z lam s dz dlam ds α}
  have hS_ne : S.Nonempty := ⟨0, P.isAdmissibleAlphaCoupled_zero (sigmaMax := sigmaMax) dz dlam ds
    hNbhd⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ h ↦ h.1.2⟩
  obtain ⟨αHat, hαHat_pos, hαHat_lt, hαHat⟩ := P.coupledStep_well_defined_of_sigma_lt
    hNbhd hzs_pos hgU0 hgU1 hgO1 hgP hgD hσ0 hσMax hstep hNotSol
  have hαHat_mem : αHat ∈ S :=
    ⟨⟨hαHat_pos.le, hαHat_lt.le.trans (alphaBoundaryMax_le_one (s := s) (dz := dz) (ds := ds)
      (P.inCoupledNbhd_iff.mp hNbhd).1)⟩, hαHat αHat ⟨hαHat_pos.le, le_rfl⟩⟩
  have hαMax_pos : 0 < αMax := lt_of_lt_of_le hαHat_pos (le_csSup hS_bdd hαHat_mem)
  have hαMax_Icc : αMax ∈ Set.Icc 0 1 := P.maxAlphaCoupled_mem_Icc dz dlam ds hNbhd
  have hcont_prod : ∀ i, Continuous fun α : ℝ ↦ (z + α • dz) i * (s + α • ds) i := fun i ↦
    (continuous_const.add (continuous_id.mul continuous_const)).mul
      (continuous_const.add (continuous_id.mul continuous_const))
  have hcont_dot : Continuous fun α : ℝ ↦ (z + α • dz) ⬝ᵥ (s + α • ds) :=
    continuous_finsetSum Finset.univ fun i _ ↦ hcont_prod i
  have hcont_mu : Continuous fun α : ℝ ↦ dualityMeasure (z + α • dz) (s + α • ds) := by
    simp_rw [dualityMeasure_eq_div]; exact hcont_dot.div_const _
  have hU_at : ∀ i, gammaUnder * dualityMeasure (z + αMax • dz) (s + αMax • ds) ≤
      (z + αMax • dz) i * (s + αMax • ds) i := fun i ↦ sub_nonneg.mp
    (continuous_nonneg_at_sSup hS_ne hS_bdd ((hcont_prod i).sub (continuous_const.mul hcont_mu))
      fun α hα ↦ sub_nonneg.mpr ((P.inCoupledNbhd_iff.mp hα.2.1).2.2.1 i).1)
  have hO_at : ∀ i, (z + αMax • dz) i * (s + αMax • ds) i ≤
      gammaOver * dualityMeasure (z + αMax • dz) (s + αMax • ds) := fun i ↦ sub_nonneg.mp
    (continuous_nonneg_at_sSup hS_ne hS_bdd ((continuous_const.mul hcont_mu).sub (hcont_prod i))
      fun α hα ↦ sub_nonneg.mpr ((P.inCoupledNbhd_iff.mp hα.2.1).2.2.1 i).2)
  have hgp_at : gammaP * Optimization.InteriorPoint.vecNorm (P.residualB (z + αMax • dz)) ≤
      (z + αMax • dz) ⬝ᵥ (s + αMax • ds) := sub_nonneg.mp (continuous_nonneg_at_sSup hS_ne hS_bdd
    (hcont_dot.sub (continuous_const.mul (P.continuous_residualB_vecNorm z dz)))
    fun α hα ↦ sub_nonneg.mpr (P.inCoupledNbhd_iff.mp hα.2.1).2.2.2.1)
  have hgd_at : gammaD * Optimization.InteriorPoint.vecNorm
        (P.residualC (z + αMax • dz) (lam + αMax • dlam) (s + αMax • ds)) ≤
      (z + αMax • dz) ⬝ᵥ (s + αMax • ds) := sub_nonneg.mp (continuous_nonneg_at_sSup hS_ne hS_bdd
    (hcont_dot.sub (continuous_const.mul (P.continuous_residualC_vecNorm z dz lam dlam s ds)))
    fun α hα ↦ sub_nonneg.mpr (P.inCoupledNbhd_iff.mp hα.2.1).2.2.2.2)
  have harm_at : IsArmijoStep sigmaMax z s dz ds αMax := by
    rw [isArmijoStep_iff, ← sub_nonneg]
    exact continuous_nonneg_at_sSup hS_ne hS_bdd
      (((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const).sub
        hcont_mu) fun α hα ↦ sub_nonneg.mpr hα.2.2
  have hNbhd' := P.inCoupledNbhd_iff.mp hNbhd
  have hpos_at : ∀ i, 0 < (z + αMax • dz) i ∧ 0 < (s + αMax • ds) i := by
    rcases eq_or_lt_of_le (P.maxAlphaCoupled_le_alphaBoundaryMax (sigmaMax := sigmaMax)
        dz dlam ds hNbhd) with heq | hlt
    · change αMax = alphaBoundaryMax z s dz ds at heq
      have hnn := fun i ↦
        add_smul_nonneg_at_alphaBoundaryMax (dz := dz) (ds := ds) hNbhd'.1 hNbhd'.2.1 i
      by_contra hnot; obtain ⟨l, hl⟩ := not_forall.mp hnot
      have hl0 : (z + alphaBoundaryMax z s dz ds • dz) l *
          (s + alphaBoundaryMax z s dz ds • ds) l = 0 := by
        rcases not_and_or.mp hl with hlz | hls
        · rw [heq] at hlz; rw [le_antisymm (not_lt.mp hlz) (hnn l).1, zero_mul]
        · rw [heq] at hls; rw [le_antisymm (not_lt.mp hls) (hnn l).2, mul_zero]
      rw [heq] at hU_at hgd_at hgp_at
      exact hNotSol (P.coupled_boundary_contradiction hgU0 hgP hgD (fun i ↦ (hnn i).1)
        (fun i ↦ (hnn i).2) ⟨l, hl0⟩ (fun i ↦ sub_nonneg.mpr (hU_at i))
        (sub_nonneg.mpr hgd_at) (sub_nonneg.mpr hgp_at))
    · change αMax < alphaBoundaryMax z s dz ds at hlt
      exact fun i ↦ add_smul_pos_of_lt_alphaBoundaryMax hNbhd'.1 hNbhd'.2.1 hαMax_Icc.1 hlt i
  exact ⟨hαMax_pos, hαMax_Icc, P.inCoupledNbhd_iff.mpr
    ⟨fun i ↦ (hpos_at i).1, fun i ↦ (hpos_at i).2, fun i ↦ ⟨hU_at i, hO_at i⟩,
      hgp_at, hgd_at⟩, harm_at⟩

/-- Concrete `2 × 2` (`A_I ≠ 0`) counterexample showing that allowing `σ = σMax` in Theorem 3.11
permits `dz ⬝ᵥ ds > 0`, which forces `IsArmijoStep` to fail for every `α > 0`. -/
theorem coupledWellDef_sigmaMax_counterexample :
    ∃ (P : QuadraticMinMaxProblem 2 2 1 1)
      (z dz s ds : Fin 2 ⊕ Fin 2 → ℝ) (lam dlam : Fin 1 ⊕ Fin 1 → ℝ)
      (gammaOver gammaUnder gammaP gammaD sigmaMax : ℝ),
      0 < gammaUnder ∧ gammaUnder < 1 ∧ 1 < gammaOver ∧ 0 < gammaP ∧ 0 < gammaD ∧
      0 < sigmaMax ∧ sigmaMax < 1 ∧
      P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD z lam s ∧
      0 < z ⬝ᵥ s ∧ P.IsIPMNewtonStep z lam s sigmaMax dz dlam ds ∧
      0 < dz ⬝ᵥ ds ∧
      P.ipmHatF (z + alphaBoundaryMax z s dz ds • dz) (lam + alphaBoundaryMax z s dz ds • dlam)
        (s + alphaBoundaryMax z s dz ds • ds) ≠ 0 ∧
      ∀ α > 0, ¬ IsArmijoStep sigmaMax z s dz ds α := by
  have hQ11 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ 1) by simp]
    exact Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ zero_le_one
  let AO : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let AI : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0
  let BI : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then 1 else 0
  let cx : Fin 2 → ℝ := fun _ ↦ 1 / 4; let cy : Fin 2 → ℝ := fun _ ↦ -1 / 4
  have hnonempty : ∀ x : Fin 2 → ℝ, (AO *ᵥ x = (fun _ ↦ 1) ∧ ∀ i, 0 ≤ x i) →
      ∃ y : Fin 2 → ℝ, (AI *ᵥ x + BI *ᵥ y = (fun _ ↦ 1) ∧ ∀ j, 0 ≤ y j) ∧
        ∀ y' : Fin 2 → ℝ, (AI *ᵥ x + BI *ᵥ y' = (fun _ ↦ 1) ∧ ∀ j, 0 ≤ y' j) →
          (1 / 2 : ℝ) * (x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x)) +
              x ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y') -
              (1 / 2 : ℝ) * (y' ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y')) +
              cx ⬝ᵥ x + cy ⬝ᵥ y' ≤
            (1 / 2 : ℝ) * (x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x)) +
              x ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) -
              (1 / 2 : ℝ) * (y ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y)) +
              cx ⬝ᵥ x + cy ⬝ᵥ y := by
    rintro x ⟨hxEq, hxnn⟩
    have hxsum : x 0 + x 1 = 1 := by
      simpa [AO, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxEq 0
    have hx0_le : x 0 ≤ 1 := by linarith [hxnn 1]
    refine ⟨fun j : Fin 2 ↦ if j.1 = 0 then 1 - x 0 else 0, ⟨funext fun i ↦ ?_, fun j ↦ ?_⟩,
        fun y' hy' ↦ ?_⟩
    · fin_cases i; simp [AI, BI, mulVec, dotProduct]
    · fin_cases j <;> simp [hx0_le]
    · have hy0' : y' 0 = 1 - x 0 := by
        have h0 := congrFun hy'.1 0; simp [AI, BI, mulVec, dotProduct] at h0; linarith
      simp [dotProduct, Fin.sum_univ_two, cy, hy0']; nlinarith [hy'.2 1, sq_nonneg (y' 1)]
  let P : QuadraticMinMaxProblem 2 2 1 1 :=
    { Q11 := 1, Q22 := 1, Q12 := 0, cx := cx, cy := cy, AO := AO, bO := fun _ ↦ 1,
      AI := AI, BI := BI, bI := fun _ ↦ 1, Q11_posSemidef := hQ11, Q22_posSemidef := hQ11,
      p_lt_n := by decide, q_lt_m := by decide, nonempty_S := hnonempty }
  let z : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ 1; let s : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ 1
  let dz : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ -1 / 2; let ds : Fin 2 ⊕ Fin 2 → ℝ := fun _ ↦ -1 / 4
  let lam : Fin 1 ⊕ Fin 1 → ℝ := 0; let dlam : Fin 1 ⊕ Fin 1 → ℝ := 0
  have hz_e : z = Sum.elim (fun _ ↦ 1) (fun _ ↦ 1) := by ext (i | j) <;> rfl
  have hdz_e : dz = Sum.elim (fun _ ↦ -1 / 2) (fun _ ↦ -1 / 2) := by ext (i | j) <;> rfl
  have hds_e : ds = Sum.elim (fun _ ↦ -1 / 4) (fun _ ↦ -1 / 4) := by ext (i | j) <;> rfl
  have hlam_e : lam = Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) := by ext (i | j) <;> rfl
  have hdlam_e : dlam = Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) := by ext (i | j) <;> rfl
  have hzs : z ⬝ᵥ s = 4 := by simp [z, s, dotProduct]
  have hmu : dualityMeasure z s = 1 := by rw [dualityMeasure_eq_div, hzs]; norm_num
  have hrb : P.residualB z = fun _ ↦ 1 := by
    rw [residualB_def, hz_e, P.jointA_def, P.jointB_def, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero]
    ext (i | j)
    · simp [P, AO, mulVec, dotProduct]; norm_num
    · simp [P, AI, BI, mulVec, dotProduct]
  have hrc : P.residualC z lam s = fun _ ↦ 1 / 4 := by
    rw [residualC_def, hz_e, hlam_e, show s = Sum.elim (fun _ ↦ 1) (fun _ ↦ 1) from hz_e,
      P.hatQ_def, P.hatAT_def, P.hatC_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
    ext (i | j) <;> simp [P, cx, cy]; norm_num
  have hNbhd : P.InCoupledNbhd 2 (1 / 2) 1 1 z lam s := by
    rw [P.inCoupledNbhd_iff, hmu, hzs, hrb, hrc]
    refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ by simp [z, s]; norm_num, ?_, ?_⟩
    · rw [one_mul]; refine le_of_sq_le_sq ?_ (by norm_num)
      rw [Optimization.InteriorPoint.vecNorm_sq]; simp [dotProduct]; norm_num
    · rw [one_mul]; refine le_of_sq_le_sq ?_ (by norm_num)
      rw [Optimization.InteriorPoint.vecNorm_sq]; simp [dotProduct]; norm_num
  have hstep : P.IsIPMNewtonStep z lam s (1 / 4) dz dlam ds := by
    rw [P.isIPMNewtonStep_iff, hrb, hrc, hmu]
    refine ⟨?_, ?_, fun i ↦ by simp [z, s, dz, ds]; norm_num⟩
    · rw [hdz_e, hdlam_e, hds_e, P.hatQ_def, P.hatAT_def, Matrix.fromBlocks_mulVec,
        Matrix.fromBlocks_mulVec]
      ext (i | j) <;> (simp [P]; norm_num)
    · rw [hdz_e, P.jointA_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero]
      ext (i | j)
      · simp [P, AO, mulVec, dotProduct]; norm_num
      · simp [P, AI, BI, mulVec, dotProduct]
  have hdzds : dz ⬝ᵥ ds = 1 / 2 := by simp [dz, ds, dotProduct]; norm_num
  have hαStar : alphaBoundaryMax z s dz ds = 1 := by
    have hp1 : alphaPrimalMax z dz = 1 := le_antisymm
      (alphaRay_sSup_mem z dz (fun _ ↦ zero_lt_one)).1.2
      (le_csSup (alphaRay_bddAbove z dz) ⟨⟨zero_le_one, le_rfl⟩, fun _ ↦ by simp [z, dz]; norm_num⟩)
    have hd1 : alphaDualMax s ds = 1 := le_antisymm
      (alphaRay_sSup_mem s ds (fun _ ↦ zero_lt_one)).1.2
      (le_csSup (alphaRay_bddAbove s ds) ⟨⟨zero_le_one, le_rfl⟩, fun _ ↦ by simp [s, ds]; norm_num⟩)
    rw [alphaBoundaryMax, hp1, hd1, min_self]
  have hNotSol : P.ipmHatF (z + alphaBoundaryMax z s dz ds • dz)
      (lam + alphaBoundaryMax z s dz ds • dlam) (s + alphaBoundaryMax z s dz ds • ds) ≠ 0 := by
    intro h0; have hcomp := congrFun h0 (Sum.inr (Sum.inr (Sum.inl 0)))
    simp only [ipmHatF_def, hαStar, one_smul, Pi.zero_apply, z, s, dz, ds] at hcomp
    norm_num at hcomp
  refine ⟨P, z, dz, s, ds, lam, dlam, 2, 1 / 2, 1, 1, 1 / 4, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hNbhd, by rw [hzs]; norm_num,
    hstep, by rw [hdzds]; norm_num, hNotSol, fun α hα harm ↦ ?_⟩
  rw [isArmijoStep_iff, P.dualityMeasure_step hstep α, hmu, hdzds] at harm
  have : 0 < α ^ 2 * ((1 / 2 : ℝ) / ((2 + 2 : ℕ) : ℝ)) := by positivity
  linarith

end CoupledWellDefinedness

/-! ### 3. Bounded Newton RHS and Local Convergence for `A_I ≠ 0` (Corollary 3.12 & Theorem 3.13) -/

section LocalConvergenceCoupled

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

private lemma vecNorm_le_div_sqrt_mul_dotProduct [Nonempty (Fin n ⊕ Fin m)] {c : ℝ} (hc : 0 ≤ c)
    {z s f : Fin n ⊕ Fin m → ℝ} (hμ : 0 ≤ dualityMeasure z s)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ c * dualityMeasure z s) :
    Optimization.InteriorPoint.vecNorm f ≤ (c / Real.sqrt ((n + m : ℕ) : ℝ)) * (z ⬝ᵥ s) := by
  have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by
    have : 0 < Fintype.card (Fin n ⊕ Fin m) := Fintype.card_pos
    simpa [Fintype.card_sum] using (Nat.cast_pos.mpr this)
  have hzs_nn : 0 ≤ z ⬝ᵥ s := calc
    0 ≤ dualityMeasure z s * ((n + m : ℕ) : ℝ) := mul_nonneg hμ hnm_pos.le
    _ = z ⬝ᵥ s := by rw [dualityMeasure_eq_div]; field_simp
  refine le_of_sq_le_sq ?_ (mul_nonneg (div_nonneg hc (Real.sqrt_nonneg _)) hzs_nn)
  rw [Optimization.InteriorPoint.vecNorm_sq, dotProduct]
  calc ∑ i, f i * f i ≤ ∑ _i : Fin n ⊕ Fin m, (c * dualityMeasure z s) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by rw [← sq]; exact pow_le_pow_left₀ (hf i).1 (hf i).2 2
    _ = ((n + m : ℕ) : ℝ) * (c * dualityMeasure z s) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, nsmul_eq_mul]
    _ = ((c / Real.sqrt ((n + m : ℕ) : ℝ)) * (z ⬝ᵥ s)) ^ 2 := by
        simp only [dualityMeasure_eq_div, mul_pow, div_pow, Real.sq_sqrt hnm_pos.le]; field_simp

private lemma norm_ipmVec_le_sum_vecNorm (w : IPMVec n m p q) :
    ‖w‖ ≤ Optimization.InteriorPoint.vecNorm (ipmZ w) +
      Optimization.InteriorPoint.vecNorm (ipmLam w) +
      Optimization.InteriorPoint.vecNorm (ipmS w) := by
  have hz := Optimization.InteriorPoint.vecNorm_nonneg (ipmZ w)
  have hl := Optimization.InteriorPoint.vecNorm_nonneg (ipmLam w)
  have hs := Optimization.InteriorPoint.vecNorm_nonneg (ipmS w)
  refine le_of_sq_le_sq ?_ (by linarith)
  have hz2 := Optimization.InteriorPoint.vecNorm_sq (ipmZ w)
  have hl2 := Optimization.InteriorPoint.vecNorm_sq (ipmLam w)
  have hs2 := Optimization.InteriorPoint.vecNorm_sq (ipmS w)
  simp only [dotProduct, ← sq] at hz2 hl2 hs2
  rw [norm_sq_ipmVec, ← hz2, ← hl2, ← hs2]
  nlinarith

private lemma quad_nonneg_of_bound {a b c d α αMax : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : |b| ≤ d)
    (hα0 : 0 ≤ α) (hα : α ≤ αMax) (hc : αMax * d ≤ c) : 0 ≤ a + α ^ 2 * b + α * c := by
  have h1 : -(α ^ 2 * d) ≤ α ^ 2 * b :=
    (mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (sq_nonneg α)).trans_eq' (by ring)
  have h2 : α ^ 2 * d ≤ α * c :=
    calc α ^ 2 * d = α * (α * d) := by ring
      _ ≤ α * (αMax * d) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα hd) hα0
      _ ≤ α * c := mul_le_mul_of_nonneg_left hc hα0
  linarith

/-- **Corollary 3.12 (`rem:uniform_boundedness_rhs`)**: along iterates in
`𝒩(γ̄, γ̲, γ_p, γ_d)` with `(z^k)ᵀ s^k ≤ (z⁰)ᵀ s⁰`, the residuals `r_b^k`, `r_c^k`,
`S^k Z^k e - σ_k μ_k e`, and the joint Newton RHS `H(v^k, σ_k μ_k)` are uniformly bounded. -/
theorem uniformBoundedness_coupled_newtonRhs
    {gammaOver gammaUnder gammaP gammaD sigmaMax : ℝ}
    (hgO : 0 ≤ gammaOver) (hgP : 0 < gammaP) (hgD : 0 < gammaD)
    {zSeq : ℕ → Fin n ⊕ Fin m → ℝ} {lamSeq : ℕ → Fin p ⊕ Fin q → ℝ}
    {sSeq : ℕ → Fin n ⊕ Fin m → ℝ} {sigmaSeq : ℕ → ℝ}
    (hNbhd : ∀ k, P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD
      (zSeq k) (lamSeq k) (sSeq k))
    (hσ0 : ∀ k, 0 ≤ sigmaSeq k) (hσMax : ∀ k, sigmaSeq k ≤ sigmaMax)
    (hMono : ∀ k, zSeq k ⬝ᵥ sSeq k ≤ zSeq 0 ⬝ᵥ sSeq 0) (k : ℕ) :
    Optimization.InteriorPoint.vecNorm (P.residualB (zSeq k)) ≤
        (zSeq 0 ⬝ᵥ sSeq 0) / gammaP ∧
      Optimization.InteriorPoint.vecNorm (P.residualC (zSeq k) (lamSeq k) (sSeq k)) ≤
        (zSeq 0 ⬝ᵥ sSeq 0) / gammaD ∧
      Optimization.InteriorPoint.vecNorm
          (fun i ↦ zSeq k i * sSeq k i - sigmaSeq k * dualityMeasure (zSeq k) (sSeq k)) ≤
        ((gammaOver + sigmaSeq k) / Real.sqrt ((n + m : ℕ) : ℝ)) * (zSeq 0 ⬝ᵥ sSeq 0) ∧
      ‖P.ipmH (packIPM (zSeq k) (lamSeq k) (sSeq k))
          (sigmaSeq k * dualityMeasure (zSeq k) (sSeq k))‖ ≤
        (1 / gammaP + 1 / gammaD + (gammaOver + sigmaMax) / Real.sqrt ((n + m : ℕ) : ℝ)) *
          (zSeq 0 ⬝ᵥ sSeq 0) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hNb := P.inCoupledNbhd_iff.mp (hNbhd k)
  have hμk_nn : 0 ≤ dualityMeasure (zSeq k) (sSeq k) :=
    dualityMeasure_nonneg (fun i ↦ (hNb.1 i).le) (fun i ↦ (hNb.2.1 i).le)
  have hrb : Optimization.InteriorPoint.vecNorm (P.residualB (zSeq k)) ≤
      (zSeq 0 ⬝ᵥ sSeq 0) / gammaP := (le_div_iff₀ hgP).mpr (by linarith [hNb.2.2.2.1, hMono k])
  have hrc : Optimization.InteriorPoint.vecNorm (P.residualC (zSeq k) (lamSeq k) (sSeq k)) ≤
      (zSeq 0 ⬝ᵥ sSeq 0) / gammaD := (le_div_iff₀ hgD).mpr (by linarith [hNb.2.2.2.2, hMono k])
  have hzs_le := vecNorm_le_div_sqrt_mul_dotProduct hgO hμk_nn (f := fun i ↦ zSeq k i * sSeq k i)
    fun i ↦ ⟨mul_nonneg (hNb.1 i).le (hNb.2.1 i).le, (hNb.2.2.1 i).2⟩
  have hsm_le := vecNorm_le_div_sqrt_mul_dotProduct (hσ0 k) hμk_nn
    (f := fun _ : Fin n ⊕ Fin m ↦ sigmaSeq k * dualityMeasure (zSeq k) (sSeq k))
    fun _ ↦ ⟨mul_nonneg (hσ0 k) hμk_nn, le_rfl⟩
  have hsz_le : Optimization.InteriorPoint.vecNorm
      (fun i ↦ zSeq k i * sSeq k i - sigmaSeq k * dualityMeasure (zSeq k) (sSeq k)) ≤
      ((gammaOver + sigmaSeq k) / Real.sqrt ((n + m : ℕ) : ℝ)) * (zSeq 0 ⬝ᵥ sSeq 0) := by
    have htri := Optimization.InteriorPoint.vecNorm_add_le (fun i ↦ zSeq k i * sSeq k i)
      (-(fun _ : Fin n ⊕ Fin m ↦ sigmaSeq k * dualityMeasure (zSeq k) (sSeq k)))
    have heq : (fun i ↦ zSeq k i * sSeq k i) +
        -(fun _ : Fin n ⊕ Fin m ↦ sigmaSeq k * dualityMeasure (zSeq k) (sSeq k)) =
        (fun i ↦ zSeq k i * sSeq k i - sigmaSeq k * dualityMeasure (zSeq k) (sSeq k)) := by
      ext i; simp [sub_eq_add_neg]
    rw [heq, Optimization.InteriorPoint.vecNorm_neg] at htri
    have h1 : Optimization.InteriorPoint.vecNorm
        (fun i ↦ zSeq k i * sSeq k i - sigmaSeq k * dualityMeasure (zSeq k) (sSeq k)) ≤
        ((gammaOver + sigmaSeq k) / Real.sqrt ((n + m : ℕ) : ℝ)) * (zSeq k ⬝ᵥ sSeq k) := by
      linarith [show (gammaOver / Real.sqrt ((n + m : ℕ) : ℝ)) * (zSeq k ⬝ᵥ sSeq k) +
        (sigmaSeq k / Real.sqrt ((n + m : ℕ) : ℝ)) * (zSeq k ⬝ᵥ sSeq k) =
        ((gammaOver + sigmaSeq k) / Real.sqrt ((n + m : ℕ) : ℝ)) * (zSeq k ⬝ᵥ sSeq k) from by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left (hMono k)
      (div_nonneg (add_nonneg hgO (hσ0 k)) (Real.sqrt_nonneg _)))
  let w := P.ipmH (packIPM (zSeq k) (lamSeq k) (sSeq k))
    (sigmaSeq k * dualityMeasure (zSeq k) (sSeq k))
  have hw_z : ipmZ w = P.residualC (zSeq k) (lamSeq k) (sSeq k) := by
    rw [ipmZ_ipmH, ipmZ_packIPM, ipmLam_packIPM, ipmS_packIPM, residualC_def]; abel
  have hw_l : ipmLam w = P.residualB (zSeq k) := by rw [ipmLam_ipmH, ipmZ_packIPM, residualB_def]
  have hw_s : ipmS w =
      fun i ↦ zSeq k i * sSeq k i - sigmaSeq k * dualityMeasure (zSeq k) (sSeq k) := by
    ext i; simp [w, ipmS_ipmH]
  have hw_norm := norm_ipmVec_le_sum_vecNorm w
  rw [hw_z, hw_l, hw_s] at hw_norm
  have hzs0_nn : 0 ≤ zSeq 0 ⬝ᵥ sSeq 0 := Finset.sum_nonneg fun i _ ↦
    mul_nonneg ((P.inCoupledNbhd_iff.mp (hNbhd 0)).1 i).le
      ((P.inCoupledNbhd_iff.mp (hNbhd 0)).2.1 i).le
  have hσ_le_term : ((gammaOver + sigmaSeq k) / Real.sqrt ((n + m : ℕ) : ℝ)) * (zSeq 0 ⬝ᵥ sSeq 0) ≤
      ((gammaOver + sigmaMax) / Real.sqrt ((n + m : ℕ) : ℝ)) * (zSeq 0 ⬝ᵥ sSeq 0) := by
    gcongr; exact hσMax k
  refine ⟨hrb, hrc, hsz_le, ?_⟩
  linarith [show (zSeq 0 ⬝ᵥ sSeq 0) / gammaP + (zSeq 0 ⬝ᵥ sSeq 0) / gammaD +
    ((gammaOver + sigmaMax) / Real.sqrt ((n + m : ℕ) : ℝ)) * (zSeq 0 ⬝ᵥ sSeq 0) =
    (1 / gammaP + 1 / gammaD + (gammaOver + sigmaMax) / Real.sqrt ((n + m : ℕ) : ℝ)) *
      (zSeq 0 ⬝ᵥ sSeq 0) from by ring]

/-- **Theorem 3.13, Claim 1**: along iterates remaining in `closedBall v* δ₁ ∩ 𝒩(γ̄, γ̲, γ_p, γ_d)`
with `(z^k)ᵀ s^k ≤ (z⁰)ᵀ s⁰` and `σ_k ≤ σ_max`, the Newton directions `Δv^k = (Δz^k, Δλ^k, Δs^k)`
are uniformly bounded by `C₁`. -/
theorem coupled_newtonStep_uniformBound {vStar : IPMVec n m p q}
    {δ₁ K gammaOver gammaUnder gammaP gammaD sigmaMax : ℝ}
    (hK : 0 < K) (hgO : 0 ≤ gammaOver) (hgP : 0 < gammaP) (hgD : 0 < gammaD)
    (hInv : ∀ u ∈ Metric.closedBall vStar δ₁,
      IsUnit (P.dHatF (ipmZ u) (ipmS u)) ∧ ‖(P.dHatFLin (ipmZ u) (ipmS u)).inverse‖ ≤ K)
    {zSeq dzSeq : ℕ → Fin n ⊕ Fin m → ℝ} {lamSeq dlamSeq : ℕ → Fin p ⊕ Fin q → ℝ}
    {sSeq dsSeq : ℕ → Fin n ⊕ Fin m → ℝ} {sigmaSeq : ℕ → ℝ}
    (hv_cb : ∀ k, packIPM (zSeq k) (lamSeq k) (sSeq k) ∈ Metric.closedBall vStar δ₁)
    (hNbhd : ∀ k, P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD
      (zSeq k) (lamSeq k) (sSeq k))
    (hσ0 : ∀ k, 0 ≤ sigmaSeq k) (hσMax : ∀ k, sigmaSeq k ≤ sigmaMax)
    (hMono : ∀ k, zSeq k ⬝ᵥ sSeq k ≤ zSeq 0 ⬝ᵥ sSeq 0)
    (hstep : ∀ k, P.IsIPMNewtonStep (zSeq k) (lamSeq k) (sSeq k) (sigmaSeq k)
      (dzSeq k) (dlamSeq k) (dsSeq k)) :
    let C₁ := K * (1 / gammaP + 1 / gammaD +
      (gammaOver + sigmaMax) / Real.sqrt ((n + m : ℕ) : ℝ)) * (zSeq 0 ⬝ᵥ sSeq 0)
    0 ≤ C₁ ∧ ∀ k, ‖packIPM (dzSeq k) (dlamSeq k) (dsSeq k)‖ ≤ C₁ := by
  intro C₁
  have hzs0_nn : 0 ≤ zSeq 0 ⬝ᵥ sSeq 0 := Finset.sum_nonneg fun i _ ↦
    mul_nonneg ((P.inCoupledNbhd_iff.mp (hNbhd 0)).1 i).le
      ((P.inCoupledNbhd_iff.mp (hNbhd 0)).2.1 i).le
  have hσMax_nn : 0 ≤ sigmaMax := (hσ0 0).trans (hσMax 0)
  refine ⟨mul_nonneg (mul_nonneg hK.le (by positivity)) hzs0_nn, fun k ↦ ?_⟩
  obtain ⟨hUnit, hInv_le⟩ := hInv (packIPM (zSeq k) (lamSeq k) (sSeq k)) (hv_cb k)
  rw [ipmZ_packIPM, ipmS_packIPM] at hUnit hInv_le
  have hpack := P.packIPM_newtonStep_eq_neg_inverse_ipmH hUnit (hstep k)
  have hRHS := (P.uniformBoundedness_coupled_newtonRhs hgO hgP hgD hNbhd hσ0 hσMax hMono k).2.2.2
  calc ‖packIPM (dzSeq k) (dlamSeq k) (dsSeq k)‖
      = ‖(P.dHatFLin (zSeq k) (sSeq k)).inverse (P.ipmH (packIPM (zSeq k) (lamSeq k) (sSeq k))
          (sigmaSeq k * dualityMeasure (zSeq k) (sSeq k)))‖ := by rw [hpack, norm_neg]
    _ ≤ ‖(P.dHatFLin (zSeq k) (sSeq k)).inverse‖ * ‖P.ipmH (packIPM (zSeq k) (lamSeq k) (sSeq k))
          (sigmaSeq k * dualityMeasure (zSeq k) (sSeq k))‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ K * ((1 / gammaP + 1 / gammaD +
          (gammaOver + sigmaMax) / Real.sqrt ((n + m : ℕ) : ℝ)) * (zSeq 0 ⬝ᵥ sSeq 0)) :=
        mul_le_mul hInv_le hRHS (norm_nonneg _) hK.le
    _ = C₁ := by ring

private lemma coupled_deltas_bound_of_norm_le [Nonempty (Fin n ⊕ Fin m)]
    {dz ds : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {gammaUnder gammaOver C₁ : ℝ}
    (hgU0 : 0 ≤ gammaUnder) (hgUO : gammaUnder ≤ gammaOver)
    (hNorm : ‖packIPM dz dlam ds‖ ≤ C₁) :
    let C₂ := max 1 ((1 + gammaOver) * C₁ ^ 2)
    0 < C₂ ∧
      (∀ i, |dz i * ds i - gammaUnder * ((dz ⬝ᵥ ds) / ((n + m : ℕ) : ℝ))| ≤ C₂) ∧
      (∀ i, |gammaOver * ((dz ⬝ᵥ ds) / ((n + m : ℕ) : ℝ)) - dz i * ds i| ≤ C₂) ∧
      |dz ⬝ᵥ ds| ≤ C₂ := by
  intro C₂
  have hNorm_sq : ‖packIPM dz dlam ds‖ ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  have hsum := sum_sq_ipmZ_add_ipmS_le (packIPM dz dlam ds)
  rw [ipmZ_packIPM, ipmS_packIPM] at hsum
  have hprod : ∀ i, |dz i * ds i| ≤ C₁ ^ 2 := fun i ↦ by
    have h1 := Finset.single_le_sum (fun j _ ↦ sq_nonneg (dz j)) (Finset.mem_univ i)
    have h2 := Finset.single_le_sum (fun j _ ↦ sq_nonneg (ds j)) (Finset.mem_univ i)
    rw [abs_mul]; nlinarith [sq_nonneg (|dz i| - |ds i|), sq_abs (dz i), sq_abs (ds i)]
  have hdot : |dz ⬝ᵥ ds| ≤ C₁ ^ 2 := by
    have h1 : |dz ⬝ᵥ ds| ≤ ∑ i, |dz i * ds i| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i, |dz i * ds i| ≤ ∑ i, (dz i ^ 2 + ds i ^ 2) / 2 := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]; nlinarith [sq_nonneg (|dz i| - |ds i|), sq_abs (dz i), sq_abs (ds i)]
    have h3 : ∑ i, (dz i ^ 2 + ds i ^ 2) / 2 = (∑ i, dz i ^ 2 + ∑ i, ds i ^ 2) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith [sq_nonneg C₁]
  have hnm_ge1 : (1 : ℝ) ≤ ((n + m : ℕ) : ℝ) := by
    have : 1 ≤ Fintype.card (Fin n ⊕ Fin m) := Fintype.card_pos
    simpa [Fintype.card_sum] using (Nat.cast_le (α := ℝ).mpr this)
  have havg : |(dz ⬝ᵥ ds) / ((n + m : ℕ) : ℝ)| ≤ C₁ ^ 2 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < ((n + m : ℕ) : ℝ) by linarith)]
    exact (div_le_self (abs_nonneg _) hnm_ge1).trans hdot
  have hC12_le : (1 + gammaOver) * C₁ ^ 2 ≤ C₂ := le_max_right 1 _
  have hgO_nn : 0 ≤ gammaOver := hgU0.trans hgUO
  refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 _), fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · have h2 : |gammaUnder * ((dz ⬝ᵥ ds) / ((n + m : ℕ) : ℝ))| ≤ gammaUnder * C₁ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hgU0]; exact mul_le_mul_of_nonneg_left havg hgU0
    exact (abs_sub _ _).trans (by nlinarith [hprod i, h2, sq_nonneg C₁, hC12_le, hgUO])
  · have h2 : |gammaOver * ((dz ⬝ᵥ ds) / ((n + m : ℕ) : ℝ))| ≤ gammaOver * C₁ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hgO_nn]; exact mul_le_mul_of_nonneg_left havg hgO_nn
    exact (abs_sub _ _).trans (by nlinarith [hprod i, h2, sq_nonneg C₁, hC12_le])
  · exact hdot.trans (by nlinarith [sq_nonneg C₁, hC12_le, hgO_nn])

/-- Explicit uniform stepsize lower bound `α*` from Theorem 3.13, Claim 2
(`MinMax.tex:1893`). -/
noncomputable def coupledAlphaLower (gammaOver gammaUnder sigmaMin sigmaMid sigmaMax C₂ epsStar : ℝ)
    (N : ℝ) : ℝ :=
  min 1
    (min (sigmaMin * (1 - gammaUnder) * epsStar / (C₂ * N))
      (min (sigmaMin * (gammaOver - 1) * epsStar / (C₂ * N))
        (min ((sigmaMax - sigmaMid) * epsStar / C₂) (sigmaMin * epsStar / C₂))))

/-- **Theorem 3.13, Claim 2**: if `zᵀ s ≥ ε* > 0` and the quadratic step terms are bounded by
`C₂ > 0`, then `maxAlphaCoupled ≥ coupledAlphaLower > 0`. -/
theorem coupled_maxAlpha_lowerBound_of_ge
    {gammaOver gammaUnder gammaP gammaD sigmaMin sigma sigmaMid sigmaMax C₂ epsStar : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {dz : Fin n ⊕ Fin m → ℝ} {dlam : Fin p ⊕ Fin q → ℝ} {ds : Fin n ⊕ Fin m → ℝ}
    (hgU1 : gammaUnder < 1) (hgO1 : 1 < gammaOver)
    (hσMin : 0 < sigmaMin) (hσlo : sigmaMin ≤ sigma) (hσhi : sigma ≤ sigmaMid)
    (hσMax : sigmaMid < sigmaMax) (hC₂ : 0 < C₂) (hEps0 : 0 < epsStar) (hEps : epsStar ≤ z ⬝ᵥ s)
    (hNbhd : P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD z lam s)
    (hstep : P.IsIPMNewtonStep z lam s sigma dz dlam ds)
    (hB1 : ∀ i, |dz i * ds i - gammaUnder * ((dz ⬝ᵥ ds) / ((n + m : ℕ) : ℝ))| ≤ C₂)
    (hB2 : ∀ i, |gammaOver * ((dz ⬝ᵥ ds) / ((n + m : ℕ) : ℝ)) - dz i * ds i| ≤ C₂)
    (hB3 : |dz ⬝ᵥ ds| ≤ C₂)
    (hAdmMax : P.IsAdmissibleAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax
      z lam s dz dlam ds
      (P.maxAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax z lam s dz dlam ds)) :
    let αStar := coupledAlphaLower gammaOver gammaUnder sigmaMin sigmaMid sigmaMax C₂ epsStar
      ((n + m : ℕ) : ℝ)
    0 < αStar ∧ αStar ≤ 1 ∧
      αStar ≤ P.maxAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax z lam s dz dlam ds := by
  intro αStar
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt P.p_lt_n) (Nat.le_add_right n m))
  have h1g := sub_pos.mpr hgU1; have hg1 := sub_pos.mpr hgO1; have hs1 := sub_pos.mpr hσMax
  have hσ_pos : 0 < sigma := hσMin.trans_le hσlo
  have hαStar_pos : 0 < αStar :=
    lt_min zero_lt_one (lt_min (div_pos (by positivity) (mul_pos hC₂ hnm_pos))
      (lt_min (div_pos (by positivity) (mul_pos hC₂ hnm_pos))
        (lt_min (div_pos (by positivity) hC₂) (div_pos (by positivity) hC₂))))
  have hαStar_le1 : αStar ≤ 1 := min_le_left _ _
  have hNbhd' := P.inCoupledNbhd_iff.mp hNbhd
  have hid := P.coupled_step_identities hstep
  have hIneq : ∀ α ∈ Set.Icc 0 αStar,
      (∀ i, gammaUnder * dualityMeasure (z + α • dz) (s + α • ds) ≤
          (z + α • dz) i * (s + α • ds) i ∧
        (z + α • dz) i * (s + α • ds) i ≤
          gammaOver * dualityMeasure (z + α • dz) (s + α • ds)) ∧
      gammaP * Optimization.InteriorPoint.vecNorm (P.residualB (z + α • dz)) ≤
        (z + α • dz) ⬝ᵥ (s + α • ds) ∧
      gammaD * Optimization.InteriorPoint.vecNorm
          (P.residualC (z + α • dz) (lam + α • dlam) (s + α • ds)) ≤
        (z + α • dz) ⬝ᵥ (s + α • ds) ∧
      IsArmijoStep sigmaMax z s dz ds α := fun α hα ↦ by
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr (hα.2.trans hαStar_le1)
    have hA1 : αStar * C₂ ≤ sigma * (1 - gammaUnder) * ((z ⬝ᵥ s) / ((n + m : ℕ) : ℝ)) := by
      have hle : αStar ≤ sigmaMin * (1 - gammaUnder) * epsStar / (C₂ * ((n + m : ℕ) : ℝ)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h1' := (le_div_iff₀ (mul_pos hC₂ hnm_pos)).mp hle
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hσlo h1g.le) hEps hEps0.le (by positivity)
      rw [← mul_assoc] at h1'
      exact ((le_div_iff₀ hnm_pos).mpr (h1'.trans h2)).trans_eq (by ring)
    have hA2 : αStar * C₂ ≤ sigma * (gammaOver - 1) * ((z ⬝ᵥ s) / ((n + m : ℕ) : ℝ)) := by
      have hle : αStar ≤ sigmaMin * (gammaOver - 1) * epsStar / (C₂ * ((n + m : ℕ) : ℝ)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h1' := (le_div_iff₀ (mul_pos hC₂ hnm_pos)).mp hle
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_right hσlo hg1.le) hEps hEps0.le (by positivity)
      rw [← mul_assoc] at h1'
      exact ((le_div_iff₀ hnm_pos).mpr (h1'.trans h2)).trans_eq (by ring)
    have hA3 : αStar * C₂ ≤ (z ⬝ᵥ s) * (sigmaMax - sigma) := by
      have hle : αStar ≤ (sigmaMax - sigmaMid) * epsStar / C₂ := (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := mul_le_mul (by linarith : sigmaMax - sigmaMid ≤ sigmaMax - sigma)
        hEps hEps0.le (by linarith)
      exact (((le_div_iff₀ hC₂).mp hle).trans h2).trans_eq (mul_comm _ _)
    have hA4 : αStar * C₂ ≤ sigma * (z ⬝ᵥ s) := by
      have hle : αStar ≤ sigmaMin * epsStar / C₂ := (min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      exact ((le_div_iff₀ hC₂).mp hle).trans (mul_le_mul hσlo hEps hEps0.le hσ_pos.le)
    refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · linarith [quad_nonneg_of_bound (mul_nonneg h1α (sub_nonneg.mpr (hNbhd'.2.2.1 i).1))
        hC₂.le (hB1 i) hα.1 hα.2 hA1, (hid α).1 gammaUnder i]
    · linarith [quad_nonneg_of_bound (mul_nonneg h1α (sub_nonneg.mpr (hNbhd'.2.2.1 i).2))
        hC₂.le (hB2 i) hα.1 hα.2 hA2, (hid α).2.1 gammaOver i]
    · linarith [quad_nonneg_of_bound (mul_nonneg h1α (sub_nonneg.mpr hNbhd'.2.2.2.1))
        hC₂.le hB3 hα.1 hα.2 hA4, (hid α).2.2.2.2 gammaP h1α]
    · linarith [quad_nonneg_of_bound (mul_nonneg h1α (sub_nonneg.mpr hNbhd'.2.2.2.2))
        hC₂.le hB3 hα.1 hα.2 hA4, (hid α).2.2.2.1 gammaD h1α]
    · rw [isArmijoStep_iff, ← sub_nonneg, (hid α).2.2.1 sigmaMax]
      have hq := quad_nonneg_of_bound (b := -(dz ⬝ᵥ ds)) le_rfl hC₂.le
        (by rw [abs_neg]; exact hB3) hα.1 hα.2 hA3
      exact div_nonneg (by linarith) hnm_pos.le
  set αB := alphaBoundaryMax z s dz ds
  set αMax := P.maxAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax z lam s dz dlam ds
  let S := {α | P.IsAdmissibleAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax
    z lam s dz dlam ds α}
  have hS_bdd : BddAbove S := ⟨1, fun _ h ↦ h.1.2⟩
  have hAdm_of_lt : ∀ α, 0 ≤ α → α ≤ αStar → α < αB → α ∈ S := fun α hα0 hα_le hα_lt ↦ by
    have hpos := add_smul_pos_of_lt_alphaBoundaryMax hNbhd'.1 hNbhd'.2.1 hα0 hα_lt
    have hAt := hIneq α ⟨hα0, hα_le⟩
    exact ⟨⟨hα0, hα_le.trans hαStar_le1⟩,
      P.inCoupledNbhd_iff.mpr ⟨fun i ↦ (hpos i).1, fun i ↦ (hpos i).2, hAt.1, hAt.2.1,
        hAt.2.2.1⟩, hAt.2.2.2⟩
  rcases lt_or_ge αStar αB with hlt | hge
  · exact ⟨hαStar_pos, hαStar_le1, le_csSup hS_bdd (hAdm_of_lt αStar hαStar_pos.le le_rfl hlt)⟩
  · have hαMax_le : αMax ≤ αB :=
      P.maxAlphaCoupled_le_alphaBoundaryMax (sigmaMax := sigmaMax) dz dlam ds hNbhd
    have hαB_le : αB ≤ αMax := by
      by_contra hlt_max; push Not at hlt_max
      have ht_lt : (αMax + αB) / 2 < αB := by linarith
      have hle_sup : (αMax + αB) / 2 ≤ αMax :=
        le_csSup hS_bdd (hAdm_of_lt _ (by linarith [hAdmMax.1.1]) (ht_lt.le.trans hge) ht_lt)
      linarith
    rcases eq_or_lt_of_le hge with heq | hlt1
    · exact ⟨hαStar_pos, hαStar_le1, by linarith⟩
    · exfalso
      obtain ⟨l, hl0⟩ := exists_zero_prod_at_alphaBoundaryMax_of_lt_one hNbhd'.1 hNbhd'.2.1
        (hlt1.trans_le hαStar_le1)
      have hpos_l := P.inCoupledNbhd_iff.mp hAdmMax.2.1
      rw [le_antisymm hαMax_le hαB_le] at hpos_l
      linarith [mul_pos (hpos_l.1 l) (hpos_l.2.1 l)]

/-- Algorithm 1 step relation in `𝒩(γ̄, γ̲, γ_p, γ_d)` with centering parameter restricted to
`[σ_min, σ_mid]` (`σ_mid < σ_max`). -/
def IsAlg1StepCoupledWithSigmaBound (gammaOver gammaUnder gammaP gammaD sigmaMin sigmaMid
    sigmaMax : ℝ) (z : Fin n ⊕ Fin m → ℝ) (lam : Fin p ⊕ Fin q → ℝ)
    (s : Fin n ⊕ Fin m → ℝ) (zNext : Fin n ⊕ Fin m → ℝ)
    (lamNext : Fin p ⊕ Fin q → ℝ) (sNext : Fin n ⊕ Fin m → ℝ) : Prop :=
  ∃ sigma ∈ Set.Icc sigmaMin sigmaMid, ∃ dz dlam ds,
    P.IsIPMNewtonStep z lam s sigma dz dlam ds ∧
      let α := P.maxAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax z lam s dz dlam ds
      P.IsAdmissibleAlphaCoupled gammaOver gammaUnder gammaP gammaD sigmaMax
        z lam s dz dlam ds α ∧
      zNext = z + α • dz ∧ lamNext = lam + α • dlam ∧ sNext = s + α • ds

theorem IsAlg1StepCoupledWithSigmaBound.isAlg1StepCoupled
    {gammaOver gammaUnder gammaP gammaD sigmaMin sigmaMid sigmaMax : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    {zNext : Fin n ⊕ Fin m → ℝ} {lamNext : Fin p ⊕ Fin q → ℝ} {sNext : Fin n ⊕ Fin m → ℝ}
    (hMid : sigmaMid ≤ sigmaMax)
    (h : P.IsAlg1StepCoupledWithSigmaBound gammaOver gammaUnder gammaP gammaD
      sigmaMin sigmaMid sigmaMax z lam s zNext lamNext sNext) :
    P.IsAlg1StepCoupled gammaOver gammaUnder gammaP gammaD sigmaMin sigmaMax
      z lam s zNext lamNext sNext := by
  rcases h with ⟨σ, hσ, dz, dlam, ds, hNewt, hAdm, hz, hl, hs⟩
  exact ⟨σ, ⟨hσ.1, hσ.2.trans hMid⟩, dz, dlam, ds, hNewt, hAdm, hz, hl, hs⟩

/-- Step existence for `IsAlg1StepCoupledWithSigmaBound`: from any point in `𝒩(γ̄, γ̲, γ_p, γ_d)`
with `zᵀ s > 0` and invertible Jacobian `D\hat{F}(z, s)`, if the ray boundary point for `σ ∈
[σ_min, σ_mid]` does not solve `\hat{F} = 0`, an Algorithm 1 step exists with `α > 0`. -/
theorem isAlg1StepCoupledWithSigmaBound_exists_of_ne_zero
    {gammaOver gammaUnder gammaP gammaD sigmaMin sigma sigmaMid sigmaMax : ℝ}
    {z : Fin n ⊕ Fin m → ℝ} {lam : Fin p ⊕ Fin q → ℝ} {s : Fin n ⊕ Fin m → ℝ}
    (hNbhd : P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD z lam s)
    (hzs_pos : 0 < z ⬝ᵥ s) (hgU0 : 0 < gammaUnder) (hgU1 : gammaUnder < 1) (hgO1 : 1 < gammaOver)
    (hgP : 0 < gammaP) (hgD : 0 < gammaD)
    (hσ0 : 0 < sigmaMin) (hσlo : sigmaMin ≤ sigma) (hσhi : sigma ≤ sigmaMid)
    (hσMax : sigmaMid < sigmaMax) (hUnit : IsUnit (P.dHatF z s))
    (hNotSol : ∀ dz dlam ds, P.IsIPMNewtonStep z lam s sigma dz dlam ds →
      let αStar := alphaBoundaryMax z s dz ds
      P.ipmHatF (z + αStar • dz) (lam + αStar • dlam) (s + αStar • ds) ≠ 0) :
    ∃ zNext lamNext sNext,
      P.IsAlg1StepCoupledWithSigmaBound gammaOver gammaUnder gammaP gammaD
        sigmaMin sigmaMid sigmaMax z lam s zNext lamNext sNext := by
  obtain ⟨⟨dz, dlam, ds⟩, hstep, _⟩ := P.existsUnique_isIPMNewtonStep hUnit sigma
  obtain ⟨_, hAdm⟩ := P.isAdmissibleAlphaCoupled_maxAlphaCoupled_of_ne_zero hNbhd hzs_pos hgU0 hgU1
    hgO1 hgP hgD (hσ0.trans_le hσlo) (hσhi.trans_lt hσMax) hstep (hNotSol dz dlam ds hstep)
  exact ⟨_, _, _, sigma, ⟨hσlo, hσhi⟩, dz, dlam, ds, hstep, hAdm, rfl, rfl, rfl⟩

/-- **Theorem 3.13 (`th:convergence`)**: starting in `B(v*, δ*) ∩ 𝒩(γ̄, γ̲, γ_p, γ_d)` with
`σ_mid μ₀ < μ*` and `0 < σ_min ≤ σ_mid < σ_max < 1`, any Algorithm 1 iterate sequence remains in
`B(v*, δ*) ∩ 𝒩(γ̄, γ̲, γ_p, γ_d)`, drives `(z^k)ᵀ s^k → 0`, `‖r_b^k‖ → 0`, `‖r_c^k‖ → 0`, and
converges to `v*`. -/
theorem localConvergence_coupled {vStar : IPMVec n m p q}
    {g : ℝ → IPMVec n m p q} {μBar C δ δ₁ L K : ℝ}
    {gammaOver gammaUnder gammaP gammaD sigmaMin sigmaMid sigmaMax : ℝ}
    (hμBar : 0 < μBar) (hC : 0 < C) (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hL : 0 < L) (hK : 0 < K)
    (hInv : ∀ u ∈ Metric.closedBall vStar δ₁,
      IsUnit (P.dHatF (ipmZ u) (ipmS u)) ∧ ‖(P.dHatFLin (ipmZ u) (ipmS u)).inverse‖ ≤ K)
    (hLip : ∀ u ∈ Metric.closedBall vStar δ₁, ∀ u' ∈ Metric.closedBall vStar δ₁,
      ‖P.dHatFLin (ipmZ u) (ipmS u) - P.dHatFLin (ipmZ u') (ipmS u')‖ ≤ L * ‖u - u'‖)
    (hg0 : g 0 = vStar)
    (hg_H : ∀ μ ∈ Metric.ball 0 μBar, P.ipmH (g μ) μ = 0)
    (hg_lip : ∀ μ₁ ∈ Metric.ball 0 μBar, ∀ μ₂ ∈ Metric.ball 0 μBar,
      ‖g μ₁ - g μ₂‖ ≤ C * |μ₁ - μ₂|)
    (hgU0 : 0 < gammaUnder) (hgU1 : gammaUnder < 1) (hgO1 : 1 < gammaOver)
    (hgP : 0 < gammaP) (hgD : 0 < gammaD)
    (hσMin : 0 < sigmaMin) (hσMid : sigmaMin ≤ sigmaMid) (hσMax : sigmaMid < sigmaMax)
    (hσMax1 : sigmaMax < 1)
    {zSeq : ℕ → Fin n ⊕ Fin m → ℝ} {lamSeq : ℕ → Fin p ⊕ Fin q → ℝ}
    {sSeq : ℕ → Fin n ⊕ Fin m → ℝ}
    (hv0_ball : packIPM (zSeq 0) (lamSeq 0) (sSeq 0) ∈ Metric.ball vStar (deltaStar δ δ₁ L K))
    (hv0_nbhd : P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD (zSeq 0) (lamSeq 0) (sSeq 0))
    (hμ0_lt : sigmaMid * dualityMeasure (zSeq 0) (sSeq 0) < muStar μBar C δ δ₁ L K)
    (hAlg : ∀ k, P.IsAlg1StepCoupledWithSigmaBound gammaOver gammaUnder gammaP gammaD
      sigmaMin sigmaMid sigmaMax (zSeq k) (lamSeq k) (sSeq k)
      (zSeq (k + 1)) (lamSeq (k + 1)) (sSeq (k + 1))) :
    (∀ k, packIPM (zSeq k) (lamSeq k) (sSeq k) ∈ Metric.ball vStar (deltaStar δ δ₁ L K) ∧
        P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD (zSeq k) (lamSeq k) (sSeq k)) ∧
      Filter.Tendsto (fun k ↦ zSeq k ⬝ᵥ sSeq k) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun k ↦ Optimization.InteriorPoint.vecNorm (P.residualB (zSeq k)))
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto
          (fun k ↦ Optimization.InteriorPoint.vecNorm (P.residualC (zSeq k) (lamSeq k) (sSeq k)))
        Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun k ↦ packIPM (zSeq k) (lamSeq k) (sSeq k)) Filter.atTop (𝓝 vStar) := by
  have : Nonempty (Fin n ⊕ Fin m) := ⟨Sum.inl ⟨0, Nat.zero_lt_of_lt P.p_lt_n⟩⟩
  have hnm_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.zero_lt_of_lt P.p_lt_n) (Nat.le_add_right n m))
  let vSeq : ℕ → IPMVec n m p q := fun k ↦ packIPM (zSeq k) (lamSeq k) (sSeq k)
  have hμ_step_le : ∀ {z s dz ds : Fin n ⊕ Fin m → ℝ} {α : ℝ},
      (∀ i, 0 < z i) → (∀ i, 0 < s i) → 0 ≤ α → IsArmijoStep sigmaMax z s dz ds α →
      dualityMeasure (z + α • dz) (s + α • ds) ≤ dualityMeasure z s := by
    intro z s dz ds α hz hs hα0 harm
    have hfac : 1 - (1 - sigmaMax) * α ≤ 1 := by nlinarith [hσMax1]
    exact (isArmijoStep_iff.mp harm).trans (le_trans (mul_le_mul_of_nonneg_right hfac
      (dualityMeasure_nonneg (fun i ↦ (hz i).le) (fun i ↦ (hs i).le))) (by rw [one_mul]))
  have hcb_of_ball : ∀ u ∈ Metric.ball vStar (deltaStar δ δ₁ L K),
      u ∈ Metric.closedBall vStar δ₁ := fun u hu ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hu; rw [Metric.mem_closedBall, dist_eq_norm]
    exact hu.le.trans (deltaStar_le_delta1 δ δ₁ L K)
  have hInv_step : ∀ k, vSeq k ∈ Metric.ball vStar (deltaStar δ δ₁ L K) ∧
      P.InCoupledNbhd gammaOver gammaUnder gammaP gammaD (zSeq k) (lamSeq k) (sSeq k) ∧
      dualityMeasure (zSeq k) (sSeq k) ≤ dualityMeasure (zSeq 0) (sSeq 0) := fun k ↦ by
    induction k with
    | zero => exact ⟨hv0_ball, hv0_nbhd, le_rfl⟩
    | succ k ih =>
      rcases ih with ⟨hvk_ball, hNb_k, hμ_le0⟩
      rcases hAlg k with ⟨σk, hσk, dzk, dlamk, dsk, hstepk, hAdmk, hzNext, hlNext, hsNext⟩
      obtain ⟨hUnit_k, _⟩ := hInv (vSeq k) (hcb_of_ball (vSeq k) hvk_ball)
      rw [ipmZ_packIPM, ipmS_packIPM] at hUnit_k
      have hpack_step := P.packIPM_newtonStep_eq_neg_inverse_ipmH hUnit_k hstepk
      have hNb_k' := P.inCoupledNbhd_iff.mp hNb_k
      have hμk_nn := dualityMeasure_nonneg (fun i ↦ (hNb_k'.1 i).le) (fun i ↦ (hNb_k'.2.1 i).le)
      have hμPlus_mem : σk * dualityMeasure (zSeq k) (sSeq k) ∈
          Set.Ico 0 (muStar μBar C δ δ₁ L K) :=
        ⟨mul_nonneg (hσMin.le.trans hσk.1) hμk_nn,
          (mul_le_mul hσk.2 hμ_le0 hμk_nn (hσMin.trans_le hσMid).le).trans_lt hμ0_lt⟩
      have hDamp := P.dampedNewton_bounds_near_centralPath hμBar hC hδ hδ₁ hL hK hInv hLip hg0
        hg_H hg_lip hvk_ball hμPlus_mem hAdmk.1
      have hvNext_eq : vSeq (k + 1) = vSeq k + P.maxAlphaCoupled gammaOver gammaUnder gammaP gammaD
          sigmaMax (zSeq k) (lamSeq k) (sSeq k) dzk dlamk dsk •
          ((vSeq k - (P.dHatFLin (ipmZ (vSeq k)) (ipmS (vSeq k))).inverse
            (P.ipmH (vSeq k) (σk * dualityMeasure (zSeq k) (sSeq k)))) - vSeq k) := by
        dsimp only [vSeq]
        rw [sub_sub_cancel_left, ipmZ_packIPM, ipmS_packIPM, ← hpack_step, hzNext, hlNext, hsNext]
        ext (i | j | i) <;> rfl
      refine ⟨hvNext_eq ▸ hDamp.2.2, by rw [hzNext, hlNext, hsNext]; exact hAdmk.2.1, ?_⟩
      rw [hzNext, hsNext]
      exact (hμ_step_le hNb_k'.1 hNb_k'.2.1 hAdmk.1.1 hAdmk.2.2).trans hμ_le0
  have hDot_succ_le : ∀ k, zSeq (k + 1) ⬝ᵥ sSeq (k + 1) ≤ zSeq k ⬝ᵥ sSeq k := fun k ↦ by
    rcases hAlg k with ⟨_, _, _, _, _, _, hAdmk, hzNext, _, hsNext⟩
    have hNb := P.inCoupledNbhd_iff.mp (hInv_step k).2.1
    have hμ_le := hμ_step_le hNb.1 hNb.2.1 hAdmk.1.1 hAdmk.2.2
    rw [← hzNext, ← hsNext, dualityMeasure_eq_div, dualityMeasure_eq_div] at hμ_le
    exact (div_le_div_iff_of_pos_right hnm_pos).mp hμ_le
  have hAnti : Antitone (fun k ↦ zSeq k ⬝ᵥ sSeq k) := antitone_nat_of_succ_le hDot_succ_le
  have hMono : ∀ k, zSeq k ⬝ᵥ sSeq k ≤ zSeq 0 ⬝ᵥ sSeq 0 := fun k ↦ hAnti (Nat.zero_le k)
  have hDot_tendsto : Filter.Tendsto (fun k ↦ zSeq k ⬝ᵥ sSeq k) Filter.atTop (𝓝 0) := by
    by_contra hNot
    have hEps_ex : ∃ epsStar > 0, ∀ k, epsStar ≤ zSeq k ⬝ᵥ sSeq k := by
      by_contra hAll; push Not at hAll; apply hNot; rw [Metric.tendsto_atTop]
      intro eps heps; obtain ⟨N, hN⟩ := hAll eps heps; refine ⟨N, fun k hk ↦ ?_⟩
      have hNbk := P.inCoupledNbhd_iff.mp (hInv_step k).2.1
      have hnn : 0 ≤ zSeq k ⬝ᵥ sSeq k :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hNbk.1 i).le (hNbk.2.1 i).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith [hAnti hk]
    obtain ⟨epsStar, hEps0, hEps⟩ := hEps_ex
    choose σSeq hσSeq dzSeq dlamSeq dsSeq hRest using hAlg
    let C₁ := K * (1 / gammaP + 1 / gammaD +
      (gammaOver + sigmaMax) / Real.sqrt ((n + m : ℕ) : ℝ)) * (zSeq 0 ⬝ᵥ sSeq 0)
    have hC₁_bd : ∀ k, ‖packIPM (dzSeq k) (dlamSeq k) (dsSeq k)‖ ≤ C₁ :=
      (P.coupled_newtonStep_uniformBound hK (by linarith) hgP hgD hInv
        (fun k ↦ hcb_of_ball (vSeq k) (hInv_step k).1) (fun k ↦ (hInv_step k).2.1)
        (fun k ↦ hσMin.le.trans (hσSeq k).1) (fun k ↦ (hσSeq k).2.trans hσMax.le) hMono
        (fun k ↦ (hRest k).1)).2
    let C₂ : ℝ := max 1 ((1 + gammaOver) * C₁ ^ 2)
    let αStar := coupledAlphaLower gammaOver gammaUnder sigmaMin sigmaMid sigmaMax C₂ epsStar
      ((n + m : ℕ) : ℝ)
    obtain ⟨hC₂_pos0, hB1_0, hB2_0, hB3_0⟩ :=
      coupled_deltas_bound_of_norm_le hgU0.le (hgU1.le.trans hgO1.le) (hC₁_bd 0)
    obtain ⟨hαStar_pos, hαStar_le1, _⟩ := P.coupled_maxAlpha_lowerBound_of_ge hgU1 hgO1 hσMin
      (hσSeq 0).1 (hσSeq 0).2 hσMax hC₂_pos0 hEps0 (hEps 0) (hInv_step 0).2.1 (hRest 0).1
      hB1_0 hB2_0 hB3_0 (hRest 0).2.1
    have hStep_dec : ∀ k, zSeq (k + 1) ⬝ᵥ sSeq (k + 1) ≤
        (1 - (1 - sigmaMax) * αStar) * (zSeq k ⬝ᵥ sSeq k) := fun k ↦ by
      obtain ⟨hC₂_pos', hB1, hB2, hB3⟩ :=
        coupled_deltas_bound_of_norm_le hgU0.le (hgU1.le.trans hgO1.le) (hC₁_bd k)
      obtain ⟨_, _, hα_le⟩ := P.coupled_maxAlpha_lowerBound_of_ge hgU1 hgO1 hσMin (hσSeq k).1
        (hσSeq k).2 hσMax hC₂_pos' hEps0 (hEps k) (hInv_step k).2.1 (hRest k).1
        hB1 hB2 hB3 (hRest k).2.1
      have hμk_nn : 0 ≤ dualityMeasure (zSeq k) (sSeq k) :=
        dualityMeasure_nonneg (fun i ↦ ((P.inCoupledNbhd_iff.mp (hInv_step k).2.1).1 i).le)
          (fun i ↦ ((P.inCoupledNbhd_iff.mp (hInv_step k).2.1).2.1 i).le)
      have harm := isArmijoStep_iff.mp (hRest k).2.1.2.2
      rw [← (hRest k).2.2.1, ← (hRest k).2.2.2.2] at harm
      have hfac : 1 - (1 - sigmaMax) * P.maxAlphaCoupled gammaOver gammaUnder gammaP gammaD
          sigmaMax (zSeq k) (lamSeq k) (sSeq k) (dzSeq k) (dlamSeq k) (dsSeq k) ≤
          1 - (1 - sigmaMax) * αStar := by nlinarith [hσMax1]
      have hμ_dec := harm.trans (mul_le_mul_of_nonneg_right hfac hμk_nn)
      rw [dualityMeasure_eq_div, dualityMeasure_eq_div, ← mul_div_assoc] at hμ_dec
      exact (div_le_div_iff_of_pos_right hnm_pos).mp hμ_dec
    have hσM_nn : 0 ≤ sigmaMax := ((hσMin.trans_le hσMid).trans hσMax).le
    have hr1 : (1 - sigmaMax) * αStar ≤ 1 := by nlinarith
    have h1r0 : 0 ≤ 1 - (1 - sigmaMax) * αStar := by nlinarith
    have h1r1 : 1 - (1 - sigmaMax) * αStar < 1 := by nlinarith
    have hDecay := Optimization.InteriorPoint.armijo_geometric_decay
      (μ := fun k ↦ zSeq k ⬝ᵥ sSeq k) (r := (1 - sigmaMax) * αStar) hr1 hStep_dec
    have hGeom : Filter.Tendsto (fun k ↦ (1 - (1 - sigmaMax) * αStar) ^ k * (zSeq 0 ⬝ᵥ sSeq 0))
        Filter.atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one h1r0 h1r1).mul_const
        (zSeq 0 ⬝ᵥ sSeq 0)
    obtain ⟨k, hk⟩ := (hGeom.eventually (Iio_mem_nhds hEps0)).exists; linarith [hDecay k, hEps k]
  have hResB_tendsto : Filter.Tendsto
      (fun k ↦ Optimization.InteriorPoint.vecNorm (P.residualB (zSeq k))) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ Optimization.InteriorPoint.vecNorm_nonneg _)
      (fun k ↦ ((le_div_iff₀ hgP).mpr
        (by linarith [(P.inCoupledNbhd_iff.mp (hInv_step k).2.1).2.2.2.1]) :
        Optimization.InteriorPoint.vecNorm (P.residualB (zSeq k)) ≤ (zSeq k ⬝ᵥ sSeq k) / gammaP))
      (by simpa only [mul_zero, div_eq_inv_mul] using hDot_tendsto.const_mul gammaP⁻¹)
  have hResC_tendsto : Filter.Tendsto
      (fun k ↦ Optimization.InteriorPoint.vecNorm (P.residualC (zSeq k) (lamSeq k) (sSeq k)))
      Filter.atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ Optimization.InteriorPoint.vecNorm_nonneg _)
      (fun k ↦ ((le_div_iff₀ hgD).mpr
        (by linarith [(P.inCoupledNbhd_iff.mp (hInv_step k).2.1).2.2.2.2]) :
        Optimization.InteriorPoint.vecNorm (P.residualC (zSeq k) (lamSeq k) (sSeq k)) ≤
          (zSeq k ⬝ᵥ sSeq k) / gammaD))
      (by simpa only [mul_zero, div_eq_inv_mul] using hDot_tendsto.const_mul gammaD⁻¹)
  have hv_tendsto : Filter.Tendsto vSeq Filter.atTop (𝓝 vStar) := by
    have hF0 : P.ipmHatFVec vStar = 0 := by
      rw [← P.ipmH_zero_right, ← hg0]; exact hg_H 0 (by simpa [Metric.mem_ball] using hμBar)
    obtain ⟨hUnit0, hInv0⟩ := hInv vStar (Metric.mem_closedBall_self hδ₁.le)
    have hJ0 := (P.isInvertible_dHatFLin_iff_isUnit_dHatF (ipmZ vStar) (ipmS vStar)).mpr hUnit0
    let J0 := P.dHatFLin (ipmZ vStar) (ipmS vStar)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
      simpa only [mul_zero] using
        hDot_tendsto.const_mul ((4 * K / 3) * (1 / gammaP + 1 / gammaD + 1)))
    have hvk_norm : ‖vSeq k - vStar‖ < deltaStar δ δ₁ L K := by
      simpa [Metric.mem_ball, dist_eq_norm] using (hInv_step k).1
    have hTay := P.norm_ipmHatFVec_sub_taylor_le_of_lip hLip
      (Metric.mem_closedBall_self hδ₁.le) (hcb_of_ball (vSeq k) (hInv_step k).1)
    rw [hF0, sub_zero] at hTay
    have hv_id : vSeq k - vStar =
        J0.inverse (P.ipmHatFVec (vSeq k) - (P.ipmHatFVec (vSeq k) - J0 (vSeq k - vStar))) := by
      rw [sub_sub_cancel]; exact (hJ0.inverse_apply_self _).symm
    have hv_norm_le : ‖vSeq k - vStar‖ ≤
        K * ‖P.ipmHatFVec (vSeq k)‖ + K * (L / 2) * ‖vSeq k - vStar‖ ^ 2 := by
      have h1 : ‖vSeq k - vStar‖ ≤ ‖J0.inverse‖ *
          ‖P.ipmHatFVec (vSeq k) - (P.ipmHatFVec (vSeq k) - J0 (vSeq k - vStar))‖ := by
        conv_lhs => rw [hv_id]
        exact ContinuousLinearMap.le_opNorm _ _
      have h2 := mul_le_mul hInv0
        (norm_sub_le (P.ipmHatFVec (vSeq k)) (P.ipmHatFVec (vSeq k) - J0 (vSeq k - vStar)))
        (norm_nonneg _) hK.le
      nlinarith [h1, h2, hTay, hK.le]
    have hKL : K * (L / 2) * ‖vSeq k - vStar‖ ≤ 1 / 4 :=
      ((mul_le_mul_of_nonneg_left (hvk_norm.le.trans (deltaStar_le_inv δ δ₁ L K))
        (by positivity))).trans_eq (by field_simp; norm_num)
    have hquad_le : K * (L / 2) * ‖vSeq k - vStar‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖vSeq k - vStar‖ := by
      nlinarith [norm_nonneg (vSeq k - vStar)]
    have hFk_le : ‖P.ipmHatFVec (vSeq k)‖ ≤
        (1 / gammaP + 1 / gammaD + 1) * (zSeq k ⬝ᵥ sSeq k) := by
      have hNb := P.inCoupledNbhd_iff.mp (hInv_step k).2.1
      have hrb : Optimization.InteriorPoint.vecNorm (P.residualB (zSeq k)) ≤
          (zSeq k ⬝ᵥ sSeq k) / gammaP := (le_div_iff₀ hgP).mpr (by linarith [hNb.2.2.2.1])
      have hrc : Optimization.InteriorPoint.vecNorm (P.residualC (zSeq k) (lamSeq k) (sSeq k)) ≤
          (zSeq k ⬝ᵥ sSeq k) / gammaD := (le_div_iff₀ hgD).mpr (by linarith [hNb.2.2.2.2])
      have hzs_nn : 0 ≤ zSeq k ⬝ᵥ sSeq k :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hNb.1 i).le (hNb.2.1 i).le
      have hzs_le : Optimization.InteriorPoint.vecNorm (zSeq k * sSeq k) ≤ zSeq k ⬝ᵥ sSeq k := by
        refine le_of_sq_le_sq ?_ hzs_nn
        rw [Optimization.InteriorPoint.vecNorm_sq, dotProduct]
        calc ∑ i, (zSeq k * sSeq k) i * (zSeq k * sSeq k) i
            ≤ ∑ i, (zSeq k i * sSeq k i) * (zSeq k ⬝ᵥ sSeq k) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hNb.1 j).le (hNb.2.1 j).le)
                  (Finset.mem_univ i)) (mul_nonneg (hNb.1 i).le (hNb.2.1 i).le)
          _ = (zSeq k ⬝ᵥ sSeq k) ^ 2 := by rw [← Finset.sum_mul, sq]; rfl
      have hresC_eq : P.hatQ *ᵥ zSeq k + P.hatC + P.hatAT *ᵥ lamSeq k - sSeq k =
          P.residualC (zSeq k) (lamSeq k) (sSeq k) := by rw [residualC_def]; abel
      have hnorm := norm_ipmVec_le_sum_vecNorm (P.ipmHatFVec (vSeq k))
      rw [ipmZ_ipmHatFVec, ipmLam_ipmHatFVec, ipmS_ipmHatFVec] at hnorm
      dsimp only [vSeq] at hnorm
      rw [ipmZ_packIPM, ipmLam_packIPM, ipmS_packIPM, hresC_eq, ← residualB_def] at hnorm
      linarith [show (1 / gammaP + 1 / gammaD + 1) * (zSeq k ⬝ᵥ sSeq k) =
        (zSeq k ⬝ᵥ sSeq k) / gammaP + (zSeq k ⬝ᵥ sSeq k) / gammaD + (zSeq k ⬝ᵥ sSeq k) from by
        ring]
    have h4K : ‖vSeq k - vStar‖ ≤ (4 * K / 3) * ‖P.ipmHatFVec (vSeq k)‖ := by linarith
    exact h4K.trans ((mul_le_mul_of_nonneg_left hFk_le (by positivity)).trans_eq (by ring))
  exact ⟨fun k ↦ ⟨(hInv_step k).1, (hInv_step k).2.1⟩, hDot_tendsto, hResB_tendsto,
    hResC_tendsto, hv_tendsto⟩

end LocalConvergenceCoupled

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
