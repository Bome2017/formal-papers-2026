module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Abbas, A. Azzouz, "Rectifiability of the
   straight visible boundary and the limits of segment-based Hardy criteria", arXiv:2609.22407,
   https://arxiv.org/abs/2609.22407. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22407.PuncturedHalfPlane

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Counterexample to the Unlocalized Visual Boundary Criterion

Under standard Lean axioms, this module completes the planar counterexample refuting the
unlocalized paraphrase of the Koskela–Lehrbäck visual boundary criterion in
`\label{thm:visual-criterion}` of Abbas and Azzouz (`arXiv:2609.22407`): on the punctured upper
half-plane $\Omega_{\mathrm{punc}} = \{x \in \mathbb{R}^2 : x_1 > 0 \wedge x \neq (0, 1)\}$ from
`Papers.arxiv_2609_22407.PuncturedHalfPlane`, logarithmic radial cutoff test functions around
$(0, 1)$ have unbounded unweighted Hardy quotient ($p = 2$, $\beta = 0 < 2 - 2 + 1$), proving
`¬ AdmitsWeightedHardy puncturedHalfPlane 2 0` (`not_admitsWeightedHardy_puncturedHalfPlane`) and
refuting the unlocalized implication (`errata_unlocalized_visual_criterion_counterexample`,
`not_unlocalized_visual_criterion`).

## Main declarations

* `Papers.arxiv_2609_22407.not_admitsWeightedHardy_puncturedHalfPlane`,
  `Papers.arxiv_2609_22407.errata_unlocalized_visual_criterion_counterexample`,
  `Papers.arxiv_2609_22407.not_unlocalized_visual_criterion`.

## Source correspondence

* `Rectifiability_straight_visible_boundary.tex`:
  `\label{sec:notation}`.

## Formalization Notes

* In `\label{thm:visual-criterion}` (`Rectifiability_straight_visible_boundary.tex`, lines
  151–158), $v_x(c)\text{--}\partial\Omega$ is defined via $\ell \le c|x - \xi|$ without localizing
  to $B(x, C_0 d_\Omega(x))$. Puncturing the upper half-plane at $(0, 1)$ preserves global visual
  $1$-content $\ge \frac{1}{2} d_\Omega(x)$ while destroying the $(2, 0)$-Hardy inequality. See
  `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_22407

/-! ### 1. Logarithmic Radial Cutoff Test Family Around the Puncture -/

private theorem dist_sq_two (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private theorem abs_sub_coord_le_dist (i : Fin 2) (p q : EuclideanSpace ℝ (Fin 2)) :
    |p i - q i| ≤ dist p q := by
  have hsq : |p i - q i| ^ 2 ≤ dist p q ^ 2 := by
    rw [sq_abs, dist_sq_two]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      linarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]
  nlinarith [abs_nonneg (p i - q i), dist_nonneg (x := p) (y := q)]

private theorem quarter_pow_eq_sq (k : ℕ) : (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
  rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num

private theorem log_quarter_pow (k : ℕ) : Real.log ((1 / 4 : ℝ) ^ k) = -(k : ℝ) * Real.log 4 := by
  rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_pow, Real.log_inv]; ring

private theorem integrable_finset_sum_aux {μ : Measure (EuclideanSpace ℝ (Fin 2))} (s : Finset ℕ)
    {f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum_aux {μ : Measure (EuclideanSpace ℝ (Fin 2))} (s : Finset ℕ)
    {f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private theorem integrable_indicator_ball (y : EuclideanSpace ℝ (Fin 2)) (r c : ℝ) :
    Integrable ((Metric.ball y r).indicator fun _ ↦ c) volume :=
  (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
    (integrableOn_const (hs := measure_ball_lt_top.ne) (hC := eNorm_ne_top))

private noncomputable def radialLogProfile (m : ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else Real.smoothTransition ((Real.log t + 2 * (m : ℝ) * Real.log 4) / ((m : ℝ) * Real.log 4)) *
    Real.smoothTransition (32 * (1 / 16 - t))

private theorem radialLogProfile_zero_of_lt {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ≤ (1 / 4 : ℝ) ^ (2 * m)) : radialLogProfile m t = 0 := by
  by_cases ht0 : t ≤ 0; · simp [radialLogProfile, ht0]
  push Not at ht0
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog_le : Real.log t ≤ -(2 * (m : ℝ) * Real.log 4) :=
    (Real.log_le_log ht0 ht).trans_eq (by rw [log_quarter_pow]; push_cast; ring)
  have harg : (Real.log t + 2 * (m : ℝ) * Real.log 4) / ((m : ℝ) * Real.log 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hm_pos hlog4).le
  simp only [radialLogProfile, not_le.mpr ht0, ↓reduceIte]
  rw [Real.smoothTransition.zero_of_nonpos harg, zero_mul]

private theorem radialLogProfile_zero_of_gt {m : ℕ} {t : ℝ} (ht : 1 / 16 ≤ t) :
    radialLogProfile m t = 0 := by
  have ht_pos : ¬ t ≤ 0 := by linarith
  have h2 : Real.smoothTransition (32 * (1 / 16 - t)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [radialLogProfile, ht_pos, ↓reduceIte]; rw [h2, mul_zero]

private theorem radialLogProfile_one {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht_low : (1 / 4 : ℝ) ^ m ≤ t) (ht_high : t ≤ 1 / 32) : radialLogProfile m t = 1 := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_low
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog_ge : -(m : ℝ) * Real.log 4 ≤ Real.log t :=
    log_quarter_pow m ▸ Real.log_le_log (by positivity) ht_low
  have harg1 : 1 ≤ (Real.log t + 2 * (m : ℝ) * Real.log 4) / ((m : ℝ) * Real.log 4) := by
    rw [le_div_iff₀ (mul_pos hm_pos hlog4)]; linarith
  have h2 : Real.smoothTransition (32 * (1 / 16 - t)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  simp only [radialLogProfile, not_le.mpr ht_pos, ↓reduceIte]
  rw [Real.smoothTransition.one_of_one_le harg1, h2, mul_one]

private theorem contDiff_radialLogProfile {m : ℕ} (hm : 1 ≤ m) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialLogProfile m) := by
  rw [contDiff_iff_contDiffAt]; intro t
  by_cases ht : t < (1 / 4 : ℝ) ^ (2 * m)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with y hy using radialLogProfile_zero_of_lt hm hy.le
  · have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (not_lt.mp ht)
    let g : ℝ → ℝ := fun y ↦
      Real.smoothTransition ((Real.log y + 2 * (m : ℝ) * Real.log 4) / ((m : ℝ) * Real.log 4)) *
        Real.smoothTransition (32 * (1 / 16 - y))
    have hlog : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.log t :=
      Real.contDiffAt_log.mpr ht_pos.ne'
    have hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g t :=
      (Real.smoothTransition.contDiff.contDiffAt.comp t
        ((hlog.add contDiffAt_const).div_const _)).mul
        (Real.smoothTransition.contDiff.contDiffAt.comp t
          (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)))
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht_pos] with y hy; simp [radialLogProfile, not_le.mpr hy, g]

private theorem exists_deriv_smoothTransition_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |deriv Real.smoothTransition y| ≤ M := by
  have hcont : Continuous (fun y : ℝ ↦ |deriv Real.smoothTransition y|) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).abs
  obtain ⟨y₀, _, hy₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  refine ⟨|deriv Real.smoothTransition y₀|, abs_nonneg _, fun y ↦ ?_⟩
  by_cases hy0 : y < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 y] 0 := by
      filter_upwards [gt_mem_nhds hy0] with z hz using Real.smoothTransition.zero_of_nonpos hz.le
    rw [hev.deriv_eq]; simp
  · by_cases hy1 : 1 < y
    · have hev : Real.smoothTransition =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [lt_mem_nhds hy1] with z hz using Real.smoothTransition.one_of_one_le hz.le
      rw [hev.deriv_eq]; simp
    · exact hy₀_max ⟨not_lt.mp hy0, not_lt.mp hy1⟩

private theorem norm_fderiv_comp_norm_sq {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (fun y ↦ g (‖y - puncturePoint‖ ^ 2)) x‖ ≤
      2 * |deriv g (‖x - puncturePoint‖ ^ 2)| * ‖x - puncturePoint‖ := by
  have hs := ((hasFDerivAt_id x).sub_const puncturePoint).norm_sq
  have hcomp := (hg (‖x - puncturePoint‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x hs
  have hf : fderiv ℝ (fun y ↦ g (‖y - puncturePoint‖ ^ 2)) x = _ := hcomp.fderiv
  rw [hf, ContinuousLinearMap.comp_id, ← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, norm_smul,
    Real.norm_eq_abs, Nat.cast_ofNat, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    innerSL_apply_norm]
  dsimp only [id_eq]
  linarith

private theorem volume_real_ball_two (y₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (Metric.ball y₀ ρ) =
      ρ ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball volume y₀ hρ.le,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ.le 2)]

private theorem Icc_subset_biUnion_dyadic (m : ℕ) (hm : 1 ≤ m) :
    Icc ((1 / 4 : ℝ) ^ (2 * m)) ((1 / 4 : ℝ) ^ m) ⊆
      ⋃ j ∈ Finset.Ico m (2 * m), Icc ((1 / 4 : ℝ) ^ (j + 1)) ((1 / 4 : ℝ) ^ j) := by
  have hstep : ∀ k : ℕ, 1 ≤ k → Icc ((1 / 4 : ℝ) ^ (m + k)) ((1 / 4 : ℝ) ^ m) ⊆
      ⋃ j ∈ Finset.Ico m (m + k), Icc ((1 / 4 : ℝ) ^ (j + 1)) ((1 / 4 : ℝ) ^ j) := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      exact fun t ht ↦ mem_iUnion₂.mpr ⟨m, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self m⟩, ht⟩
    | succ k _ ih =>
      intro t ht; by_cases hmid : (1 / 4 : ℝ) ^ (m + k) ≤ t
      · obtain ⟨j, hj, hjt⟩ := mem_iUnion₂.mp (ih ⟨hmid, ht.2⟩)
        exact mem_iUnion₂.mpr ⟨j, Finset.mem_Ico.mpr
          ⟨(Finset.mem_Ico.mp hj).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2⟩, hjt⟩
      · exact mem_iUnion₂.mpr ⟨m + k, Finset.mem_Ico.mpr ⟨Nat.le_add_right m k,
          Nat.lt_succ_self (m + k)⟩, ⟨ht.1, le_of_not_ge hmid⟩⟩
  simpa [two_mul] using hstep m hm

private noncomputable def radialCutoff (m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  radialLogProfile m (‖x - puncturePoint‖ ^ 2)

private theorem radialCutoff_smooth_and_support {m : ℕ} (hm : 1 ≤ m) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialCutoff m) ∧
      HasCompactSupport (radialCutoff m) ∧ tsupport (radialCutoff m) ⊆ puncturedHalfPlane := by
  have hdiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radialCutoff m) :=
    (contDiff_radialLogProfile hm).comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hsupp_K : tsupport (radialCutoff m) ⊆
      Metric.closedBall puncturePoint (1 / 4) \ Metric.ball puncturePoint ((1 / 2 : ℝ) ^ (2 * m)) :=
    closure_minimal (fun x hx ↦ ⟨by
      rw [Metric.mem_closedBall, dist_eq_norm]; by_contra hgt
      exact Function.mem_support.mp hx (radialLogProfile_zero_of_gt (by nlinarith [not_le.mp hgt])),
      fun hlt ↦ Function.mem_support.mp hx (radialLogProfile_zero_of_lt hm
        ((sq_le_sq' (by linarith [norm_nonneg (x - puncturePoint),
            show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * m) by positivity])
          (dist_eq_norm x puncturePoint ▸ Metric.mem_ball.mp hlt).le).trans_eq
          (quarter_pow_eq_sq (2 * m)).symm))⟩) (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball)
  have hsub : tsupport (radialCutoff m) ⊆ puncturedHalfPlane := fun x hx ↦ by
    rcases hsupp_K hx with ⟨hx_cb, hx_nb⟩
    refine mem_puncturedHalfPlane_iff.mpr ⟨?_, fun heq ↦ hx_nb (by simp [heq])⟩
    have h1 := (abs_sub_coord_le_dist 1 x puncturePoint).trans (Metric.mem_closedBall.mp hx_cb)
    rw [puncturePoint_one] at h1; linarith [(abs_le.mp h1).1]
  exact ⟨hdiff, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall puncturePoint (1 / 4))
    ((subset_tsupport _).trans (hsupp_K.trans sdiff_subset)), hsub⟩

/-! ### 2. Failure of the $(2, 0)$-Hardy Inequality and Erratum Refutations -/

private theorem radialCutoff_lhs_ge {m : ℕ} (hm6 : 6 ≤ m) :
    ((m - 3 : ℕ) : ℝ) * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) / 64) ≤
      ∫ x in puncturedHalfPlane, |radialCutoff m x| ^ (2 : ℝ) *
        frontierDist puncturedHalfPlane x ^ ((0 : ℝ) - 2) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hum_diff, hum_supp, hum_sub⟩ := radialCutoff_smooth_and_support hm1
  let v₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  let ck : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ !₂[(3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k, 1]
  let rk : ℕ → ℝ := fun k ↦ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k
  let Bk : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ Metric.ball (ck k) (rk k)
  have hBk_dist : ∀ k x, x ∈ Bk k → (5 / 8 : ℝ) * (1 / 2 : ℝ) ^ k < dist x puncturePoint ∧
      dist x puncturePoint < (7 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := fun k x hx ↦ by
    have hck : dist (ck k) puncturePoint = (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      have hsq : dist (ck k) puncturePoint ^ 2 = ((3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 := by
        rw [dist_sq_two]; simp [ck]
      nlinarith [dist_nonneg (x := ck k) (y := puncturePoint),
        show (0 : ℝ) ≤ (3 / 4) * (1 / 2 : ℝ) ^ k by positivity]
    have hlt := Metric.mem_ball.mp hx
    have h1 := dist_triangle (ck k) x puncturePoint; rw [dist_comm (ck k) x] at h1
    have h2 := dist_triangle x (ck k) puncturePoint
    exact ⟨by dsimp [rk] at hlt; linarith, by dsimp [rk] at hlt; linarith⟩
  have hBk_disj : ∀ j k, j ≠ k → Disjoint (Bk j) (Bk k) := by
    have hlt_disj : ∀ {j k : ℕ}, j < k → Disjoint (Bk j) (Bk k) := fun {j k} hjk ↦ by
      rw [Set.disjoint_left]; intro x hxj hxk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hjk
      have hpow : (1 / 2 : ℝ) ^ (j + d + 1) ≤ (1 / 2) * (1 / 2 : ℝ) ^ j := by
        calc (1 / 2 : ℝ) ^ (j + d + 1) = (1 / 2) * (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ d := by ring
          _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ j * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
          _ = (1 / 2) * (1 / 2 : ℝ) ^ j := mul_one _
      have hpj_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
      nlinarith [(hBk_dist j x hxj).1, (hBk_dist (j + d + 1) x hxk).2]
    exact fun j k hne ↦ (lt_or_gt_of_ne hne).elim hlt_disj fun h ↦ (hlt_disj h).symm
  have hBk_sub : ∀ k ∈ Finset.Icc 3 (m - 1), Bk k ⊆ puncturedHalfPlane := fun k hk x hx ↦ by
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 / 8 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_Icc.mp hk).1).trans_eq
        (by norm_num)
    obtain ⟨hd_low, hd_high⟩ := hBk_dist k x hx
    refine mem_puncturedHalfPlane_iff.mpr
      ⟨?_, dist_pos.mp (lt_of_lt_of_le (by positivity) hd_low.le)⟩
    have h1 := (abs_sub_coord_le_dist 1 x puncturePoint).trans hd_high.le
    rw [puncturePoint_one] at h1; linarith [(abs_le.mp h1).1]
  have hint_L := integrableOn_weightedHardy_lhs isOpen_puncturedHalfPlane
    isDomain_puncturedHalfPlane.ne_univ (by norm_num : (0 : ℝ) < 2) 0 hum_diff hum_supp hum_sub
  let gl : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ∑ k ∈ Finset.Icc 3 (m - 1), (Bk k).indicator (fun _ ↦ (4 : ℝ) ^ k) x
  have hint_gl : IntegrableOn gl puncturedHalfPlane volume :=
    integrable_finset_sum_aux _ fun k _ ↦ (integrable_indicator_ball _ _ _).integrableOn
  have hpwise : ∀ x ∈ puncturedHalfPlane, gl x ≤
      |radialCutoff m x| ^ (2 : ℝ) * frontierDist puncturedHalfPlane x ^ ((0 : ℝ) - 2) :=
    fun x _ ↦ by
    by_cases hex : ∃ k ∈ Finset.Icc 3 (m - 1), x ∈ Bk k
    · obtain ⟨k, hk_mem, hxk⟩ := hex
      have hgl_eq : gl x = (4 : ℝ) ^ k := by
        dsimp [gl]; rw [Finset.sum_eq_single k
          (fun j _ hjk ↦ indicator_of_notMem (Set.disjoint_left.mp (hBk_disj k j hjk.symm) hxk) _)
          (fun hnot ↦ absurd hk_mem hnot), indicator_of_mem hxk]
      rw [hgl_eq]; rcases Finset.mem_Icc.mp hk_mem with ⟨hk3, hkm⟩
      obtain ⟨hd_low, hd_high⟩ := hBk_dist k x hxk
      have hpow_k3 : (1 / 2 : ℝ) ^ k ≤ 1 / 8 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk3).trans_eq (by norm_num)
      have hsx_low : (1 / 4 : ℝ) ^ m ≤ ‖x - puncturePoint‖ ^ 2 := by
        calc (1 / 4 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ (k + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = (1 / 4) * ((1 / 2 : ℝ) ^ k) ^ 2 := by rw [pow_succ, quarter_pow_eq_sq, mul_comm]
          _ ≤ ((5 / 8 : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 := by nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ k)]
          _ ≤ ‖x - puncturePoint‖ ^ 2 := dist_eq_norm x puncturePoint ▸
              sq_le_sq' (by linarith [dist_nonneg (x := x) (y := puncturePoint)]) hd_low.le
      have hsx_high : ‖x - puncturePoint‖ ^ 2 ≤ (1 / 4 : ℝ) ^ k :=
        dist_eq_norm x puncturePoint ▸
          (sq_le_sq' (by linarith [dist_nonneg (x := x) (y := puncturePoint)]) hd_high.le).trans
          (by rw [quarter_pow_eq_sq]; nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ k)])
      have hsx_32 : ‖x - puncturePoint‖ ^ 2 ≤ 1 / 32 :=
        hsx_high.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk3).trans (by norm_num))
      have hum1 : radialCutoff m x = 1 := radialLogProfile_one hm1 hsx_low hsx_32
      have hfd_eq : frontierDist puncturedHalfPlane x = ‖x - puncturePoint‖ := by
        rw [frontierDist_puncturedHalfPlane_near_puncture (by linarith), dist_eq_norm]
      have hnorm_pos : 0 < ‖x - puncturePoint‖ :=
        dist_eq_norm x puncturePoint ▸ lt_of_lt_of_le (by positivity) hd_low.le
      rw [hum1, abs_one, Real.one_rpow, one_mul, hfd_eq,
        zero_sub, Real.rpow_neg hnorm_pos.le, Real.rpow_two, ← one_div,
        le_div_iff₀ (pow_pos hnorm_pos 2)]
      exact (mul_le_mul_of_nonneg_left hsx_high (by positivity)).trans_eq
        (by rw [← mul_pow]; norm_num)
    · push Not at hex
      rw [show gl x = 0 from Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (hex k hk) _]
      exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (frontierDist_nonneg _ _) _)
  refine le_trans ?_ (setIntegral_mono_on hint_gl hint_L isOpen_puncturedHalfPlane.measurableSet
    hpwise)
  rw [integral_finset_sum_aux _ fun k _ ↦ (integrable_indicator_ball _ _ _).integrableOn]
  have hterm : ∀ k ∈ Finset.Icc 3 (m - 1),
      ∫ x in puncturedHalfPlane, (Bk k).indicator (fun _ ↦ (4 : ℝ) ^ k) x = v₀ / 64 :=
    fun k hk ↦ by
    rw [setIntegral_indicator Metric.isOpen_ball.measurableSet, inter_eq_right.mpr (hBk_sub k hk),
      setIntegral_const, smul_eq_mul, volume_real_ball_two (ck k) (by dsimp [rk]; positivity)]
    dsimp [rk, v₀]
    have hcancel : (4 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← quarter_pow_eq_sq, ← mul_pow]; norm_num
    calc (1 / 8 * (1 / 2 : ℝ) ^ k) ^ 2 * v₀ * (4 : ℝ) ^ k
        = ((4 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ 2) * (v₀ / 64) := by ring
      _ = v₀ / 64 := by rw [hcancel, one_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
    show m - 1 + 1 - 3 = m - 3 by omega, nsmul_eq_mul]

private theorem abs_deriv_radialLogProfile_inner {m : ℕ} (hm6 : 6 ≤ m) {Mη : ℝ}
    (hMη : ∀ y : ℝ, |deriv Real.smoothTransition y| ≤ Mη) {t : ℝ}
    (ht_low : (1 / 4 : ℝ) ^ (2 * m) ≤ t) (ht_high : t ≤ (1 / 4 : ℝ) ^ m) :
    |deriv (radialLogProfile m) t| ≤ Mη * (t⁻¹ / ((m : ℝ) * Real.log 4)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_low
  have ht_lt32 : t < 1 / 32 := ht_high.trans_lt
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hm6).trans_lt (by norm_num))
  have hev : radialLogProfile m =ᶠ[𝓝 t] fun y ↦
      Real.smoothTransition ((Real.log y + 2 * (m : ℝ) * Real.log 4) / ((m : ℝ) * Real.log 4)) := by
    filter_upwards [Ioo_mem_nhds ht_pos ht_lt32] with y hy
    have h2_one : Real.smoothTransition (32 * (1 / 16 - y)) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [hy.2])
    simp only [radialLogProfile, not_le.mpr hy.1, ↓reduceIte]; rw [h2_one, mul_one]
  rw [hev.deriv_eq]
  have h1 : HasDerivAt Real.smoothTransition _
      ((Real.log t + 2 * (m : ℝ) * Real.log 4) / ((m : ℝ) * Real.log 4)) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
      (by simp)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt
      (fun y ↦ (Real.log y + 2 * (m : ℝ) * Real.log 4) / ((m : ℝ) * Real.log 4))
      (t⁻¹ / ((m : ℝ) * Real.log 4)) t := by
    simpa using ((Real.hasDerivAt_log ht_pos.ne').add_const _).div_const _
  change |deriv (Real.smoothTransition ∘ fun y ↦
    (Real.log y + 2 * (m : ℝ) * Real.log 4) / ((m : ℝ) * Real.log 4)) t| ≤ _
  rw [(h1.comp t h2).deriv, abs_mul,
    abs_of_pos (div_pos (inv_pos.mpr ht_pos) (mul_pos hm_pos hlog4))]
  exact mul_le_mul_of_nonneg_right (hMη _) (by positivity)

private theorem abs_deriv_radialLogProfile_outer {m : ℕ} (hm6 : 6 ≤ m) {Mη : ℝ}
    (hMη : ∀ y : ℝ, |deriv Real.smoothTransition y| ≤ Mη) {t : ℝ} (ht_mid : 1 / 32 ≤ t) :
    |deriv (radialLogProfile m) t| ≤ 32 * Mη := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ht_gt_m : (1 / 4 : ℝ) ^ m < t :=
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hm6).trans_lt (by norm_num)).trans_le ht_mid
  have hev : radialLogProfile m =ᶠ[𝓝 t] fun y ↦ Real.smoothTransition (32 * (1 / 16 - y)) := by
    filter_upwards [lt_mem_nhds ht_gt_m] with y hy
    have hy_pos : 0 < y := lt_trans (by positivity) hy
    have hlog_ge : -(m : ℝ) * Real.log 4 ≤ Real.log y :=
      log_quarter_pow m ▸ Real.log_le_log (by positivity) hy.le
    have harg1 : 1 ≤ (Real.log y + 2 * (m : ℝ) * Real.log 4) / ((m : ℝ) * Real.log 4) := by
      rw [le_div_iff₀ (mul_pos hm_pos hlog4)]; linarith
    simp only [radialLogProfile, not_le.mpr hy_pos, ↓reduceIte]
    rw [Real.smoothTransition.one_of_one_le harg1, one_mul]
  rw [hev.deriv_eq]
  have h1 : HasDerivAt Real.smoothTransition _ (32 * (1 / 16 - t)) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
      (by simp)).differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ 32 * (1 / 16 - y)) (-32) t := by
    have hd := ((hasDerivAt_const t (1 / 16 : ℝ)).sub (hasDerivAt_id t)).const_mul 32
    convert hd using 1; · ext y; simp
    · ring
  change |deriv (Real.smoothTransition ∘ fun y : ℝ ↦ 32 * (1 / 16 - y)) t| ≤ _
  rw [(h1.comp t h2).deriv, abs_mul, show |(-32 : ℝ)| = 32 by norm_num, mul_comm]
  exact mul_le_mul_of_nonneg_left (hMη _) (by norm_num)

private theorem radialCutoff_rhs_le {m : ℕ} (hm6 : 6 ≤ m) {Mη : ℝ} (hMη_nn : 0 ≤ Mη)
    (hMη : ∀ y : ℝ, |deriv Real.smoothTransition y| ≤ Mη) :
    ∫ x in puncturedHalfPlane,
        ‖fderiv ℝ (radialCutoff m) x‖ ^ (2 : ℝ) * frontierDist puncturedHalfPlane x ^ (0 : ℝ) ≤
      (16 * Mη) ^ 2 * ((1 / 4) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) +
        64 * Mη ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) /
          (Real.log 4) ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨hum_diff, hum_supp, _⟩ := radialCutoff_smooth_and_support hm1
  let v₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hcongr : EqOn
      (fun x ↦ ‖fderiv ℝ (radialCutoff m) x‖ ^ (2 : ℝ) *
        frontierDist puncturedHalfPlane x ^ (0 : ℝ))
      (fun x ↦ ‖fderiv ℝ (radialCutoff m) x‖ ^ 2) puncturedHalfPlane := fun x _ ↦ by
    simp [Real.rpow_zero]
  rw [setIntegral_congr_fun isOpen_puncturedHalfPlane.measurableSet hcongr]
  have hF_supp : HasCompactSupport (fun x ↦ ‖fderiv ℝ (radialCutoff m) x‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hum_supp fun x hx ↦ by
      by_contra hx_not
      have hev : radialCutoff m =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx_not] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact Function.mem_support.mp hx (by simp [hev.fderiv_eq])
  have hint_F : Integrable (fun x ↦ ‖fderiv ℝ (radialCutoff m) x‖ ^ 2) volume :=
    (((hum_diff.continuous_fderiv (by simp)).norm).pow 2).integrable_of_hasCompactSupport hF_supp
  let B_out : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball puncturePoint (1 / 2)
  let Bj : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ Metric.ball puncturePoint (2 * (1 / 2 : ℝ) ^ j)
  let cj : ℕ → ℝ := fun j ↦ (4 * Mη / ((m : ℝ) * Real.log 4)) ^ 2 * (4 : ℝ) ^ j
  let gu : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ B_out.indicator (fun _ ↦ (16 * Mη) ^ 2) x +
    ∑ j ∈ Finset.Ico m (2 * m), (Bj j).indicator (fun _ ↦ cj j) x
  have hint_gu : Integrable gu volume := (integrable_indicator_ball _ _ _).add
    (integrable_finset_sum_aux _ fun j _ ↦ integrable_indicator_ball _ _ _)
  have hgu_nn : ∀ x, 0 ≤ gu x := fun x ↦ add_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)
    (Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ by dsimp [cj]; positivity) x)
  have hpwise : ∀ x, ‖fderiv ℝ (radialCutoff m) x‖ ^ 2 ≤ gu x := fun x ↦ by
    let t : ℝ := ‖x - puncturePoint‖ ^ 2
    have hchain := norm_fderiv_comp_norm_sq
      ((contDiff_radialLogProfile hm1).differentiable (by simp)) x
    have hzero_case : deriv (radialLogProfile m) t = 0 →
        ‖fderiv ℝ (radialCutoff m) x‖ ^ 2 ≤ gu x := fun hd0 ↦ by
      have hf0 : ‖fderiv ℝ (radialCutoff m) x‖ = 0 :=
        le_antisymm (hchain.trans_eq (by simp [t, hd0])) (norm_nonneg _)
      rw [hf0]; simpa using hgu_nn x
    by_cases ht_low : t < (1 / 4 : ℝ) ^ (2 * m)
    · have hev : radialLogProfile m =ᶠ[𝓝 t] 0 := by
        filter_upwards [gt_mem_nhds ht_low] with y hy using radialLogProfile_zero_of_lt hm1 hy.le
      exact hzero_case (by simpa using hev.deriv_eq)
    · by_cases ht_in : t ≤ (1 / 4 : ℝ) ^ m
      · obtain ⟨j, hj_mem, hjt⟩ := mem_iUnion₂.mp
          (Icc_subset_biUnion_dyadic m hm1 ⟨not_lt.mp ht_low, ht_in⟩)
        have hnorm_ge : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j ≤ ‖x - puncturePoint‖ := by
          have hsq : ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j) ^ 2 ≤ ‖x - puncturePoint‖ ^ 2 := by
            have heq : ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j) ^ 2 = (1 / 4 : ℝ) ^ (j + 1) := by
              rw [pow_succ, quarter_pow_eq_sq]; ring
            exact heq.trans_le hjt.1
          nlinarith [norm_nonneg (x - puncturePoint),
            show (0 : ℝ) ≤ (1 / 2) * (1 / 2 : ℝ) ^ j by positivity]
        have hnorm_pos : 0 < ‖x - puncturePoint‖ := lt_of_lt_of_le (by positivity) hnorm_ge
        have hd_le := abs_deriv_radialLogProfile_inner hm6 hMη (not_lt.mp ht_low) ht_in
        have hinv_le : ‖x - puncturePoint‖⁻¹ ≤ 2 * (2 : ℝ) ^ j :=
          (inv_le_comm₀ hnorm_pos (by positivity)).mpr
            ((show (2 * (2 : ℝ) ^ j)⁻¹ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j by
              rw [mul_inv, ← inv_pow]; norm_num).trans_le hnorm_ge)
        have hf_le : ‖fderiv ℝ (radialCutoff m) x‖ ≤
            (4 * Mη / ((m : ℝ) * Real.log 4)) * (2 : ℝ) ^ j := by
          have ht_eq : t⁻¹ * ‖x - puncturePoint‖ = ‖x - puncturePoint‖⁻¹ := by
            dsimp [t]; field_simp [hnorm_pos.ne']
          refine hchain.trans ?_
          calc 2 * |deriv (radialLogProfile m) t| * ‖x - puncturePoint‖
              ≤ 2 * (Mη * (t⁻¹ / ((m : ℝ) * Real.log 4))) * ‖x - puncturePoint‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le zero_le_two)
                  hnorm_pos.le
            _ = (2 * Mη / ((m : ℝ) * Real.log 4)) * ‖x - puncturePoint‖⁻¹ := by rw [← ht_eq]; ring
            _ ≤ (2 * Mη / ((m : ℝ) * Real.log 4)) * (2 * (2 : ℝ) ^ j) :=
                mul_le_mul_of_nonneg_left hinv_le (by positivity)
            _ = (4 * Mη / ((m : ℝ) * Real.log 4)) * (2 : ℝ) ^ j := by ring
        have hsq_le : ‖fderiv ℝ (radialCutoff m) x‖ ^ 2 ≤ cj j :=
          (sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ (radialCutoff m) x),
            show (0 : ℝ) ≤ (4 * Mη / ((m : ℝ) * Real.log 4)) * (2 : ℝ) ^ j by positivity])
            hf_le).trans_eq (by
              dsimp [cj]; rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num)
        have hx_Bj : x ∈ Bj j := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hpos_j : (0 : ℝ) < ((1 / 2 : ℝ) ^ j) ^ 2 := by positivity
          have h1 : ‖x - puncturePoint‖ ^ 2 < (2 * (1 / 2 : ℝ) ^ j) ^ 2 := by
            calc ‖x - puncturePoint‖ ^ 2 ≤ (1 / 4 : ℝ) ^ j := hjt.2
              _ = ((1 / 2 : ℝ) ^ j) ^ 2 := quarter_pow_eq_sq j
              _ < (2 * (1 / 2 : ℝ) ^ j) ^ 2 := by nlinarith
          nlinarith [norm_nonneg (x - puncturePoint),
            show (0 : ℝ) < 2 * (1 / 2 : ℝ) ^ j by positivity]
        refine hsq_le.trans (le_add_of_nonneg_of_le (indicator_nonneg (fun _ _ ↦ sq_nonneg _) x) ?_)
        have hsing : (Bj j).indicator (fun _ ↦ cj j) x ≤
            ∑ i ∈ Finset.Ico m (2 * m), (Bj i).indicator (fun _ ↦ cj i) x :=
          Finset.single_le_sum (f := fun i ↦ (Bj i).indicator (fun _ ↦ cj i) x)
            (fun i _ ↦ indicator_nonneg (fun _ _ ↦ by dsimp [cj]; positivity) x) hj_mem
        exact (indicator_of_mem hx_Bj (fun _ ↦ cj j)).symm.trans_le hsing
      · by_cases ht_mid : t < 1 / 32
        · have hev : radialLogProfile m =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
            filter_upwards [Ioo_mem_nhds (not_le.mp ht_in) ht_mid] with y hy
            exact radialLogProfile_one hm1 hy.1.le hy.2.le
          exact hzero_case (by simpa using hev.deriv_eq)
        · by_cases ht_out : t ≤ 1 / 16
          · have hd_le := abs_deriv_radialLogProfile_outer hm6 hMη (not_lt.mp ht_mid)
            have hnorm_le : ‖x - puncturePoint‖ ≤ 1 / 4 := by
              nlinarith [ht_out, norm_nonneg (x - puncturePoint)]
            have hf_le : ‖fderiv ℝ (radialCutoff m) x‖ ≤ 16 * Mη :=
              hchain.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hd_le zero_le_two) hnorm_le
                (norm_nonneg _) (by positivity)).trans_eq (by ring))
            have hx_Bout : x ∈ B_out := by rw [Metric.mem_ball, dist_eq_norm]; linarith
            refine (sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ (radialCutoff m) x)])
              hf_le).trans ?_
            dsimp [gu]; rw [indicator_of_mem hx_Bout]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦
              indicator_nonneg (fun _ _ ↦ by dsimp [cj]; positivity) x)
          · have hev : radialLogProfile m =ᶠ[𝓝 t] 0 := by
              filter_upwards [lt_mem_nhds (not_le.mp ht_out)] with y hy
              exact radialLogProfile_zero_of_gt hy.le
            exact hzero_case (by simpa using hev.deriv_eq)
  refine ((setIntegral_le_integral hint_F (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans
    (integral_mono hint_F hint_gu hpwise)).trans ?_
  dsimp [gu]
  rw [integral_add (integrable_indicator_ball _ _ _)
    (integrable_finset_sum_aux _ fun j _ ↦ integrable_indicator_ball _ _ _),
    integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
    volume_real_ball_two puncturePoint (by norm_num : (0 : ℝ) < 1 / 2),
    integral_finset_sum_aux _ fun j _ ↦ integrable_indicator_ball _ _ _]
  have hsum_eq : ∑ j ∈ Finset.Ico m (2 * m), ∫ x, (Bj j).indicator (fun _ ↦ cj j) x =
      64 * Mη ^ 2 * v₀ / ((m : ℝ) * (Real.log 4) ^ 2) := by
    have hterm : ∀ j ∈ Finset.Ico m (2 * m),
        ∫ x, (Bj j).indicator (fun _ ↦ cj j) x =
          64 * Mη ^ 2 * v₀ / ((m : ℝ) * Real.log 4) ^ 2 := fun j _ ↦ by
      rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
        volume_real_ball_two puncturePoint (by positivity)]
      dsimp [cj, v₀]
      have hcancel : (4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j) ^ 2 = 1 := by
        rw [← quarter_pow_eq_sq, ← mul_pow]; norm_num
      calc (2 * (1 / 2 : ℝ) ^ j) ^ 2 * v₀ * ((4 * Mη / ((m : ℝ) * Real.log 4)) ^ 2 * (4 : ℝ) ^ j)
          = ((4 : ℝ) ^ j * ((1 / 2 : ℝ) ^ j) ^ 2) *
              (64 * Mη ^ 2 * v₀ / ((m : ℝ) * Real.log 4) ^ 2) := by ring
        _ = 64 * Mη ^ 2 * v₀ / ((m : ℝ) * Real.log 4) ^ 2 := by rw [hcancel, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
      show 2 * m - m = m by omega, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hl_ne : Real.log 4 ≠ 0 := hlog4.ne'
    field_simp
  rw [hsum_eq]
  have hm1_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hdiv_le : 64 * Mη ^ 2 * v₀ / ((m : ℝ) * (Real.log 4) ^ 2) ≤
      64 * Mη ^ 2 * v₀ / (Real.log 4) ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hm1_ge)) (by positivity)
  dsimp [v₀]; linarith

/-- Under standard Lean axioms, `puncturedHalfPlane` does not admit the $(2, 0)$-Hardy
inequality. -/
theorem not_admitsWeightedHardy_puncturedHalfPlane :
    ¬ AdmitsWeightedHardy puncturedHalfPlane 2 0 := by
  rw [admitsWeightedHardy_iff_fderiv]; rintro ⟨C, hC_pos, hHardy⟩
  obtain ⟨Mη, hMη_nn, hMη⟩ := exists_deriv_smoothTransition_bound
  let v₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let M_rhs : ℝ := (16 * Mη) ^ 2 * ((1 / 4) * v₀) + 64 * Mη ^ 2 * v₀ / (Real.log 4) ^ 2
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (64 * (C * M_rhs + 1) / v₀ + 6)
  let m : ℕ := max 6 m₀
  have hm6 : 6 ≤ m := le_max_left 6 m₀
  obtain ⟨hum_diff, hum_supp, hum_sub⟩ :=
    radialCutoff_smooth_and_support (Nat.le_trans (by decide : 1 ≤ 6) hm6)
  have hineq : ((m - 3 : ℕ) : ℝ) * (v₀ / 64) ≤ C * M_rhs :=
    (radialCutoff_lhs_ge hm6).trans ((hHardy _ hum_diff hum_supp hum_sub).trans
      (mul_le_mul_of_nonneg_left (radialCutoff_rhs_le hm6 hMη_nn hMη) hC_pos.le))
  have hm_sub : (m : ℝ) - 3 = ((m - 3 : ℕ) : ℝ) :=
    (Nat.cast_sub (Nat.le_trans (by decide : 3 ≤ 6) hm6)).symm
  rw [← hm_sub] at hineq
  have hgt : 64 * (C * M_rhs + 1) / v₀ + 6 < (m : ℝ) :=
    lt_of_lt_of_le hm₀ (Nat.cast_le.mpr (le_max_right 6 m₀))
  have h2 := (div_lt_iff₀ hv₀_pos).mp (by linarith : 64 * (C * M_rhs + 1) / v₀ < (m : ℝ) - 3)
  linarith

/-- Counterexample refuting the unlocalized visual boundary criterion: `puncturedHalfPlane` is a
proper planar domain ($n = 2$) satisfying `UnlocalizedVisualBoundaryContentCondition` at $c = 4$,
$\lambda = 1$, $C = 1 / 2$, yet failing `AdmitsWeightedHardy` at $p = 2$, $\beta = 0 < 2 - 2 + 1$.
-/
theorem errata_unlocalized_visual_criterion_counterexample :
    IsDomain puncturedHalfPlane ∧
      UnlocalizedVisualBoundaryContentCondition puncturedHalfPlane 4 1 (1 / 2) ∧
      ¬ AdmitsWeightedHardy puncturedHalfPlane 2 0 :=
  ⟨isDomain_puncturedHalfPlane,
    unlocalizedVisualBoundaryContentCondition_puncturedHalfPlane,
    not_admitsWeightedHardy_puncturedHalfPlane⟩

/-- Refutation of the universally quantified unlocalized visual boundary implication in
$\mathbb{R}^2$. -/
theorem not_unlocalized_visual_criterion :
    ¬ (∀ Ω : Set (EuclideanSpace ℝ (Fin 2)), IsDomain Ω →
        ∀ {p s c C β : ℝ}, 1 < p → 0 ≤ s → s ≤ (2 : ℝ) → 1 ≤ c → 0 < C →
          UnlocalizedVisualBoundaryContentCondition Ω c s C →
          β < p - (2 : ℝ) + s → AdmitsWeightedHardy Ω p β) := fun hall ↦
  not_admitsWeightedHardy_puncturedHalfPlane
    (hall puncturedHalfPlane isDomain_puncturedHalfPlane
      (p := 2) (s := 1) (c := 4) (C := 1 / 2) (β := 0)
      one_lt_two zero_le_one (by norm_num) (by norm_num) (by norm_num)
      unlocalizedVisualBoundaryContentCondition_puncturedHalfPlane (by norm_num))

end Papers.arxiv_2609_22407
