module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Kewarth, "Boundary and Interior of
   Root Sets of Power Series", arXiv:2610.36279v1, https://arxiv.org/abs/2610.36279v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36279.InteriorCriterion
public import Papers.arxiv_2610_36279.Annulus
public import Papers.arxiv_2610_36279.HausdorffDimension
public import Papers.arxiv_2610_36279.SeparationEstimates

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Lebesgue Measure Zero and Hausdorff Dimension on the Relative Boundary

This module formalizes Section 6 (`\label{m0lemma}`, Lemma 6.1), Theorem 1.3 (`\label{thm3}`),
and Theorem 1.2 (`\label{hthm}`) of `Interiorpts.tex`:
1. `exists_ball_subset_interior_rootSet_near_boundary` (Lemma 6.1): around every nonreal boundary
   parameter $\lambda \in \partial \mathcal{M}_M \setminus \mathbb{R}$ with
   $\|\lambda\| < (M + 1)^{-1/2}$, there exist constants $a, C > 0$ and $N_0 \in \mathbb{N}$ such
   that for all $N > N_0$, some root $\lambda_N$ of the degree-$N$ truncation satisfies
   $\|\lambda_N - \lambda\| < C \|\lambda\|^{N+1}$ and
   $B(\lambda_N, a \|\lambda\|^{N+1}) \subseteq \mathrm{int}\,\mathcal{M}_M$.
2. `volume_boundaryM_eq_zero` (Theorem 1.3): for every integer $M \ge 1$, the relative boundary
   $\partial \mathcal{M}_M$ has two-dimensional Lebesgue measure zero.
3. `hausdorffMeasure_and_dimH_and_osc_of_mem_boundaryM` (Theorem 1.2): for every integer $M \ge 1$
   and every $\lambda \in \partial \mathcal{M}_M \setminus \mathbb{R}$, with similarity exponent
   $s(\lambda) = \log(M + 1) / (-\log \|\lambda\|)$, one has
   $0 < \mathcal{H}^{s(\lambda)}(A_{\lambda, M}) < \infty$, $\dim_H(A_{\lambda, M}) = s(\lambda)$,
   and the Open Set Condition holds for $\{f_{s, \lambda}\}_{s \in T_M}$.

## Main declarations

- `exists_ball_subset_interior_rootSet_near_boundary`: Lemma 6.1 (`\label{m0lemma}`), producing
  polynomial-root balls in $\mathrm{int}\,\mathcal{M}_M$ accumulating geometrically at nonreal
  boundary points inside the critical circle.
- `volume_boundaryM_eq_zero`: Theorem 1.3 (`\label{thm3}`), showing
  $\mathrm{volume}(\partial \mathcal{M}_M) = 0$.
- `hausdorffMeasure_and_dimH_and_osc_of_mem_boundaryM`: Theorem 1.2 (`\label{hthm}`), establishing
  positive finite Hausdorff measure, the Hausdorff dimension formula, and the Open Set Condition
  for attractors at nonreal boundary parameters.

## Source correspondence

- `Interiorpts.tex` (Section 6, Lemma 6.1 `\label{m0lemma}`):
  `exists_ball_subset_interior_rootSet_near_boundary`.
- `Interiorpts.tex` (Section 1, Theorem 1.3 `\label{thm3}` & Section 6 proof):
  `volume_boundaryM_eq_zero`.
- `Interiorpts.tex` (Section 1, Theorem 1.2 `\label{hthm}` & Section 5 proof):
  `hausdorffMeasure_and_dimH_and_osc_of_mem_boundaryM`.
-/

public section

namespace Papers.arxiv_2610_36279

section BoundaryInteriorBalls

open Filter Metric Set
open scoped Topology

private lemma exists_small_closedBall_params {M : ℕ} {p : ℕ → ℤ}
    (hp : ∀ j, 1 ≤ j → p j ∈ coeffE M) {lam : ℂ} (hlam_ball : lam ∈ Metric.ball (0 : ℂ) 1)
    (hderiv_ne : derivSeries p lam ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hlam_pos : 0 < ‖lam‖) :
    ∃ r₀ > 0,
      Metric.closedBall lam r₀ ⊆ Metric.ball (0 : ℂ) 1 ∧
      r₀ < ρ ∧
      r₀ ≤ ‖lam‖ / 2 ∧
      (∀ z ∈ Metric.closedBall lam r₀,
        ‖derivSeries p z - derivSeries p lam‖ < ‖derivSeries p lam‖ / 4) ∧
      (∀ z ∈ Metric.sphere lam r₀, evalSeries p z ≠ 0) := by
  obtain ⟨Cp, hCp⟩ := exists_bound_of_one_le_mem_coeffE hp
  set d : ℝ := ‖derivSeries p lam‖
  have hd : 0 < d := norm_pos_iff.mpr hderiv_ne
  have hderiv_cont : ContinuousAt (derivSeries p) lam :=
    (continuousOn_derivSeries hCp).continuousAt (Metric.isOpen_ball.mem_nhds hlam_ball)
  have hnhds1 : {z : ℂ | ‖derivSeries p z - derivSeries p lam‖ < d / 4} ∈ 𝓝 lam := by
    have h := Metric.tendsto_nhds.mp hderiv_cont (d / 4) (by positivity)
    filter_upwards [h] with z hz
    simpa [Complex.dist_eq] using hz
  have hf_an : AnalyticAt ℂ (evalSeries p) lam := analyticOnNhd_evalSeries hCp lam hlam_ball
  have hnhds2 : {z : ℂ | z ≠ lam → evalSeries p z ≠ 0} ∈ 𝓝 lam := by
    rcases hf_an.eventually_eq_zero_or_eventually_ne_zero with heq0 | hne0
    · exfalso
      have hderiv0 : deriv (evalSeries p) lam = 0 := by
        rw [Filter.EventuallyEq.deriv_eq heq0]; simp
      rw [deriv_evalSeries_eq hCp hlam_ball] at hderiv0
      exact hderiv_ne hderiv0
    · rw [eventually_nhdsWithin_iff] at hne0
      exact hne0
  have hinter : Metric.ball (0 : ℂ) 1 ∩
      ({z : ℂ | ‖derivSeries p z - derivSeries p lam‖ < d / 4} ∩
       {z : ℂ | z ≠ lam → evalSeries p z ≠ 0}) ∈ 𝓝 lam :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hlam_ball) (Filter.inter_mem hnhds1 hnhds2)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hinter
  let r₀ : ℝ := min (δ / 2) (min (ρ / 2) (‖lam‖ / 2))
  have hr₀_pos : 0 < r₀ :=
    lt_min (half_pos hδ_pos) (lt_min (half_pos hρ) (half_pos hlam_pos))
  have hr₀_δ : r₀ ≤ δ :=
    (min_le_left _ _).trans (half_le_self hδ_pos.le)
  have hr₀_ρ : r₀ < ρ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ)
  have hr₀_lam : r₀ ≤ ‖lam‖ / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsub_δ : Metric.closedBall lam r₀ ⊆ Metric.closedBall lam δ :=
    Metric.closedBall_subset_closedBall hr₀_δ
  refine ⟨r₀, hr₀_pos, fun z hz ↦ (hδ_sub (hsub_δ hz)).1, hr₀_ρ, hr₀_lam,
    fun z hz ↦ (hδ_sub (hsub_δ hz)).2.1, fun z hz ↦ ?_⟩
  have hz_ne : z ≠ lam := by
    intro hzeq
    rw [Metric.mem_sphere, hzeq, dist_self] at hz
    linarith
  exact (hδ_sub (hsub_δ (Metric.sphere_subset_closedBall hz))).2.2 hz_ne

private lemma closedBall_norm_upper_lt_one {lam : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsub : Metric.closedBall lam r₀ ⊆ Metric.ball (0 : ℂ) 1) :
    ‖lam‖ + r₀ < 1 := by
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hmem : (r₀ : ℂ) ∈ Metric.closedBall (0 : ℂ) r₀ := by
      simp [Metric.mem_closedBall, abs_of_pos hr₀]
    have hb := hsub hmem
    simpa [Metric.mem_ball, abs_of_pos hr₀] using hb
  · have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
    let w : ℂ := lam + ((r₀ / ‖lam‖ : ℝ) : ℂ) * lam
    have hw_dist : dist w lam = r₀ := by
      rw [Complex.dist_eq]
      have hsub_eq : w - lam = ((r₀ / ‖lam‖ : ℝ) : ℂ) * lam := by dsimp [w]; ring
      rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hr₀ hlam_pos), div_mul_cancel₀ _ hlam_pos.ne']
    have hw_mem : w ∈ Metric.closedBall lam r₀ := by
      rw [Metric.mem_closedBall]; exact hw_dist.le
    have hw_norm : ‖w‖ = ‖lam‖ + r₀ := by
      have hw_eq : w = ((1 + r₀ / ‖lam‖ : ℝ) : ℂ) * lam := by
        dsimp [w]; push_cast; ring
      rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), add_mul, one_mul, div_mul_cancel₀ _ hlam_pos.ne']
    have hb := hsub hw_mem
    rw [Metric.mem_ball, dist_zero_right, hw_norm] at hb
    exact hb

private lemma exists_large_N_thresholds {M : ℕ} {p : ℕ → ℤ}
    (hp : ∀ j, 1 ≤ j → p j ∈ coeffE M) {lam : ℂ} (hlam_pos : 0 < ‖lam‖)
    {r₀ r_max d m_sph C a : ℝ} (hr₀ : 0 < r₀) (hr_max0 : 0 ≤ r_max) (hr_max1 : r_max < 1)
    (hlam_rmax : ‖lam‖ + r₀ ≤ r_max) (hd : 0 < d) (hm_sph : 0 < m_sph) (hC : 0 < C) (ha : 0 < a) :
    ∃ N₂ : ℕ, ∀ N ≥ N₂,
      (M : ℝ) * ((N : ℝ) + 1) * r_max ^ N / (1 - r_max) ^ 2 < d / 4 ∧
      (M : ℝ) * r_max ^ (N + 1) / (1 - r_max) < m_sph ∧
      (C + a) * ‖lam‖ ^ (N + 1) ≤ r₀ ∧
      ((N : ℝ) + 1) * ((C + a) * ‖lam‖ ^ N) ≤ 1 / 2 := by
  have _ := hp
  have h1r : 0 < 1 - r_max := sub_pos.mpr hr_max1
  have hrn : ‖r_max‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hr_max0] using hr_max1
  have hnpow : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * r_max ^ N) atTop (𝓝 0) := by
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hrn).summable.tendsto_atTop_zero
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_max0 hr_max1
    simpa using (h1.add h2).congr fun N : ℕ ↦ by ring
  have ht1 : Tendsto (fun N : ℕ ↦ (M : ℝ) * ((N : ℝ) + 1) * r_max ^ N / (1 - r_max) ^ 2)
      atTop (𝓝 0) := by
    have hm := (hnpow.const_mul (M : ℝ)).div_const ((1 - r_max) ^ 2)
    simpa [mul_assoc] using hm
  have hpow_r : Tendsto (fun N : ℕ ↦ r_max ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr_max0 hr_max1).comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun N : ℕ ↦ (M : ℝ) * r_max ^ (N + 1) / (1 - r_max)) atTop (𝓝 0) := by
    simpa using (hpow_r.const_mul (M : ℝ)).div_const (1 - r_max)
  have hlam1 : ‖lam‖ < 1 := by
    calc ‖lam‖ ≤ ‖lam‖ + r₀ := by linarith
      _ ≤ r_max := hlam_rmax
      _ < 1 := hr_max1
  have hpow_l : Tendsto (fun N : ℕ ↦ ‖lam‖ ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam1).comp (tendsto_add_atTop_nat 1)
  have ht3 : Tendsto (fun N : ℕ ↦ (C + a) * ‖lam‖ ^ (N + 1)) atTop (𝓝 0) := by
    simpa using hpow_l.const_mul (C + a)
  have hlam_rn : ‖‖lam‖‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hlam_pos.le] using hlam1
  have hnpow_l : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * ‖lam‖ ^ N) atTop (𝓝 0) := by
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hlam_rn).summable.tendsto_atTop_zero
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam1
    simpa using (h1.add h2).congr fun N : ℕ ↦ by ring
  have ht4 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * ((C + a) * ‖lam‖ ^ N)) atTop (𝓝 0) := by
    simpa [mul_left_comm, mul_assoc] using hnpow_l.const_mul (C + a)
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht1 (d / 4) (by positivity))
  obtain ⟨A₂, hA₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht2 m_sph hm_sph)
  obtain ⟨A₃, hA₃⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht3 r₀ hr₀)
  obtain ⟨A₄, hA₄⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht4 (1 / 2) (by positivity))
  refine ⟨max (max A₁ A₂) (max A₃ A₄), fun N hN ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := hA₁ N (((le_max_left _ _).trans (le_max_left _ _)).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  · have h := hA₂ N (((le_max_right _ _).trans (le_max_left _ _)).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  · have h := hA₃ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le
  · have h := hA₄ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h.le

/-- **Lemma 6.1** (`\label{m0lemma}`): Let $\lambda \in \partial \mathcal{M}_M \setminus \mathbb{R}$
satisfy $\|\lambda\| < (M + 1)^{-1/2}$. Then there exist constants $a, C > 0$ and an integer
$N_0 \in \mathbb{N}$ such that for every $N > N_0$, there is a parameter $\lambda_N \in \mathbb{C}$
with $\|\lambda_N - \lambda\| < C \|\lambda\|^{N+1}$ and
$B(\lambda_N, a \|\lambda\|^{N+1}) \subseteq \mathrm{int}\,\mathcal{M}_M$. -/
theorem exists_ball_subset_interior_rootSet_near_boundary {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam : lam ∈ boundaryM M) (hlam_im : lam.im ≠ 0)
    (hlam_lt : ‖lam‖ < 1 / Real.sqrt ((M : ℝ) + 1)) :
    ∃ a > 0, ∃ C > 0, ∃ N₀ : ℕ, ∀ N > N₀, ∃ lam_N : ℂ,
      ‖lam_N - lam‖ < C * ‖lam‖ ^ (N + 1) ∧
      Metric.ball lam_N (a * ‖lam‖ ^ (N + 1)) ⊆ interior (rootSet M) := by
  obtain ⟨hlam_ball, p, hp0, hp, hroot⟩ :=
    mem_rootSet_iff.mp (boundaryM_subset_rootSet M hlam)
  have hlam_ne : lam ≠ 0 := fun h0 ↦ hlam_im (by simp [h0])
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hlam_norm1 : ‖lam‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hlam_ball
  have hderiv_ne : derivSeries p lam ≠ 0 :=
    derivSeries_ne_zero_of_evalSeries_eq_zero hM hp0 hp hlam_ball hlam_im hlam_lt.le hroot
  set d : ℝ := ‖derivSeries p lam‖
  have hd : 0 < d := norm_pos_iff.mpr hderiv_ne
  have hK_ne : ({lam} : Set ℂ).Nonempty := Set.singleton_nonempty lam
  have hKc : IsCompact ({lam} : Set ℂ) := isCompact_singleton
  have hK_sub : ({lam} : Set ℂ) ⊆ {z ∈ rootSet M | z.im ≠ 0} := by
    rintro z rfl
    exact ⟨boundaryM_subset_rootSet M hlam, hlam_im⟩
  have hK_int : ∀ w ∈ ({lam} : Set ℂ), interior (attractorSet M w) = ∅ := by
    rintro w rfl
    exact interior_attractorSet_eq_empty_of_norm_lt hlam_lt
  obtain ⟨ε, hε, ρ, hρ, N₁, hN₁⟩ :=
    exists_mem_interior_rootSet_of_near_compact hM hK_ne hKc hK_sub hK_int
      (by positivity : 0 < d / 4)
  obtain ⟨r₀, hr₀, hsub_ball, hr₀_ρ, _, hderiv_var, hsphere_ne⟩ :=
    exists_small_closedBall_params hp hlam_ball hderiv_ne hρ hlam_pos
  have hr_max1 : ‖lam‖ + r₀ < 1 := closedBall_norm_upper_lt_one hr₀ hsub_ball
  set r_max : ℝ := ‖lam‖ + r₀
  have hr_max0 : 0 ≤ r_max := by positivity
  obtain ⟨Cp, hCp⟩ := exists_bound_of_one_le_mem_coeffE hp
  have hsphere_ne_set : (Metric.sphere lam r₀).Nonempty := by
    refine ⟨lam + (r₀ : ℂ), ?_⟩
    simp [abs_of_pos hr₀]
  have hsphere_cont : ContinuousOn (fun z : ℂ ↦ ‖evalSeries p z‖) (Metric.sphere lam r₀) :=
    continuous_norm.comp_continuousOn ((continuousOn_evalSeries hCp).mono
      (Metric.sphere_subset_closedBall.trans hsub_ball))
  obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
    (isCompact_sphere lam r₀).exists_isMinOn hsphere_ne_set hsphere_cont
  set m_sph : ℝ := ‖evalSeries p z_min‖
  have hm_sph : 0 < m_sph := norm_pos_iff.mpr (hsphere_ne z_min hz_min_mem)
  let C : ℝ := 2 * (M : ℝ) / (d * (1 - ‖lam‖)) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hM)
  have h1lam : 0 < 1 - ‖lam‖ := sub_pos.mpr hlam_norm1
  have hC : 0 < C := by dsimp [C]; positivity
  let a : ℝ := ε / (3 * d + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N₂, hN₂⟩ :=
    exists_large_N_thresholds hp hlam_pos hr₀ hr_max0 hr_max1 le_rfl hd hm_sph hC ha
  refine ⟨a, ha, C, hC, max N₁ N₂, fun N hN ↦ ?_⟩
  have hN_gt1 : N > N₁ := lt_of_le_of_lt (le_max_left N₁ N₂) hN
  have hN_ge2 : N ≥ N₂ := le_of_lt (lt_of_le_of_lt (le_max_right N₁ N₂) hN)
  obtain ⟨ht1, ht2, ht3, ht4⟩ := hN₂ N hN_ge2
  have hclosed_norm : ∀ z ∈ Metric.closedBall lam r₀, ‖z‖ ≤ r_max := fun z hz ↦ by
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    calc ‖z‖ = ‖(z - lam) + lam‖ := by ring_nf
      _ ≤ ‖z - lam‖ + ‖lam‖ := norm_add_le _ _
      _ ≤ r₀ + ‖lam‖ := by linarith
      _ = r_max := add_comm _ _
  have hderiv_poly_bound : ∀ z ∈ Metric.closedBall lam r₀,
      ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) - derivSeries p lam‖ <
        d / 2 := by
    intro z hz
    have hzr : ‖z‖ ≤ r_max := hclosed_norm z hz
    have hz1 : ‖z‖ < 1 := hzr.trans_lt hr_max1
    have htail := norm_derivSeries_tail_le (M := M) (N := N) (fun j hj ↦ hp j (by omega)) hz1
    rw [← eval_derivative_coeffPoly] at htail
    have hnum : (M : ℝ) * ((N : ℝ) + 1) * ‖z‖ ^ N ≤ (M : ℝ) * ((N : ℝ) + 1) * r_max ^ N := by
      gcongr
    have hden : (1 - r_max) ^ 2 ≤ (1 - ‖z‖) ^ 2 := by
      gcongr
    have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
    have h1r : 0 < 1 - r_max := sub_pos.mpr hr_max1
    have htail' : ‖derivSeries p z -
        Polynomial.eval z (Polynomial.derivative (coeffPoly N p))‖ < d / 4 := by
      calc ‖derivSeries p z - Polynomial.eval z (Polynomial.derivative (coeffPoly N p))‖
        _ ≤ (M : ℝ) * ((N : ℝ) + 1) * ‖z‖ ^ N / (1 - ‖z‖) ^ 2 := htail
        _ ≤ (M : ℝ) * ((N : ℝ) + 1) * r_max ^ N / (1 - r_max) ^ 2 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ < d / 4 := ht1
    have hvar := hderiv_var z hz
    calc ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) - derivSeries p lam‖
      _ = ‖(derivSeries p z - derivSeries p lam) -
            (derivSeries p z - Polynomial.eval z (Polynomial.derivative (coeffPoly N p)))‖ := by
          ring_nf
      _ ≤ ‖derivSeries p z - derivSeries p lam‖ +
            ‖derivSeries p z - Polynomial.eval z (Polynomial.derivative (coeffPoly N p))‖ :=
          norm_sub_le _ _
      _ < d / 4 + d / 4 := add_lt_add hvar htail'
      _ = d / 2 := by ring
  have hrouche_sph : ∀ z ∈ Metric.sphere lam r₀,
      ‖evalSeries p z - Polynomial.eval z (coeffPoly N p)‖ < ‖evalSeries p z‖ := by
    intro z hz
    have hzc : z ∈ Metric.closedBall lam r₀ := Metric.sphere_subset_closedBall hz
    have hzr : ‖z‖ ≤ r_max := hclosed_norm z hzc
    have hz1 : ‖z‖ < 1 := hzr.trans_lt hr_max1
    have hsub := norm_evalSeries_sub_coeffPoly_le (M := M) (N := N)
      (fun j hj ↦ hp j (by omega)) hz1
    have hnum : (M : ℝ) * ‖z‖ ^ (N + 1) ≤ (M : ℝ) * r_max ^ (N + 1) := by gcongr
    have hden : 1 - r_max ≤ 1 - ‖z‖ := by linarith
    have hlt : ‖evalSeries p z - Polynomial.eval z (coeffPoly N p)‖ < m_sph := by
      calc ‖evalSeries p z - Polynomial.eval z (coeffPoly N p)‖
        _ ≤ (M : ℝ) * ‖z‖ ^ (N + 1) / (1 - ‖z‖) := hsub
        _ ≤ (M : ℝ) * r_max ^ (N + 1) / (1 - r_max) :=
            div_le_div₀ (by positivity) hnum (sub_pos.mpr hr_max1) hden
        _ < m_sph := ht2
    exact hlt.trans_le (hz_min hz)
  have hpoly_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ Polynomial.eval z (coeffPoly N p))
      (Metric.closedBall lam r₀) := by
    simp_rw [eval_coeffPoly_eq]
    induction Finset.range (N + 1) using Finset.induction_on with
    | empty => simpa using analyticOnNhd_const
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact fun z hz ↦ (analyticAt_const.mul (analyticAt_id.pow a)).add (ih z hz)
  have hrouche := TauCeti.rouche_exists_eq_zero_iff (c := lam) (R := r₀)
    ((analyticOnNhd_evalSeries hCp).mono hsub_ball)
    hpoly_an
    hrouche_sph
  obtain ⟨lam_N, hlam_N_ball, hlam_N_root⟩ :=
    hrouche.mp ⟨lam, Metric.mem_ball_self hr₀, hroot⟩
  have hlam_N_closed : lam_N ∈ Metric.closedBall lam r₀ := Metric.ball_subset_closedBall hlam_N_ball
  have hlam_closed : lam ∈ Metric.closedBall lam r₀ := Metric.mem_closedBall_self hr₀.le
  have hmvi_root : ‖(Polynomial.eval lam (coeffPoly N p) - derivSeries p lam * lam) -
      (Polynomial.eval lam_N (coeffPoly N p) - derivSeries p lam * lam_N)‖ ≤
      (d / 2) * ‖lam - lam_N‖ := by
    refine (convex_closedBall lam r₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := (fun z : ℂ ↦ Polynomial.eval z (coeffPoly N p)) -
        (fun z : ℂ ↦ derivSeries p lam * z))
      (f' := fun z : ℂ ↦
        Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) - derivSeries p lam)
      (fun w _ ↦ (((coeffPoly N p).hasDerivAt w).sub
        (((hasDerivAt_id w).const_mul (derivSeries p lam)).congr_deriv
          (mul_one _))).hasDerivWithinAt)
      (fun w hw ↦ (hderiv_poly_bound w hw).le)
      hlam_N_closed hlam_closed
  rw [hlam_N_root, zero_sub] at hmvi_root
  have hd_mul : d * ‖lam_N - lam‖ ≤ (d / 2) * ‖lam_N - lam‖ +
      ‖Polynomial.eval lam (coeffPoly N p)‖ := by
    have hrew : (Polynomial.eval lam (coeffPoly N p) - derivSeries p lam * lam) -
        (- (derivSeries p lam * lam_N)) =
        Polynomial.eval lam (coeffPoly N p) - derivSeries p lam * (lam - lam_N) := by ring
    rw [hrew, norm_sub_rev] at hmvi_root
    calc d * ‖lam_N - lam‖
      _ = ‖derivSeries p lam‖ * ‖lam - lam_N‖ := by rw [norm_sub_rev]
      _ = ‖derivSeries p lam * (lam - lam_N)‖ := (norm_mul _ _).symm
      _ = ‖(derivSeries p lam * (lam - lam_N) - Polynomial.eval lam (coeffPoly N p)) +
            Polynomial.eval lam (coeffPoly N p)‖ := by ring_nf
      _ ≤ ‖derivSeries p lam * (lam - lam_N) - Polynomial.eval lam (coeffPoly N p)‖ +
            ‖Polynomial.eval lam (coeffPoly N p)‖ := norm_add_le _ _
      _ ≤ (d / 2) * ‖lam - lam_N‖ + ‖Polynomial.eval lam (coeffPoly N p)‖ := by linarith
      _ = (d / 2) * ‖lam_N - lam‖ + ‖Polynomial.eval lam (coeffPoly N p)‖ := by
          rw [norm_sub_rev]
  have hPN_lam : ‖Polynomial.eval lam (coeffPoly N p)‖ ≤
      (M : ℝ) * ‖lam‖ ^ (N + 1) / (1 - ‖lam‖) := by
    have hsub := norm_evalSeries_sub_coeffPoly_le (M := M) (N := N)
      (fun j hj ↦ hp j (by omega)) hlam_norm1
    simpa [hroot] using hsub
  have hlam_N_close : ‖lam_N - lam‖ < C * ‖lam‖ ^ (N + 1) := by
    have hle1 : (d / 2) * ‖lam_N - lam‖ ≤ (M : ℝ) * ‖lam‖ ^ (N + 1) / (1 - ‖lam‖) := by
      have hsplit : d * ‖lam_N - lam‖ = (d / 2) * ‖lam_N - lam‖ + (d / 2) * ‖lam_N - lam‖ := by
        ring
      linarith only [hsplit, hd_mul, hPN_lam]
    have hle2 : ‖lam_N - lam‖ ≤ (2 * (M : ℝ) / (d * (1 - ‖lam‖))) * ‖lam‖ ^ (N + 1) := by
      have hdiv : ‖lam_N - lam‖ ≤ ((M : ℝ) * ‖lam‖ ^ (N + 1) / (1 - ‖lam‖)) / (d / 2) := by
        rw [le_div_iff₀ (by positivity : 0 < d / 2), mul_comm]
        exact hle1
      calc ‖lam_N - lam‖
        _ ≤ ((M : ℝ) * ‖lam‖ ^ (N + 1) / (1 - ‖lam‖)) / (d / 2) := hdiv
        _ = (2 * (M : ℝ) / (d * (1 - ‖lam‖))) * ‖lam‖ ^ (N + 1) := by field_simp
    have hpow_pos : 0 < ‖lam‖ ^ (N + 1) := pow_pos hlam_pos (N + 1)
    calc ‖lam_N - lam‖
      _ ≤ (2 * (M : ℝ) / (d * (1 - ‖lam‖))) * ‖lam‖ ^ (N + 1) := hle2
      _ < (2 * (M : ℝ) / (d * (1 - ‖lam‖)) + 1) * ‖lam‖ ^ (N + 1) := by nlinarith
      _ = C * ‖lam‖ ^ (N + 1) := rfl
  refine ⟨lam_N, hlam_N_close, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, Complex.dist_eq] at hz
  have hz_lam_lt : ‖z - lam‖ < (C + a) * ‖lam‖ ^ (N + 1) := by
    calc ‖z - lam‖ = ‖(z - lam_N) + (lam_N - lam)‖ := by ring_nf
      _ ≤ ‖z - lam_N‖ + ‖lam_N - lam‖ := norm_add_le _ _
      _ < a * ‖lam‖ ^ (N + 1) + C * ‖lam‖ ^ (N + 1) := add_lt_add hz hlam_N_close
      _ = (C + a) * ‖lam‖ ^ (N + 1) := by ring
  have hz_closed : z ∈ Metric.closedBall lam r₀ := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    exact hz_lam_lt.le.trans ht3
  have hz_inf : Metric.infDist z {lam} < ρ := by
    rw [Metric.infDist_singleton, Complex.dist_eq]
    exact (hz_lam_lt.le.trans ht3).trans_lt hr₀_ρ
  have hderiv_z := hderiv_poly_bound z hz_closed
  have hP'_gt : d / 4 < ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p))‖ := by
    have htri :
        d ≤ ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) - derivSeries p lam‖ +
          ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p))‖ := by
      calc d = ‖derivSeries p lam‖ := rfl
        _ = ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) -
              (Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) -
               derivSeries p lam)‖ := by ring_nf
        _ ≤ ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p))‖ +
              ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) -
               derivSeries p lam‖ := norm_sub_le _ _
        _ = ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) - derivSeries p lam‖ +
              ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p))‖ := add_comm _ _
    linarith
  have hP'_lt : ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p))‖ ≤ 3 * d / 2 := by
    have htri : ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p))‖ ≤
        ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) - derivSeries p lam‖ + d := by
      calc ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p))‖
        _ = ‖(Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) - derivSeries p lam) +
              derivSeries p lam‖ := by ring_nf
        _ ≤ ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) - derivSeries p lam‖ +
              ‖derivSeries p lam‖ := norm_add_le _ _
    linarith
  have hmvi_z : ‖Polynomial.eval z (coeffPoly N p)‖ ≤ (3 * d / 2) * ‖z - lam_N‖ := by
    have hm := (convex_closedBall lam r₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun w : ℂ ↦ Polynomial.eval w (coeffPoly N p))
      (f' := fun w : ℂ ↦ Polynomial.eval w (Polynomial.derivative (coeffPoly N p)))
      (C := 3 * d / 2)
      (fun w _ ↦ ((coeffPoly N p).hasDerivAt w).hasDerivWithinAt)
      (fun w hw ↦ by
        have hw_var := hderiv_poly_bound w hw
        have htri : ‖Polynomial.eval w (Polynomial.derivative (coeffPoly N p))‖ ≤
            ‖Polynomial.eval w (Polynomial.derivative (coeffPoly N p)) - derivSeries p lam‖ +
              d := by
          calc ‖Polynomial.eval w (Polynomial.derivative (coeffPoly N p))‖
            _ = ‖(Polynomial.eval w (Polynomial.derivative (coeffPoly N p)) - derivSeries p lam) +
                  derivSeries p lam‖ := by ring_nf
            _ ≤ ‖Polynomial.eval w (Polynomial.derivative (coeffPoly N p)) - derivSeries p lam‖ +
                  ‖derivSeries p lam‖ := norm_add_le _ _
        linarith)
      hlam_N_closed hz_closed
    simpa [hlam_N_root] using hm
  have hsmall : (C + a) * ‖lam‖ ^ N ≤ 1 / 2 := by
    have h1le : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hnn : 0 ≤ (C + a) * ‖lam‖ ^ N := by positivity
    nlinarith
  have hz_norm_ge : ‖lam‖ * (1 - (C + a) * ‖lam‖ ^ N) ≤ ‖z‖ := by
    have htri : ‖lam‖ ≤ ‖z‖ + ‖z - lam‖ := by
      calc ‖lam‖ = ‖z - (z - lam)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖z - lam‖ := norm_sub_le _ _
    have hpow_eq : (C + a) * ‖lam‖ ^ (N + 1) = ‖lam‖ * ((C + a) * ‖lam‖ ^ N) := by
      rw [pow_succ]; ring
    linarith
  have hbern : 1 / 2 ≤ (1 - (C + a) * ‖lam‖ ^ N) ^ (N + 1) := by
    have hge2 : (-2 : ℝ) ≤ -((C + a) * ‖lam‖ ^ N) := by linarith
    have hb := one_add_mul_le_pow hge2 (N + 1)
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcast, ← sub_eq_add_neg] at hb
    linarith
  have hz_pow_ge : (1 / 2) * ‖lam‖ ^ (N + 1) ≤ ‖z‖ ^ (N + 1) := by
    have hnonneg : 0 ≤ ‖lam‖ * (1 - (C + a) * ‖lam‖ ^ N) :=
      mul_nonneg hlam_pos.le (by linarith)
    have hpow := pow_le_pow_left₀ hnonneg hz_norm_ge (N + 1)
    rw [mul_pow] at hpow
    calc (1 / 2) * ‖lam‖ ^ (N + 1)
      _ = ‖lam‖ ^ (N + 1) * (1 / 2) := mul_comm _ _
      _ ≤ ‖lam‖ ^ (N + 1) * (1 - (C + a) * ‖lam‖ ^ N) ^ (N + 1) := by gcongr
      _ ≤ ‖z‖ ^ (N + 1) := hpow
  have h3da : 3 * d * a < ε := by
    dsimp [a]
    rw [div_eq_mul_inv, ← mul_assoc]
    calc 3 * d * ε * (3 * d + 1)⁻¹
      _ = ε * ((3 * d) * (3 * d + 1)⁻¹) := by ring
      _ < ε * 1 := by
          gcongr
          rw [mul_inv_lt_iff₀ (by positivity)]
          linarith
      _ = ε := mul_one ε
  have hP_lt : ‖Polynomial.eval z (coeffPoly N p)‖ < ε * ‖z‖ ^ (N + 1) := by
    have hpow_pos : 0 < ‖lam‖ ^ (N + 1) := pow_pos hlam_pos (N + 1)
    calc ‖Polynomial.eval z (coeffPoly N p)‖
      _ ≤ (3 * d / 2) * ‖z - lam_N‖ := hmvi_z
      _ < (3 * d / 2) * (a * ‖lam‖ ^ (N + 1)) := by gcongr
      _ = ((3 * d * a) / 2) * ‖lam‖ ^ (N + 1) := by ring
      _ < (ε / 2) * ‖lam‖ ^ (N + 1) := by gcongr
      _ = ε * ((1 / 2) * ‖lam‖ ^ (N + 1)) := by ring
      _ ≤ ε * ‖z‖ ^ (N + 1) := by gcongr
  exact hN₁ N hN_gt1 p hp0 (fun j hj _ ↦ hp j hj) z hz_inf hP'_gt hP_lt

end BoundaryInteriorBalls

section BoundaryMeasureZero

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

private lemma volume_im_eq_zero_set :
    MeasureTheory.volume {z : ℂ | z.im = 0} = 0 := by
  let L : ℂ →ₗ[ℝ] ℝ := {
    toFun := Complex.im
    map_add' := Complex.add_im
    map_smul' := fun r z ↦ by simp
  }
  have hker : {z : ℂ | z.im = 0} = (LinearMap.ker L : Set ℂ) := by
    ext z
    simp [L]
  have hne_top : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : Complex.I ∈ LinearMap.ker L := by rw [htop]; trivial
    simp [L] at hmem
  rw [hker]
  exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker L) hne_top

private lemma measurableSet_boundaryM (M : ℕ) :
    MeasurableSet (boundaryM M) := by
  rw [boundaryM_eq_sdiff_interior]
  refine MeasurableSet.diff ?_ isOpen_interior.measurableSet
  let D := Metric.ball (0 : ℂ) 1
  have himg : (Subtype.val : D → ℂ) '' ((Subtype.val : D → ℂ) ⁻¹' rootSet M) = rootSet M := by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr (rootSet_subset_ball M)]
  rw [← himg]
  exact (MeasurableEmbedding.subtype_coe Metric.isOpen_ball.measurableSet).measurableSet_image.mpr
    (isClosed_preimage_rootSet M).measurableSet

private lemma volume_ball_complex (c : ℂ) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume (Metric.ball c r) =
      ENNReal.ofReal (r ^ 2) * MeasureTheory.volume (Metric.ball (0 : ℂ) 1) := by
  have himg : Metric.ball c r =
      (fun z : ℂ ↦ ((r : ℝ) : ℂ) * z + c) '' Metric.ball (0 : ℂ) 1 := by
    ext w
    simp only [Metric.mem_ball, dist_zero_right, Complex.dist_eq, Set.mem_image]
    constructor
    · intro hw
      refine ⟨((r⁻¹ : ℝ) : ℂ) * (w - c), ?_, ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        calc r⁻¹ * ‖w - c‖ < r⁻¹ * r := by gcongr
          _ = 1 := inv_mul_cancel₀ hr.ne'
      · calc ((r : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * (w - c)) + c
          _ = (((r * r⁻¹ : ℝ) : ℂ)) * (w - c) + c := by push_cast; ring
          _ = w := by rw [mul_inv_cancel₀ hr.ne']; simp
    · rintro ⟨z, hz, rfl⟩
      have hsub : ((r : ℝ) : ℂ) * z + c - c = ((r : ℝ) : ℂ) * z := by ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      calc r * ‖z‖ < r * 1 := by gcongr
        _ = r := mul_one r
  rw [himg, volume_smul_compl_add]
  simp [abs_of_pos hr]

private lemma volume_closedBall_complex (c : ℂ) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume (Metric.closedBall c r) =
      ENNReal.ofReal (r ^ 2) * MeasureTheory.volume (Metric.ball (0 : ℂ) 1) := by
  have hcs : Metric.closedBall c r = Metric.sphere c r ∪ Metric.ball c r := by
    ext z
    simp only [Metric.mem_closedBall, Set.mem_union, Metric.mem_ball, Metric.mem_sphere]
    exact le_iff_eq_or_lt
  refine le_antisymm ?_
    ((measure_mono Metric.ball_subset_closedBall).trans_eq' (volume_ball_complex c hr))
  calc MeasureTheory.volume (Metric.closedBall c r)
      ≤ MeasureTheory.volume (Metric.sphere c r) + MeasureTheory.volume (Metric.ball c r) :=
        hcs ▸ MeasureTheory.measure_union_le _ _
    _ = ENNReal.ofReal (r ^ 2) * MeasureTheory.volume (Metric.ball (0 : ℂ) 1) := by
        rw [MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume c r, zero_add,
          volume_ball_complex c hr]

private lemma volume_nonreal_subcrit_boundaryM_eq_zero {M : ℕ} (hM : 1 ≤ M) :
    MeasureTheory.volume
      {lam ∈ boundaryM M | lam.im ≠ 0 ∧ ‖lam‖ < 1 / Real.sqrt ((M : ℝ) + 1)} = 0 := by
  let E : Set ℂ := {lam ∈ boundaryM M | lam.im ≠ 0 ∧ ‖lam‖ < 1 / Real.sqrt ((M : ℝ) + 1)}
  have hE_meas : MeasurableSet E :=
    (measurableSet_boundaryM M).inter
      ((isOpen_ne.preimage Complex.continuous_im).measurableSet.inter
        (isOpen_lt continuous_norm continuous_const).measurableSet)
  let f : ℂ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hf_li : LocallyIntegrable f MeasureTheory.volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hE_meas
  have hae : ∀ᵐ lam ∂MeasureTheory.volume,
      Tendsto (fun r ↦ ⨍ y in Metric.closedBall lam r, f y ∂MeasureTheory.volume)
        (𝓝[>] 0) (𝓝 (f lam)) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average MeasureTheory.volume hf_li 1] with
      lam hlam
    simpa using hlam (fun _ ↦ lam) id tendsto_id
      (by filter_upwards [self_mem_nhdsWithin] with r hr using by simpa using (le_of_lt hr))
  have hsub_null : E ⊆ {lam : ℂ | ¬ Tendsto (fun r ↦
      ⨍ y in Metric.closedBall lam r, f y ∂MeasureTheory.volume) (𝓝[>] 0) (𝓝 (f lam))} := by
    intro lam hlamE htend
    have hlamE' :
        lam ∈ boundaryM M ∧ lam.im ≠ 0 ∧ ‖lam‖ < 1 / Real.sqrt ((M : ℝ) + 1) := hlamE
    obtain ⟨hlam_b, hlam_im, hlam_lt⟩ := hlamE'
    have hflam : f lam = 1 := Set.indicator_of_mem hlamE _
    rw [hflam] at htend
    obtain ⟨a, ha, C, hC, N₀, hN₀⟩ :=
      exists_ball_subset_interior_rootSet_near_boundary hM hlam_b hlam_im hlam_lt
    have hlam_ne : lam ≠ 0 := fun h0 ↦ hlam_im (by simp [h0])
    have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
    have hlam_norm1 : ‖lam‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using boundaryM_subset_ball M hlam_b
    let r_seq : ℕ → ℝ := fun N ↦ (C + a) * ‖lam‖ ^ (N + 1)
    have hr_seq_pos : ∀ N, 0 < r_seq N := fun N ↦ by
      dsimp [r_seq]; positivity
    have hr_seq_tendsto : Tendsto r_seq atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hr_seq_pos)
      have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_norm1).comp
        (tendsto_add_atTop_nat 1)
      simpa [r_seq] using hp.const_mul (C + a)
    have hcomp := htend.comp hr_seq_tendsto
    let q : ℝ := 1 - (a / (C + a)) ^ 2
    have hq_lt : q < 1 := by
      dsimp [q]
      have : 0 < (a / (C + a)) ^ 2 := by positivity
      linarith
    have hev_le : ∀ᶠ N in atTop,
        ⨍ y in Metric.closedBall lam (r_seq N), f y ∂MeasureTheory.volume ≤ q := by
      filter_upwards [eventually_gt_atTop N₀] with N hN
      obtain ⟨lam_N, hlam_N_close, hball_int⟩ := hN₀ N hN
      set r_big : ℝ := r_seq N
      set r_small : ℝ := a * ‖lam‖ ^ (N + 1)
      have hr_big_pos : 0 < r_big := hr_seq_pos N
      have hr_small_pos : 0 < r_small := by dsimp [r_small]; positivity
      have hB_sub : Metric.ball lam_N r_small ⊆ Metric.closedBall lam r_big := by
        intro z hz
        rw [Metric.mem_ball, Complex.dist_eq] at hz
        rw [Metric.mem_closedBall, Complex.dist_eq]
        calc ‖z - lam‖ = ‖(z - lam_N) + (lam_N - lam)‖ := by ring_nf
          _ ≤ ‖z - lam_N‖ + ‖lam_N - lam‖ := norm_add_le _ _
          _ ≤ r_small + C * ‖lam‖ ^ (N + 1) := add_le_add hz.le hlam_N_close.le
          _ = r_big := by dsimp [r_big, r_small, r_seq]; ring
      have hB_disj : Disjoint E (Metric.ball lam_N r_small) := by
        refine Disjoint.mono ?_ hball_int (disjoint_boundaryM_interior M)
        exact fun _ hx ↦ hx.1
      have hEB_sub : E ∩ Metric.closedBall lam r_big ⊆
          Metric.closedBall lam r_big \ Metric.ball lam_N r_small := by
        rintro z ⟨hzE, hzB⟩
        exact ⟨hzB, fun hzS ↦ Set.disjoint_left.mp hB_disj hzE hzS⟩
      set v₀ : ℝ≥0∞ := MeasureTheory.volume (Metric.ball (0 : ℂ) 1)
      have hv₀_pos : 0 < v₀ := Metric.measure_ball_pos MeasureTheory.volume 0 zero_lt_one
      have hv₀_lt_top : v₀ < ⊤ := measure_ball_lt_top
      have hv₀_real_pos : 0 < v₀.toReal := ENNReal.toReal_pos hv₀_pos.ne' hv₀_lt_top.ne
      have hvol_small : MeasureTheory.volume (Metric.ball lam_N r_small) =
          ENNReal.ofReal (r_small ^ 2) * v₀ := volume_ball_complex lam_N hr_small_pos
      have hvol_big : MeasureTheory.volume (Metric.closedBall lam r_big) =
          ENNReal.ofReal (r_big ^ 2) * v₀ := volume_closedBall_complex lam hr_big_pos
      have hvol_small_ne_top : MeasureTheory.volume (Metric.ball lam_N r_small) ≠ ⊤ := by
        rw [hvol_small]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv₀_lt_top.ne
      have hvol_diff : MeasureTheory.volume (E ∩ Metric.closedBall lam r_big) ≤
          ENNReal.ofReal (r_big ^ 2 - r_small ^ 2) * v₀ := by
        calc MeasureTheory.volume (E ∩ Metric.closedBall lam r_big)
          _ ≤ MeasureTheory.volume (Metric.closedBall lam r_big \ Metric.ball lam_N r_small) :=
              measure_mono hEB_sub
          _ = MeasureTheory.volume (Metric.closedBall lam r_big) -
                MeasureTheory.volume (Metric.ball lam_N r_small) :=
              measure_sdiff hB_sub measurableSet_ball.nullMeasurableSet hvol_small_ne_top
          _ = (ENNReal.ofReal (r_big ^ 2) - ENNReal.ofReal (r_small ^ 2)) * v₀ := by
              rw [hvol_big, hvol_small, ENNReal.sub_mul (fun _ _ ↦ hv₀_lt_top.ne)]
          _ = ENNReal.ofReal (r_big ^ 2 - r_small ^ 2) * v₀ := by
              rw [ENNReal.ofReal_sub _ (sq_nonneg r_small)]
      have havg_eq : ⨍ y in Metric.closedBall lam r_big, f y ∂MeasureTheory.volume =
          (MeasureTheory.volume (E ∩ Metric.closedBall lam r_big)).toReal /
            (MeasureTheory.volume (Metric.closedBall lam r_big)).toReal := by
        simp [f, MeasureTheory.setAverage_eq, MeasureTheory.setIntegral_indicator hE_meas,
          MeasureTheory.Measure.real, Set.inter_comm (Metric.closedBall lam r_big) E,
          div_eq_inv_mul]
      rw [havg_eq]
      have hnum_real : (MeasureTheory.volume (E ∩ Metric.closedBall lam r_big)).toReal ≤
          (r_big ^ 2 - r_small ^ 2) * v₀.toReal := by
        have hle := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv₀_lt_top.ne) hvol_diff
        have hdiff_nn : 0 ≤ r_big ^ 2 - r_small ^ 2 := by
          have : r_small ≤ r_big := by
            dsimp [r_small, r_big, r_seq]
            have : 0 ≤ C * ‖lam‖ ^ (N + 1) := by positivity
            linarith
          nlinarith
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdiff_nn] at hle
        exact hle
      have hden_real : (MeasureTheory.volume (Metric.closedBall lam r_big)).toReal =
          r_big ^ 2 * v₀.toReal := by
        rw [hvol_big, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r_big)]
      rw [hden_real]
      have hden_pos : 0 < r_big ^ 2 * v₀.toReal := by positivity
      calc (MeasureTheory.volume (E ∩ Metric.closedBall lam r_big)).toReal /
            (r_big ^ 2 * v₀.toReal)
        _ ≤ ((r_big ^ 2 - r_small ^ 2) * v₀.toReal) / (r_big ^ 2 * v₀.toReal) :=
            div_le_div_of_nonneg_right hnum_real hden_pos.le
        _ = 1 - (r_small / r_big) ^ 2 := by field_simp
        _ = q := by
            dsimp [q, r_small, r_big, r_seq]
            have hpow_ne : ‖lam‖ ^ (N + 1) ≠ 0 := (pow_pos hlam_pos (N + 1)).ne'
            congr 2
            field_simp
    have hlim_le : (1 : ℝ) ≤ q := le_of_tendsto hcomp hev_le
    linarith
  exact measure_mono_null hsub_null (ae_iff.mp hae)

/-- **Theorem 1.3** (`\label{thm3}`): For every integer $M \ge 1$, the relative boundary
$\partial \mathcal{M}_M$ has two-dimensional Lebesgue measure zero. -/
theorem volume_boundaryM_eq_zero {M : ℕ} (hM : 1 ≤ M) :
    MeasureTheory.volume (boundaryM M) = 0 := by
  let S_real : Set ℂ := {z : ℂ | z.im = 0}
  let S_circ : Set ℂ := Metric.sphere (0 : ℂ) (1 / Real.sqrt ((M : ℝ) + 1))
  let E : Set ℂ := {lam ∈ boundaryM M | lam.im ≠ 0 ∧ ‖lam‖ < 1 / Real.sqrt ((M : ℝ) + 1)}
  have hcov : boundaryM M ⊆ S_real ∪ S_circ ∪ E := by
    intro lam hlam
    by_cases him : lam.im = 0
    · exact Or.inl (Or.inl him)
    · have hle := norm_le_inv_sqrt_of_mem_boundaryM hM hlam
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inr ⟨hlam, him, hlt⟩
      · exact Or.inl (Or.inr (by simpa [S_circ, Metric.mem_sphere, dist_zero_right] using heq))
  have hnull_real : MeasureTheory.volume S_real = 0 := volume_im_eq_zero_set
  have hnull_circ : MeasureTheory.volume S_circ = 0 :=
    MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume (0 : ℂ)
      (1 / Real.sqrt ((M : ℝ) + 1))
  have hnull_E : MeasureTheory.volume E = 0 :=
    volume_nonreal_subcrit_boundaryM_eq_zero hM
  exact measure_mono_null hcov
    (measure_union_null (measure_union_null hnull_real hnull_circ) hnull_E)

/-- **Theorem 1.2** (`\label{hthm}`): for every integer $M \ge 1$ and every nonreal boundary
parameter $\lambda \in \partial \mathcal{M}_M \setminus \mathbb{R}$, with similarity exponent
$s(\lambda) = \frac{\log(M + 1)}{-\log \|\lambda\|}$, the attractor $A_{\lambda, M}$ satisfies
$0 < \mathcal{H}^{s(\lambda)}(A_{\lambda, M}) < \infty$ and
$\dim_H(A_{\lambda, M}) = s(\lambda)$, and the affine iterated function system
$\{f_{s, \lambda}\}_{s \in T_M}$ satisfies the Open Set Condition. -/
theorem hausdorffMeasure_and_dimH_and_osc_of_mem_boundaryM {M : ℕ} (hM : 1 ≤ M) {lam : ℂ}
    (hlam : lam ∈ boundaryM M) (hlam_im : lam.im ≠ 0) :
    0 < MeasureTheory.Measure.hausdorffMeasure (similarityExponent M lam) (attractorSet M lam) ∧
      MeasureTheory.Measure.hausdorffMeasure (similarityExponent M lam) (attractorSet M lam) < ⊤ ∧
      dimH (attractorSet M lam) = ENNReal.ofReal (similarityExponent M lam) ∧
      Dynamics.SatisfiesOSC (ifsMap (M := M) lam) :=
  hausdorffMeasure_and_dimH_and_osc_of_poly_lower_bound hM hlam_im
    (norm_le_inv_sqrt_of_mem_boundaryM hM hlam)
    (exists_poly_lower_bound_of_mem_boundaryM hM hlam hlam_im)

end BoundaryMeasureZero

end Papers.arxiv_2610_36279
