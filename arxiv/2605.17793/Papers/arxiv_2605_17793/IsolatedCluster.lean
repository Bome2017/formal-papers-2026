module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Mei Yang,
   "Convergence Analysis of Two Alternating Iterative Schemes for Tucker Decomposition",
   arXiv:2605.17793, https://arxiv.org/abs/2605.17793. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.MetricSpace.ProperSpace

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Convergence of Sequences with an Isolated Accumulation Point

Formalization of the metric-space isolated-cluster-point convergence criterion used in the
convergence analyses of HOOI and ASI (`arXiv:2605.17793`), together with a sharp
infinite-dimensional `ℓ²(ℕ, ℝ)` counterexample demonstrating the necessity of local compactness.

## Main declarations

* `Papers.arxiv_2605_17793.tendsto_of_isolated_mapClusterPt_subseq`: if `yStar` is an isolated
  cluster point of `y` inside a compact closed ball `closedBall yStar r` and every subsequence
  converging to `yStar` admits a further subsequence with `dist (y i) (y (i + 1)) → 0`, then
  `y → yStar`.
* `Papers.arxiv_2605_17793.tendsto_of_isolated_mapClusterPt_subseq_properSpace`: `ProperSpace`
  specialization where closed balls are automatically compact.
* `Papers.arxiv_2605_17793.isolatedconvg_not_general_metric`: explicit `ℓ²(ℕ, ℝ)` sequence
  showing the local compactness hypothesis cannot be omitted.

## Source correspondence

- Section `sec:HOOI` (`TDm.tex`, `arXiv:2605.17793`): `\label{lm:isolatedconvg}`.

## Formalization Notes

- `\label{lm:isolatedconvg}` (`TDm.tex:1151-1159`, `arXiv:2605.17793`): stated for a general metric
  space without local compactness around the isolated accumulation point (whereas the cited result
  Moré and Sorensen, *SIAM J. Sci. Statist. Comput.* 4(3):553–572, 1983, Lemma 4.10 is in finite
  dimensions). `isolatedconvg_not_general_metric` constructs an `ℓ²(ℕ, ℝ)` counterexample, and
  `tendsto_of_isolated_mapClusterPt_subseq` / `tendsto_of_isolated_mapClusterPt_subseq_properSpace`
  provide the sharp locally compact / `ProperSpace` formulations (which apply unchanged to the
  finite-dimensional Stiefel products in Sections 4 and 5). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_17793

/-- If `yStar` is an isolated cluster point of `y` inside a compact closed ball
`Metric.closedBall yStar r`, and every subsequence converging to `yStar` admits a further
subsequence along which `dist (y i) (y (i + 1)) → 0`, then `y` converges to `yStar`. -/
theorem tendsto_of_isolated_mapClusterPt_subseq {X : Type*} [MetricSpace X]
    {y : ℕ → X} {yStar : X} {r : ℝ} (hr : 0 < r)
    (hcompact : IsCompact (Metric.closedBall yStar r))
    (hcluster : MapClusterPt yStar Filter.atTop y)
    (hisol : ∀ z ∈ Metric.closedBall yStar r, MapClusterPt z Filter.atTop y → z = yStar)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → Filter.Tendsto (y ∘ φ) Filter.atTop (nhds yStar) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Filter.Tendsto (fun n ↦ dist (y (φ (ψ n))) (y (φ (ψ n) + 1))) Filter.atTop (nhds 0)) :
    Filter.Tendsto y Filter.atTop (nhds yStar) := by
  have hnojump :
      ∃ δ₀ > 0, ∃ N₀ : ℕ, ∀ i ≥ N₀, dist (y i) yStar < δ₀ → dist (y (i + 1)) yStar < r := by
    by_contra! hfail
    have hfreq : ∀ k : ℕ, ∃ᶠ i in Filter.atTop,
        dist (y i) yStar < 1 / ((k : ℝ) + 1) ∧ r ≤ dist (y (i + 1)) yStar := by
      intro k
      rw [Filter.frequently_atTop]
      intro N
      exact hfail (1 / ((k : ℝ) + 1)) (by positivity) N
    obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_forall_of_frequently hfreq
    have hφ_tend : Filter.Tendsto (y ∘ φ) Filter.atTop (nhds yStar) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K, fun n hn ↦ ?_⟩
      have hn1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact (hφ_prop n).1.trans (hn1.trans_lt hK)
    obtain ⟨ψ, hψ_mono, hψ_tend⟩ := hsub φ hφ_mono hφ_tend
    have hstep :
        Filter.Tendsto (fun n ↦ dist (y (φ (ψ n) + 1)) yStar) Filter.atTop (nhds 0) := by
      have h1 := hφ_tend.comp hψ_mono.tendsto_atTop
      rw [tendsto_iff_dist_tendsto_zero] at h1
      have hsum : Filter.Tendsto (fun n ↦
          dist (y (φ (ψ n))) (y (φ (ψ n) + 1)) + dist (y (φ (ψ n))) yStar)
          Filter.atTop (nhds (0 + 0)) := hψ_tend.add h1
      rw [add_zero] at hsum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
        (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      rw [dist_comm (y (φ (ψ n))) (y (φ (ψ n) + 1))]
      exact dist_triangle _ _ _
    rw [Metric.tendsto_atTop] at hstep
    obtain ⟨N, hN⟩ := hstep r hr
    have hlt : dist (y (φ (ψ N) + 1)) yStar < r := by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN N le_rfl
    linarith [(hφ_prop (ψ N)).2]
  obtain ⟨δ₀, hδ₀, N₀, hstep⟩ := hnojump
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₁, hε₁, hfreq_far⟩ := hnot
  let ε := min δ₀ ε₁
  have hε : 0 < ε := lt_min hδ₀ hε₁
  have hfreq_ann : ∃ᶠ m in Filter.atTop,
      y m ∈ Metric.closedBall yStar r \ Metric.ball yStar ε := by
    rw [Filter.frequently_atTop]
    intro K
    have hcl := mapClusterPt_iff_frequently.mp hcluster (Metric.ball yStar ε)
      (Metric.ball_mem_nhds yStar hε)
    rw [Filter.frequently_atTop] at hcl
    obtain ⟨i₀, hi₀_ge, hi₀_ball⟩ := hcl (max K N₀)
    have hfar_gt : ∃ d : ℕ, ε ≤ dist (y (i₀ + d + 1)) yStar := by
      obtain ⟨m, hm_ge, hm_far⟩ := hfreq_far (i₀ + 1)
      refine ⟨m - (i₀ + 1), ?_⟩
      have hm_eq : i₀ + (m - (i₀ + 1)) + 1 = m := by omega
      rw [hm_eq]
      exact (min_le_right δ₀ ε₁).trans hm_far
    classical
    let d := Nat.find hfar_gt
    have hd_spec : ε ≤ dist (y (i₀ + d + 1)) yStar := Nat.find_spec hfar_gt
    have hprev : dist (y (i₀ + d)) yStar < ε := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdpos
      · simpa [hd0] using hi₀_ball
      · have hmin := Nat.find_min hfar_gt (Nat.sub_lt hdpos Nat.one_pos)
        have hidx : i₀ + (d - 1) + 1 = i₀ + d := by omega
        rw [hidx] at hmin
        exact lt_of_not_ge hmin
    have hnext_ball : dist (y (i₀ + d + 1)) yStar < r :=
      hstep (i₀ + d) (by omega) (hprev.trans_le (min_le_left δ₀ ε₁))
    refine ⟨i₀ + d + 1, by omega, ?_, ?_⟩
    · exact Metric.mem_closedBall.mpr hnext_ball.le
    · simpa [Metric.mem_ball] using hd_spec
  have hcomp_ann : IsCompact (Metric.closedBall yStar r \ Metric.ball yStar ε) :=
    hcompact.diff Metric.isOpen_ball
  obtain ⟨z, hz_mem, hz_cl⟩ := hcomp_ann.exists_mapClusterPt_of_frequently hfreq_ann
  have hzeq : z = yStar := hisol z hz_mem.1 hz_cl
  rw [hzeq] at hz_mem
  exact hz_mem.2 (Metric.mem_ball_self hε)

/-- Specialization of `tendsto_of_isolated_mapClusterPt_subseq` to `ProperSpace` metric spaces,
where closed balls are automatically compact. -/
theorem tendsto_of_isolated_mapClusterPt_subseq_properSpace {X : Type*} [MetricSpace X]
    [ProperSpace X] {y : ℕ → X} {yStar : X}
    (hcluster : MapClusterPt yStar Filter.atTop y)
    (hisol : ∃ r > 0, ∀ z ∈ Metric.closedBall yStar r, MapClusterPt z Filter.atTop y → z = yStar)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ → Filter.Tendsto (y ∘ φ) Filter.atTop (nhds yStar) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Filter.Tendsto (fun n ↦ dist (y (φ (ψ n))) (y (φ (ψ n) + 1))) Filter.atTop (nhds 0)) :
    Filter.Tendsto y Filter.atTop (nhds yStar) := by
  obtain ⟨r, hr, hball⟩ := hisol
  exact tendsto_of_isolated_mapClusterPt_subseq hr (isCompact_closedBall yStar r) hcluster
    hball hsub

/-- Counterexample showing `tendsto_of_isolated_mapClusterPt_subseq` fails in general metric
spaces without local compactness: in `ℓ²(ℕ, ℝ)`, a sequence with `0` as its unique (hence
isolated) cluster point and `dist (y i) (y (i + 1)) → 0` need not converge to `0`. -/
theorem isolatedconvg_not_general_metric :
    ∃ y : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
      MapClusterPt 0 Filter.atTop y ∧
      (∀ z, MapClusterPt z Filter.atTop y → z = 0) ∧
      Filter.Tendsto (fun i ↦ dist (y i) (y (i + 1))) Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto y Filter.atTop (nhds 0) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun m ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 m (1 : ℝ)
  let y : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦
    let m := Nat.sqrt i
    let t := i - m ^ 2
    (((min t (2 * m - t) : ℕ) : ℝ) / m) • e m
  have hy_sq (m : ℕ) : y (m ^ 2) = 0 := by
    simp [y, Nat.sqrt_eq']
  have hy_peak {m : ℕ} (hm : 0 < m) : y (m ^ 2 + m) = e m := by
    have hsqrt : Nat.sqrt (m ^ 2 + m) = m :=
      Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by nlinarith)))
        (Nat.le_sqrt'.mpr (by nlinarith))
    have hsub : m ^ 2 + m - m ^ 2 = m := by omega
    have hmin : min m (2 * m - m) = m := by omega
    dsimp [y]
    rw [hsqrt, hsub, hmin, div_self (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · rw [mapClusterPt_iff_frequently]
    intro s hs
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨(N + 1) ^ 2, ?_, ?_⟩
    · nlinarith
    · rw [hy_sq]
      exact mem_of_mem_nhds hs
  · intro z hz
    by_contra hz0
    have hznorm : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
    have hsumm : Summable (fun m ↦ ‖z m‖ ^ 2) := by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      simpa using (lp.memℓp z).summable hp
    have htend : Filter.Tendsto (fun m ↦ ‖z m‖ ^ 2) Filter.atTop (nhds 0) :=
      Nat.cofinite_eq_atTop ▸ hsumm.tendsto_cofinite_zero
    have hsqrt_top : Filter.Tendsto Nat.sqrt Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨M ^ 2, fun i hi ↦ ?_⟩
      exact Nat.le_sqrt'.mpr hi
    have hz_sqrt : Filter.Tendsto (fun i ↦ ‖z (Nat.sqrt i)‖ ^ 2) Filter.atTop (nhds 0) :=
      htend.comp hsqrt_top
    rw [Metric.tendsto_atTop] at hz_sqrt
    obtain ⟨N, hN⟩ := hz_sqrt (‖z‖ ^ 2 / 2) (by positivity)
    have hfar : ∀ i ≥ N, ‖z‖ / √2 ≤ dist (y i) z := by
      intro i hi
      have hzm : ‖z (Nat.sqrt i)‖ ^ 2 < ‖z‖ ^ 2 / 2 := by
        have := hN i hi
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at this
        exact this
      let m := Nat.sqrt i
      let c : ℝ := (((min (i - m ^ 2) (2 * m - (i - m ^ 2)) : ℕ) : ℝ) / m)
      have hsingle_norm : ‖e m‖ = 1 := by
        simp [e]
      have hinner : inner ℝ (e m) z = z m := by
        simp [e, lp.inner_single_left]
      have hsq : ‖z‖ ^ 2 / 2 ≤ ‖y i - z‖ ^ 2 := by
        change ‖z‖ ^ 2 / 2 ≤ ‖c • e m - z‖ ^ 2
        rw [norm_sub_sq_real, norm_smul, hsingle_norm, mul_one, real_inner_smul_left, hinner]
        have hcs : (c - z m) ^ 2 ≥ 0 := sq_nonneg _
        have : ‖c‖ ^ 2 - 2 * (c * z m) + ‖z‖ ^ 2 =
            (c - z m) ^ 2 + (‖z‖ ^ 2 - ‖z m‖ ^ 2) := by
          simp [Real.norm_eq_abs]; ring
        linarith [hzm]
      rw [dist_eq_norm]
      refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
      rw [div_pow, Real.sq_sqrt zero_le_two]
      exact hsq
    have hfreq := mapClusterPt_iff_frequently.mp hz (Metric.ball z (‖z‖ / √2))
      (Metric.ball_mem_nhds z (by positivity))
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨i, hi_ge, hi_ball⟩ := hfreq N
    exact (hfar i hi_ge).not_gt (Metric.mem_ball.mp hi_ball)
  · have hbound (i : ℕ) : dist (y i) (y (i + 1)) ≤ 1 / ((Nat.sqrt i : ℝ)) := by
      set m := Nat.sqrt i
      have hmlo : m ^ 2 ≤ i := Nat.sqrt_le' i
      have hmhi : i < (m + 1) ^ 2 := Nat.lt_succ_sqrt' i
      by_cases h0 : m = 0
      · have hi0 : i = 0 := by nlinarith
        subst hi0
        have hy0 : y 0 = 0 := hy_sq 0
        have hy1 : y 1 = 0 := by simpa using hy_sq 1
        simp [hy0, hy1]
      · have hmpos : 0 < m := Nat.pos_of_ne_zero h0
        rw [dist_eq_norm]
        by_cases hsame : i + 1 < (m + 1) ^ 2
        · have hsqrt1 : Nat.sqrt (i + 1) = m :=
            Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hsame))
              (Nat.le_sqrt'.mpr (hmlo.trans (Nat.le_succ i)))
          let t := i - m ^ 2
          have hm_sq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
          have hsame' : i + 1 < m ^ 2 + 2 * m + 1 := hm_sq ▸ hsame
          have ht_le : t < 2 * m := by
            dsimp [t]
            omega
          have ht1 : i + 1 - m ^ 2 = t + 1 := by omega
          let f := fun k ↦ (min k (2 * m - k) : ℕ)
          have hf_step : |(f (t + 1) : ℝ) - f t| ≤ 1 := by
            dsimp [f]
            by_cases h1 : t < m
            · have ha : min t (2 * m - t) = t := min_eq_left (by omega)
              have hb : min (t + 1) (2 * m - (t + 1)) = t + 1 := min_eq_left (by omega)
              rw [ha, hb]
              push_cast
              norm_num
            · have ha : min t (2 * m - t) = 2 * m - t := min_eq_right (by omega)
              have hb : min (t + 1) (2 * m - (t + 1)) = 2 * m - (t + 1) :=
                min_eq_right (by omega)
              rw [ha, hb]
              have hsub2 : 2 * m - t = (2 * m - (t + 1)) + 1 := by omega
              rw [hsub2]
              push_cast
              norm_num
          have hyi : y i = ((f t : ℝ) / m) • e m := by
            dsimp [y, f, t]
          have hyi1 : y (i + 1) = ((f (t + 1) : ℝ) / m) • e m := by
            dsimp [y, f, t]
            rw [hsqrt1, ht1]
          have hdiff : y i - y (i + 1) = (((f t : ℝ) - f (t + 1)) / m) • e m := by
            rw [hyi, hyi1, ← sub_smul]
            congr 1; ring
          have hmposR : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
          rw [hdiff, norm_smul, show ‖e m‖ = 1 by simp [e], mul_one, Real.norm_eq_abs, abs_div,
            abs_of_pos hmposR, abs_sub_comm]
          exact div_le_div_of_nonneg_right hf_step hmposR.le
        · have hi_eq : i + 1 = (m + 1) ^ 2 := by omega
          have hm_sq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
          have h1 : y (i + 1) = 0 := by rw [hi_eq]; exact hy_sq (m + 1)
          have h0' : y i = 0 := by
            have ht : i - m ^ 2 = 2 * m := by
              rw [hm_sq] at hi_eq
              omega
            dsimp [y]
            change (((min (i - m ^ 2) (2 * m - (i - m ^ 2)) : ℕ) : ℝ) / m) • e m = 0
            rw [ht, Nat.sub_self, min_zero]
            simp
          rw [h0', h1, sub_zero, norm_zero]
          positivity
    have hsqrt_top : Filter.Tendsto Nat.sqrt Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨M ^ 2, fun i hi ↦ Nat.le_sqrt'.mpr hi⟩
    have h1div : Filter.Tendsto (fun i ↦ 1 / ((Nat.sqrt i : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hsqrt_top
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1div
      (fun _ ↦ dist_nonneg) hbound
  · intro htend
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend 1 zero_lt_one
    have hm : 0 < N + 1 := Nat.succ_pos N
    have hle : N ≤ (N + 1) ^ 2 + (N + 1) := by nlinarith
    have hpeak := hN _ hle
    rw [hy_peak hm, dist_zero_right] at hpeak
    have h1 : ‖e (N + 1)‖ = 1 := by simp [e]
    linarith

end Papers.arxiv_2605_17793
