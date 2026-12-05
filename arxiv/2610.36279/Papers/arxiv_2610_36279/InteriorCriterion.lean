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

public import Papers.arxiv_2610_36279.DifferenceSets

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Interior Criterion for Nonreal Polynomial Roots Near Compact Sets

This module formalizes Proposition 4.1 (`\label{intprop}` in Section 4 of `Interiorpts.tex`),
which combines the locally uniform interior ball property of difference sets
(`exists_ball_subset_differenceSet_compact`) with Rouché's theorem
(`TauCeti.rouche_exists_eq_zero_iff`)
to show that any parameter $\mu \in \mathbb{C}$ sufficiently close to a nonempty compact set
$K \subseteq \mathcal{M}_M \setminus \mathbb{R}$ with $\mathrm{int}\, A_{\lambda, M} = \emptyset$
($\lambda \in K$) lies in $\mathrm{int}\, \mathcal{M}_M$ whenever a polynomial
$P(z) = 1 + \sum_{j=1}^N p_j z^j$ ($p_j \in E_M$) of sufficiently large degree $N$ satisfies
$\|P'(\mu)\| > b$ and $\|P(\mu)\| < \varepsilon \|\mu\|^{N+1}$.

## Main declarations

- `exists_mem_interior_rootSet_of_near_compact`: Proposition 4.1 (`\label{intprop}`), giving the
  open-neighborhood interior criterion for $\mathcal{M}_M$ near a compact nonreal subset $K$ whose
  attractors have empty interior.

## Source correspondence

- `Interiorpts.tex` (Section 4, Proposition 4.1 `\label{intprop}`):
  `exists_mem_interior_rootSet_of_near_compact`.
-/

public section

namespace Papers.arxiv_2610_36279

section SeparationInteriorCriterion

open Filter Metric Set
open scoped Topology

private lemma exists_compact_norm_bounds {M : ℕ} {K : Set ℂ}
    (hK_ne : K.Nonempty) (hKc : IsCompact K)
    (hK_sub : K ⊆ {z ∈ rootSet M | z.im ≠ 0}) :
    ∃ R_min R_max r : ℝ,
      0 < R_min ∧ R_min ≤ R_max ∧ R_max < r ∧ r < 1 ∧
      ∀ lam ∈ K, R_min ≤ ‖lam‖ ∧ ‖lam‖ ≤ R_max := by
  obtain ⟨lam_max, hmax_K, hmax⟩ := hKc.exists_isMaxOn hK_ne continuous_norm.continuousOn
  obtain ⟨lam_min, hmin_K, hmin⟩ := hKc.exists_isMinOn hK_ne continuous_norm.continuousOn
  refine ⟨‖lam_min‖, ‖lam_max‖, (‖lam_max‖ + 1) / 2, ?_, hmax hmin_K, ?_, ?_, fun lam hlamK ↦
    ⟨hmin hlamK, hmax hlamK⟩⟩
  · have him : lam_min.im ≠ 0 := (hK_sub hmin_K).2
    have hne : lam_min ≠ 0 := fun h0 ↦ him (by simp [h0])
    exact norm_pos_iff.mpr hne
  · have hball : ‖lam_max‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using rootSet_subset_ball M (hK_sub hmax_K).1
    linarith
  · have hball : ‖lam_max‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using rootSet_subset_ball M (hK_sub hmax_K).1
    linarith

private lemma norm_bounds_of_infDist_lt {K : Set ℂ} {R_min R_max r ρ : ℝ}
    (hK_ne : K.Nonempty) (hKc : IsCompact K) (hR_min : 0 < R_min)
    (hK_bnd : ∀ lam ∈ K, R_min ≤ ‖lam‖ ∧ ‖lam‖ ≤ R_max)
    (hρ_r : ρ ≤ (r - R_max) / 3) (hρ_min : ρ ≤ R_min / 2)
    {mu : ℂ} (hmu : Metric.infDist mu K < ρ) :
    0 < ‖mu‖ ∧ ‖mu‖ + 2 * ρ < r := by
  obtain ⟨lam₀, hlam₀_K, hdist_eq⟩ := hKc.exists_infDist_eq_dist hK_ne mu
  have hmu_lam₀ : ‖mu - lam₀‖ < ρ := by
    rw [← Complex.dist_eq, ← hdist_eq]; exact hmu
  obtain ⟨hlo, hhi⟩ := hK_bnd lam₀ hlam₀_K
  refine ⟨?_, ?_⟩
  · have htri : ‖lam₀‖ ≤ ‖mu - lam₀‖ + ‖mu‖ := by
      calc ‖lam₀‖ = ‖mu - (mu - lam₀)‖ := by ring_nf
        _ ≤ ‖mu‖ + ‖mu - lam₀‖ := norm_sub_le _ _
        _ = ‖mu - lam₀‖ + ‖mu‖ := add_comm _ _
    linarith
  · have htri : ‖mu‖ ≤ ‖mu - lam₀‖ + ‖lam₀‖ := by
      calc ‖mu‖ = ‖(mu - lam₀) + lam₀‖ := by ring_nf
        _ ≤ ‖mu - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
    linarith

private lemma exists_asymptotic_threshold {L₀ L₁ r b : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hb : 0 < b) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      L₁ * r ^ (N + 1) < b / 8 ∧
      ((N : ℝ) + 1) * L₀ * r ^ N + L₁ * r ^ (N + 1) < b / 4 := by
  have hrn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hpow : Tendsto (fun N : ℕ ↦ r ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
  have ht1 : Tendsto (fun N : ℕ ↦ L₁ * r ^ (N + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using hpow.const_mul L₁
  have hnpow : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * r ^ N) atTop (𝓝 0) := by
    have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hrn).summable.tendsto_atTop_zero
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa using (h1.add h2).congr fun N : ℕ ↦ by ring
  have ht2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) * L₀ * r ^ N + L₁ * r ^ (N + 1)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun N : ℕ ↦ L₀ * (((N : ℝ) + 1) * r ^ N)) atTop (𝓝 0) := by
      simpa [mul_zero] using hnpow.const_mul L₀
    simpa using (hmul.add ht1).congr fun N : ℕ ↦ by ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht1 (b / 8) (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht2 (b / 4) (by positivity))
  refine ⟨max N₁ N₂, fun N hN ↦ ⟨?_, ?_⟩⟩
  · have h := hN₁ N ((le_max_left N₁ N₂).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  · have h := hN₂ N ((le_max_right N₁ N₂).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h

private lemma exists_closest_mem_rootSet {M : ℕ} {K : Set ℂ} {ρ : ℝ}
    (hK_ne : K.Nonempty) (hKc : IsCompact K) (hK_root : K ⊆ rootSet M)
    {mu : ℂ} (hmu_inf : Metric.infDist mu K < ρ) (hmu_rad : ‖mu‖ + ρ < 1) :
    ∃ lam ∈ rootSet M,
      dist mu lam ≤ Metric.infDist mu K ∧
      ∀ z ∈ rootSet M, dist mu lam ≤ dist mu z := by
  let R := Metric.infDist mu K
  have hsub_ball : Metric.closedBall mu R ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    have htri : ‖z‖ ≤ ‖z - mu‖ + ‖mu‖ := by
      calc ‖z‖ = ‖(z - mu) + mu‖ := by ring_nf
        _ ≤ ‖z - mu‖ + ‖mu‖ := norm_add_le _ _
    linarith
  let D := Metric.ball (0 : ℂ) 1
  let B' : Set D := (Subtype.val : D → ℂ) ⁻¹' Metric.closedBall mu R
  have hB'_img : (Subtype.val : D → ℂ) '' B' = Metric.closedBall mu R := by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsub_ball]
  have hB'_comp : IsCompact B' :=
    (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr
      (by rw [hB'_img]; exact isCompact_closedBall _ _)
  let C' : Set D := (Subtype.val : D → ℂ) ⁻¹' rootSet M
  have hS_comp : IsCompact (rootSet M ∩ Metric.closedBall mu R) := by
    have himg : (Subtype.val : D → ℂ) '' (C' ∩ B') = rootSet M ∩ Metric.closedBall mu R := by
      rw [Set.image_inter Subtype.val_injective, hB'_img, Subtype.image_preimage_coe,
        Set.inter_eq_right.mpr (rootSet_subset_ball M)]
    rw [← himg]
    exact (hB'_comp.inter_left (isClosed_preimage_rootSet M)).image continuous_subtype_val
  obtain ⟨lam₀, hlam₀_K, hdist₀⟩ := hKc.exists_infDist_eq_dist hK_ne mu
  have hS_ne : (rootSet M ∩ Metric.closedBall mu R).Nonempty :=
    ⟨lam₀, hK_root hlam₀_K, by rw [Metric.mem_closedBall, dist_comm]; exact hdist₀.ge⟩
  obtain ⟨lam, hlam_S, hmin⟩ :=
    hS_comp.exists_isMinOn hS_ne (continuous_const.dist continuous_id).continuousOn
  refine ⟨lam, hlam_S.1, by simpa [Metric.mem_closedBall, dist_comm] using hlam_S.2, fun z hz ↦ ?_⟩
  by_cases hzB : z ∈ Metric.closedBall mu R
  · exact hmin ⟨hz, hzB⟩
  · rw [Metric.mem_closedBall, dist_comm, not_le] at hzB
    have hlam_le : dist mu lam ≤ R := by simpa [Metric.mem_closedBall, dist_comm] using hlam_S.2
    exact hlam_le.trans hzB.le

private def concatCoeff (N : ℕ) (p h : ℕ → ℤ) (j : ℕ) : ℤ :=
  if j ≤ N then p j else h (j - (N + 1))

private lemma concatCoeff_zero (N : ℕ) (p h : ℕ → ℤ) : concatCoeff N p h 0 = p 0 := by
  simp [concatCoeff]

private lemma concatCoeff_mem_coeffE {M N : ℕ} {p h : ℕ → ℤ}
    (hp : ∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) (hh : ∀ j, h j ∈ coeffE M) :
    ∀ j, 1 ≤ j → concatCoeff N p h j ∈ coeffE M := fun j hj ↦ by
  dsimp [concatCoeff]
  split_ifs with hle
  · exact hp j hj hle
  · exact hh (j - (N + 1))

private lemma evalSeries_concatCoeff {M N : ℕ} {p h : ℕ → ℤ}
    (hp : ∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) (hh : ∀ j, h j ∈ coeffE M)
    {z : ℂ} (hz : ‖z‖ < 1) :
    evalSeries (concatCoeff N p h) z =
      Polynomial.eval z (coeffPoly N p) + z ^ (N + 1) * evalSeries h z := by
  obtain ⟨Cf, hCf⟩ := exists_bound_of_one_le_mem_coeffE (concatCoeff_mem_coeffE hp hh)
  have hhC : ∀ j, ‖(h j : ℂ)‖ ≤ (M : ℝ) := fun j ↦ norm_int_le_of_mem_coeffE (hh j)
  rw [evalSeries_def, ← (summable_evalSeries hCf hz).sum_add_tsum_nat_add (N + 1)]
  congr 1
  · rw [eval_coeffPoly_eq]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [concatCoeff, hjN]
  · have htail : (fun k : ℕ ↦ (concatCoeff N p h (k + (N + 1)) : ℂ) * z ^ (k + (N + 1))) =
        fun k : ℕ ↦ z ^ (N + 1) * ((h k : ℂ) * z ^ k) := funext fun k ↦ by
      have hnot : ¬ (k + (N + 1) ≤ N) := by omega
      simp only [concatCoeff, hnot, ↓reduceIte, Nat.add_sub_cancel]
      rw [pow_add]; ring
    rw [htail, (summable_evalSeries hhC hz).tsum_mul_left, evalSeries_def]

private lemma derivSeries_concatCoeff {M N : ℕ} {p h : ℕ → ℤ}
    (hp : ∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) (hh : ∀ j, h j ∈ coeffE M)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    derivSeries (concatCoeff N p h) z =
      Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) +
        ((N + 1 : ℕ) : ℂ) * z ^ N * evalSeries h z + z ^ (N + 1) * derivSeries h z := by
  obtain ⟨Cf, hCf⟩ := exists_bound_of_one_le_mem_coeffE (concatCoeff_mem_coeffE hp hh)
  have hhC : ∀ j, ‖(h j : ℂ)‖ ≤ (M : ℝ) := fun j ↦ norm_int_le_of_mem_coeffE (hh j)
  have h1 : HasDerivAt (evalSeries (concatCoeff N p h)) (derivSeries (concatCoeff N p h) z) z :=
    hasDerivAt_evalSeries hCf hz
  have hpoly := (coeffPoly N p).hasDerivAt z
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (N + 1)) (((N + 1 : ℕ) : ℂ) * z ^ N) z := by
    simpa using hasDerivAt_pow (N + 1) z
  have htail := hpow.mul (hasDerivAt_evalSeries hhC hz)
  have h2 := hpoly.add htail
  have heq : evalSeries (concatCoeff N p h) =ᶠ[𝓝 z]
      fun w ↦ Polynomial.eval w (coeffPoly N p) + w ^ (N + 1) * evalSeries h w :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦
      evalSeries_concatCoeff hp hh (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have h2' := h2.congr_of_eventuallyEq heq
  rw [h1.unique h2']
  ring

private lemma norm_evalSeries_sub_le_of_closedBall {M : ℕ} {h : ℕ → ℤ}
    (hh : ∀ j, h j ∈ coeffE M) {r : ℝ} (hr : r < 1)
    {mu lam : ℂ} (hmu : ‖mu‖ ≤ r) (hlam : ‖lam‖ ≤ r) :
    ‖evalSeries h mu - evalSeries h lam‖ ≤ ((M : ℝ) / (1 - r) ^ 2) * ‖mu - lam‖ := by
  have hhC : ∀ j, ‖(h j : ℂ)‖ ≤ (M : ℝ) := fun j ↦ norm_int_le_of_mem_coeffE (hh j)
  refine (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := derivSeries h) (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hlam)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hmu)
  · have hwr : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hwr.trans_lt hr
    exact (hasDerivAt_evalSeries hhC hw1).hasDerivWithinAt
  · have hwr : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    exact norm_derivSeries_le (fun j _ ↦ hh j) hwr hr

private lemma norm_deriv_coeffPoly_sub_le {M N : ℕ} {p : ℕ → ℤ}
    (hp : ∀ j, 1 ≤ j → p j ∈ coeffE M) {r : ℝ} (hr : r < 1)
    {z mu : ℂ} (hz : ‖z‖ ≤ r) (hmu : ‖mu‖ ≤ r) :
    ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) -
      Polynomial.eval mu (Polynomial.derivative (coeffPoly N p))‖ ≤
      (2 * (M : ℝ) / (1 - r) ^ 3) * ‖z - mu‖ := by
  refine (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun w ↦
      Polynomial.eval w (Polynomial.derivative (Polynomial.derivative (coeffPoly N p))))
    (fun w _ ↦ ((Polynomial.derivative (coeffPoly N p)).hasDerivAt w).hasDerivWithinAt)
    (fun w hw ↦ ?_)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hmu)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  have hwr : ‖w‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  rw [← Polynomial.deriv (Polynomial.derivative (coeffPoly N p)),
    show (fun x ↦ Polynomial.eval x (Polynomial.derivative (coeffPoly N p))) =
      deriv (fun w ↦ Polynomial.eval w (coeffPoly N p)) from
      funext fun _ ↦ (Polynomial.deriv (coeffPoly N p)).symm]
  exact norm_deriv_deriv_coeffPoly_le hp hwr hr

private lemma isOpen_interiorCriterionSet {N : ℕ} {p : ℕ → ℤ} {K : Set ℂ} {ρ b ε : ℝ} :
    IsOpen {mu : ℂ |
      Metric.infDist mu K < ρ ∧
      b < ‖Polynomial.eval mu (Polynomial.derivative (coeffPoly N p))‖ ∧
      ‖Polynomial.eval mu (Polynomial.derivative (coeffPoly N p))‖ * 0 +
        ‖Polynomial.eval mu (coeffPoly N p)‖ < ε * ‖mu‖ ^ (N + 1)} := by
  have h1 : IsOpen {mu : ℂ | Metric.infDist mu K < ρ} :=
    isOpen_Iio.preimage (Metric.continuous_infDist_pt K)
  have h2 : IsOpen {mu : ℂ | b < ‖Polynomial.eval mu (Polynomial.derivative (coeffPoly N p))‖} :=
    isOpen_Ioi.preimage (Polynomial.derivative (coeffPoly N p)).continuous.norm
  have h3 : IsOpen {mu : ℂ | ‖Polynomial.eval mu (Polynomial.derivative (coeffPoly N p))‖ * 0 +
      ‖Polynomial.eval mu (coeffPoly N p)‖ < ε * ‖mu‖ ^ (N + 1)} := by
    have hcont : Continuous (fun mu : ℂ ↦
        (‖Polynomial.eval mu (Polynomial.derivative (coeffPoly N p))‖ * 0 +
          ‖Polynomial.eval mu (coeffPoly N p)‖) - ε * ‖mu‖ ^ (N + 1)) :=
      (((Polynomial.derivative (coeffPoly N p)).continuous.norm.mul continuous_const).add
        (coeffPoly N p).continuous.norm).sub
        (continuous_const.mul (continuous_norm.pow (N + 1)))
    have hpre : IsOpen ((fun mu : ℂ ↦
        (‖Polynomial.eval mu (Polynomial.derivative (coeffPoly N p))‖ * 0 +
          ‖Polynomial.eval mu (coeffPoly N p)‖) - ε * ‖mu‖ ^ (N + 1)) ⁻¹' Set.Iio 0) :=
      isOpen_Iio.preimage hcont
    convert hpre using 1
    ext mu
    simp only [Set.mem_preimage, Set.mem_Iio, sub_lt_zero, Set.mem_ofPred_eq]
  have hinter := (h1.inter h2).inter h3
  convert hinter using 1
  ext mu
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

/-- **Proposition 4.1** (`\label{intprop}`): Let $K \subseteq \mathcal{M}_M \setminus \mathbb{R}$
be nonempty and compact with $\mathrm{int}\, A_{\lambda, M} = \emptyset$ for all $\lambda \in K$.
For any $b > 0$, there exist $\varepsilon, \rho > 0$ and $N_0 \in \mathbb{N}$ such that for every
$N > N_0$, every polynomial $P(z) = 1 + \sum_{j=1}^N p_j z^j$ with $p_j \in E_M$, and every
$\mu \in \mathbb{C}$ satisfying $\mathrm{dist}(\mu, K) < \rho$, $\|P'(\mu)\| > b$, and
$\|P(\mu)\| < \varepsilon \|\mu\|^{N+1}$, we have $\mu \in \mathrm{int}\, \mathcal{M}_M$. -/
theorem exists_mem_interior_rootSet_of_near_compact {M : ℕ} (hM : 1 ≤ M) {K : Set ℂ}
    (hK_ne : K.Nonempty) (hKc : IsCompact K)
    (hK_sub : K ⊆ {z ∈ rootSet M | z.im ≠ 0})
    (hK_int : ∀ lam ∈ K, interior (attractorSet M lam) = ∅)
    {b : ℝ} (hb : 0 < b) :
    ∃ ε > 0, ∃ ρ > 0, ∃ N₀ : ℕ, ∀ N > N₀, ∀ p : ℕ → ℤ,
      p 0 = 1 → (∀ j, 1 ≤ j → j ≤ N → p j ∈ coeffE M) →
      ∀ mu : ℂ, Metric.infDist mu K < ρ →
        b < ‖Polynomial.eval mu (Polynomial.derivative (coeffPoly N p))‖ →
        ‖Polynomial.eval mu (coeffPoly N p)‖ < ε * ‖mu‖ ^ (N + 1) →
        mu ∈ interior (rootSet M) := by
  obtain ⟨δ, hδ, ε, hε, hdiff⟩ :=
    exists_ball_subset_differenceSet_compact hM hK_ne hKc hK_sub hK_int
  obtain ⟨R_min, R_max, r, hR_min, hR_le, hR_r, hr1, hK_bnd⟩ :=
    exists_compact_norm_bounds hK_ne hKc hK_sub
  have hr0 : 0 < r := (hR_min.trans_le hR_le).trans hR_r
  let L₀ : ℝ := (M : ℝ) / (1 - r)
  let L₁ : ℝ := (M : ℝ) / (1 - r) ^ 2
  let L₂ : ℝ := 2 * (M : ℝ) / (1 - r) ^ 3
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; have : 0 < 1 - r := sub_pos.mpr hr1; positivity
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; have : 0 < 1 - r := sub_pos.mpr hr1; positivity
  have hL₂ : 0 < L₂ := by
    dsimp [L₂]; have : 0 < 1 - r := sub_pos.mpr hr1
    have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hM)
    positivity
  let ρ : ℝ := min (min (δ / 2) ((r - R_max) / 3))
    (min (min (R_min / 2) (b / (2 * L₂))) ((1 - r) / 2))
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]
    refine lt_min (lt_min (half_pos hδ) (by linarith))
      (lt_min (lt_min (half_pos hR_min) (by positivity)) (by linarith))
  have hρ_δ : ρ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_r : ρ ≤ (r - R_max) / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_min : ρ ≤ R_min / 2 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_L₂ : ρ ≤ b / (2 * L₂) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_1r : ρ ≤ (1 - r) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := exists_asymptotic_threshold hr0.le hr1 hL₀ hL₁ hb
  refine ⟨ε, hε, ρ, hρ_pos, N₀, fun N hN p hp0 hp mu hmu_inf hP'_gt hP_lt ↦ ?_⟩
  let U : Set ℂ := {w : ℂ |
    Metric.infDist w K < ρ ∧
    b < ‖Polynomial.eval w (Polynomial.derivative (coeffPoly N p))‖ ∧
    ‖Polynomial.eval w (Polynomial.derivative (coeffPoly N p))‖ * 0 +
      ‖Polynomial.eval w (coeffPoly N p)‖ < ε * ‖w‖ ^ (N + 1)}
  have hU_open : IsOpen U :=
    isOpen_interiorCriterionSet (N := N) (p := p) (K := K) (ρ := ρ) (b := b) (ε := ε)
  suffices hU_sub : U ⊆ rootSet M from
    (interior_maximal hU_sub hU_open) ⟨hmu_inf, hP'_gt, by simpa using hP_lt⟩
  intro w ⟨hw_inf, hwP'_gt, hwP_lt'⟩
  have hwP_lt : ‖Polynomial.eval w (coeffPoly N p)‖ < ε * ‖w‖ ^ (N + 1) := by
    simpa using hwP_lt'
  by_contra hw_not
  obtain ⟨hw_pos, hw_2ρ⟩ := norm_bounds_of_infDist_lt hK_ne hKc hR_min hK_bnd hρ_r hρ_min hw_inf
  have hw_rad : ‖w‖ + ρ < 1 := by linarith
  obtain ⟨lam, hlam_root, hlam_le_inf, hlam_min⟩ :=
    exists_closest_mem_rootSet hK_ne hKc (fun z hz ↦ (hK_sub hz).1) hw_inf hw_rad
  let d : ℝ := dist w lam
  have hd_pos : 0 < d := dist_pos.mpr fun hwl ↦ hw_not (hwl ▸ hlam_root)
  have hd_lt_ρ : d < ρ := hlam_le_inf.trans_lt hw_inf
  have hlam_norm : ‖lam‖ ≤ r := by
    have htri : ‖lam‖ ≤ ‖lam - w‖ + ‖w‖ := by
      calc ‖lam‖ = ‖(lam - w) + w‖ := by ring_nf
        _ ≤ ‖lam - w‖ + ‖w‖ := norm_add_le _ _
    have hlw : ‖lam - w‖ = d := by rw [← Complex.dist_eq, dist_comm]
    linarith
  have hlam_inf_δ : Metric.infDist lam K < δ := by
    obtain ⟨lam₀, hlam₀_K, hdist₀⟩ := hKc.exists_infDist_eq_dist hK_ne w
    calc Metric.infDist lam K ≤ dist lam lam₀ := Metric.infDist_le_dist_of_mem hlam₀_K
      _ ≤ dist lam w + dist w lam₀ := dist_triangle lam w lam₀
      _ = d + Metric.infDist w K := by rw [dist_comm lam w, hdist₀]
      _ < ρ + ρ := add_lt_add hd_lt_ρ hw_inf
      _ ≤ δ := by linarith
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  let target : ℂ := -Polynomial.eval w (coeffPoly N p) / w ^ (N + 1)
  have htarget_ball : target ∈ Metric.ball (0 : ℂ) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [target]
    rw [norm_div, norm_neg, norm_pow, div_lt_iff₀ (pow_pos hw_pos (N + 1))]
    exact hwP_lt
  have hlam_ball : ‖lam‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using rootSet_subset_ball M hlam_root
  obtain ⟨h, hh, hH_lam⟩ :=
    (mem_differenceSet_iff_evalSeries hlam_ball).mp (hdiff lam hlam_root hlam_inf_δ htarget_ball)
  let f : ℕ → ℤ := concatCoeff N p h
  have hf0 : f 0 = 1 := by dsimp [f]; rw [concatCoeff_zero, hp0]
  have hf : ∀ j, 1 ≤ j → f j ∈ coeffE M := concatCoeff_mem_coeffE hp hh
  obtain ⟨Cf, hCf⟩ := exists_bound_of_one_le_mem_coeffE hf
  have hhC : ∀ j, ‖(h j : ℂ)‖ ≤ (M : ℝ) := fun j ↦ norm_int_le_of_mem_coeffE (hh j)
  obtain ⟨hN_1, hN_2⟩ := hN₀ N hN.le
  have hFw_eq : evalSeries f w = w ^ (N + 1) * (evalSeries h w - evalSeries h lam) := by
    rw [evalSeries_concatCoeff hp hh (by linarith), hH_lam]
    dsimp [target]
    have hpow_ne : w ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hw_ne
    field_simp [hpow_ne]
    ring
  have hFw_bound : ‖evalSeries f w‖ < b * d / 8 := by
    rw [hFw_eq, norm_mul, norm_pow]
    have hwr : ‖w‖ ≤ r := by linarith
    have hH_diff : ‖evalSeries h w - evalSeries h lam‖ ≤ L₁ * ‖w - lam‖ :=
      norm_evalSeries_sub_le_of_closedBall hh hr1 hwr hlam_norm
    have hpow_le : ‖w‖ ^ (N + 1) ≤ r ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg w) hwr _
    have hmul1 : ‖w‖ ^ (N + 1) * ‖evalSeries h w - evalSeries h lam‖ ≤
        (L₁ * r ^ (N + 1)) * d := by
      calc ‖w‖ ^ (N + 1) * ‖evalSeries h w - evalSeries h lam‖
          ≤ r ^ (N + 1) * (L₁ * ‖w - lam‖) :=
            mul_le_mul hpow_le hH_diff (norm_nonneg _) (by positivity)
        _ = (L₁ * r ^ (N + 1)) * d := by rw [← Complex.dist_eq]; ring
    calc ‖w‖ ^ (N + 1) * ‖evalSeries h w - evalSeries h lam‖
        ≤ (L₁ * r ^ (N + 1)) * d := hmul1
      _ < (b / 8) * d := mul_lt_mul_of_pos_right hN_1 hd_pos
      _ = b * d / 8 := by ring
  let p_trunc : ℕ → ℤ := fun j ↦ if j ≤ N then p j else 0
  have hp_trunc : ∀ j, 1 ≤ j → p_trunc j ∈ coeffE M := fun j hj ↦ by
    dsimp [p_trunc]; split_ifs with hle
    · exact hp j hj hle
    · exact zero_mem_coeffE M
  have hcoeffPoly_eq : coeffPoly N p_trunc = coeffPoly N p := by
    simp only [coeffPoly_def]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [p_trunc, hjN]
  have hball_sub_r : ∀ z ∈ Metric.closedBall w (d / 2), ‖z‖ ≤ r := by
    intro z hz
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
      calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
    linarith
  have hF'_bound : ∀ z ∈ Metric.closedBall w (d / 2),
      ‖derivSeries f z - Polynomial.eval w (Polynomial.derivative (coeffPoly N p))‖ ≤ b / 2 := by
    intro z hz
    have hzr : ‖z‖ ≤ r := hball_sub_r z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hzr.trans_lt hr1
    rw [derivSeries_concatCoeff hp hh hz1]
    have hsplit : Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) +
        ((N + 1 : ℕ) : ℂ) * z ^ N * evalSeries h z + z ^ (N + 1) * derivSeries h z -
        Polynomial.eval w (Polynomial.derivative (coeffPoly N p)) =
        (Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) -
          Polynomial.eval w (Polynomial.derivative (coeffPoly N p))) +
        (((N + 1 : ℕ) : ℂ) * z ^ N * evalSeries h z + z ^ (N + 1) * derivSeries h z) := by ring
    rw [hsplit]
    have h1 : ‖Polynomial.eval z (Polynomial.derivative (coeffPoly N p)) -
        Polynomial.eval w (Polynomial.derivative (coeffPoly N p))‖ ≤ L₂ * (d / 2) := by
      rw [← hcoeffPoly_eq]
      refine (norm_deriv_coeffPoly_sub_le hp_trunc hr1 hzr (by linarith)).trans ?_
      rw [← Complex.dist_eq]
      exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) hL₂.le
    have h2L₂ρ : 2 * L₂ * ρ ≤ b := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * L₂)).mp hρ_L₂
    have h1' : L₂ * (d / 2) ≤ b / 4 := by nlinarith
    have h2 : ‖((N + 1 : ℕ) : ℂ) * z ^ N * evalSeries h z + z ^ (N + 1) * derivSeries h z‖ ≤
        ((N : ℝ) + 1) * L₀ * r ^ N + L₁ * r ^ (N + 1) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        have hHz := norm_evalSeries_le hh hzr hr1
        have hzn : ‖z‖ ^ N ≤ r ^ N := pow_le_pow_left₀ (norm_nonneg z) hzr N
        calc (((N + 1 : ℕ) : ℝ) * ‖z‖ ^ N) * ‖evalSeries h z‖
            ≤ (((N : ℝ) + 1) * r ^ N) * L₀ := by push_cast; gcongr
          _ = ((N : ℝ) + 1) * L₀ * r ^ N := by ring
      · rw [norm_mul, norm_pow]
        have hH'z := norm_derivSeries_le (fun j _ ↦ hh j) hzr hr1
        have hzn1 : ‖z‖ ^ (N + 1) ≤ r ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg z) hzr (N + 1)
        calc ‖z‖ ^ (N + 1) * ‖derivSeries h z‖ ≤ r ^ (N + 1) * L₁ := by gcongr
          _ = L₁ * r ^ (N + 1) := mul_comm _ _
    exact (norm_add_le _ _).trans (by linarith)
  let P'_w : ℂ := Polynomial.eval w (Polynomial.derivative (coeffPoly N p))
  have hF_rem : ∀ z ∈ Metric.closedBall w (d / 2),
      ‖evalSeries f z - P'_w * (z - w)‖ < 3 * b * d / 8 := by
    intro z hz
    let g : ℂ → ℂ := fun u ↦ evalSeries f u - P'_w * u
    have hg_bound : ‖g z - g w‖ ≤ (b / 2) * ‖z - w‖ := by
      refine (convex_closedBall w (d / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun u ↦ derivSeries f u - P'_w)
        (fun u hu ↦ ?_) (fun u hu ↦ ?_) (Metric.mem_closedBall_self (by positivity)) hz
      · have hu1 : u ∈ Metric.ball (0 : ℂ) 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using (hball_sub_r u hu).trans_lt hr1
        convert ((hasDerivAt_evalSeries hCf hu1).sub
          ((hasDerivAt_id u).const_mul P'_w)).hasDerivWithinAt using 1
        · ext y; simp [g]
        · simp
      · simpa [sub_mul] using hF'_bound u hu
    have hdiff_eq : evalSeries f z - P'_w * (z - w) = (g z - g w) + evalSeries f w := by
      dsimp [g]; ring
    rw [hdiff_eq]
    have hzw : ‖z - w‖ ≤ d / 2 := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hz
    have htri : ‖(g z - g w) + evalSeries f w‖ ≤ ‖g z - g w‖ + ‖evalSeries f w‖ := norm_add_le _ _
    have hmul : (b / 2) * ‖z - w‖ ≤ (b / 2) * (d / 2) :=
      mul_le_mul_of_nonneg_left hzw (by positivity)
    linarith
  have hrouche : (∃ z ∈ Metric.ball w (d / 2), P'_w * (z - w) = 0) ↔
      ∃ z ∈ Metric.ball w (d / 2), evalSeries f z = 0 := by
    refine TauCeti.rouche_exists_eq_zero_iff
      (fun _ _ ↦ analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
      ((analyticOnNhd_evalSeries hCf).mono fun z hz ↦ ?_) fun z hz ↦ ?_
    · simpa [Metric.mem_ball, dist_zero_right] using (hball_sub_r z hz).trans_lt hr1
    · have hzs : dist z w = d / 2 := Metric.mem_sphere.mp hz
      have hzw_norm : ‖z - w‖ = d / 2 := by rwa [← Complex.dist_eq]
      have hdom : 3 * b * d / 8 < ‖P'_w * (z - w)‖ := by
        rw [norm_mul, hzw_norm]
        have : b * (d / 2) < ‖P'_w‖ * (d / 2) :=
          mul_lt_mul_of_pos_right hwP'_gt (half_pos hd_pos)
        nlinarith
      rw [norm_sub_rev]
      exact (hF_rem z (Metric.sphere_subset_closedBall hz)).trans hdom
  obtain ⟨z₀, hz₀_ball, hz₀_root⟩ := hrouche.mp
    ⟨w, Metric.mem_ball_self (half_pos hd_pos), by simp⟩
  have hz₀_mem : z₀ ∈ rootSet M := by
    refine ⟨?_, f, hf0, hf, hz₀_root⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (hball_sub_r z₀ (Metric.ball_subset_closedBall hz₀_ball)).trans_lt hr1
  have hcloser : dist w z₀ < d := by
    rw [dist_comm]
    exact (Metric.mem_ball.mp hz₀_ball).trans (half_lt_self hd_pos)
  exact not_lt_of_ge (hlam_min z₀ hz₀_mem) hcloser

end SeparationInteriorCriterion

end Papers.arxiv_2610_36279

end
