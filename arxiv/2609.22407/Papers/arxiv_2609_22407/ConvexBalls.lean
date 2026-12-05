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

public import Papers.arxiv_2609_22407.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Convex Domains, Euclidean Balls, and the Endpoint Threshold $C_0 > 1$

Under standard Lean axioms, this module formalizes the convex-domain and Euclidean-ball sharpness
results from Section 4.1
of Abbas and Azzouz (`arXiv:2609.22407`), establishing that the critical Hausdorff-content
exponent $\lambda = n - 1$ is attained under standard Lean axioms, together with counterexamples
and the sharp $C_0 > 1$ repair for the open-ball endpoint $C_0 = 1$:

1. **Convex domains (`frontier_inter_ball_subset_straightVisibleBoundary_of_convex`,
   `frontier_inter_ball_subset_straightVisibleBoundary_of_bounded_convex`)**:
   for every convex proper domain $\Omega \subsetneq \mathbb{R}^n$, $x \in \Omega$, and $C_0 \ge 1$,
   $$\partial\Omega \cap B(x, C_0 d_\Omega(x)) \subseteq
     \partial^{\mathrm{str}}_{x, C_0^{-1}}\Omega.$$
2. **Endpoint counterexamples at $C_0 = 1$ (`errata_ball_straightVisibleBoundary_empty_at_one`,
   `errata_ball_straightVisibleBoundary_content_zero_at_one`,
   `errata_not_ball_straightVisibleBoundary_lower_at_one`)**:
   because $B(x, r)$ denotes the open Euclidean ball, at $C_0 = 1$ the localized set
   $\partial^{\mathrm{str}}_{x, 1} B(x_0, R) \cap B(x, 1 \cdot d_\Omega(x))$ is empty and has zero
   open-ball Hausdorff content, refuting the positive lower bound at $C_0 = 1$.
3. **Sharp two-sided content comparability on Euclidean balls**:
   for every $C_0 > 1$, two-sided open-ball Hausdorff content bounds
   $c_1 d_\Omega(x)^{n-1} \le \mathcal{H}^{n-1}_{\infty,\mathrm{ball}}(S_x) \le
   c_2 d_\Omega(x)^{n-1}$ with $0 < c_1 \le c_2 = C_0^{n-1}$ hold in both `Fin (k + 1)`
   (`ball_straightVisibleBoundary_content_asymp`) and `{n : ℕ} (hn : 1 ≤ n)`
   (`ball_straightVisibleBoundary_content_asymp_of_dim_pos`) forms, together with the induced
   $(n - 1)$-dimensional Hausdorff measure lower bound
   (`ball_straightVisibleBoundary_hausdorffMeasure_lower`) and global
   `StraightVisibilityContentCondition` for $C_0 \ge 2$ (`ball_straightVisibilityContentCondition`,
   `ball_straightVisibilityContentCondition_of_dim_pos`).

## Main declarations

* `Papers.arxiv_2609_22407.frontier_inter_ball_subset_straightVisibleBoundary_of_convex`,
  `Papers.arxiv_2609_22407.frontier_inter_ball_subset_straightVisibleBoundary_of_bounded_convex`.
* `Papers.arxiv_2609_22407.errata_ball_straightVisibleBoundary_empty_at_one`,
  `Papers.arxiv_2609_22407.errata_ball_straightVisibleBoundary_content_zero_at_one`,
  `Papers.arxiv_2609_22407.errata_not_ball_straightVisibleBoundary_lower_at_one`.
* `Papers.arxiv_2609_22407.ball_straightVisibleBoundary_content_asymp`,
  `Papers.arxiv_2609_22407.ball_straightVisibleBoundary_content_asymp_of_dim_pos`,
  `Papers.arxiv_2609_22407.ball_straightVisibleBoundary_hausdorffMeasure_lower`,
  `Papers.arxiv_2609_22407.ball_straightVisibilityContentCondition`,
  `Papers.arxiv_2609_22407.ball_straightVisibilityContentCondition_of_dim_pos`.

## Source correspondence

* `Rectifiability_straight_visible_boundary.tex`:
  `\label{sec:sharp}`.

## Formalization Notes

* In `\label{cor:balls}` (`Rectifiability_straight_visible_boundary.tex`, lines 358–368 of
  `arXiv:2609.22407`), the comparability
  $\mathcal{H}^{n-1}_\infty(\partial^{\mathrm{str}}_{x, 1/C_0}\Omega \cap B(x, C_0 d_\Omega(x)))
  \asymp d_\Omega(x)^{n-1}$ is stated for all $C_0 \ge 1$. Under the paper's open-ball convention
  $B(x, r) = \{y : |x - y| < r\}$ (line 109), every boundary point $\xi \in \partial\Omega$
  satisfies $|x - \xi| \ge d_\Omega(x)$, so at the endpoint $C_0 = 1$ the intersection
  $\partial\Omega \cap B(x, d_\Omega(x))$ is empty and has Hausdorff content $0$ while
  $d_\Omega(x)^{n-1} > 0$ (`errata_ball_straightVisibleBoundary_empty_at_one`,
  `errata_ball_straightVisibleBoundary_content_zero_at_one`,
  `errata_not_ball_straightVisibleBoundary_lower_at_one`). Restricting to $C_0 > 1$ restores the
  two-sided comparability (`ball_straightVisibleBoundary_content_asymp`,
  `ball_straightVisibleBoundary_content_asymp_of_dim_pos`), and $C_0 \ge 2$ yields the global
  segment-based condition `\eqref{eq:str-hypothesis}` (`ball_straightVisibilityContentCondition`,
  `ball_straightVisibilityContentCondition_of_dim_pos`); see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_22407

/-! ### 1. Convex Domains -/

section ConvexDomains

private lemma convex_combo_mem_of_mem_closure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {y ξ : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Ω) (hξ : ξ ∈ closure Ω)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • y + t • ξ ∈ Ω := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa using hy
  · obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hΩ_open y hy
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    have heps_pos : 0 < ((1 - t) / t) * δ := by positivity
    obtain ⟨ξ', hξ'_mem, hξ'_dist⟩ := Metric.mem_closure_iff.mp hξ (((1 - t) / t) * δ) heps_pos
    let y' : EuclideanSpace ℝ (Fin n) := y + (t / (1 - t)) • (ξ - ξ')
    have hy'_mem : y' ∈ Ω := by
      refine hδ_ball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y' - y = (t / (1 - t)) • (ξ - ξ') := by
        dsimp [y']
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      have h1 : (t / (1 - t)) * dist ξ ξ' < (t / (1 - t)) * (((1 - t) / t) * δ) :=
        mul_lt_mul_of_pos_left hξ'_dist (by positivity)
      have h2 : (t / (1 - t)) * (((1 - t) / t) * δ) = δ := by
        field_simp [ht_pos.ne', h1t_pos.ne']
      linarith
    have hcombo : (1 - t) • y' + t • ξ' = (1 - t) • y + t • ξ := by
      dsimp [y']
      rw [smul_add, smul_smul, mul_div_cancel₀ t h1t_pos.ne']
      module
    rw [← hcombo]
    exact hΩ_conv hy'_mem hξ'_mem h1t_pos.le ht_pos.le (sub_add_cancel 1 t)

/-- If $\Omega \subsetneq \mathbb{R}^n$ is a convex proper domain and $C_0 \ge 1$, then for every
$x \in \Omega$, every boundary point in $\partial\Omega \cap B(x, C_0 d_\Omega(x))$ lies in the
quantitatively straight visible boundary $\partial^{\mathrm{str}}_{x, C_0^{-1}}\Omega$. -/
theorem frontier_inter_ball_subset_straightVisibleBoundary_of_convex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω) (hΩ_conv : Convex ℝ Ω)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    frontier Ω ∩ Metric.ball x (C₀ * frontierDist Ω x) ⊆
      straightVisibleBoundary Ω x C₀⁻¹ := by
  intro ξ ⟨hξ_fr, hξ_ball⟩
  let r : ℝ := frontierDist Ω x
  have hr_pos : 0 < r := hΩ.frontierDist_pos hx
  have hC₀_pos : 0 < C₀ := by linarith
  have hξ_clos : ξ ∈ closure Ω := frontier_subset_closure hξ_fr
  rw [mem_straightVisibleBoundary_iff, mem_directVisibleBoundary_iff]
  refine ⟨⟨hξ_fr, fun t ht0 ht1 ↦ ?_⟩, fun t ht0 ht1 ↦ ?_⟩
  · exact convex_combo_mem_of_mem_closure hΩ.isOpen hΩ_conv hx hξ_clos ht0 ht1
  · let z : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • ξ
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    have hball_z : Metric.ball z ((1 - t) * r) ⊆ Ω := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      let y : EuclideanSpace ℝ (Fin n) := x + (1 - t)⁻¹ • (w - z)
      have hy_mem : y ∈ Ω := by
        refine hΩ.ball_subset hx le_rfl ?_
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : y - x = (1 - t)⁻¹ • (w - z) := by
          dsimp [y]
          module
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t_pos.le)]
        calc (1 - t)⁻¹ * ‖w - z‖
            < (1 - t)⁻¹ * ((1 - t) * r) :=
              mul_lt_mul_of_pos_left hw (inv_pos.mpr h1t_pos)
          _ = r := by field_simp [h1t_pos.ne']
      have hw_eq : w = (1 - t) • y + t • ξ := by
        dsimp [y, z]
        rw [smul_add, smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul]
        module
      rw [hw_eq]
      exact convex_combo_mem_of_mem_closure hΩ.isOpen hΩ_conv hy_mem hξ_clos ht0.le ht1
    have hz_mem : z ∈ Ω := hball_z (Metric.mem_ball_self (mul_pos h1t_pos hr_pos))
    have hfr_ge : (1 - t) * r ≤ frontierDist Ω z := by
      rw [frontierDist_def, Metric.infDist_frontier_eq_infDist_compl hΩ.isOpen hz_mem]
      refine (Metric.le_infDist (nonempty_compl.mpr hΩ.ne_univ)).mpr fun q hq ↦ ?_
      by_contra! hlt
      exact hq (hball_z (Metric.mem_ball.mpr (dist_comm z q ▸ hlt)))
    have hdist_lt : dist x ξ < C₀ * r := by
      rw [Metric.mem_ball, dist_comm] at hξ_ball
      exact hξ_ball
    have hdiv_le : C₀⁻¹ * dist x ξ ≤ r := by
      rw [← div_eq_inv_mul, div_le_iff₀ hC₀_pos, mul_comm]
      exact hdist_lt.le
    calc C₀⁻¹ * min t (1 - t) * dist x ξ
        = min t (1 - t) * (C₀⁻¹ * dist x ξ) := by ring
      _ ≤ (1 - t) * r := by
          gcongr
          exact min_le_right t (1 - t)
      _ ≤ frontierDist Ω z := hfr_ge

/-- Bounded convex domain specialization of
`frontier_inter_ball_subset_straightVisibleBoundary_of_convex`:
for any nonempty bounded open preconnected convex set $\Omega \subseteq \mathbb{R}^n$, $C_0 \ge 1$,
and $x \in \Omega$, $\partial\Omega \cap B(x, C_0 d_\Omega(x)) \subseteq
\partial^{\mathrm{str}}_{x, C_0^{-1}}\Omega$. -/
theorem frontier_inter_ball_subset_straightVisibleBoundary_of_bounded_convex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    frontier Ω ∩ Metric.ball x (C₀ * frontierDist Ω x) ⊆
      straightVisibleBoundary Ω x C₀⁻¹ := by
  by_cases hn : n = 0
  · subst hn
    intro ξ ⟨hξ_fr, _⟩
    obtain rfl : ξ = x := Subsingleton.elim ξ x
    exact absurd hx (hΩ_open.frontier_eq ▸ hξ_fr).2
  · have hΩ_univ : Ω ≠ Set.univ := fun huniv ↦ by
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall
        (0 : EuclideanSpace ℝ (Fin n))).mp hΩ_bdd
      let e₀ : EuclideanSpace ℝ (Fin n) :=
        EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ (1 : ℝ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      let z : EuclideanSpace ℝ (Fin n) := (|R| + 1) • e₀
      have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
        hR (huniv ▸ trivial)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by positivity), he₀, mul_one] at hz_mem
      linarith [le_abs_self R]
    exact frontier_inter_ball_subset_straightVisibleBoundary_of_convex
      ((isDomain_iff Ω).mpr ⟨hΩ_open, hΩ_conn, hΩ_ne, hΩ_univ⟩) hΩ_conv hC₀ hx

end ConvexDomains

/-! ### 2. Euclidean Balls, Endpoint Counterexamples at $C_0 = 1$, and Sharp Repair for $C_0 > 1$ -/

section BallsAndErratum

/-- For any open Euclidean ball $\Omega = B(x_0, R)$ ($R > 0$) in $\mathbb{R}^{k+1}$ and any
$x \in \Omega$, at the endpoint $C_0 = 1$ the open ball $B(x, 1 \cdot d_\Omega(x))$ is disjoint
from $\partial\Omega$, so $\partial^{\mathrm{str}}_{x, 1}\Omega \cap B(x, 1 \cdot d_\Omega(x)) =
\emptyset$. -/
theorem errata_ball_straightVisibleBoundary_empty_at_one {k : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin (k + 1))) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : x ∈ Metric.ball x₀ R) :
    straightVisibleBoundary (Metric.ball x₀ R) x (1 / 1) ∩
      Metric.ball x (1 * frontierDist (Metric.ball x₀ R) x) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ξ ⟨hξ_str, hξ_ball⟩ ↦ ?_
  have hξ_fr : ξ ∈ frontier (Metric.ball x₀ R) :=
    straightVisibleBoundary_subset_frontier _ x _ hξ_str
  rw [frontier_ball x₀ hR.ne', mem_sphere_iff_norm, ← dist_eq_norm] at hξ_fr
  rw [frontierDist_ball hx, Metric.mem_ball, one_mul] at hξ_ball
  linarith [dist_triangle ξ x x₀, dist_comm x x₀]

/-- For $\Omega = B(x_0, R)$ ($R > 0$) in $\mathbb{R}^{k+1}$ and every $x \in \Omega$, the
$k$-dimensional open-ball Hausdorff content of
$\partial^{\mathrm{str}}_{x, 1}\Omega \cap B(x, 1 \cdot d_\Omega(x))$ vanishes identically. -/
theorem errata_ball_straightVisibleBoundary_content_zero_at_one {k : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin (k + 1))) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : x ∈ Metric.ball x₀ R) :
    ballHausdorffContent (k : ℝ)
      (straightVisibleBoundary (Metric.ball x₀ R) x (1 / 1) ∩
        Metric.ball x (1 * frontierDist (Metric.ball x₀ R) x)) = 0 := by
  rw [errata_ball_straightVisibleBoundary_empty_at_one x₀ hR hx, ballHausdorffContent_empty]

/-- For every $k \in \mathbb{N}$, $x_0 \in \mathbb{R}^{k+1}$, $R > 0$, $x \in B(x_0, R)$, and
every constant $c_0 > 0$, the lower bound $\mathcal{H}^k_{\infty,\mathrm{ball}}(
\partial^{\mathrm{str}}_{x, 1} B(x_0, R) \cap B(x, 1 \cdot d_\Omega(x))) \ge c_0 d_\Omega(x)^k$
fails at $C_0 = 1$. -/
theorem errata_not_ball_straightVisibleBoundary_lower_at_one {k : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin (k + 1))) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : x ∈ Metric.ball x₀ R)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ¬ (ENNReal.ofReal (c₀ * frontierDist (Metric.ball x₀ R) x ^ (k : ℝ)) ≤
      ballHausdorffContent (k : ℝ)
        (straightVisibleBoundary (Metric.ball x₀ R) x (1 / 1) ∩
          Metric.ball x (1 * frontierDist (Metric.ball x₀ R) x))) := by
  rw [errata_ball_straightVisibleBoundary_content_zero_at_one x₀ hR hx,
    nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  have hd_pos : 0 < frontierDist (Metric.ball x₀ R) x :=
    (isDomain_ball x₀ hR).frontierDist_pos hx
  have hpos : 0 < c₀ * frontierDist (Metric.ball x₀ R) x ^ (k : ℝ) :=
    mul_pos hc₀ (Real.rpow_pos_of_pos hd_pos (k : ℝ))
  linarith

private lemma exists_unit_dir_from {k : ℕ} (x₀ x : EuclideanSpace ℝ (Fin (k + 1))) :
    ∃ u : EuclideanSpace ℝ (Fin (k + 1)), ‖u‖ = 1 ∧ x - x₀ = dist x x₀ • u := by
  by_cases h : x = x₀
  · subst h
    let e : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos k⟩ 1
    exact ⟨e, by simp [e], by simp⟩
  · have hd : 0 < dist x x₀ := dist_pos.mpr h
    let u : EuclideanSpace ℝ (Fin (k + 1)) := (dist x x₀)⁻¹ • (x - x₀)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm,
        inv_mul_cancel₀ hd.ne']
    have hsub : x - x₀ = dist x x₀ • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    exact ⟨u, hu, hsub⟩

private lemma eq_of_sq_eq_sq_nonneg {a b : ℝ} (h : a ^ 2 = b ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = b := by nlinarith

private lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (h : a ^ 2 < b ^ 2) (hb : 0 ≤ b) :
    a < b := by nlinarith

private lemma sub_le_div_of_sq_eq {R a b : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (hRa : 0 ≤ R - a)
    (hsq : a ^ 2 = R ^ 2 - b ^ 2) : R - a ≤ b ^ 2 / R := by
  rw [le_div_iff₀ hR]
  nlinarith

private lemma ball_straightVisibleBoundary_lower_of_gt_one (k : ℕ)
    {C₀ : ℝ} (hC₀ : 1 < C₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₀ ^ k ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin (k + 1))) {R : ℝ}, 0 < R →
        ∀ {x : EuclideanSpace ℝ (Fin (k + 1))}, x ∈ Metric.ball x₀ R →
          ENNReal.ofReal (c₁ * frontierDist (Metric.ball x₀ R) x ^ (k : ℝ)) ≤
            ballHausdorffContent (k : ℝ)
              (straightVisibleBoundary (Metric.ball x₀ R) x C₀⁻¹ ∩
                Metric.ball x (C₀ * frontierDist (Metric.ball x₀ R) x)) := by
  let c₁ : ℝ := (min (1 / 2 : ℝ) (Real.sqrt (C₀ ^ 2 - 1) / 2)) ^ k
  have hC₀_sq : 0 < C₀ ^ 2 - 1 := by nlinarith
  have hmin_pos : 0 < min (1 / 2 : ℝ) (Real.sqrt (C₀ ^ 2 - 1) / 2) :=
    lt_min (by norm_num) (half_pos (Real.sqrt_pos.mpr hC₀_sq))
  have hc₁_pos : 0 < c₁ := pow_pos hmin_pos k
  have hmin_le_C₀ : min (1 / 2 : ℝ) (Real.sqrt (C₀ ^ 2 - 1) / 2) ≤ C₀ :=
    (min_le_left _ _).trans (by linarith)
  have hc₁_le : c₁ ≤ C₀ ^ k := pow_le_pow_left₀ hmin_pos.le hmin_le_C₀ k
  refine ⟨c₁, hc₁_pos, hc₁_le, fun x₀ {R} hR {x} hx ↦ ?_⟩
  let Ω : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.ball x₀ R
  have hΩ : IsDomain Ω := isDomain_ball x₀ hR
  let d : ℝ := frontierDist Ω x
  have hd_pos : 0 < d := hΩ.frontierDist_pos hx
  have hd_eq : d = R - dist x x₀ := frontierDist_ball hx
  have hconv_sub : frontier Ω ∩ Metric.ball x (C₀ * d) ⊆
      straightVisibleBoundary Ω x C₀⁻¹ ∩ Metric.ball x (C₀ * d) :=
    Set.subset_inter
      (frontier_inter_ball_subset_straightVisibleBoundary_of_convex
        hΩ (convex_ball x₀ R) hC₀.le hx)
      Set.inter_subset_right
  refine le_trans ?_ (ballHausdorffContent_mono (k : ℝ) hconv_sub)
  obtain ⟨u, hu, hxu⟩ := exists_unit_dir_from x₀ x
  cases k with
  | zero =>
    have hc₁_one : c₁ = 1 := pow_zero _
    rw [hc₁_one, Nat.cast_zero, Real.rpow_zero, mul_one, ENNReal.ofReal_one]
    refine ballHausdorffContent_nonempty_zero ⟨x₀ + R • u, ?_, ?_⟩
    · rw [frontier_ball x₀ hR.ne', mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hR.le, hu, mul_one]
    · rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      have hsub : x - (x₀ + R • u) = (-d) • u := by
        calc x - (x₀ + R • u)
            = (x - x₀) - R • u := by abel
          _ = dist x x₀ • u - R • u := by rw [hxu]
          _ = (dist x x₀ - R) • u := (sub_smul _ _ _).symm
          _ = (-d) • u := by rw [hd_eq]; ring_nf
      rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg hd_pos.le, hu, mul_one]
      nlinarith
  | succ m =>
    let k' := m + 1
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k' + 1))) = k' + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let P := (ℝ ∙ u)ᗮ.orthogonalProjectionOnto
    let e : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k') :=
      (OrthonormalBasis.fromOrthogonalSpanSingleton k'
        (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))).repr
    let π : EuclideanSpace ℝ (Fin (k' + 1)) → EuclideanSpace ℝ (Fin k') :=
      fun z ↦ e (P (z - x₀))
    have hπ_lip : LipschitzWith 1 π := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro z₁ z₂
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, e.norm_map, ← map_sub]
      have hsub : (z₁ - x₀) - (z₂ - x₀) = z₁ - z₂ := by abel
      rw [hsub]
      simpa [P] using (ℝ ∙ u)ᗮ.lipschitzWith_orthogonalProjectionOnto.dist_le_mul (z₁ - z₂) 0
    have hPu0 : P u = 0 := by
      have hsum := (ℝ ∙ u).starProjection_add_starProjection_orthogonal u
      have hunit := Submodule.starProjection_unit_singleton ℝ hu u
      have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      rw [hunit, huu, one_smul] at hsum
      have hcoe : (P u : EuclideanSpace ℝ (Fin (k' + 1))) = 0 := by
        simpa [P] using congrArg (fun z ↦ z - u) hsum
      exact Subtype.ext hcoe
    let ρ : ℝ := min (1 / 2 : ℝ) (Real.sqrt (C₀ ^ 2 - 1) / 2) * d
    have hρ_pos : 0 < ρ := mul_pos hmin_pos hd_pos
    have hd_le_R : d ≤ R := by
      rw [hd_eq]
      linarith [dist_nonneg (x := x) (y := x₀)]
    have hcov : Metric.ball (0 : EuclideanSpace ℝ (Fin k')) ρ ⊆
        π '' (frontier Ω ∩ Metric.ball x (C₀ * d)) := by
      intro w hw
      have hw_norm : ‖w‖ < ρ := by simpa [dist_zero_right] using Metric.mem_ball.mp hw
      have hρ_le : ρ ≤ d / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) _) hd_pos.le).trans_eq
          (one_div_mul_eq_div 2 d)
      have hw_half : ‖w‖ < d / 2 := hw_norm.trans_le hρ_le
      have hw_lt_R : ‖w‖ < R := by linarith
      have hw_sq_lt_R : ‖w‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg w]
      let a : ℝ := Real.sqrt (R ^ 2 - ‖w‖ ^ 2)
      have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
      have ha_sq : a ^ 2 = R ^ 2 - ‖w‖ ^ 2 := Real.sq_sqrt (by linarith)
      let w' : EuclideanSpace ℝ (Fin (k' + 1)) := (e.symm w : EuclideanSpace ℝ (Fin (k' + 1)))
      have hw'_norm : ‖w'‖ = ‖w‖ := (Submodule.norm_coe (e.symm w)).trans (e.symm.norm_map w)
      have horth : ∀ t : ℝ, ⟪t • u, w'⟫_ℝ = 0 := fun t ↦ by
        rw [inner_smul_left, real_inner_comm,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Subtype.coe_prop (e.symm w)),
          mul_zero]
      let ξ : EuclideanSpace ℝ (Fin (k' + 1)) := x₀ + a • u + w'
      have hξ_fr : ξ ∈ frontier Ω := by
        rw [frontier_ball x₀ hR.ne', mem_sphere_iff_norm]
        have hsub : ξ - x₀ = a • u + w' := by
          dsimp [ξ]
          abel
        have hnorm_sq : ‖ξ - x₀‖ ^ 2 = R ^ 2 := by
          rw [hsub, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth a)]
          simp only [← sq, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, hw'_norm]
          linarith
        exact eq_of_sq_eq_sq_nonneg hnorm_sq (norm_nonneg _) hR.le
      have hξ_ball : ξ ∈ Metric.ball x (C₀ * d) := by
        rw [Metric.mem_ball, dist_eq_norm]
        let s₀ : ℝ := dist x x₀
        have hs₀_eq : s₀ = R - d := by rw [hd_eq, sub_sub_cancel]
        have hsub : ξ - x = (a - s₀) • u + w' := by
          calc ξ - x
              = (x₀ + a • u + w') - x := rfl
            _ = a • u - (x - x₀) + w' := by abel
            _ = a • u - s₀ • u + w' := by rw [hxu]
            _ = (a - s₀) • u + w' := by rw [← sub_smul]
        have hnorm_sq : ‖ξ - x‖ ^ 2 = d ^ 2 + 2 * s₀ * (R - a) := by
          rw [hsub, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth (a - s₀))]
          simp only [← sq, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, hw'_norm]
          calc (a - s₀) ^ 2 + ‖w‖ ^ 2
              = a ^ 2 + ‖w‖ ^ 2 + s₀ ^ 2 - 2 * s₀ * a := by ring
            _ = R ^ 2 + s₀ ^ 2 - 2 * s₀ * a := by rw [ha_sq, sub_add_cancel]
            _ = (R - s₀) ^ 2 + 2 * s₀ * (R - a) := by ring
            _ = d ^ 2 + 2 * s₀ * (R - a) := by rw [hs₀_eq, sub_sub_cancel]
        have ha_le_R : a ≤ R := Real.sqrt_le_iff.mpr ⟨hR.le, sub_le_self _ (sq_nonneg ‖w‖)⟩
        have hRa_nn : 0 ≤ R - a := sub_nonneg.mpr ha_le_R
        have hRa_le : R - a ≤ ‖w‖ ^ 2 / R := sub_le_div_of_sq_eq hR ha_nonneg hRa_nn ha_sq
        have h2s₀_le : 2 * s₀ ≤ 2 * R :=
          mul_le_mul_of_nonneg_left (hs₀_eq ▸ sub_le_self R hd_pos.le) zero_le_two
        have hterm : 2 * s₀ * (R - a) ≤ 2 * ‖w‖ ^ 2 := by
          calc 2 * s₀ * (R - a)
              ≤ (2 * R) * (R - a) := mul_le_mul_of_nonneg_right h2s₀_le hRa_nn
            _ ≤ (2 * R) * (‖w‖ ^ 2 / R) :=
                mul_le_mul_of_nonneg_left hRa_le (mul_nonneg zero_le_two hR.le)
            _ = 2 * ‖w‖ ^ 2 := by field_simp [hR.ne']
        have hw_c0 : ‖w‖ ≤ (Real.sqrt (C₀ ^ 2 - 1) / 2) * d :=
          hw_norm.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hd_pos.le)
        have hw_sq_c0 : 2 * ‖w‖ ^ 2 ≤ ((C₀ ^ 2 - 1) / 2) * d ^ 2 := by
          calc 2 * ‖w‖ ^ 2
              ≤ 2 * ((Real.sqrt (C₀ ^ 2 - 1) / 2) * d) ^ 2 := by gcongr
            _ = 2 * ((Real.sqrt (C₀ ^ 2 - 1) ^ 2 / 4) * d ^ 2) := by ring
            _ = 2 * (((C₀ ^ 2 - 1) / 4) * d ^ 2) := by rw [Real.sq_sqrt hC₀_sq.le]
            _ = ((C₀ ^ 2 - 1) / 2) * d ^ 2 := by ring
        have h1lt : (1 + C₀ ^ 2) / 2 < C₀ ^ 2 := by
          rw [div_lt_iff₀ zero_lt_two]
          linarith [hC₀_sq]
        have hlt_sq : ‖ξ - x‖ ^ 2 < (C₀ * d) ^ 2 := by
          calc ‖ξ - x‖ ^ 2
              = d ^ 2 + 2 * s₀ * (R - a) := hnorm_sq
            _ ≤ d ^ 2 + ((C₀ ^ 2 - 1) / 2) * d ^ 2 :=
                add_le_add_right (hterm.trans hw_sq_c0) (d ^ 2)
            _ = ((1 + C₀ ^ 2) / 2) * d ^ 2 := by ring
            _ < C₀ ^ 2 * d ^ 2 := mul_lt_mul_of_pos_right h1lt (sq_pos_of_pos hd_pos)
            _ = (C₀ * d) ^ 2 := by ring
        exact lt_of_sq_lt_sq_nonneg hlt_sq (mul_pos (by linarith) hd_pos).le
      have hπ_ξ : π ξ = w := by
        dsimp [π]
        have hsub : ξ - x₀ = a • u + w' := by
          dsimp [ξ]
          abel
        rw [hsub, map_add, map_smul, hPu0, smul_zero, zero_add]
        have hPw' : P w' = e.symm w := by
          change (ℝ ∙ u)ᗮ.orthogonalProjectionOnto
            ((e.symm w : (ℝ ∙ u)ᗮ) : EuclideanSpace ℝ (Fin (k' + 1))) = e.symm w
          exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e.symm w)
        rw [hPw', e.apply_symm_apply]
      exact ⟨ξ, ⟨hξ_fr, hξ_ball⟩, hπ_ξ⟩
    have hrpow : ENNReal.ofReal (ρ ^ k') ≤
        ballHausdorffContent (k' : ℝ) (Metric.ball (0 : EuclideanSpace ℝ (Fin k')) ρ) := by
      simpa using rpow_le_ballHausdorffContent_ball (m := k') 0 hρ_pos
    have hmono : ballHausdorffContent (k' : ℝ)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin k')) ρ) ≤
        ballHausdorffContent (k' : ℝ) (π '' (frontier Ω ∩ Metric.ball x (C₀ * d))) :=
      ballHausdorffContent_mono (k' : ℝ) hcov
    have hscale : ballHausdorffContent (k' : ℝ)
          (π '' (frontier Ω ∩ Metric.ball x (C₀ * d))) ≤
        ((1 : ℝ≥0) : ℝ≥0∞) ^ (k' : ℝ) *
          ballHausdorffContent (k' : ℝ) (frontier Ω ∩ Metric.ball x (C₀ * d)) :=
      lipschitzWith_ballHausdorffContent_image_le hπ_lip (Nat.cast_nonneg k') _
    have hlhs : ENNReal.ofReal (c₁ * d ^ (k' : ℝ)) = ENNReal.ofReal (ρ ^ k') := by
      congr 1
      dsimp [c₁, ρ]
      rw [Real.rpow_natCast, mul_pow]
    have hrhs : ((1 : ℝ≥0) : ℝ≥0∞) ^ (k' : ℝ) *
          ballHausdorffContent (k' : ℝ) (frontier Ω ∩ Metric.ball x (C₀ * d)) =
        ballHausdorffContent (k' : ℝ) (frontier Ω ∩ Metric.ball x (C₀ * d)) := by
      simp
    exact hlhs.trans_le (hrpow.trans (hmono.trans (hscale.trans_eq hrhs)))

/-- Two-sided $k$-dimensional open-ball Hausdorff content comparability on Euclidean balls in
$\mathbb{R}^{k+1}$ for every radius factor $C_0 > 1$: there exist constants
$0 < c_1 \le c_2$ depending only on $(k, C_0)$ such that for every open ball $\Omega = B(x_0, R)$
($R > 0$) and every $x \in \Omega$,
$$\mathrm{ENNReal.ofReal}\bigl(c_1 d_\Omega(x)^k\bigr) \le
  \mathcal{H}^k_{\infty,\mathrm{ball}}\bigl(\partial^{\mathrm{str}}_{x, C_0^{-1}}\Omega \cap
    B(x, C_0 d_\Omega(x))\bigr) \le
  \mathrm{ENNReal.ofReal}\bigl(c_2 d_\Omega(x)^k\bigr).$$ -/
theorem ball_straightVisibleBoundary_content_asymp (k : ℕ) {C₀ : ℝ} (hC₀ : 1 < C₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin (k + 1))) {R : ℝ}, 0 < R →
        ∀ {x : EuclideanSpace ℝ (Fin (k + 1))}, x ∈ Metric.ball x₀ R →
          let Ω : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.ball x₀ R
          let Sx := straightVisibleBoundary Ω x C₀⁻¹ ∩
            Metric.ball x (C₀ * frontierDist Ω x)
          ENNReal.ofReal (c₁ * frontierDist Ω x ^ (k : ℝ)) ≤
            ballHausdorffContent (k : ℝ) Sx ∧
          ballHausdorffContent (k : ℝ) Sx ≤
            ENNReal.ofReal (c₂ * frontierDist Ω x ^ (k : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, hc₁_le, hlow⟩ := ball_straightVisibleBoundary_lower_of_gt_one k hC₀
  have hC₀_pos : 0 < C₀ := by linarith
  refine ⟨c₁, C₀ ^ k, hc₁_pos, hc₁_le, fun x₀ {R} hR {x} hx ↦ ?_⟩
  dsimp only
  let Ω : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.ball x₀ R
  let d : ℝ := frontierDist Ω x
  let Sx := straightVisibleBoundary Ω x C₀⁻¹ ∩ Metric.ball x (C₀ * d)
  have hd_pos : 0 < d := (isDomain_ball x₀ hR).frontierDist_pos hx
  have hCd_pos : 0 < C₀ * d := mul_pos hC₀_pos hd_pos
  let r₀ : ℝ≥0 := ⟨C₀ * d, hCd_pos.le⟩
  have hcov : Sx ⊆ ⋃ _ : Fin 1, Metric.ball x (r₀ : ℝ) :=
    fun _ hξ ↦ mem_iUnion.mpr ⟨0, hξ.2⟩
  refine ⟨hlow x₀ hR hx, ?_⟩
  refine (ballHausdorffContent_le_sum_finset (k : ℝ) (fun _ : Fin 1 ↦ x) (fun _ ↦ r₀) hcov).trans_eq
    ?_
  rw [Finset.univ_unique, Finset.sum_singleton, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow r₀.coe_nonneg]
  congr 1
  change (C₀ * d) ^ k = C₀ ^ k * d ^ (k : ℝ)
  rw [mul_pow, Real.rpow_natCast]

/-- Dimension-indexed phrasing of `ball_straightVisibleBoundary_content_asymp`
on $\mathbb{R}^n$ for every $n \ge 1$ and $C_0 > 1$. -/
theorem ball_straightVisibleBoundary_content_asymp_of_dim_pos {n : ℕ} (hn : 1 ≤ n)
    {C₀ : ℝ} (hC₀ : 1 < C₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
        ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ Metric.ball x₀ R →
          let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball x₀ R
          let Sx := straightVisibleBoundary Ω x C₀⁻¹ ∩
            Metric.ball x (C₀ * frontierDist Ω x)
          ENNReal.ofReal (c₁ * frontierDist Ω x ^ ((n : ℝ) - 1)) ≤
            ballHausdorffContent ((n : ℝ) - 1) Sx ∧
          ballHausdorffContent ((n : ℝ) - 1) Sx ≤
            ENNReal.ofReal (c₂ * frontierDist Ω x ^ ((n : ℝ) - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hdim : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
  rw [hdim]
  exact ball_straightVisibleBoundary_content_asymp k hC₀

/-- On every open ball $\Omega = B(x_0, R)$ ($R > 0$) in $\mathbb{R}^{k+1}$ and for every
$C_0 > 1$, the $k$-dimensional Hausdorff measure $\mu H[k]$ of
$\partial^{\mathrm{str}}_{x, C_0^{-1}}\Omega \cap B(x, C_0 d_\Omega(x))$ is bounded below by a
positive multiple of $d_\Omega(x)^k$, witnessing attainment of the $(n - 1)$-dimensional measure
bound. -/
theorem ball_straightVisibleBoundary_hausdorffMeasure_lower (k : ℕ) {C₀ : ℝ} (hC₀ : 1 < C₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin (k + 1))) {R : ℝ}, 0 < R →
        ∀ {x : EuclideanSpace ℝ (Fin (k + 1))}, x ∈ Metric.ball x₀ R →
          let Ω : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.ball x₀ R
          ENNReal.ofReal (c₁ * frontierDist Ω x ^ (k : ℝ)) ≤
            μH[(k : ℝ)] (straightVisibleBoundary Ω x C₀⁻¹ ∩
              Metric.ball x (C₀ * frontierDist Ω x)) := by
  obtain ⟨c₁, hc₁_pos, _, hlow⟩ := ball_straightVisibleBoundary_lower_of_gt_one k hC₀
  refine ⟨c₁, hc₁_pos, fun x₀ {R} hR {x} hx ↦ (hlow x₀ hR hx).trans ?_⟩
  let Sx := straightVisibleBoundary (Metric.ball x₀ R) x C₀⁻¹ ∩
    Metric.ball x (C₀ * frontierDist (Metric.ball x₀ R) x)
  have hk_or : (0 : ℝ) < (k : ℝ) ∨ ((k : ℝ) = 0 ∧ Bornology.IsBounded Sx) := by
    rcases k.eq_zero_or_pos with rfl | hk_pos
    · exact Or.inr ⟨Nat.cast_zero, Metric.isBounded_ball.subset Set.inter_subset_right⟩
    · exact Or.inl (Nat.cast_pos.mpr hk_pos)
  exact (ballHausdorffContent_le_hausdorffContent Sx hk_or).trans
    (hausdorffContent_le_hausdorffMeasure (k : ℝ) Sx)

/-- For every $k \in \mathbb{N}$, $C_0 \ge 2$, $x_0 \in \mathbb{R}^{k+1}$, and $R > 0$, the open
ball $\Omega = B(x_0, R)$ globally satisfies `StraightVisibilityContentCondition` at the critical
exponent $\lambda = k$. -/
theorem ball_straightVisibilityContentCondition (k : ℕ) {C₀ : ℝ} (hC₀ : 2 ≤ C₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin (k + 1))) {R : ℝ}, 0 < R →
        StraightVisibilityContentCondition
          (Metric.ball x₀ R) C₀⁻¹ (k : ℝ) c₁ C₀ := by
  have hC₀_gt : 1 < C₀ := by linarith
  obtain ⟨c₁, hc₁_pos, _, hlow⟩ := ball_straightVisibleBoundary_lower_of_gt_one k hC₀_gt
  have hC₀_pos : 0 < C₀ := by linarith
  refine ⟨c₁, hc₁_pos, fun x₀ {R} hR ↦ ?_⟩
  rw [straightVisibilityContentCondition_iff]
  exact ⟨inv_pos.mpr hC₀_pos, inv_le_one_iff₀.mpr (Or.inr hC₀_gt.le), hc₁_pos, hC₀,
    fun x hx ↦ hlow x₀ hR hx⟩

/-- Dimension-indexed phrasing of `ball_straightVisibilityContentCondition`:
for every $n \ge 1$, $C_0 \ge 2$, $x_0 \in \mathbb{R}^n$, and $R > 0$, the open ball
$\Omega = B(x_0, R)$ globally satisfies `StraightVisibilityContentCondition` at the critical
exponent $\lambda = n - 1$. -/
theorem ball_straightVisibilityContentCondition_of_dim_pos {n : ℕ} (hn : 1 ≤ n)
    {C₀ : ℝ} (hC₀ : 2 ≤ C₀) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}, 0 < R →
        StraightVisibilityContentCondition
          (Metric.ball x₀ R) C₀⁻¹ ((n : ℝ) - 1) c₁ C₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  have hdim : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
  rw [hdim]
  exact ball_straightVisibilityContentCondition k hC₀

end BallsAndErratum

end Papers.arxiv_2609_22407
