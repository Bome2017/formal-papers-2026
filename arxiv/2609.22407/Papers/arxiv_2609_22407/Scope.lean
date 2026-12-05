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

public import PaperLib.Analysis.Sobolev.HardyContentCriteria
public import Papers.arxiv_2609_22407.Rectifiability

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Scope of Segment-Based Criteria, Dichotomy, and Raw Straight Visibility

This module formalizes Sections 2, 4, and 6 of Abbas and Azzouz (`arXiv:2609.22407`):

1. **Known Hausdorff-content criteria (`lehrback_density_criterion`,
   `koskela_lehrback_visual_criterion`, `koskela_lehrback_johnVisual_criterion`)**:
   - Lehrbäck's boundary density criterion: if
     $\Omega \subseteq \mathbb{R}^n$ is open, $1 < p < \infty$, $0 \le \lambda \le n - 1$,
     $C_0 > 0$, and $\mathcal{H}^\lambda_{\infty,\mathrm{ball}}(\partial\Omega \cap
     B(x, 2 d_\Omega(x))) \ge C_0 d_\Omega(x)^\lambda$ for all $x \in \Omega$, then $\Omega$
     admits the $(p, \beta)$-Hardy inequality for every $\beta < p - n + \lambda$.
   - Koskela–Lehrbäck's localized visual boundary criterion: if
     $\Omega \subsetneq \mathbb{R}^n$ is a domain, $1 < p < \infty$, $0 \le \lambda \le n$,
     $c \ge 1$, $C_0 \ge 2$, $C > 0$, and
     $\mathcal{H}^\lambda_{\infty,\mathrm{ball}}(v_x(c)\text{--}\partial\Omega \cap
     B(x, C_0 d_\Omega(x))) \ge C d_\Omega(x)^\lambda$ for all $x \in \Omega$ (or equivalently
     for the John visual boundary $v^{\mathrm{John}}_x(c)\text{--}\partial\Omega$), then $\Omega$
     admits the $(p, \beta)$-Hardy inequality for every $\beta < p - n + \lambda$.
2. **Radius normalization and segment-based dichotomy (`radius_normalization`,
   `dichotomy_straightVisibility_unsatisfiable`, `dichotomy_straightVisibility_redundant`,
   `dichotomy_straightVisibility`)**:
   - Radius normalization: under standard Lean axioms, a local boundary
     content lower bound at radius $C_0 d_\Omega(x)$ ($C_0 \ge 2$) normalizes to radius
     $2 d_\Omega(x)$ with constant $c_0 C_0^{-\lambda}$.
   - Segment-based dichotomy: for $\lambda > n - 1$, no domain
     satisfies the quantitatively straight visibility content condition (proved under standard
     Lean axioms); for $0 \le \lambda \le n - 1$, any domain satisfying it satisfies Lehrbäck's
     density condition with constant $c_0 C_0^{-\lambda}$ and admits the $(p, \beta)$-Hardy
     inequality for all $\beta < p - n + \lambda \le p - 1$.
3. **Raw straight visibility (`raw_visibility_subcritical`,
   `directVisibleBoundary_radial_injective`, `RawVisibilityContentProblem`,
   `RawVisibilityHardyProblem`)**:
   - Subcritical raw straight visibility: for
     $0 \le \lambda \le n - 1$, a uniform lower $\lambda$-content bound on
     $\partial^{\mathrm{dir}}_x\Omega \cap B(x, C_0 d_\Omega(x))$ ($C_0 \ge 2$) reduces to
     Lehrbäck's density criterion and implies the $(p, \beta)$-Hardy inequality for all
     $\beta < p - n + \lambda$.
   - Radial graph property: under standard Lean axioms, $\partial^{\mathrm{dir}}_x\Omega$ meets
     each open ray from $x$ in at most one point.
   - Open problems in the supercritical regime $\lambda > n - 1$.

## Main declarations

* `Papers.arxiv_2609_22407.lehrback_density_criterion`,
  `Papers.arxiv_2609_22407.admitsWeightedHardy_of_boundaryDensityCondition`,
  `Papers.arxiv_2609_22407.koskela_lehrback_visual_criterion`,
  `Papers.arxiv_2609_22407.admitsWeightedHardy_of_visualBoundaryContentCondition`,
  `Papers.arxiv_2609_22407.koskela_lehrback_johnVisual_criterion`.
* `Papers.arxiv_2609_22407.frontier_ballHausdorffContent_two_mul_le`,
  `Papers.arxiv_2609_22407.radius_normalization`.
* `Papers.arxiv_2609_22407.dichotomy_straightVisibility_pointwise_unsatisfiable`,
  `Papers.arxiv_2609_22407.dichotomy_straightVisibility_unsatisfiable`,
  `Papers.arxiv_2609_22407.not_exists_domain_straightVisibilityContentCondition`,
  `Papers.arxiv_2609_22407.dichotomy_straightVisibility_redundant`,
  `Papers.arxiv_2609_22407.dichotomy_straightVisibility`.
* `Papers.arxiv_2609_22407.raw_visibility_subcritical`,
  `Papers.arxiv_2609_22407.admitsWeightedHardy_of_rawVisibility`,
  `Papers.arxiv_2609_22407.notMem_directVisibleBoundary_of_ray`,
  `Papers.arxiv_2609_22407.directVisibleBoundary_radial_injective`,
  `Papers.arxiv_2609_22407.RawVisibilityContentProblem`,
  `Papers.arxiv_2609_22407.RawVisibilityHardyProblem`,
  `Papers.arxiv_2609_22407.not_rawVisibilityContentProblem_of_dim_lt`,
  `Papers.arxiv_2609_22407.rawVisibilityHardyProblem_of_le`.

## Source correspondence

* `Rectifiability_straight_visible_boundary.tex`:
  `\label{sec:notation}`,
  `\label{sec:scope}` (`\label{lem:radius}`, `\eqref{eq:str-hypothesis}`), and `\label{sec:raw}`
  (`\label{prop:raw-subcritical}`,
  `\eqref{eq:raw-hypothesis}`).

## Formalization Notes

* In `\label{thm:visual-criterion}` (`Rectifiability_straight_visible_boundary.tex`, lines
  151–158), $v_x(c)\text{--}\partial\Omega$ is paraphrased via the symmetric cigar bound
  $\ell \le c|x - \xi|$ without localizing to $B(x, C_0 d_\Omega(x))$; see
  `Papers.arxiv_2609_22407.VisualErratum` and `README.md#formalization-notes` for a planar
  counterexample to the unlocalized statement, and `koskela_lehrback_visual_criterion` /
  `koskela_lehrback_johnVisual_criterion` below for the localized and John-curve repairs.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_22407

/-! ### 1. Lehrbäck and Koskela–Lehrbäck Sufficiency Criteria -/

section KnownCriteria

/-- **Lehrbäck's Boundary Density Criterion**: if
$\Omega \subseteq \mathbb{R}^n$ is open, $1 < p < \infty$, $0 \le \lambda \le n - 1$, $C_0 > 0$,
and
$$\mathcal{H}^\lambda_{\infty,\mathrm{ball}}\bigl(\partial\Omega \cap B(x, 2 d_\Omega(x))\bigr) \ge
  C_0 d_\Omega(x)^\lambda \qquad \text{for every } x \in \Omega,$$
then $\Omega$ admits the $(p, \beta)$-Hardy inequality for all $\beta < p - n + \lambda$. -/
theorem lehrback_density_criterion {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {p s C₀ : ℝ} (hp : 1 < p) (hs₀ : 0 ≤ s) (hs₁ : s ≤ (n : ℝ) - 1) (hC₀ : 0 < C₀)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (C₀ * frontierDist Ω x ^ s) ≤
      ballHausdorffContent s (frontier Ω ∩ Metric.ball x (2 * frontierDist Ω x)))
    {β : ℝ} (hβ : β < p - (n : ℝ) + s) :
    AdmitsWeightedHardy Ω p β := by
  have hn_real : (1 : ℝ) ≤ n := by linarith
  have hn : 1 ≤ n := by exact_mod_cast hn_real
  by_cases hΩ_ne : Ω.Nonempty
  · by_cases hΩ_univ : Ω = Set.univ
    · subst hΩ_univ
      rw [admitsWeightedHardy_iff]
      refine ⟨1, one_pos, fun u _ _ _ ↦ ?_⟩
      have hbp : β - p ≠ 0 := by linarith
      have hL : ∫ x in (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
          |u x| ^ p * Metric.infDist x (frontier Set.univ) ^ (β - p) = 0 := by
        simp [Real.zero_rpow hbp]
      have hR : 0 ≤ ∫ x in (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
          ‖gradient u x‖ ^ p * Metric.infDist x (frontier Set.univ) ^ β :=
        integral_nonneg fun x ↦ mul_nonneg (by positivity)
          (Real.rpow_nonneg Metric.infDist_nonneg β)
      linarith
    · exact lehrback_weightedHardy_of_hausdorffContent
        hn hΩ_open hΩ_ne hΩ_univ hp hs₀ hs₁ hC₀ hcov hβ
  · rw [Set.not_nonempty_iff_eq_empty] at hΩ_ne
    subst hΩ_ne
    rw [admitsWeightedHardy_iff]
    refine ⟨1, one_pos, fun u _ _ _ ↦ ?_⟩
    simp

/-- Bundled form of Lehrbäck's boundary density criterion via `BoundaryDensityCondition`. -/
theorem admitsWeightedHardy_of_boundaryDensityCondition {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    {p s c₀ : ℝ} (hp : 1 < p) (hs₀ : 0 ≤ s) (hs₁ : s ≤ (n : ℝ) - 1)
    (hcond : BoundaryDensityCondition Ω s c₀ 2)
    {β : ℝ} (hβ : β < p - (n : ℝ) + s) :
    AdmitsWeightedHardy Ω p β := by
  rcases boundaryDensityCondition_iff Ω s c₀ 2 |>.mp hcond with ⟨hc₀, _, hcov⟩
  exact lehrback_density_criterion hΩ_open hp hs₀ hs₁ hc₀ hcov hβ

/-- **Koskela–Lehrbäck's Localized Visual Boundary Criterion**:
if $\Omega \subsetneq \mathbb{R}^n$ is a domain, $1 < p < \infty$, $0 \le \lambda \le n$,
$c \ge 1$, $C_0 \ge 2$, $C > 0$, and
$$\mathcal{H}^\lambda_{\infty,\mathrm{ball}}\bigl(v_x(c)\text{--}\partial\Omega \cap
  B(x, C_0 d_\Omega(x))\bigr) \ge C d_\Omega(x)^\lambda \qquad \text{for every } x \in \Omega,$$
then $\Omega$ admits the $(p, \beta)$-Hardy inequality for all $\beta < p - n + \lambda$. -/
theorem koskela_lehrback_visual_criterion {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {p s c C₀ C : ℝ} (hp : 1 < p) (hs₀ : 0 ≤ s) (hs₁ : s ≤ (n : ℝ))
    (hc : 1 ≤ c) (hC₀ : 2 ≤ C₀) (hC : 0 < C)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (C * frontierDist Ω x ^ s) ≤
      ballHausdorffContent s
        (Metric.visualBoundary Ω x c ∩ Metric.ball x (C₀ * frontierDist Ω x)))
    {β : ℝ} (hβ : β < p - (n : ℝ) + s) :
    AdmitsWeightedHardy Ω p β :=
  koskelaLehrback_weightedHardy_of_visualBoundary
    hΩ.dim_pos hΩ.isOpen hΩ.isPreconnected hΩ.nonempty hΩ.ne_univ hp hs₀ hs₁ hc hC₀ hC hcov hβ

/-- Bundled form of Koskela–Lehrbäck's localized visual boundary criterion via
`VisualBoundaryContentCondition`. -/
theorem admitsWeightedHardy_of_visualBoundaryContentCondition {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {p c s C C₀ : ℝ} (hp : 1 < p) (hs₀ : 0 ≤ s) (hs₁ : s ≤ (n : ℝ))
    (hcond : VisualBoundaryContentCondition Ω c s C C₀)
    {β : ℝ} (hβ : β < p - (n : ℝ) + s) :
    AdmitsWeightedHardy Ω p β := by
  rcases visualBoundaryContentCondition_iff Ω c s C C₀ |>.mp hcond with ⟨hc, hC₀, hC, hcov⟩
  exact koskela_lehrback_visual_criterion hΩ hp hs₀ hs₁ hc hC₀ hC hcov hβ

/-- **Koskela–Lehrbäck's John-Curve Visual Boundary Criterion**:
if $\Omega \subsetneq \mathbb{R}^n$ is a domain, $1 < p < \infty$, $0 \le \lambda \le n$,
$c \ge 1$, $C > 0$, and
$$\mathcal{H}^\lambda_{\infty,\mathrm{ball}}\bigl(v^{\mathrm{John}}_x(c)\text{--}\partial\Omega
  \bigr) \ge C d_\Omega(x)^\lambda \qquad \text{for every } x \in \Omega,$$
then $\Omega$ admits the $(p, \beta)$-Hardy inequality for all $\beta < p - n + \lambda$. -/
theorem koskela_lehrback_johnVisual_criterion {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {p s c C : ℝ} (hp : 1 < p) (hs₀ : 0 ≤ s) (hs₁ : s ≤ (n : ℝ))
    (hc : 1 ≤ c) (hC : 0 < C)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (C * frontierDist Ω x ^ s) ≤
      ballHausdorffContent s (Metric.johnVisualBoundary Ω x c))
    {β : ℝ} (hβ : β < p - (n : ℝ) + s) :
    AdmitsWeightedHardy Ω p β :=
  koskelaLehrback_weightedHardy_of_johnVisualBoundary
    hΩ.dim_pos hΩ.isOpen hΩ.isPreconnected hΩ.nonempty hΩ.ne_univ hp hs₀ hs₁ hc hC hcov hβ

end KnownCriteria

/-! ### 2. Radius Normalization and Segment-Based Dichotomy -/

section Dichotomy

/-- **Radius Normalization (Lemma 4.1, unbundled)**: under standard Lean
axioms, if $\Omega \subsetneq \mathbb{R}^n$ is a domain, $\lambda, c_0 \in \mathbb{R}$,
$C_0 \ge 2$, and
$\mathcal{H}^\lambda_{\infty,\mathrm{ball}}(\partial\Omega \cap B(x, C_0 d_\Omega(x))) \ge
c_0 d_\Omega(x)^\lambda$ for every $x \in \Omega$, then
$\mathcal{H}^\lambda_{\infty,\mathrm{ball}}(\partial\Omega \cap B(x, 2 d_\Omega(x))) \ge
c_0 C_0^{-\lambda} d_\Omega(x)^\lambda$ for every $x \in \Omega$. -/
theorem frontier_ballHausdorffContent_two_mul_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {s c₀ C₀ : ℝ} (hC₀ : 2 ≤ C₀)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (c₀ * frontierDist Ω x ^ s) ≤
      ballHausdorffContent s (frontier Ω ∩ Metric.ball x (C₀ * frontierDist Ω x))) :
    ∀ x ∈ Ω,
      ENNReal.ofReal (c₀ * C₀ ^ (-s) * frontierDist Ω x ^ s) ≤
        ballHausdorffContent s (frontier Ω ∩ Metric.ball x (2 * frontierDist Ω x)) := by
  intro x hx
  let d : ℝ := frontierDist Ω x
  have hd_pos : 0 < d := hΩ.frontierDist_pos hx
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₀_inv_pos : 0 < C₀⁻¹ := inv_pos.mpr hC₀_pos
  have h1_sub_nn : 0 ≤ 1 - C₀⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨ξ, hξ_fr, hξ_dist⟩ :=
    isClosed_frontier.exists_infDist_eq_dist hΩ.frontier_nonempty x
  have hdist_xξ : dist x ξ = d := hξ_dist.symm
  let y : EuclideanSpace ℝ (Fin n) := x + (1 - C₀⁻¹) • (ξ - x)
  have hdist_yx : dist y x = (1 - C₀⁻¹) * d := by
    rw [dist_eq_norm]
    have hsub : y - x = (1 - C₀⁻¹) • (ξ - x) := by dsimp [y]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg h1_sub_nn, ← dist_eq_norm, dist_comm, hdist_xξ]
  have hdist_yx_lt : dist y x < d := by
    rw [hdist_yx]
    nlinarith [mul_pos hC₀_inv_pos hd_pos]
  have hy_mem : y ∈ Ω := hΩ.ball_subset hx le_rfl (Metric.mem_ball.mpr hdist_yx_lt)
  have hdist_yξ : dist y ξ = C₀⁻¹ * d := by
    rw [dist_eq_norm]
    have hsub : y - ξ = (-C₀⁻¹) • (ξ - x) := by dsimp [y]; module
    rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg hC₀_inv_pos.le,
      ← dist_eq_norm, dist_comm, hdist_xξ]
  have hfd_y : frontierDist Ω y = C₀⁻¹ * d := by
    refine le_antisymm ?_ ?_
    · exact (frontierDist_le_dist_of_mem_frontier hξ_fr).trans_eq hdist_yξ
    · have hlip := (lipschitzWith_frontierDist Ω).dist_le_mul x y
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm x y, hdist_yx] at hlip
      have hle := le_abs_self (d - frontierDist Ω y)
      linarith
  have hC₀_fd_y : C₀ * frontierDist Ω y = d := by
    rw [hfd_y, ← mul_assoc, mul_inv_cancel₀ hC₀_pos.ne', one_mul]
  have hball_sub :
      frontier Ω ∩ Metric.ball y (C₀ * frontierDist Ω y) ⊆
        frontier Ω ∩ Metric.ball x (2 * d) := by
    rw [hC₀_fd_y]
    refine Set.inter_subset_inter_right _ fun z hz ↦ Metric.mem_ball.mpr ?_
    have hzy : dist z y < d := Metric.mem_ball.mp hz
    linarith [dist_triangle z y x]
  have hrpow_eq : c₀ * C₀ ^ (-s) * d ^ s = c₀ * frontierDist Ω y ^ s := by
    rw [hfd_y, Real.mul_rpow hC₀_inv_pos.le hd_pos.le, Real.inv_rpow hC₀_pos.le,
      ← Real.rpow_neg hC₀_pos.le]
    ring
  exact (ENNReal.ofReal_le_ofReal hrpow_eq.le).trans
    ((hcov y hy_mem).trans (ballHausdorffContent_mono s hball_sub))

/-- **Radius Normalization (Lemma 4.1)**: a uniform $\lambda$-Hausdorff
content lower bound at scale $C_0 d_\Omega(x)$ ($C_0 \ge 2$) normalizes to scale $2 d_\Omega(x)$
with constant $c_0 C_0^{-\lambda}$. -/
theorem radius_normalization {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {s c₀ C₀ : ℝ} (hcond : BoundaryDensityCondition Ω s c₀ C₀) :
    BoundaryDensityCondition Ω s (c₀ * C₀ ^ (-s)) 2 := by
  rw [boundaryDensityCondition_iff] at hcond ⊢
  rcases hcond with ⟨hc₀, hC₀, hcov⟩
  have hC₀_pos : 0 < C₀ := by linarith
  refine ⟨mul_pos hc₀ (Real.rpow_pos_of_pos hC₀_pos (-s)), le_rfl, ?_⟩
  exact frontier_ballHausdorffContent_two_mul_le hΩ hC₀ hcov

/-- Pointwise form of Theorem 4.2(i) (`\label{thm:dichotomy}`(i)): for any domain
$\Omega \subsetneq \mathbb{R}^n$, any $x \in \Omega$, $\alpha \in (0, 1]$, $c_0 > 0$, $C_0 \ge 1$,
and $\lambda > n - 1$, the lower content inequality fails at $x$. -/
theorem dichotomy_straightVisibility_pointwise_unsatisfiable {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    {α s c₀ C₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hc₀ : 0 < c₀) (hC₀ : 1 ≤ C₀)
    (hs : (n : ℝ) - 1 < s) :
    ¬ ENNReal.ofReal (c₀ * frontierDist Ω x ^ s) ≤
        ballHausdorffContent s
          (straightVisibleBoundary Ω x α ∩ Metric.ball x (C₀ * frontierDist Ω x)) := by
  intro hle
  rw [straightVisible_ballHausdorffContent_eq_zero hΩ hx hα₀ hα₁ hC₀ hs,
    nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  linarith [mul_pos hc₀ (Real.rpow_pos_of_pos (hΩ.frontierDist_pos hx) s)]

/-- **Dichotomy, Part (i) (`\label{thm:dichotomy}`(i), Supercritical Unsatisfiability)**: if
$\lambda > n - 1$, then no domain $\Omega \subsetneq \mathbb{R}^n$ satisfies the segment-based
visibility content condition for any $c_0 > 0$, $C_0 \ge 2$, and $\alpha \in (0, 1]$. -/
theorem dichotomy_straightVisibility_unsatisfiable {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {α s c₀ C₀ : ℝ} (hs : (n : ℝ) - 1 < s) :
    ¬ StraightVisibilityContentCondition Ω α s c₀ C₀ := by
  intro hcond
  rcases straightVisibilityContentCondition_iff Ω α s c₀ C₀ |>.mp hcond with
    ⟨hα₀, hα₁, hc₀, hC₀, hbound⟩
  obtain ⟨x, hx⟩ := hΩ.nonempty
  exact dichotomy_straightVisibility_pointwise_unsatisfiable
    hΩ hx hα₀ hα₁ hc₀ (by linarith) hs (hbound x hx)

/-- Existential formulation of supercritical unsatisfiability: no domain in $\mathbb{R}^n$ satisfies
the segment-based visibility content condition with $\lambda > n - 1$. -/
theorem not_exists_domain_straightVisibilityContentCondition (n : ℕ)
    {α s c₀ C₀ : ℝ} (hs : (n : ℝ) - 1 < s) :
    ¬ ∃ Ω : Set (EuclideanSpace ℝ (Fin n)),
      IsDomain Ω ∧ StraightVisibilityContentCondition Ω α s c₀ C₀ := by
  rintro ⟨Ω, hΩ, hcond⟩
  exact dichotomy_straightVisibility_unsatisfiable hΩ hs hcond

/-- **Dichotomy, Part (ii) (`\label{thm:dichotomy}`(ii), Subcritical Redundancy)**: if
$0 \le \lambda \le n - 1$ and $\Omega$ satisfies the segment-based visibility content condition
with constants $(c_0, C_0, \alpha)$, then $\Omega$ satisfies Lehrbäck's boundary density condition
with constant $c_0 C_0^{-\lambda}$ and admits the $(p, \beta)$-Hardy inequality for all $p > 1$ and
$\beta < p - n + \lambda \le p - 1$. -/
theorem dichotomy_straightVisibility_redundant {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {p α s c₀ C₀ : ℝ} (hp : 1 < p) (hs₀ : 0 ≤ s) (hs₁ : s ≤ (n : ℝ) - 1)
    (hcond : StraightVisibilityContentCondition Ω α s c₀ C₀) :
    BoundaryDensityCondition Ω s (c₀ * C₀ ^ (-s)) 2 ∧
      ∀ β : ℝ, β < p - (n : ℝ) + s →
        β < p - 1 ∧ AdmitsWeightedHardy Ω p β := by
  have hdens : BoundaryDensityCondition Ω s (c₀ * C₀ ^ (-s)) 2 :=
    radius_normalization hΩ (boundaryDensityCondition_of_straightVisibility hcond)
  refine ⟨hdens, fun β hβ ↦ ⟨hardyExponent_lt_sub_one_of_le hs₁ hβ, ?_⟩⟩
  exact admitsWeightedHardy_of_boundaryDensityCondition hΩ.isOpen hp hs₀ hs₁ hdens hβ

/-- **Segment-Based Dichotomy Theorem**: for any domain
$\Omega \subsetneq \mathbb{R}^n$ and $1 < p < \infty$:
(i) for $\lambda > n - 1$, no choice of $(c_0, C_0, \alpha)$ satisfies the segment-based visibility
    content condition;
(ii) for $0 \le \lambda \le n - 1$, the segment-based visibility content condition reduces to
    Lehrbäck's boundary density condition with constant $c_0 C_0^{-\lambda}$ and yields the
    $(p, \beta)$-Hardy inequality only in the subcritical range $\beta < p - n + \lambda \le
    p - 1$. -/
theorem dichotomy_straightVisibility {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {p : ℝ} (hp : 1 < p) :
    (∀ {α s c₀ C₀ : ℝ}, (n : ℝ) - 1 < s →
      ¬ StraightVisibilityContentCondition Ω α s c₀ C₀) ∧
    (∀ {α s c₀ C₀ : ℝ}, 0 ≤ s → s ≤ (n : ℝ) - 1 →
      StraightVisibilityContentCondition Ω α s c₀ C₀ →
      BoundaryDensityCondition Ω s (c₀ * C₀ ^ (-s)) 2 ∧
        ∀ β : ℝ, β < p - (n : ℝ) + s →
          β < p - 1 ∧ AdmitsWeightedHardy Ω p β) ∧
    (∀ {α s c₀ C₀ β : ℝ}, 0 ≤ s →
      StraightVisibilityContentCondition Ω α s c₀ C₀ →
      β < p - (n : ℝ) + s →
      s ≤ (n : ℝ) - 1 ∧ β < p - 1 ∧
        BoundaryDensityCondition Ω s (c₀ * C₀ ^ (-s)) 2 ∧
        AdmitsWeightedHardy Ω p β) := by
  refine ⟨fun hs ↦ dichotomy_straightVisibility_unsatisfiable hΩ hs,
    fun hs₀ hs₁ hcond ↦ dichotomy_straightVisibility_redundant hΩ hp hs₀ hs₁ hcond,
    fun {α s c₀ C₀ β} hs₀ hcond hβ ↦ ?_⟩
  have hs₁ : s ≤ (n : ℝ) - 1 := by
    by_contra hlt
    exact dichotomy_straightVisibility_unsatisfiable hΩ (not_le.mp hlt) hcond
  obtain ⟨hdens, hres⟩ := dichotomy_straightVisibility_redundant hΩ hp hs₀ hs₁ hcond
  exact ⟨hs₁, (hres _ hβ).1, hdens, (hres _ hβ).2⟩

end Dichotomy

/-! ### 3. Raw Straight Visibility and Open Problems -/

section RawVisibility

/-- **Subcritical Raw Straight Visibility**: if
$\Omega \subsetneq \mathbb{R}^n$ is a domain, $1 < p < \infty$, $c_0 > 0$, $C_0 \ge 2$,
$0 \le \lambda \le n - 1$, and
$$\mathcal{H}^\lambda_{\infty,\mathrm{ball}}\bigl(\partial^{\mathrm{dir}}_x\Omega \cap
  B(x, C_0 d_\Omega(x))\bigr) \ge c_0 d_\Omega(x)^\lambda \qquad \text{for every } x \in \Omega,$$
then $\Omega$ satisfies Lehrbäck's density condition with constant $c_0 C_0^{-\lambda}$ and
admits the $(p, \beta)$-Hardy inequality for every $\beta < p - n + \lambda$. -/
theorem raw_visibility_subcritical {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {p c₀ C₀ s : ℝ} (hp : 1 < p) (hs₀ : 0 ≤ s) (hs₁ : s ≤ (n : ℝ) - 1)
    (hraw : RawVisibilityContentCondition Ω s c₀ C₀) :
    BoundaryDensityCondition Ω s (c₀ * C₀ ^ (-s)) 2 ∧
      ∀ β : ℝ, β < p - (n : ℝ) + s →
        AdmitsWeightedHardy Ω p β := by
  have hdens : BoundaryDensityCondition Ω s (c₀ * C₀ ^ (-s)) 2 :=
    radius_normalization hΩ (boundaryDensityCondition_of_rawVisibility hraw)
  exact ⟨hdens, fun β hβ ↦
    admitsWeightedHardy_of_boundaryDensityCondition hΩ.isOpen hp hs₀ hs₁ hdens hβ⟩

/-- Unbundled form of Proposition 6.1. -/
theorem admitsWeightedHardy_of_rawVisibility {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {p c₀ C₀ s : ℝ} (hp : 1 < p) (hc₀ : 0 < c₀) (hC₀ : 2 ≤ C₀)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ (n : ℝ) - 1)
    (hcov : ∀ x ∈ Ω, ENNReal.ofReal (c₀ * frontierDist Ω x ^ s) ≤
      ballHausdorffContent s
        (directVisibleBoundary Ω x ∩ Metric.ball x (C₀ * frontierDist Ω x)))
    {β : ℝ} (hβ : β < p - (n : ℝ) + s) :
    AdmitsWeightedHardy Ω p β :=
  (raw_visibility_subcritical hΩ hp hs₀ hs₁
    (rawVisibilityContentCondition_iff Ω s c₀ C₀ |>.mpr ⟨hc₀, hC₀, hcov⟩)).2 β hβ

/-- Any point $\xi = (1 - t)x + t\xi'$ ($0 \le t < 1$) strictly ahead of a directly visible
boundary point $\xi' \in \partial^{\mathrm{dir}}_x\Omega$ lies inside $\Omega$ and hence cannot
belong to $\partial^{\mathrm{dir}}_x\Omega$. -/
theorem notMem_directVisibleBoundary_of_ray {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {x ξ' : EuclideanSpace ℝ (Fin n)}
    (hξ' : ξ' ∈ directVisibleBoundary Ω x)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ((1 - t) • x + t • ξ') ∉ directVisibleBoundary Ω x := by
  intro hmem
  have hzΩ : (1 - t) • x + t • ξ' ∈ Ω := (mem_directVisibleBoundary_iff.mp hξ').2 t ht0 ht1
  have hz_fr : (1 - t) • x + t • ξ' ∈ frontier Ω := directVisibleBoundary_subset_frontier Ω x hmem
  exact hΩ.mem_compl_of_mem_frontier hz_fr hzΩ

/-- **Radial Graph Property of Raw Straight Visibility**: if two directly visible boundary points
$\xi, \xi' \in \partial^{\mathrm{dir}}_x\Omega$ ($x \in \Omega$) lie on the same ray from $x$,
then $\xi = \xi'$. -/
theorem directVisibleBoundary_radial_injective {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsDomain Ω)
    {x ξ ξ' : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hξ : ξ ∈ directVisibleBoundary Ω x)
    (hξ' : ξ' ∈ directVisibleBoundary Ω x)
    (hray : (dist x ξ)⁻¹ • (ξ - x) = (dist x ξ')⁻¹ • (ξ' - x)) :
    ξ = ξ' := by
  have hxξ : x ≠ ξ := fun h ↦
    hΩ.mem_compl_of_mem_frontier (directVisibleBoundary_subset_frontier Ω x hξ) (h ▸ hx)
  have hxξ' : x ≠ ξ' := fun h ↦
    hΩ.mem_compl_of_mem_frontier (directVisibleBoundary_subset_frontier Ω x hξ') (h ▸ hx)
  have hd : 0 < dist x ξ := dist_pos.mpr hxξ
  have hd' : 0 < dist x ξ' := dist_pos.mpr hxξ'
  have haux : ∀ {a b : EuclideanSpace ℝ (Fin n)},
      a ∈ directVisibleBoundary Ω x →
      b ∈ directVisibleBoundary Ω x →
      0 < dist x b →
      (dist x a)⁻¹ • (a - x) = (dist x b)⁻¹ • (b - x) →
      ¬ dist x a < dist x b := by
    intro a b ha hb hdb hab hlt
    have hxa : x ≠ a := fun h ↦
      hΩ.mem_compl_of_mem_frontier (directVisibleBoundary_subset_frontier Ω x ha) (h ▸ hx)
    have hda : 0 < dist x a := dist_pos.mpr hxa
    let t : ℝ := dist x a / dist x b
    have ht0 : 0 ≤ t := div_nonneg dist_nonneg hdb.le
    have ht1 : t < 1 := (div_lt_one hdb).mpr hlt
    have ha_eq : a = (1 - t) • x + t • b := by
      have h1 : t • (b - x) = a - x := by
        calc t • (b - x)
            = (dist x a * (dist x b)⁻¹) • (b - x) := by simp [t, div_eq_mul_inv]
          _ = dist x a • ((dist x b)⁻¹ • (b - x)) := (smul_smul _ _ _).symm
          _ = dist x a • ((dist x a)⁻¹ • (a - x)) := by rw [hab]
          _ = a - x := by rw [smul_smul, mul_inv_cancel₀ hda.ne', one_smul]
      calc a = x + (a - x) := (add_sub_cancel x a).symm
        _ = x + t • (b - x) := by rw [h1]
        _ = (1 - t) • x + t • b := by module
    exact notMem_directVisibleBoundary_of_ray hΩ hb ht0 ht1 (ha_eq ▸ ha)
  rcases lt_trichotomy (dist x ξ) (dist x ξ') with hlt | heq | hgt
  · exact absurd hlt (haux hξ hξ' hd' hray)
  · calc ξ = x + dist x ξ • ((dist x ξ)⁻¹ • (ξ - x)) := by
          rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul, add_sub_cancel]
      _ = x + dist x ξ' • ((dist x ξ')⁻¹ • (ξ' - x)) := by rw [hray, heq]
      _ = ξ' := by
          rw [smul_smul, mul_inv_cancel₀ hd'.ne', one_smul, add_sub_cancel]
  · exact absurd hgt (haux hξ' hξ hd hray.symm)

/-- **Problem 6.2(a) (`\label{prob:raw-fractal}`(a))**: existence of a proper domain
$\Omega \subsetneq \mathbb{R}^n$ satisfying the raw straight visibility content condition
`\eqref{eq:raw-hypothesis}` at exponent $\lambda$ (posed in the paper as an open problem for
$\lambda > n - 1$). -/
def RawVisibilityContentProblem (n : ℕ) (s : ℝ) : Prop :=
  ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (c₀ C₀ : ℝ),
    IsDomain Ω ∧ RawVisibilityContentCondition Ω s c₀ C₀

/-- Definitional unfolding of `RawVisibilityContentProblem`. -/
theorem rawVisibilityContentProblem_def (n : ℕ) (s : ℝ) :
    RawVisibilityContentProblem n s =
      (∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (c₀ C₀ : ℝ),
        IsDomain Ω ∧ RawVisibilityContentCondition Ω s c₀ C₀) := by
  unfold RawVisibilityContentProblem; rfl

/-- Definitional characterization of `RawVisibilityContentProblem`. -/
@[simp]
theorem rawVisibilityContentProblem_iff (n : ℕ) (s : ℝ) :
    RawVisibilityContentProblem n s ↔
      ∃ (Ω : Set (EuclideanSpace ℝ (Fin n))) (c₀ C₀ : ℝ),
        IsDomain Ω ∧ RawVisibilityContentCondition Ω s c₀ C₀ := by
  unfold RawVisibilityContentProblem; rfl

/-- **Problem 6.2(b) (`\label{prob:raw-fractal}`(b))**: whether every proper domain
$\Omega \subsetneq \mathbb{R}^n$ satisfying the raw straight visibility content condition
`\eqref{eq:raw-hypothesis}` at exponent $\lambda$ admits the $(p, \beta)$-Hardy inequality for all
$1 < p < \infty$ and $\beta < p - n + \lambda$ (posed in the paper as an open problem for
$\lambda > n - 1$). -/
def RawVisibilityHardyProblem (n : ℕ) (s : ℝ) : Prop :=
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (c₀ C₀ p β : ℝ),
    IsDomain Ω → RawVisibilityContentCondition Ω s c₀ C₀ →
      1 < p → β < p - (n : ℝ) + s → AdmitsWeightedHardy Ω p β

/-- Definitional unfolding of `RawVisibilityHardyProblem`. -/
theorem rawVisibilityHardyProblem_def (n : ℕ) (s : ℝ) :
    RawVisibilityHardyProblem n s =
      (∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (c₀ C₀ p β : ℝ),
        IsDomain Ω → RawVisibilityContentCondition Ω s c₀ C₀ →
          1 < p → β < p - (n : ℝ) + s → AdmitsWeightedHardy Ω p β) := by
  unfold RawVisibilityHardyProblem; rfl

/-- Definitional characterization of `RawVisibilityHardyProblem`. -/
@[simp]
theorem rawVisibilityHardyProblem_iff (n : ℕ) (s : ℝ) :
    RawVisibilityHardyProblem n s ↔
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (c₀ C₀ p β : ℝ),
        IsDomain Ω → RawVisibilityContentCondition Ω s c₀ C₀ →
          1 < p → β < p - (n : ℝ) + s → AdmitsWeightedHardy Ω p β := by
  unfold RawVisibilityHardyProblem; rfl

/-- In the subcritical range $0 \le \lambda \le n - 1$, `RawVisibilityHardyProblem n λ` holds by
Proposition 6.1 (`raw_visibility_subcritical`). -/
theorem rawVisibilityHardyProblem_of_le (n : ℕ) {s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ (n : ℝ) - 1) :
    RawVisibilityHardyProblem n s := by
  rw [rawVisibilityHardyProblem_iff]
  intro Ω c₀ C₀ p β hΩ hraw hp hβ
  exact (raw_visibility_subcritical hΩ hp hs₀ hs₁ hraw).2 β hβ

/-- Above the ambient dimension ($\lambda > n$), `RawVisibilityContentProblem n λ` is
unconditionally false under standard Lean axioms since every bounded subset of $\mathbb{R}^n$ has
vanishing $\lambda$-dimensional Hausdorff content. -/
theorem not_rawVisibilityContentProblem_of_dim_lt (n : ℕ) {s : ℝ} (hs : (n : ℝ) < s) :
    ¬ RawVisibilityContentProblem n s := by
  rw [rawVisibilityContentProblem_iff]
  rintro ⟨Ω, c₀, C₀, hΩ, hraw⟩
  rcases rawVisibilityContentCondition_iff Ω s c₀ C₀ |>.mp hraw with ⟨hc₀, _, hbound⟩
  obtain ⟨x, hx⟩ := hΩ.nonempty
  let d : ℝ := frontierDist Ω x
  have hd_pos : 0 < d := hΩ.frontierDist_pos hx
  let S : Set (EuclideanSpace ℝ (Fin n)) := directVisibleBoundary Ω x ∩ Metric.ball x (C₀ * d)
  have hS_sub : S ⊆ Metric.closedBall x (C₀ * d) :=
    Set.inter_subset_right.trans Metric.ball_subset_closedBall
  have hμHE_lt : μHE[n] (Metric.closedBall x (C₀ * d)) < ⊤ := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
    exact measure_closedBall_lt_top
  have hμH_ne : μH[(n : ℝ)] (Metric.closedBall x (C₀ * d)) ≠ ∞ :=
    (Measure.euclideanHausdorffMeasure_lt_top_iff.mp hμHE_lt).ne
  have hμHs_ball : μH[s] (Metric.closedBall x (C₀ * d)) = 0 :=
    (Measure.hausdorffMeasure_zero_or_top hs (Metric.closedBall x (C₀ * d))).resolve_right hμH_ne
  have hμHs_S : μH[s] S = 0 := nonpos_iff_eq_zero.mp ((measure_mono hS_sub).trans_eq hμHs_ball)
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg n) hs
  have hzero : ballHausdorffContent s S = 0 :=
    (ballHausdorffContent_eq_zero_iff_hausdorffMeasure_eq_zero hs_pos.le S).mpr hμHs_S
  have hle := hbound x hx
  change ENNReal.ofReal (c₀ * d ^ s) ≤ ballHausdorffContent s S at hle
  rw [hzero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
  linarith [mul_pos hc₀ (Real.rpow_pos_of_pos hd_pos s)]

end RawVisibility

end Papers.arxiv_2609_22407
