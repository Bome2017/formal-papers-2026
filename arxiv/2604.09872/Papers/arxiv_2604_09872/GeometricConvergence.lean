module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Morsalani and Mohammed Barkatou, "Non-Autonomous Return Dynamics for Nested Convex
Bodies: Cubic Tangency, Summable Geometric Variation, and Critical Regimes", arXiv:2604.09872 (v2),
https://arxiv.org/abs/2604.09872v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_09872.AbstractDrift
public import Papers.arxiv_2604_09872.C2Norm
public import Papers.arxiv_2604_09872.CriticalRegimes
public import Papers.arxiv_2604_09872.GeometricTransition
public import Papers.arxiv_2604_09872.ParabolicComparison
public import Papers.arxiv_2604_09872.ParabolicModel
public import Papers.arxiv_2604_09872.ParabolicNormalForm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Summable Geometric Variation, Nonzero Limit Convergence, and Regime Separation

This module formalizes Section 4, Section 5.6, and Figure 1 of `arXiv:2604.09872v2`:
1. Summable local geometric variation `SummableGeomVariation` (`∑' k, ε_k < ∞`) and existence of
   the limiting $C^2$ boundary jet $f_\infty$ on `NestedConvexGraphs`, preserving common tangency
   $f_\infty(0) = f_\infty'(0) = 0$ and local concavity (`limiting_boundary_jet`).
2. Summability of the normalized transition defect $A_r = \sum_{k=0}^\infty D_k(r) \le C \sum_k
   \varepsilon_k$ (`summable_transition_defect`).
3. Convergence of every sufficiently small nonzero geometric transition orbit to a nonzero limit
   $s_\infty \ne 0$ with cubic total-variation and limit-drift bounds
   (`geometric_summable_convergence`).
4. Parabolic Lyapunov stability without local attractiveness (`geometric_stable_not_attractive`)
   and cubic asymptotics of the limiting displacement map $\mathcal{L}(s) = s + B s^3 + o(s^3)$
   with $B = \sum_{k=0}^\infty \beta_k$ (`geometric_limiting_map_cubic`).
5. Separation of the summable geometric regime from all critical polynomial and logarithmic decay
   regimes of Section 5 (`separation_geometric_critical`).
6. End-to-end instantiation of Section 4 on the concrete nested parabolic boundary-germ family
   `parabolicFamily` (`parabolicFamily_summable_convergence`,
   `parabolicFamily_limitingDisplacement_cubic`) and verification of the exact first-intersection
   geometry depicted in Figure 1 (`figure1_parabolic_transition`).

## Main declarations

* `Papers.arxiv_2604_09872.NestedConvexGraphs.SummableGeomVariation`,
  `Papers.arxiv_2604_09872.NestedConvexGraphs.totalGeomVariation`,
  `Papers.arxiv_2604_09872.limiting_boundary_jet`: summable $C^2$ geometric variation and
  limiting boundary graph with preserved tangency data and concavity.
* `Papers.arxiv_2604_09872.NestedConvexGraphs.totalNormalizedDefect`,
  `Papers.arxiv_2604_09872.summable_transition_defect`: summable normalized transition defect
  $A_r \le C \sum_k \varepsilon_k$.
* `Papers.arxiv_2604_09872.geometric_summable_convergence`,
  `Papers.arxiv_2604_09872.geometric_finite_drift`: qualitative and quantitative convergence to a
  nonzero limit under summable geometric variation.
* `Papers.arxiv_2604_09872.geometric_stable_not_attractive`,
  `Papers.arxiv_2604_09872.geometric_limiting_map_cubic`: Lyapunov stability without attraction
  and cubic expansion of `limitingDisplacement G.scalarTransition`.
* `Papers.arxiv_2604_09872.separation_geometric_critical`: incompatibility of summable geometric
  variation with `s_k → 0` and with the decay rates of Corollary 5.2 and Theorems 5.5, 5.6, and
  5.8.
* `Papers.arxiv_2604_09872.parabolicFamily_summable_convergence`,
  `Papers.arxiv_2604_09872.parabolicFamily_limitingDisplacement_cubic`,
  `Papers.arxiv_2604_09872.figure1_parabolic_transition`: concrete `parabolicFamily` verification
  and Figure 1 first-hit normal transition check.

## Source correspondence

Formalizes Section 4, Section 5.6, and Figure 1 of
`cubic_Dynamics_v3.tex` (`arXiv:2604.09872v2`):
* `\label{def:summable-geometric-variation}`, `\label{eq:summable-C2-variation}` —
  `NestedConvexGraphs.SummableGeomVariation` and `NestedConvexGraphs.totalGeomVariation`.
* `\label{prop:limiting-boundary}`, `\label{eq:C2-tail-bound}` —
  `limiting_boundary_jet`.
* `\label{prop:summable-transition-defect}`,
  `\label{eq:Ar-geometric-bound}` — `NestedConvexGraphs.totalNormalizedDefect` and
  `summable_transition_defect`.
* `\label{thm:geometric-summable-convergence}`, `\label{eq:geometric-limit-drift}` —
  `geometric_summable_convergence` and `geometric_finite_drift`.
* `\label{cor:stable-not-attractive}` — `geometric_stable_not_attractive`.
* `\label{cor:limiting-map-cubic}` — `geometric_limiting_map_cubic`.
* `\label{prop:separation-geometric-critical}` — `separation_geometric_critical`.
* `\label{fig:nested-parabolic-transition}` — `figure1_parabolic_transition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_09872

open Filter Asymptotics Topology

/-! ### Section 4.1: Summable geometric variation and limiting boundary jet -/

/-- A nested family `G : NestedConvexGraphs` has summable local geometric variation if the series
`∑' k, G.geomVariation k = ∑' k, ‖f_{k+1} - f_k‖_{C^2(I_{ρ₀})}` converges. -/
def NestedConvexGraphs.SummableGeomVariation (G : NestedConvexGraphs) : Prop :=
  Summable G.geomVariation

theorem summableGeomVariation_iff (G : NestedConvexGraphs) :
    G.SummableGeomVariation ↔ Summable G.geomVariation := by
  rw [NestedConvexGraphs.SummableGeomVariation]

/-- Total $C^2$ geometric variation `E = ∑' k, G.geomVariation k`. -/
noncomputable def NestedConvexGraphs.totalGeomVariation (G : NestedConvexGraphs) : ℝ :=
  ∑' k, G.geomVariation k

theorem totalGeomVariation_def (G : NestedConvexGraphs) :
    G.totalGeomVariation = ∑' k, G.geomVariation k := by
  rw [NestedConvexGraphs.totalGeomVariation]

theorem totalGeomVariation_nonneg (G : NestedConvexGraphs) :
    0 ≤ G.totalGeomVariation := by
  rw [totalGeomVariation_def]
  exact tsum_nonneg (geomVariation_nonneg G)

/-- Existence of a limiting $C^2$ boundary jet on `NestedConvexGraphs` under summable geometric
variation: `G.f k` converges in `c2Norm G.ρ₀` (with explicit tail bound) and pointwise up to second
derivatives on `Set.Ioo (-G.ρ₀) G.ρ₀` to a concave $C^2$-bounded limit `f_inf` that retains the
common tangency data `f_inf 0 = 0`, `deriv f_inf 0 = 0`, and `c2Norm G.ρ₀ f_inf ≤ G.M₂`. -/
theorem limiting_boundary_jet (G : NestedConvexGraphs) (hsum : G.SummableGeomVariation) :
    ∃ f_inf : ℝ → ℝ,
      ContDiffOn ℝ 2 f_inf (Set.Ioo (-G.ρ₀) G.ρ₀) ∧
      IsC2Bounded G.ρ₀ f_inf ∧
      c2Norm G.ρ₀ f_inf ≤ G.M₂ ∧
      ConcaveOn ℝ (Set.Ioo (-G.ρ₀) G.ρ₀) f_inf ∧
      f_inf 0 = 0 ∧
      deriv f_inf 0 = 0 ∧
      Tendsto (fun k ↦ c2Norm G.ρ₀ (fun x ↦ G.f k x - f_inf x)) atTop (nhds 0) ∧
      (∀ k, c2Norm G.ρ₀ (fun x ↦ f_inf x - G.f k x) ≤ ∑' j, G.geomVariation (k + j)) ∧
      (∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀, Tendsto (fun k ↦ G.f k x) atTop (nhds (f_inf x))) ∧
      (∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀,
        Tendsto (fun k ↦ deriv (G.f k) x) atTop (nhds (deriv f_inf x))) ∧
      (∀ x ∈ Set.Ioo (-G.ρ₀) G.ρ₀,
        Tendsto (fun k ↦ deriv (deriv (G.f k)) x) atTop (nhds (deriv (deriv f_inf) x))) := by
  have hsum_raw : Summable (fun k ↦ c2Norm G.ρ₀ (fun x ↦ G.f (k + 1) x - G.f k x)) :=
    ((summableGeomVariation_iff G).mp hsum).congr fun k ↦ geomVariation_def G k
  obtain ⟨f_inf, hc2, hbdd, htend_c2, htail, hpt0, hpt1, hpt2⟩ :=
    exists_c2_limit_of_summable_variation G.hρ₀ G.smooth G.bounded hsum_raw
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-G.ρ₀) G.ρ₀ := ⟨neg_lt_zero.mpr G.hρ₀, G.hρ₀⟩
  have hf_inf0 : f_inf 0 = 0 := by
    have hconst : Tendsto (fun k ↦ G.f k 0) atTop (nhds 0) := by
      simpa only [G.value_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
    exact tendsto_nhds_unique (hpt0 0 h0_mem) hconst
  have hf_inf'0 : deriv f_inf 0 = 0 := by
    have hconst : Tendsto (fun k ↦ deriv (G.f k) 0) atTop (nhds 0) := by
      simpa only [G.deriv_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
    exact tendsto_nhds_unique (hpt1 0 h0_mem) hconst
  have hc2_le : c2Norm G.ρ₀ f_inf ≤ G.M₂ := by
    have hlim : Tendsto (fun k ↦ G.M₂ + c2Norm G.ρ₀ (fun x ↦ G.f k x - f_inf x))
        atTop (nhds (G.M₂ + 0)) := tendsto_const_nhds.add htend_c2
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have heq : f_inf = fun x ↦ G.f k x + (f_inf x - G.f k x) := by funext x; ring
    have hsub_c2 : ContDiffOn ℝ 2 (fun x ↦ f_inf x - G.f k x) (Set.Ioo (-G.ρ₀) G.ρ₀) :=
      hc2.sub (G.smooth k)
    have hsub_bdd : IsC2Bounded G.ρ₀ (fun x ↦ f_inf x - G.f k x) :=
      isC2Bounded_sub hc2 (G.smooth k) hbdd (G.bounded k)
    have htri : c2Norm G.ρ₀ f_inf ≤
        c2Norm G.ρ₀ (G.f k) + c2Norm G.ρ₀ (fun x ↦ f_inf x - G.f k x) := by
      simpa [← heq] using
        c2Norm_add_le G.hρ₀ (G.smooth k) hsub_c2 (G.bounded k) hsub_bdd
    rw [c2Norm_sub_comm] at htri
    linarith [G.c2_le k]
  have hconc : ConcaveOn ℝ (Set.Ioo (-G.ρ₀) G.ρ₀) f_inf := by
    refine ⟨convex_Ioo (-G.ρ₀) G.ρ₀, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hxy : a • x + b • y ∈ Set.Ioo (-G.ρ₀) G.ρ₀ :=
      convex_Ioo (-G.ρ₀) G.ρ₀ hx hy ha hb hab
    have hlhs : Tendsto (fun k ↦ a • G.f k x + b • G.f k y) atTop
        (nhds (a • f_inf x + b • f_inf y)) :=
      ((hpt0 x hx).const_smul a).add ((hpt0 y hy).const_smul b)
    have hrhs : Tendsto (fun k ↦ G.f k (a • x + b • y)) atTop
        (nhds (f_inf (a • x + b • y))) := hpt0 (a • x + b • y) hxy
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Eventually.of_forall fun k ↦ (G.concave k).2 hx hy ha hb hab)
  have htail' : ∀ k, c2Norm G.ρ₀ (fun x ↦ f_inf x - G.f k x) ≤
      ∑' j, G.geomVariation (k + j) := fun k ↦ by
    have htsum_eq : (∑' j, c2Norm G.ρ₀ (fun x ↦ G.f (k + j + 1) x - G.f (k + j) x)) =
        ∑' j, G.geomVariation (k + j) :=
      tsum_congr fun j ↦ (geomVariation_def G (k + j)).symm
    rw [← htsum_eq]
    exact htail k
  exact ⟨f_inf, hc2, hbdd, hc2_le, hconc, hf_inf0, hf_inf'0, htend_c2, htail', hpt0, hpt1, hpt2⟩

/-! ### Section 4.2: Summability of the transition defect -/

/-- Accumulated normalized transition defect `A_r = ∑' k, D_k(r)` on `[-r, r]`. -/
noncomputable def NestedConvexGraphs.totalNormalizedDefect (G : NestedConvexGraphs)
    (r : ℝ) : ℝ :=
  ∑' k, G.normalizedDefect k r

theorem totalNormalizedDefect_def (G : NestedConvexGraphs) (r : ℝ) :
    G.totalNormalizedDefect r = ∑' k, G.normalizedDefect k r := by
  rw [NestedConvexGraphs.totalNormalizedDefect]

/-- Summability and geometric variation bound for the normalized transition defect: if
`G.SummableGeomVariation` holds and `0 < r ≤ G.r₀`, then `k ↦ G.normalizedDefect k r` is summable
with `A_r ≤ G.defectConst * ∑' k, G.geomVariation k` and `|G_k(s) - s| ≤ D_k(r) * |s|^3` on
`|s| ≤ r`. -/
theorem summable_transition_defect (G : NestedConvexGraphs) (hsum : G.SummableGeomVariation)
    {r : ℝ} (hr0 : 0 < r) (hr : r ≤ G.r₀) :
    Summable (fun k ↦ G.normalizedDefect k r) ∧
    G.totalNormalizedDefect r ≤ G.defectConst * G.totalGeomVariation ∧
    (∀ k s, |s| ≤ r → |G.scalarTransition k s - s| ≤ G.normalizedDefect k r * |s| ^ 3) := by
  have hdom : Summable (fun k ↦ G.defectConst * G.geomVariation k) :=
    hsum.mul_left G.defectConst
  have hsum_D : Summable (fun k ↦ G.normalizedDefect k r) :=
    Summable.of_nonneg_of_le (fun k ↦ normalizedDefect_nonneg G k hr0 hr)
      (fun k ↦ normalizedDefect_le G k hr0 hr) hdom
  have hle_tsum : G.totalNormalizedDefect r ≤ G.defectConst * G.totalGeomVariation := by
    rw [totalNormalizedDefect_def, totalGeomVariation_def, ← tsum_mul_left]
    exact hsum_D.tsum_le_tsum (fun k ↦ normalizedDefect_le G k hr0 hr) hdom
  exact ⟨hsum_D, hle_tsum, fun k _ hs ↦ abs_scalarTransition_sub_le_normalizedDefect G k hr hs⟩

/-! ### Section 4.3: Convergence to a nonzero limit under summable geometric variation -/

private lemma exists_geometric_drift_radius (G : NestedConvexGraphs) :
    ∃ ρ > 0, 2 * ρ ≤ G.r₀ ∧ 16 * (G.defectConst * G.totalGeomVariation) * ρ ^ 2 ≤ 1 := by
  set A := G.defectConst * G.totalGeomVariation
  have hA_nonneg : 0 ≤ A := mul_nonneg (defectConst_pos G).le (totalGeomVariation_nonneg G)
  let ρ : ℝ := min (G.r₀ / 2) (1 / (16 * A + 1))
  have hρ_pos : 0 < ρ := lt_min (half_pos G.r₀_pos) (by positivity)
  have h2ρ : 2 * ρ ≤ G.r₀ := by linarith [min_le_left (G.r₀ / 2) (1 / (16 * A + 1))]
  have hAρ : 16 * A * ρ ^ 2 ≤ 1 := by
    have hle : ρ ≤ 1 / (16 * A + 1) := min_le_right _ _
    have hρ1 : ρ ≤ 1 := hle.trans (div_le_one_of_le₀ (by linarith) (by positivity))
    have hsq : ρ ^ 2 ≤ ρ := by nlinarith
    have hmul : 16 * A * ρ ≤ 16 * A / (16 * A + 1) := by
      rw [← mul_one_div]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hfrac : 16 * A / (16 * A + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    nlinarith
  exact ⟨ρ, hρ_pos, h2ρ, hAρ⟩

private lemma geom_defect_seq_spec (G : NestedConvexGraphs) (hsum : G.SummableGeomVariation) :
    Summable (fun k ↦ G.defectConst * G.geomVariation k) ∧
    (∑' k, G.defectConst * G.geomVariation k) = G.defectConst * G.totalGeomVariation ∧
    (∀ k s, |s| < G.r₀ →
      |G.scalarTransition k s - s| ≤ (G.defectConst * G.geomVariation k) * |s| ^ 3) :=
  ⟨hsum.mul_left G.defectConst, by rw [totalGeomVariation_def]; exact tsum_mul_left,
    fun k _ hs ↦ abs_scalarTransition_sub_le G k hs.le⟩

/-- Quantitative finite drift on `NestedConvexGraphs` under summable geometric variation: for any
radius `ρ > 0` satisfying `2 * ρ ≤ G.r₀` and `16 * G.defectConst * G.totalGeomVariation * ρ^2 ≤ 1`
and any initial arclength `0 < |s₀| ≤ ρ`, the scalar geometric transition orbit remains in
`(-G.r₀, G.r₀)` inside the annulus `[(1/2)|s₀|, (3/2)|s₀|]`, preserves sign, has total variation
bounded by `8 * G.defectConst * G.totalGeomVariation * |s₀|^3`, and converges to a nonzero limit
`s_inf` satisfying `|s_inf - s₀| ≤ 8 * G.defectConst * G.totalGeomVariation * |s₀|^3`. -/
theorem geometric_finite_drift (G : NestedConvexGraphs) (hsum : G.SummableGeomVariation)
    {ρ s₀ : ℝ} (hρ_pos : 0 < ρ) (h2ρ : 2 * ρ ≤ G.r₀)
    (hCEρ : 16 * G.defectConst * G.totalGeomVariation * ρ ^ 2 ≤ 1)
    (hs₀_pos : 0 < |s₀|) (hs₀_le : |s₀| ≤ ρ) :
    (∀ k, |nonautOrbit G.scalarTransition s₀ k| < G.r₀) ∧
    Summable (fun k ↦ |nonautOrbit G.scalarTransition s₀ (k + 1) -
      nonautOrbit G.scalarTransition s₀ k|) ∧
    (∑' k, |nonautOrbit G.scalarTransition s₀ (k + 1) -
      nonautOrbit G.scalarTransition s₀ k|) ≤
        8 * G.defectConst * G.totalGeomVariation * |s₀| ^ 3 ∧
    (∀ k, |nonautOrbit G.scalarTransition s₀ k - s₀| ≤
      8 * G.defectConst * G.totalGeomVariation * |s₀| ^ 3) ∧
    (∀ k, (1 / 2) * |s₀| ≤ |nonautOrbit G.scalarTransition s₀ k| ∧
      |nonautOrbit G.scalarTransition s₀ k| ≤ (3 / 2) * |s₀|) ∧
    (∀ k, 0 < nonautOrbit G.scalarTransition s₀ k * s₀) ∧
    ∃ s_inf : ℝ,
      s_inf ≠ 0 ∧
      Tendsto (nonautOrbit G.scalarTransition s₀) atTop (nhds s_inf) ∧
      |s_inf - s₀| ≤ 8 * G.defectConst * G.totalGeomVariation * |s₀| ^ 3 ∧
      (1 / 2) * |s₀| ≤ |s_inf| ∧
      0 < s_inf * s₀ := by
  obtain ⟨hsum_a, htsum_a, hdefect⟩ := geom_defect_seq_spec G hsum
  have hAρ : 16 * (∑' k, G.defectConst * G.geomVariation k) * ρ ^ 2 ≤ 1 := by
    rw [htsum_a]; linarith
  have hfd := finite_drift G.r₀_pos hdefect hsum_a hρ_pos h2ρ hAρ hs₀_pos hs₀_le
  rw [htsum_a, ← mul_assoc] at hfd
  exact ⟨hfd.1, hfd.2.1, hfd.2.2.1, hfd.2.2.2.1, hfd.2.2.2.2.2.1, hfd.2.2.2.2.2.2.1,
    hfd.2.2.2.2.2.2.2⟩

/-- **Convergence under summable geometric variation**: if `G : NestedConvexGraphs` satisfies
`G.SummableGeomVariation`, then there exists `ρ > 0` (satisfying `2 * ρ ≤ G.r₀` and
`16 * G.defectConst * G.totalGeomVariation * ρ^2 ≤ 1`) such that every nonzero orbit starting at
`0 < |s₀| ≤ ρ` has total variation at most `8 * G.defectConst * G.totalGeomVariation * |s₀|^3`
and converges to a nonzero limit `s_inf ≠ 0` with drift at most
`8 * G.defectConst * G.totalGeomVariation * |s₀|^3`. -/
theorem geometric_summable_convergence (G : NestedConvexGraphs) (hsum : G.SummableGeomVariation) :
    (∃ ρ > 0, 2 * ρ ≤ G.r₀ ∧ 16 * G.defectConst * G.totalGeomVariation * ρ ^ 2 ≤ 1 ∧
      ∀ s₀, 0 < |s₀| → |s₀| ≤ ρ →
        Summable (fun k ↦ |nonautOrbit G.scalarTransition s₀ (k + 1) -
          nonautOrbit G.scalarTransition s₀ k|) ∧
        (∑' k, |nonautOrbit G.scalarTransition s₀ (k + 1) -
          nonautOrbit G.scalarTransition s₀ k|) ≤
            8 * G.defectConst * G.totalGeomVariation * |s₀| ^ 3 ∧
        ∃ s_inf : ℝ,
          s_inf ≠ 0 ∧
          Tendsto (nonautOrbit G.scalarTransition s₀) atTop (nhds s_inf) ∧
          |s_inf - s₀| ≤ 8 * G.defectConst * G.totalGeomVariation * |s₀| ^ 3) ∧
    (∀ ρ > 0, 2 * ρ ≤ G.r₀ → 16 * G.defectConst * G.totalGeomVariation * ρ ^ 2 ≤ 1 →
      ∀ s₀, 0 < |s₀| → |s₀| ≤ ρ →
        (∑' k, |nonautOrbit G.scalarTransition s₀ (k + 1) -
          nonautOrbit G.scalarTransition s₀ k|) ≤
            8 * G.defectConst * G.totalGeomVariation * |s₀| ^ 3 ∧
        ∃ s_inf : ℝ,
          s_inf ≠ 0 ∧
          Tendsto (nonautOrbit G.scalarTransition s₀) atTop (nhds s_inf) ∧
          |s_inf - s₀| ≤ 8 * G.defectConst * G.totalGeomVariation * |s₀| ^ 3) := by
  refine ⟨?_, fun ρ hρ h2ρ hCEρ s₀ hs₀_pos hs₀_le ↦ ?_⟩
  · obtain ⟨ρ, hρ_pos, h2ρ, hAρ⟩ := exists_geometric_drift_radius G
    have hCEρ : 16 * G.defectConst * G.totalGeomVariation * ρ ^ 2 ≤ 1 := by linarith
    refine ⟨ρ, hρ_pos, h2ρ, hCEρ, fun s₀ hs₀_pos hs₀_le ↦ ?_⟩
    have hfd := geometric_finite_drift G hsum hρ_pos h2ρ hCEρ hs₀_pos hs₀_le
    rcases hfd.2.2.2.2.2.2 with ⟨s_inf, hne, htend, hdrift, -, -⟩
    exact ⟨hfd.2.1, hfd.2.2.1, s_inf, hne, htend, hdrift⟩
  · have hfd := geometric_finite_drift G hsum hρ h2ρ hCEρ hs₀_pos hs₀_le
    rcases hfd.2.2.2.2.2.2 with ⟨s_inf, hne, htend, hdrift, -, -⟩
    exact ⟨hfd.2.2.1, s_inf, hne, htend, hdrift⟩

/-! ### Section 4.4: Lyapunov stability without attraction and cubic limiting displacement -/

/-- **Parabolic stability without attraction**: under summable geometric variation, the common
tangency fixed point `0` of `G.scalarTransition` is Lyapunov stable (`IsLyapunovStable`) but not
locally attractive (`¬ IsLocallyAttractive`), because every sufficiently small nonzero initial
condition converges to a nonzero limit. -/
theorem geometric_stable_not_attractive (G : NestedConvexGraphs) (hsum : G.SummableGeomVariation) :
    IsLyapunovStable G.scalarTransition ∧ ¬ IsLocallyAttractive G.scalarTransition ∧
    (∃ ρ > 0, ∀ s₀, 0 < |s₀| → |s₀| ≤ ρ →
      ∃ s_inf : ℝ, s_inf ≠ 0 ∧ Tendsto (nonautOrbit G.scalarTransition s₀) atTop (nhds s_inf)) := by
  obtain ⟨ρ, hρ_pos, h2ρ, hAρ⟩ := exists_geometric_drift_radius G
  obtain ⟨hsum_a, htsum_a, hdefect⟩ := geom_defect_seq_spec G hsum
  have hstab := abstract_lyapunov_stable_not_attractive G.r₀_pos hdefect hsum_a hρ_pos h2ρ
    (by rwa [htsum_a])
  refine ⟨hstab.1, hstab.2, ρ, hρ_pos, fun s₀ hs₀_pos hs₀_le ↦ ?_⟩
  have hfd := geometric_finite_drift G hsum hρ_pos h2ρ (by linarith) hs₀_pos hs₀_le
  rcases hfd.2.2.2.2.2.2 with ⟨s_inf, hne, htend, -, -, -⟩
  exact ⟨s_inf, hne, htend⟩

/-- **Cubic asymptotics of the limiting displacement map**: under summable geometric variation and
`C^4` boundary regularity at `0` (so the cubic coefficients `β_k = G.transitionTaylorCoeff k 3` are
defined and equal `G.cubicCoeff k`), the limiting displacement map
`ℒ = limitingDisplacement G.scalarTransition` converges pointwise near `0` and satisfies
`ℒ(0) = 0`, `ℒ'(0) = 1`, and `ℒ(s) = s + (∑' k, β_k) s^3 + o(s^3)` as `s → 0`. -/
theorem geometric_limiting_map_cubic (G : NestedConvexGraphs) (hsum : G.SummableGeomVariation)
    (hreg : ∀ k, ContDiffAt ℝ 4 (G.f k) 0) :
    Summable (fun k ↦ |G.transitionTaylorCoeff k 3|) ∧
    (∑' k, G.transitionTaylorCoeff k 3) = (∑' k, G.cubicCoeff k) ∧
    (∃ ρ > 0, ∀ s, |s| ≤ ρ →
      Tendsto (nonautOrbit G.scalarTransition s) atTop
        (nhds (limitingDisplacement G.scalarTransition s))) ∧
    limitingDisplacement G.scalarTransition 0 = 0 ∧
    HasDerivAt (limitingDisplacement G.scalarTransition) 1 0 ∧
    (fun s ↦ limitingDisplacement G.scalarTransition s -
        (s + (∑' k, G.transitionTaylorCoeff k 3) * s ^ 3))
      =o[nhds 0] (fun s ↦ s ^ 3) := by
  have hcoeff_eq : ∀ k, G.transitionTaylorCoeff k 3 = G.cubicCoeff k :=
    fun k ↦ (cubic_tangency_law G k (hreg k) (hreg (k + 1))).1
  have ⟨hsum_abs_tay, hsum_tay⟩ := summable_transitionTaylorCoeff_three G hreg
  have htsum_eq : (∑' k, G.transitionTaylorCoeff k 3) = ∑' k, G.cubicCoeff k :=
    tsum_congr hcoeff_eq
  obtain ⟨hsum_a, htsum_a, hdefect⟩ := geom_defect_seq_spec G hsum
  obtain ⟨ρ, hρ_pos, h2ρ, hAρ⟩ := exists_geometric_drift_radius G
  have hlim_pt : ∀ s, |s| ≤ ρ →
      Tendsto (nonautOrbit G.scalarTransition s) atTop
        (nhds (limitingDisplacement G.scalarTransition s)) := fun s hs ↦
    (tendsto_nonautOrbit_limitingDisplacement G.r₀_pos hdefect hsum_a hρ_pos h2ρ
      (by rwa [htsum_a]) hs).1
  have hG_exp : ∀ k,
      (fun s ↦ G.scalarTransition k s - (s + G.transitionTaylorCoeff k 3 * s ^ 3))
        =O[nhds 0] (fun s ↦ s ^ 4) := fun k ↦ by
    rw [hcoeff_eq k]
    exact (cubic_tangency_law G k (hreg k) (hreg (k + 1))).2.1
  have habs := abstract_limitingDisplacement_cubic G.r₀_pos hdefect hsum_a hsum_tay hG_exp
  exact ⟨hsum_abs_tay, htsum_eq, ⟨ρ, hρ_pos, hlim_pt⟩, habs.1, habs.2.1, habs.2.2⟩

/-! ### Section 5.6: Separation of geometric and critical regimes -/

private lemma tendsto_zero_of_isEquivalent_zero {f g : ℕ → ℝ}
    (hf : f ~[atTop] g) (hg : Tendsto g atTop (nhds 0)) :
    Tendsto f atTop (nhds 0) := by
  have hdiff : Tendsto (fun n ↦ f n - g n) atTop (nhds 0) :=
    (isLittleO_one_iff ℝ).mp (hf.isLittleO.trans_isBigO
      (by rw [isBigO_iff]; refine ⟨1, ?_⟩
          filter_upwards [hg.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn
          rw [Real.dist_eq, sub_zero] at hn
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]; exact hn.le))
  simpa [sub_add_cancel] using hdiff.add hg

/-- **Separation of geometric and critical regimes**: under summable geometric variation, there
exists `ρ > 0` such that for every nonzero initial value `0 < |s₀| ≤ ρ`, the geometric transition
orbit `s = nonautOrbit G.scalarTransition s₀` does not converge to `0`, and therefore cannot satisfy
the critical asymptotic decay laws `(2 ∑_{j<k} α_j)^(-1/2)` (with divergent `∑ α_j`, as in
`cubic_parabolic_rate`), `(4 γ_lim k)^(-1/4)` (`quintic_constant_rate`), `(4 c log k)^(-1/4)`
(`critical_quintic_log`), or `(3 c log k)^(-1/3)` (`critical_quartic_log`). -/
theorem separation_geometric_critical (G : NestedConvexGraphs) (hsum : G.SummableGeomVariation) :
    ∃ ρ > 0, ∀ s₀ : ℝ, 0 < |s₀| → |s₀| ≤ ρ →
      let s := nonautOrbit G.scalarTransition s₀
      ¬ Tendsto s atTop (nhds 0) ∧
      (∀ α : ℕ → ℝ, Tendsto (fun n ↦ ∑ j ∈ Finset.range n, α j) atTop atTop →
        ¬ (s ~[atTop] fun n ↦ (2 * ∑ j ∈ Finset.range n, α j) ^ (-(1 : ℝ) / 2))) ∧
      (∀ γ_lim > 0,
        ¬ (s ~[atTop] fun n : ℕ ↦ (4 * γ_lim * (n : ℝ)) ^ (-(1 : ℝ) / 4))) ∧
      (∀ c > 0,
        ¬ (s ~[atTop] fun n : ℕ ↦ (4 * c * Real.log (n : ℝ)) ^ (-(1 : ℝ) / 4))) ∧
      (∀ c > 0,
        ¬ (s ~[atTop] fun n : ℕ ↦ (3 * c * Real.log (n : ℝ)) ^ (-(1 : ℝ) / 3))) := by
  obtain ⟨ρ, hρ_pos, h2ρ, hAρ⟩ := exists_geometric_drift_radius G
  refine ⟨ρ, hρ_pos, fun s₀ hs₀_pos hs₀_le ↦ ?_⟩
  set s := nonautOrbit G.scalarTransition s₀
  have hfd := geometric_finite_drift G hsum hρ_pos h2ρ (by linarith) hs₀_pos hs₀_le
  rcases hfd.2.2.2.2.2.2 with ⟨s_inf, hs_inf_ne, htend_inf, -, -, -⟩
  have hnot0 : ¬ Tendsto s atTop (nhds 0) := fun ht0 ↦
    hs_inf_ne (tendsto_nhds_unique htend_inf ht0)
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨hnot0, ?_, ?_, ?_, ?_⟩
  · intro α hA heq
    have hg0 : Tendsto (fun n ↦ (2 * ∑ j ∈ Finset.range n, α j) ^ (-(1 : ℝ) / 2))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      simpa only [Function.comp_def, neg_div] using
        h1.comp (hA.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    exact hnot0 (tendsto_zero_of_isEquivalent_zero heq hg0)
  · intro γ_lim hγ heq
    have hg0 : Tendsto (fun n : ℕ ↦ (4 * γ_lim * (n : ℝ)) ^ (-(1 : ℝ) / 4)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have hat : Tendsto (fun n : ℕ ↦ 4 * γ_lim * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
      simpa only [Function.comp_def, neg_div] using h1.comp hat
    exact hnot0 (tendsto_zero_of_isEquivalent_zero heq hg0)
  · intro c hc heq
    have hg0 : Tendsto (fun n : ℕ ↦ (4 * c * Real.log (n : ℝ)) ^ (-(1 : ℝ) / 4))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      simpa only [Function.comp_def, neg_div] using
        h1.comp (hlog_atTop.const_mul_atTop (by positivity))
    exact hnot0 (tendsto_zero_of_isEquivalent_zero heq hg0)
  · intro c hc heq
    have hg0 : Tendsto (fun n : ℕ ↦ (3 * c * Real.log (n : ℝ)) ^ (-(1 : ℝ) / 3))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      simpa only [Function.comp_def, neg_div] using
        h1.comp (hlog_atTop.const_mul_atTop (by positivity))
    exact hnot0 (tendsto_zero_of_isEquivalent_zero heq hg0)

/-! ### Concrete end-to-end instantiation on `parabolicFamily` and Figure 1 check -/

/-- The explicit nested parabolic family `parabolicFamily` satisfies `SummableGeomVariation`,
`geometric_summable_convergence`, and `geometric_stable_not_attractive` on `(-ρ₀, ρ₀)` for every
`0 < ρ₀ ≤ 1`. -/
theorem parabolicFamily_summable_convergence {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀) (hρ₀_le : ρ₀ ≤ 1) :
    let G := parabolicFamily hρ₀_pos hρ₀_le
    G.SummableGeomVariation ∧
    G.totalGeomVariation ≤ 1 / 2 ∧
    IsLyapunovStable G.scalarTransition ∧
    ¬ IsLocallyAttractive G.scalarTransition ∧
    (∃ ρ > 0, ∀ s₀, 0 < |s₀| → |s₀| ≤ ρ →
      ∃ s_inf : ℝ, s_inf ≠ 0 ∧ Tendsto (nonautOrbit G.scalarTransition s₀) atTop (nhds s_inf)) := by
  intro G
  have hgeom := summable_geomVariation_parabolicFamily hρ₀_pos hρ₀_le
  have hsum : G.SummableGeomVariation := hgeom.1
  have hstab := geometric_stable_not_attractive G hsum
  exact ⟨hsum, hgeom.2, hstab.1, hstab.2.1, hstab.2.2⟩

/-- Concrete instantiation of `geometric_limiting_map_cubic` on `parabolicFamily`: the limiting
displacement map `ℒ = limitingDisplacement (parabolicFamily hρ₀_pos hρ₀_le).scalarTransition`
satisfies `ℒ(0) = 0`, `ℒ'(0) = 1`, and
`ℒ(s) = s + (π^2 / 12 - 7 / 8) * s^3 + o(s^3)` as `s → 0`, with strictly negative cubic drift
coefficient `π^2 / 12 - 7 / 8 < 0`. -/
theorem parabolicFamily_limitingDisplacement_cubic {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀)
    (hρ₀_le : ρ₀ ≤ 1) :
    let G := parabolicFamily hρ₀_pos hρ₀_le
    limitingDisplacement G.scalarTransition 0 = 0 ∧
    HasDerivAt (limitingDisplacement G.scalarTransition) 1 0 ∧
    (∑' k, G.transitionTaylorCoeff k 3) = Real.pi ^ 2 / 12 - 7 / 8 ∧
    Real.pi ^ 2 / 12 - 7 / 8 < 0 ∧
    (fun s ↦ limitingDisplacement G.scalarTransition s -
        (s + (Real.pi ^ 2 / 12 - 7 / 8) * s ^ 3))
      =o[nhds 0] (fun s ↦ s ^ 3) := by
  intro G
  have hsum : G.SummableGeomVariation := (summable_geomVariation_parabolicFamily hρ₀_pos hρ₀_le).1
  have hreg : ∀ k, ContDiffAt ℝ 4 (G.f k) 0 := fun k ↦ by
    rw [show G.f k = fun x ↦ -(parabolicCurvature k / 2) * x ^ 2 from
      funext fun x ↦ by simp [G, parabolicGraph_def]]
    exact (contDiff_const.mul (contDiff_id.pow 2)).contDiffAt
  have hcub := geometric_limiting_map_cubic G hsum hreg
  have htsum : (∑' k, G.transitionTaylorCoeff k 3) = Real.pi ^ 2 / 12 - 7 / 8 := by
    rw [show (fun k ↦ G.transitionTaylorCoeff k 3) = parabolicFamilyBeta from
      funext (transitionTaylorCoeff_parabolicFamily_three hρ₀_pos hρ₀_le)]
    exact tsum_parabolicFamilyBeta
  have hneg : Real.pi ^ 2 / 12 - 7 / 8 < 0 := by
    rw [← tsum_parabolicFamilyBeta]
    have hsum_beta : Summable parabolicFamilyBeta := hasSum_parabolicFamilyBeta.summable
    have hsplit := hsum_beta.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at hsplit
    have h0_neg : parabolicFamilyBeta 0 < 0 := parabolicFamilyBeta_neg 0
    have htail_nonpos : (∑' k, parabolicFamilyBeta (k + 1)) ≤ 0 := by
      have hneg_tsum : 0 ≤ ∑' k, -parabolicFamilyBeta (k + 1) :=
        tsum_nonneg fun k ↦ (parabolicFamilyBeta_neg (k + 1)).le |> neg_nonneg.mpr
      rw [tsum_neg] at hneg_tsum
      linarith
    linarith
  refine ⟨hcub.2.2.2.1, hcub.2.2.2.2.1, htsum, hneg, ?_⟩
  simpa only [htsum] using hcub.2.2.2.2.2

/-- Exact first-intersection geometry for the explicit nested parabolic benchmark pair
(`a = 7 / 10`, `b = 11 / 10`, `x = 5 / 4` on `I_2 = (-2, 2)`): `localBody 2 f_b ⊆ localBody 2 f_a`,
`0 < lam`, `0 < X < x`, the inward normal ray from `graphPt f_a x` first meets `localBody 2 f_b` at
`lam = quadNormalParam a b x` on the boundary `graphPt f_b X`, and stays strictly outside
`localBody 2 f_b` for `0 ≤ μ < lam`. -/
theorem figure1_parabolic_transition :
    let a : ℝ := 7 / 10
    let b : ℝ := 11 / 10
    let x : ℝ := 5 / 4
    let f_a : ℝ → ℝ := fun u ↦ -(a / 2) * u ^ 2
    let f_b : ℝ → ℝ := fun u ↦ -(b / 2) * u ^ 2
    let lam : ℝ := quadNormalParam a b x
    let X : ℝ := x * (1 - a * lam)
    localBody 2 f_b ⊆ localBody 2 f_a ∧
    0 < lam ∧
    0 < X ∧ X < x ∧
    graphPt f_a x - lam • unnormalizedNormal f_a x = graphPt f_b X ∧
    graphPt f_b X ∈ localBody 2 f_b ∧
    (∀ μ, 0 ≤ μ → μ < lam → graphPt f_a x - μ • unnormalizedNormal f_a x ∉ localBody 2 f_b) := by
  intro a b x f_a f_b lam X
  have hsub : localBody 2 f_b ⊆ localBody 2 f_a := by
    intro z hz
    rw [mem_localBody] at hz ⊢
    refine ⟨hz.1, hz.2.trans ?_⟩
    dsimp only [f_a, f_b, a, b]
    nlinarith [sq_nonneg (z 0)]
  have hlam_pos : 0 < lam := by
    dsimp only [lam, a, b, x]
    rw [quadNormalParam_def]
    positivity
  have hden_ge : 2 ≤ 1 + a * b * x ^ 2 +
      Real.sqrt (1 + 2 * a * b * x ^ 2 + a ^ 3 * b * x ^ 4) := by
    have hs : 1 ≤ Real.sqrt (1 + 2 * a * b * x ^ 2 + a ^ 3 * b * x ^ 4) :=
      Real.one_le_sqrt.mpr (by dsimp only [a, b, x]; norm_num)
    have habx : 0 ≤ a * b * x ^ 2 := by dsimp only [a, b, x]; norm_num
    linarith
  have hlam_le : lam ≤ 5 / 16 := by
    dsimp only [lam]
    rw [quadNormalParam_def, div_le_iff₀ (lt_of_lt_of_le zero_lt_two hden_ge)]
    have hnum : (b - a) * x ^ 2 = 5 / 8 := by dsimp only [a, b, x]; norm_num
    calc (b - a) * x ^ 2 = 5 / 16 * 2 := by rw [hnum]; norm_num
      _ ≤ 5 / 16 * (1 + a * b * x ^ 2 +
            Real.sqrt (1 + 2 * a * b * x ^ 2 + a ^ 3 * b * x ^ 4)) :=
        mul_le_mul_of_nonneg_left hden_ge (by norm_num)
  have hX_pos : 0 < X := by
    dsimp only [X, a, x]
    nlinarith
  have hX_lt : X < x := by
    dsimp only [X, a, x]
    nlinarith
  have hderiv_a : deriv f_a x = -(a * x) := by
    dsimp only [f_a]
    have hd : HasDerivAt (fun u : ℝ ↦ -(a / 2) * u ^ 2) (-(a / 2) * (2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul (-(a / 2))
    convert hd.deriv using 1
    ring
  have hquad := quadNormalParam_satisfies_quadratic
    (by dsimp [a]; norm_num : 0 ≤ a) (by dsimp [b]; norm_num : 0 ≤ b) x
  have hpt_eq : graphPt f_a x - lam • unnormalizedNormal f_a x = graphPt f_b X := by
    ext i
    fin_cases i
    · change graphPt f_a x 0 - lam * unnormalizedNormal f_a x 0 = graphPt f_b X 0
      rw [graphPt_zero, graphPt_zero, unnormalizedNormal_zero, hderiv_a]
      dsimp only [X]
      ring
    · change graphPt f_a x 1 - lam * unnormalizedNormal f_a x 1 = graphPt f_b X 1
      rw [graphPt_one, graphPt_one, unnormalizedNormal_one]
      dsimp only [f_a, f_b, X, lam] at hquad ⊢
      linear_combination (1 / 2 : ℝ) * hquad
  have hmem_b : graphPt f_b X ∈ localBody 2 f_b := by
    rw [mem_localBody, graphPt_zero, graphPt_one]
    refine ⟨⟨by dsimp [x] at hX_lt; linarith, by dsimp [x] at hX_lt; linarith⟩, le_rfl⟩
  have hfirst : ∀ μ, 0 ≤ μ → μ < lam →
      graphPt f_a x - μ • unnormalizedNormal f_a x ∉ localBody 2 f_b := by
    intro μ hμ0 hμ_lt hmem
    rw [mem_localBody] at hmem
    have h0 : (graphPt f_a x - μ • unnormalizedNormal f_a x) 0 = x * (1 - a * μ) := by
      change graphPt f_a x 0 - μ * unnormalizedNormal f_a x 0 = x * (1 - a * μ)
      rw [graphPt_zero, unnormalizedNormal_zero, hderiv_a]
      ring
    have h1 : (graphPt f_a x - μ • unnormalizedNormal f_a x) 1 = f_a x - μ := by
      change graphPt f_a x 1 - μ * unnormalizedNormal f_a x 1 = f_a x - μ
      rw [graphPt_one, unnormalizedNormal_one]
      ring
    rw [h0, h1] at hmem
    have hineq := hmem.2
    have hdiff : b * a ^ 2 * x ^ 2 * μ ^ 2 - 2 * (1 + a * b * x ^ 2) * μ + (b - a) * x ^ 2 ≤ 0 := by
      have hid : b * a ^ 2 * x ^ 2 * μ ^ 2 - 2 * (1 + a * b * x ^ 2) * μ + (b - a) * x ^ 2 =
          2 * ((f_a x - μ) - f_b (x * (1 - a * μ))) := by
        dsimp only [f_a, f_b]
        ring
      linarith
    have hfact : b * a ^ 2 * x ^ 2 * μ ^ 2 - 2 * (1 + a * b * x ^ 2) * μ + (b - a) * x ^ 2 =
        (lam - μ) * (2 * (1 + a * b * x ^ 2) - b * a ^ 2 * x ^ 2 * (lam + μ)) := by
      dsimp only [lam]
      linear_combination hquad
    have hpos2 : 0 < 2 * (1 + a * b * x ^ 2) - b * a ^ 2 * x ^ 2 * (lam + μ) := by
      dsimp only [a, b, x] at hlam_le hμ_lt ⊢
      nlinarith
    have hpos_prod : 0 < (lam - μ) *
        (2 * (1 + a * b * x ^ 2) - b * a ^ 2 * x ^ 2 * (lam + μ)) :=
      mul_pos (sub_pos.mpr hμ_lt) hpos2
    linarith
  exact ⟨hsub, hlam_pos, hX_pos, hX_lt, hpt_eq, hmem_b, hfirst⟩

end Papers.arxiv_2604_09872

end
