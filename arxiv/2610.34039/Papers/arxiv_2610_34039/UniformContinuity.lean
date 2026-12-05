module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Uniform Continuity of
   Boundary Crossing for Convex Sets", arXiv:2610.34039, https://arxiv.org/abs/2610.34039.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Author: Douglas S. Bridges
- Title: "Uniform Continuity of Boundary Crossing for Convex Sets"
- Source: arXiv:2610.34039 (v1), https://arxiv.org/abs/2610.34039
- Copyright © 2026 Douglas S. Bridges, licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
- Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from the
  source preprint. No endorsement by the author or licensor is implied.
-/

public import Papers.arxiv_2610_34039.BoundaryCrossing

/-!
# Uniform Continuity of Boundary Crossing on Well-Contained Subsets

This module formalizes Lemma 5, Theorem 2 (the main theorem), and Corollary 6 of Douglas S. Bridges,
*Uniform Continuity of Boundary Crossing for Convex Sets* (`arXiv:2610.34039v1`), together with an
infinite-dimensional Hilbert-space model in $\ell^2(\mathbb{N}, \mathbb{R})$ and two planar
sharpness counterexamples in $\mathbb{R}^2$.

For an open, convex, metrically bounded subset $C$ of a real normed vector space $X$, Lemma 5
constructs explicit interior and metric-complement balls of radius $\varepsilon r / R$ near any
boundary point $\zeta \in \partial C$ along the ray from an interior point $\xi \in C$ satisfying
$B(\xi, r) \subseteq C \subseteq B(0, R)$. Combining Lemma 5 with two-sided parameter bracketing
yields the quantitative modulus estimate: whenever $\max(\|\xi - \xi'\|, \|z - z'\|) <
\frac{\varepsilon r}{5 R}$ with $B(\xi, r) \subseteq C$, $\xi' \in C$, and $z, z' \in -C$, one has
$$\|\varphi_C(\xi', z') - \varphi_C(\xi, z)\| < 3 \varepsilon.$$
Consequently:
- **Theorem 2** (`Convex.uniformContinuousOn_boundaryCrossing`): for every subset $K \Subset C$
  (`Metric.IsWellContained K C`), the boundary crossing map $\varphi_C$ is uniformly continuous on
  $K \times (-C)$;
- **Corollary 6** (`Convex.uniformContinuousOn_boundaryCrossing_right`): for every fixed
  $\xi \in C$, $z \mapsto \varphi_C(\xi, z)$ is uniformly continuous on $-C$.

Under standard Lean axioms, completeness of $X$ and density of $C \cup (-C)$ are not required in
theorem hypotheses (`Metric.dense_union_metricCompl` provides density unconditionally). Finally, we
verify joint non-vacuity on the non-compact closed unit ball inside the open ball of radius $2$ in
$\ell^2(\mathbb{N}, \mathbb{R})$, and prove in $\mathbb{R}^2$ that neither boundedness of $C$ nor
well-containedness $K \Subset C$ can be omitted.

## Main declarations

- `Convex.ball_combo_mem_subset_inter_ball`,
  `Convex.ball_extrapolated_subset_metricCompl_inter_ball`,
  `Convex.ball_combo_subset_inter_and_metricCompl_inter`:
  interior and exterior ray-ball inclusions near a boundary point $\zeta \in \partial C$.
- `Convex.norm_boundaryCrossing_sub_lt_three_mul`,
  `Convex.uniformContinuousOn_boundaryCrossing`,
  `Convex.surjOn_and_uniformContinuousOn_boundaryCrossing`,
  `Convex.boundaryCrossingRestrict`, `Convex.uniformContinuous_boundaryCrossingRestrict`,
  `Convex.uniformContinuousOn_boundaryCrossing_right`:
  explicit $\frac{\varepsilon r}{5R} \mapsto 3\varepsilon$ modulus, uniform continuity on
  $K \times (-C)$ for $K \Subset C$, bundled subtype restriction, and right-argument uniform
  continuity on $-C$.
- `Convex.ell2OpenBallTwo`, `Convex.ell2ClosedUnitBall`,
  `Convex.uniformContinuousOn_boundaryCrossing_ell2`,
  `Convex.boundaryCrossingTime_ell2OpenBallTwo_zero_single`,
  `Convex.boundaryCrossing_ell2OpenBallTwo_zero_single`:
  infinite-dimensional Banach/Hilbert witness on $\ell^2(\mathbb{N}, \mathbb{R})$ with non-compact
  $K = \overline{B}(0, 1) \Subset B(0, 2) = C$.
- `Convex.planarUpperHalfPlane`, `Convex.planarUpperHalfPlaneBasepoint`,
  `Convex.not_uniformContinuousOn_boundaryCrossing_planarUpperHalfPlane`,
  `Convex.planarOpenBox`, `Convex.not_isWellContained_planarOpenBox_self`,
  `Convex.not_uniformContinuousOn_boundaryCrossing_planarOpenBox`:
  planar counterexamples showing sharpness of boundedness of $C$ and well-containedness of $K$ in
  $C$.

## Source correspondence

- `Boundary_crossing_final_251026.tex` (`arXiv:2610.34039v1`):
  -  (Lemma 5): `Convex.ball_combo_mem_subset_inter_ball`,
    `Convex.ball_extrapolated_subset_metricCompl_inter_ball`,
    `Convex.ball_combo_subset_inter_and_metricCompl_inter`.
  -  (Theorem 2): `Convex.norm_boundaryCrossing_sub_lt_three_mul`,
    `Convex.uniformContinuousOn_boundaryCrossing`,
    `Convex.surjOn_and_uniformContinuousOn_boundaryCrossing`,
    `Convex.boundaryCrossingRestrict`,
    `Convex.uniformContinuous_boundaryCrossingRestrict`.
  -  (Corollary 6): `Convex.uniformContinuousOn_boundaryCrossing_right`.

## Formalization Notes

None.
-/

public section

open Bornology Set
open scoped Topology

namespace Convex

/-! ### Ray-Ball Inclusions Near the Boundary and Quantitative Uniform Continuity -/

section UniformContinuity

variable {X : Type*} [NormedAddCommGroup X]

private theorem norm_le_of_mem_frontier_of_subset_ball {C : Set X} {ζ : X} (hζ : ζ ∈ frontier C)
    {R : ℝ} (hC_sub : C ⊆ Metric.ball 0 R) : ‖ζ‖ ≤ R := by
  have hcl : closure C ⊆ Metric.closedBall 0 R :=
    Metric.isClosed_closedBall.closure_subset_iff.mpr (hC_sub.trans Metric.ball_subset_closedBall)
  simpa only [Metric.mem_closedBall, dist_zero_right] using hcl hζ.1

variable [NormedSpace ℝ X]

/-- Interior ray-ball inclusion near a boundary point: if `C` is open and convex, `ξ ∈ C`,
`ζ ∈ frontier C`, `0 < ε < r < R`, and `B(ξ, r) ⊆ C ⊆ B(0, R)`, then
`B((ε / R) • ξ + (1 - ε / R) • ζ, ε * r / R) ⊆ C ∩ B(ζ, 3 * ε)`. -/
theorem ball_combo_mem_subset_inter_ball {C : Set X} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    {ξ ζ : X} (hξ : ξ ∈ C) (hζ : ζ ∈ frontier C) {ε r R : ℝ} (hε : 0 < ε) (hεr : ε < r)
    (hrR : r < R) (hball_sub : Metric.ball ξ r ⊆ C) (hC_sub : C ⊆ Metric.ball 0 R) :
    Metric.ball ((ε / R) • ξ + (1 - ε / R) • ζ) (ε * r / R) ⊆
      C ∩ Metric.ball ζ (3 * ε) := by
  have hεR_lt : ε < R := hεr.trans hrR
  have hR_pos : 0 < R := hε.trans hεR_lt
  have hε_div_R_pos : 0 < ε / R := div_pos hε hR_pos
  have hξ_norm : ‖ξ‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hC_sub hξ
  have hζ_norm : ‖ζ‖ ≤ R := norm_le_of_mem_frontier_of_subset_ball hζ hC_sub
  intro x hx
  have hx_norm : ‖x - ((ε / R) • ξ + (1 - ε / R) • ζ)‖ < ε * r / R := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  refine ⟨?_, ?_⟩
  · set y : X := (R / ε) • (x - (1 - ε / R) • ζ)
    have hy_sub : y - ξ = (R / ε) • (x - ((ε / R) • ξ + (1 - ε / R) • ζ)) := by
      have h_cancel : R / ε * (ε / R) = 1 := by field_simp [hε.ne', hR_pos.ne']
      calc
        y - ξ = (R / ε) • (x - (1 - ε / R) • ζ) - (R / ε * (ε / R)) • ξ := by
          rw [h_cancel, one_smul]
        _ = (R / ε) • (x - ((ε / R) • ξ + (1 - ε / R) • ζ)) := by
          rw [← smul_smul, ← smul_sub, sub_sub]
          congr 1
          abel
    have hy_ball : y ∈ Metric.ball ξ r := by
      rw [Metric.mem_ball, dist_eq_norm, hy_sub, norm_smul,
        Real.norm_of_nonneg (div_pos hR_pos hε).le]
      have hprod : R / ε * (ε * r / R) = r := by field_simp [hε.ne', hR_pos.ne']
      calc
        R / ε * ‖x - ((ε / R) • ξ + (1 - ε / R) • ζ)‖
            < R / ε * (ε * r / R) := mul_lt_mul_of_pos_left hx_norm (div_pos hR_pos hε)
        _ = r := hprod
    have hy_int : y ∈ interior C := hC_open.interior_eq.symm ▸ hball_sub hy_ball
    have hb_nonneg : 0 ≤ 1 - ε / R := sub_nonneg.mpr ((div_lt_one hR_pos).mpr hεR_lt).le
    have h_combo := hC_conv.combo_interior_closure_mem_interior hy_int hζ.1
      hε_div_R_pos hb_nonneg (add_sub_cancel _ _)
    have hx_eq : (ε / R) • y + (1 - ε / R) • ζ = x := by
      dsimp only [y]
      rw [smul_smul]
      have h_cancel : ε / R * (R / ε) = 1 := by field_simp [hε.ne', hR_pos.ne']
      rw [h_cancel, one_smul, sub_add_cancel]
    exact interior_subset (hx_eq ▸ h_combo)
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdecomp :
        x - ζ =
          (x - ((ε / R) • ξ + (1 - ε / R) • ζ)) + ((ε / R) • ξ - (ε / R) • ζ) := by
      module
    have htri :
        ‖x - ζ‖ ≤
          ‖x - ((ε / R) • ξ + (1 - ε / R) • ζ)‖ + (ε / R) * ‖ξ‖ + (ε / R) * ‖ζ‖ := by
      calc
        ‖x - ζ‖
            ≤ ‖x - ((ε / R) • ξ + (1 - ε / R) • ζ)‖ + ‖(ε / R) • ξ - (ε / R) • ζ‖ := by
              rw [hdecomp]
              exact norm_add_le _ _
        _ ≤ ‖x - ((ε / R) • ξ + (1 - ε / R) • ζ)‖ + (‖(ε / R) • ξ‖ + ‖(ε / R) • ζ‖) :=
              add_le_add_right (norm_sub_le _ _) _
        _ = ‖x - ((ε / R) • ξ + (1 - ε / R) • ζ)‖ + (ε / R) * ‖ξ‖ + (ε / R) * ‖ζ‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hε_div_R_pos.le, add_assoc]
    have h1 : ε * r / R < ε := (div_lt_iff₀ hR_pos).mpr (mul_lt_mul_of_pos_left hrR hε)
    have h2 : ε / R * ‖ξ‖ < ε :=
      (mul_lt_mul_of_pos_left hξ_norm hε_div_R_pos).trans_eq (div_mul_cancel₀ ε hR_pos.ne')
    have h3 : ε / R * ‖ζ‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left hζ_norm hε_div_R_pos.le).trans_eq (div_mul_cancel₀ ε hR_pos.ne')
    linarith

/-- Exterior ray-ball inclusion near a boundary point: if `C` is open and convex, `ξ ∈ C`,
`ζ ∈ frontier C`, `0 < ε < r < R`, and `B(ξ, r) ⊆ C ⊆ B(0, R)`, then
`B(-(ε / R) • ξ + (1 + ε / R) • ζ, ε * r / R) ⊆ Metric.metricCompl C ∩ B(ζ, 3 * ε)`. -/
theorem ball_extrapolated_subset_metricCompl_inter_ball {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) {ξ ζ : X} (hξ : ξ ∈ C) (hζ : ζ ∈ frontier C) {ε r R : ℝ}
    (hε : 0 < ε) (hεr : ε < r) (hrR : r < R) (hball_sub : Metric.ball ξ r ⊆ C)
    (hC_sub : C ⊆ Metric.ball 0 R) :
    Metric.ball (-(ε / R) • ξ + (1 + ε / R) • ζ) (ε * r / R) ⊆
      Metric.metricCompl C ∩ Metric.ball ζ (3 * ε) := by
  have hεR_lt : ε < R := hεr.trans hrR
  have hR_pos : 0 < R := hε.trans hεR_lt
  have hε_div_R_pos : 0 < ε / R := div_pos hε hR_pos
  have hξ_norm : ‖ξ‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hC_sub hξ
  have hζ_norm : ‖ζ‖ ≤ R := norm_le_of_mem_frontier_of_subset_ball hζ hC_sub
  have h_disj_C :
      Metric.ball (-(ε / R) • ξ + (1 + ε / R) • ζ) (ε * r / R) ⊆ Cᶜ := by
    intro x hx hxC
    have hx_norm : ‖(-(ε / R) • ξ + (1 + ε / R) • ζ) - x‖ < ε * r / R := by
      rw [norm_sub_rev]
      simpa only [Metric.mem_ball, dist_eq_norm] using hx
    set y : X := (R / ε) • ((1 + ε / R) • ζ - x)
    have hy_sub : y - ξ = (R / ε) • ((-(ε / R) • ξ + (1 + ε / R) • ζ) - x) := by
      have h_cancel : R / ε * (ε / R) = 1 := by field_simp [hε.ne', hR_pos.ne']
      calc
        y - ξ = (R / ε) • ((1 + ε / R) • ζ - x) - (R / ε * (ε / R)) • ξ := by
          rw [h_cancel, one_smul]
        _ = (R / ε) • ((-(ε / R) • ξ + (1 + ε / R) • ζ) - x) := by
          rw [← smul_smul, ← smul_sub]
          congr 1
          module
    have hy_ball : y ∈ Metric.ball ξ r := by
      rw [Metric.mem_ball, dist_eq_norm, hy_sub, norm_smul,
        Real.norm_of_nonneg (div_pos hR_pos hε).le]
      have hprod : R / ε * (ε * r / R) = r := by field_simp [hε.ne', hR_pos.ne']
      calc
        R / ε * ‖(-(ε / R) • ξ + (1 + ε / R) • ζ) - x‖
            < R / ε * (ε * r / R) := mul_lt_mul_of_pos_left hx_norm (div_pos hR_pos hε)
        _ = r := hprod
    have hyC : y ∈ C := hball_sub hy_ball
    have hden_pos : 0 < 1 + ε / R := by linarith
    have ha : 0 ≤ (ε / R) / (1 + ε / R) := div_nonneg hε_div_R_pos.le hden_pos.le
    have hb : 0 ≤ 1 / (1 + ε / R) := div_nonneg zero_le_one hden_pos.le
    have hab : (ε / R) / (1 + ε / R) + 1 / (1 + ε / R) = 1 := by
      rw [← add_div, add_comm, div_self hden_pos.ne']
    have hζ_mem_C := hC_conv hyC hxC ha hb hab
    have hζ_eq : ((ε / R) / (1 + ε / R)) • y + (1 / (1 + ε / R)) • x = ζ := by
      dsimp only [y]
      rw [smul_smul]
      have h_mul : (ε / R) / (1 + ε / R) * (R / ε) = 1 / (1 + ε / R) := by
        field_simp [hε.ne', hR_pos.ne', hden_pos.ne']
      rw [h_mul, smul_sub, smul_smul, one_div_mul_cancel hden_pos.ne', one_smul, sub_add_cancel]
    rw [hζ_eq] at hζ_mem_C
    exact hζ.2 (hC_open.interior_eq.symm ▸ hζ_mem_C)
  have h_sub_mC :
      Metric.ball (-(ε / R) • ξ + (1 + ε / R) • ζ) (ε * r / R) ⊆ Metric.metricCompl C :=
    Metric.ball_subset_metricCompl_of_subset_compl h_disj_C
  intro x hx
  refine ⟨h_sub_mC hx, ?_⟩
  have hx_norm : ‖x - (-(ε / R) • ξ + (1 + ε / R) • ζ)‖ < ε * r / R := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  rw [Metric.mem_ball, dist_eq_norm]
  have hdecomp :
      x - ζ =
        (x - (-(ε / R) • ξ + (1 + ε / R) • ζ)) + ((ε / R) • ζ - (ε / R) • ξ) := by
    module
  have htri :
      ‖x - ζ‖ ≤
        ‖x - (-(ε / R) • ξ + (1 + ε / R) • ζ)‖ + (ε / R) * ‖ζ‖ + (ε / R) * ‖ξ‖ := by
    calc
      ‖x - ζ‖
          ≤ ‖x - (-(ε / R) • ξ + (1 + ε / R) • ζ)‖ + ‖(ε / R) • ζ - (ε / R) • ξ‖ := by
            rw [hdecomp]
            exact norm_add_le _ _
      _ ≤ ‖x - (-(ε / R) • ξ + (1 + ε / R) • ζ)‖ + (‖(ε / R) • ζ‖ + ‖(ε / R) • ξ‖) :=
            add_le_add_right (norm_sub_le _ _) _
      _ = ‖x - (-(ε / R) • ξ + (1 + ε / R) • ζ)‖ + (ε / R) * ‖ζ‖ + (ε / R) * ‖ξ‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hε_div_R_pos.le, add_assoc]
  have h1 : ε * r / R < ε := (div_lt_iff₀ hR_pos).mpr (mul_lt_mul_of_pos_left hrR hε)
  have h2 : ε / R * ‖ξ‖ < ε :=
    (mul_lt_mul_of_pos_left hξ_norm hε_div_R_pos).trans_eq (div_mul_cancel₀ ε hR_pos.ne')
  have h3 : ε / R * ‖ζ‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left hζ_norm hε_div_R_pos.le).trans_eq (div_mul_cancel₀ ε hR_pos.ne')
  linarith

/-- Paired interior and exterior ray-ball inclusions near a boundary point `ζ ∈ frontier C` along
the ray through `ξ ∈ C` when `0 < ε < r < R` and `B(ξ, r) ⊆ C ⊆ B(0, R)`. -/
theorem ball_combo_subset_inter_and_metricCompl_inter {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) {ξ ζ : X} (hξ : ξ ∈ C) (hζ : ζ ∈ frontier C) {ε r R : ℝ}
    (hε : 0 < ε) (hεr : ε < r) (hrR : r < R) (hball_sub : Metric.ball ξ r ⊆ C)
    (hC_sub : C ⊆ Metric.ball 0 R) :
    Metric.ball ((ε / R) • ξ + (1 - ε / R) • ζ) (ε * r / R) ⊆ C ∩ Metric.ball ζ (3 * ε) ∧
      Metric.ball (-(ε / R) • ξ + (1 + ε / R) • ζ) (ε * r / R) ⊆
        Metric.metricCompl C ∩ Metric.ball ζ (3 * ε) :=
  ⟨ball_combo_mem_subset_inter_ball hC_open hC_conv hξ hζ hε hεr hrR hball_sub hC_sub,
    ball_extrapolated_subset_metricCompl_inter_ball
      hC_open hC_conv hξ hζ hε hεr hrR hball_sub hC_sub⟩

/-- Quantitative modulus estimate for `Convex.boundaryCrossing`: if `C` is open and convex with
`C ⊆ B(0, R)`, `0 < ε < r < R`, `B(ξ, r) ⊆ C`, `ξ' ∈ C`, `z, z' ∈ Metric.metricCompl C`,
`‖ξ - ξ'‖ < ε * r / (5 * R)`, and `‖z - z'‖ < ε * r / (5 * R)`, then
`‖boundaryCrossing C ξ' z' - boundaryCrossing C ξ z‖ < 3 * ε`. -/
theorem norm_boundaryCrossing_sub_lt_three_mul {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) {ε r R : ℝ} (hε : 0 < ε) (hεr : ε < r) (hrR : r < R)
    (hC_sub : C ⊆ Metric.ball 0 R) {ξ ξ' z z' : X} (hball_ξ : Metric.ball ξ r ⊆ C)
    (hξ' : ξ' ∈ C) (hz : z ∈ Metric.metricCompl C) (hz' : z' ∈ Metric.metricCompl C)
    (hξ_dist : ‖ξ - ξ'‖ < ε * r / (5 * R)) (hz_dist : ‖z - z'‖ < ε * r / (5 * R)) :
    ‖boundaryCrossing C ξ' z' - boundaryCrossing C ξ z‖ < 3 * ε := by
  have hr_pos : 0 < r := hε.trans hεr
  have hR_pos : 0 < R := hr_pos.trans hrR
  have hξ : ξ ∈ C := hball_ξ (Metric.mem_ball_self hr_pos)
  set γ := boundaryCrossingTime C ξ z
  set ζ := boundaryCrossing C ξ z
  obtain ⟨hγ0, hγ1⟩ := boundaryCrossingTime_mem_Ioo hC_open hξ hz
  have hζ : ζ ∈ frontier C := boundaryCrossing_mem_frontier hC_open hξ hz
  obtain ⟨h_in_ball, h_out_ball⟩ := ball_combo_subset_inter_and_metricCompl_inter
    hC_open hC_conv hξ hζ hε hεr hrR hball_ξ hC_sub
  have hεR_pos : 0 < ε / R := div_pos hε hR_pos
  have hεR_lt_one : ε / R < 1 := (div_lt_one hR_pos).mpr (hεr.trans hrR)
  have hδ_pos : 0 < ε * r / R := div_pos (mul_pos hε hr_pos) hR_pos
  have hξ'_dist : ‖ξ' - ξ‖ < ε * r / (5 * R) := norm_sub_rev ξ' ξ ▸ hξ_dist
  have hz'_dist : ‖z' - z‖ < ε * r / (5 * R) := norm_sub_rev z' z ▸ hz_dist
  set s : ℝ := ε / R + (1 - ε / R) * γ
  have hs_pos : 0 < s := by
    have : 0 < (1 - ε / R) * γ := mul_pos (sub_pos.mpr hεR_lt_one) hγ0
    dsimp only [s]
    linarith
  have hs_lt_one : s < 1 := by
    have : 1 - s = (1 - ε / R) * (1 - γ) := by dsimp only [s]; ring
    have hpos : 0 < (1 - ε / R) * (1 - γ) := mul_pos (sub_pos.mpr hεR_lt_one) (sub_pos.mpr hγ1)
    linarith
  have hs_diff :
      (s • ξ' + (1 - s) • z') - ((ε / R) • ξ + (1 - ε / R) • ζ) =
        s • (ξ' - ξ) + (1 - s) • (z' - z) := by
    dsimp only [ζ]
    rw [boundaryCrossing_def]
    dsimp only [s]
    module
  have hs_mem_ball :
      s • ξ' + (1 - s) • z' ∈ Metric.ball ((ε / R) • ξ + (1 - ε / R) • ζ) (ε * r / R) := by
    rw [Metric.mem_ball, dist_eq_norm, hs_diff]
    calc
      ‖s • (ξ' - ξ) + (1 - s) • (z' - z)‖
          ≤ ‖s • (ξ' - ξ)‖ + ‖(1 - s) • (z' - z)‖ := norm_add_le _ _
      _ = s * ‖ξ' - ξ‖ + (1 - s) * ‖z' - z‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs_pos.le,
              Real.norm_of_nonneg (sub_pos.mpr hs_lt_one).le]
      _ ≤ 1 * ‖ξ' - ξ‖ + 1 * ‖z' - z‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hs_lt_one.le (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      _ < ε * r / (5 * R) + ε * r / (5 * R) := by linarith
      _ < ε * r / R := by
            have h5 : ε * r / (5 * R) = (1 / 5) * (ε * r / R) := by ring
            linarith
  obtain ⟨hb', hs_3ε⟩ := h_in_ball hs_mem_ball
  set t : ℝ := -(ε / R) + (1 + ε / R) * γ
  have ht_lt_γ : t < γ := by
    have : γ - t = (1 - γ) * (ε / R) := by dsimp only [t]; ring
    have hpos : 0 < (1 - γ) * (ε / R) := mul_pos (sub_pos.mpr hγ1) hεR_pos
    linarith
  have hts : t < s := by
    have : s - γ = (1 - γ) * (ε / R) := by dsimp only [s]; ring
    have hpos : 0 < (1 - γ) * (ε / R) := mul_pos (sub_pos.mpr hγ1) hεR_pos
    linarith
  have ht_abs_le : |t| ≤ 1 := by
    rw [abs_le]
    have hgt : -1 < t := by
      have : 0 < (1 + ε / R) * γ := mul_pos (by linarith) hγ0
      dsimp only [t]
      linarith
    exact ⟨hgt.le, (ht_lt_γ.trans hγ1).le⟩
  have h1t_pos : 0 < 1 - t := by linarith
  have h1t_le : 1 - t ≤ 2 := by
    have h1 : 1 - t = (1 + ε / R) * (1 - γ) := by dsimp only [t]; ring
    have h2 : (1 + ε / R) * (1 - γ) ≤ 2 * 1 :=
      mul_le_mul (by linarith) (by linarith) (sub_pos.mpr hγ1).le zero_le_two
    linarith
  have ht_diff :
      (t • ξ' + (1 - t) • z') - (-(ε / R) • ξ + (1 + ε / R) • ζ) =
        t • (ξ' - ξ) + (1 - t) • (z' - z) := by
    dsimp only [ζ]
    rw [boundaryCrossing_def]
    dsimp only [t]
    module
  have ht_mem_ball :
      t • ξ' + (1 - t) • z' ∈ Metric.ball (-(ε / R) • ξ + (1 + ε / R) • ζ) (ε * r / R) := by
    rw [Metric.mem_ball, dist_eq_norm, ht_diff]
    calc
      ‖t • (ξ' - ξ) + (1 - t) • (z' - z)‖
          ≤ ‖t • (ξ' - ξ)‖ + ‖(1 - t) • (z' - z)‖ := norm_add_le _ _
      _ = |t| * ‖ξ' - ξ‖ + (1 - t) * ‖z' - z‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg h1t_pos.le]
      _ ≤ 1 * ‖ξ' - ξ‖ + 2 * ‖z' - z‖ :=
            add_le_add (mul_le_mul_of_nonneg_right ht_abs_le (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h1t_le (norm_nonneg _))
      _ < ε * r / (5 * R) + 2 * (ε * r / (5 * R)) := by linarith
      _ < ε * r / R := by
            have h5 : ε * r / (5 * R) = (1 / 5) * (ε * r / R) := by ring
            linarith
  obtain ⟨ha', ht_3ε⟩ := h_out_ball ht_mem_ball
  obtain ⟨ht_lt_γ', hγ'_lt_s⟩ := lt_boundaryCrossingTime_and_lt_of_combo_mem
    hC_open hC_conv hξ' hz' hts hs_lt_one.le ha' hb'
  set γ' := boundaryCrossingTime C ξ' z'
  have hst_pos : 0 < s - t := sub_pos.mpr hts
  have hu : 0 ≤ (s - γ') / (s - t) := div_nonneg (sub_pos.mpr hγ'_lt_s).le hst_pos.le
  have hv : 0 ≤ (γ' - t) / (s - t) := div_nonneg (sub_pos.mpr ht_lt_γ').le hst_pos.le
  have huv : (s - γ') / (s - t) + (γ' - t) / (s - t) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self hst_pos.ne']
  have h_conv_mem := (convex_ball ζ (3 * ε)) ht_3ε hs_3ε hu hv huv
  have h_combo_eq :
      ((s - γ') / (s - t)) • (t • ξ' + (1 - t) • z') +
        ((γ' - t) / (s - t)) • (s • ξ' + (1 - s) • z') =
        boundaryCrossing C ξ' z' := by
    rw [boundaryCrossing_def, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have h_add :
        ∀ a b c d : X, (a + b) + (c + d) = (a + c) + (b + d) := fun _ _ _ _ ↦ by abel
    rw [h_add, ← add_smul, ← add_smul]
    congr 1
    · congr 1
      field_simp [hst_pos.ne']
      ring
    · congr 1
      field_simp [hst_pos.ne']
      ring
  rw [h_combo_eq, Metric.mem_ball, dist_eq_norm] at h_conv_mem
  exact h_conv_mem

/-- For any metrically bounded open convex subset `C` of a real normed space and any subset `K`
well contained in `C` (`Metric.IsWellContained K C`), the boundary crossing map `boundaryCrossing C`
is uniformly continuous on `K ×ˢ Metric.metricCompl C`. -/
theorem uniformContinuousOn_boundaryCrossing {C K : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C) (hKC : Metric.IsWellContained K C) :
    UniformContinuousOn (Function.uncurry (boundaryCrossing C)) (K ×ˢ Metric.metricCompl C) := by
  obtain ⟨r, hr_pos, hr_balls⟩ := Metric.isWellContained_iff_exists_forall_ball_subset.mp hKC
  obtain ⟨R₀, hR₀⟩ := hC_bdd.subset_ball (0 : X)
  set R : ℝ := max R₀ (r + 1)
  have hrR : r < R := (lt_add_one r).trans_le (le_max_right R₀ (r + 1))
  have hR_pos : 0 < R := hr_pos.trans hrR
  have hC_sub : C ⊆ Metric.ball 0 R := hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  rw [Metric.uniformContinuousOn_iff]
  intro η hη
  set ε : ℝ := min (η / 6) (r / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (half_pos hr_pos)
  have hεr : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  have h3ε_lt : 3 * ε < η := by
    have : ε ≤ η / 6 := min_le_left _ _
    linarith
  refine ⟨ε * r / (5 * R), div_pos (mul_pos hε_pos hr_pos) (by positivity), ?_⟩
  rintro ⟨ξ, z⟩ ⟨hξK, hz⟩ ⟨ξ', z'⟩ ⟨hξ'K, hz'⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hξ_norm : ‖ξ - ξ'‖ < ε * r / (5 * R) := dist_eq_norm ξ ξ' ▸ hdist.1
  have hz_norm : ‖z - z'‖ < ε * r / (5 * R) := dist_eq_norm z z' ▸ hdist.2
  have hlt := norm_boundaryCrossing_sub_lt_three_mul hC_open hC_conv hε_pos hεr hrR hC_sub
    (hr_balls ξ hξK) (hKC.subset hξ'K) hz hz' hξ_norm hz_norm
  dsimp only [Function.uncurry]
  rw [dist_comm, dist_eq_norm]
  exact hlt.trans h3ε_lt

/-- Combined global mapping, surjectivity onto `frontier C`, and uniform continuity of
`Convex.boundaryCrossing` on `K ×ˢ Metric.metricCompl C` for every well-contained subset
`K ⊆ C` (`Metric.IsWellContained K C`) of a bounded open convex subset `C`. -/
theorem surjOn_and_uniformContinuousOn_boundaryCrossing {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C) :
    Set.MapsTo (Function.uncurry (boundaryCrossing C))
        (C ×ˢ Metric.metricCompl C) (frontier C) ∧
      Set.SurjOn (Function.uncurry (boundaryCrossing C))
        (C ×ˢ Metric.metricCompl C) (frontier C) ∧
      ∀ K : Set X, Metric.IsWellContained K C →
        UniformContinuousOn (Function.uncurry (boundaryCrossing C))
          (K ×ˢ Metric.metricCompl C) :=
  ⟨mapsTo_boundaryCrossing hC_open,
    surjOn_boundaryCrossing hC_open hC_conv,
    fun _ hKC ↦ uniformContinuousOn_boundaryCrossing hC_open hC_conv hC_bdd hKC⟩

/-- Bundled subtype restriction of `Convex.boundaryCrossing C` to a map
`↥(K ×ˢ Metric.metricCompl C) → ↥(frontier C)` when `C` is open and `K ⊆ C`. -/
noncomputable def boundaryCrossingRestrict {C K : Set X} (hC_open : IsOpen C) (hKC_sub : K ⊆ C)
    (p : ↥(K ×ˢ Metric.metricCompl C)) : ↥(frontier C) :=
  ⟨boundaryCrossing C p.1.1 p.1.2, boundaryCrossing_mem_frontier hC_open (hKC_sub p.2.1) p.2.2⟩

/-- Equational unfolding of `Convex.boundaryCrossingRestrict`. -/
theorem boundaryCrossingRestrict_def {C K : Set X} (hC_open : IsOpen C) (hKC_sub : K ⊆ C)
    (p : ↥(K ×ˢ Metric.metricCompl C)) :
    boundaryCrossingRestrict hC_open hKC_sub p =
      ⟨boundaryCrossing C p.1.1 p.1.2,
        boundaryCrossing_mem_frontier hC_open (hKC_sub p.2.1) p.2.2⟩ := by
  rfl

/-- Coercion to the ambient space of `Convex.boundaryCrossingRestrict`. -/
@[simp, grind =]
theorem coe_boundaryCrossingRestrict_apply {C K : Set X} (hC_open : IsOpen C) (hKC_sub : K ⊆ C)
    (p : ↥(K ×ˢ Metric.metricCompl C)) :
    (boundaryCrossingRestrict hC_open hKC_sub p : X) = boundaryCrossing C p.1.1 p.1.2 := by
  rfl

/-- Uniform continuity of the bundled subtype map `Convex.boundaryCrossingRestrict` when `C` is
open, convex, and bounded and `K` is well contained in `C`. -/
theorem uniformContinuous_boundaryCrossingRestrict {C K : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C) (hKC : Metric.IsWellContained K C) :
    UniformContinuous (boundaryCrossingRestrict hC_open hKC.subset) := by
  have huc := uniformContinuousOn_boundaryCrossing hC_open hC_conv hC_bdd hKC
  rw [uniformContinuousOn_iff_restrict] at huc
  exact huc.subtype_mk _

/-- Right-argument uniform continuity: for any bounded open convex subset `C` of a real normed
space and any fixed interior point `ξ ∈ C`, the mapping `z ↦ boundaryCrossing C ξ z` is uniformly
continuous on `Metric.metricCompl C`. -/
theorem uniformContinuousOn_boundaryCrossing_right {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) (hC_bdd : Bornology.IsBounded C) {ξ : X} (hξ : ξ ∈ C) :
    UniformContinuousOn (boundaryCrossing C ξ) (Metric.metricCompl C) := by
  have h_sing : Metric.IsWellContained ({ξ} : Set X) C :=
    (hC_open.singleton_isWellContained_iff).mpr hξ
  have h_prod := uniformContinuousOn_boundaryCrossing hC_open hC_conv hC_bdd h_sing
  have h_emb : UniformContinuousOn (fun z : X ↦ (ξ, z)) (Metric.metricCompl C) :=
    (uniformContinuous_const.prodMk uniformContinuous_id).uniformContinuousOn
  have h_maps : Set.MapsTo (fun z : X ↦ (ξ, z))
      (Metric.metricCompl C) (({ξ} : Set X) ×ˢ Metric.metricCompl C) :=
    fun _ hz ↦ ⟨mem_singleton ξ, hz⟩
  exact h_prod.comp h_emb h_maps

end UniformContinuity

/-! ### Infinite-Dimensional Hilbert Witness in `ℓ²(ℕ, ℝ)` -/

section HilbertWitness

/-- The open ball `B(0, 2)` in the infinite-dimensional real Hilbert sequence space
`ℓ²(ℕ, ℝ) = lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def ell2OpenBallTwo : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Metric.ball 0 2

/-- Equational unfolding of `Convex.ell2OpenBallTwo`. -/
theorem ell2OpenBallTwo_def :
    ell2OpenBallTwo = Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 2 := by rfl

/-- Membership characterization for `Convex.ell2OpenBallTwo`. -/
@[simp, grind =]
theorem mem_ell2OpenBallTwo_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} : x ∈ ell2OpenBallTwo ↔ ‖x‖ < 2 := by
  rw [ell2OpenBallTwo_def, Metric.mem_ball, dist_zero_right]

/-- The closed unit ball `closedBall 0 1` in `ℓ²(ℕ, ℝ)`, serving as an infinite-dimensional
non-compact subset well contained in `ell2OpenBallTwo`. -/
noncomputable def ell2ClosedUnitBall : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Metric.closedBall 0 1

/-- Equational unfolding of `Convex.ell2ClosedUnitBall`. -/
theorem ell2ClosedUnitBall_def :
    ell2ClosedUnitBall = Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by rfl

/-- Membership characterization for `Convex.ell2ClosedUnitBall`. -/
@[simp, grind =]
theorem mem_ell2ClosedUnitBall_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ ell2ClosedUnitBall ↔ ‖x‖ ≤ 1 := by
  rw [ell2ClosedUnitBall_def, Metric.mem_closedBall, dist_zero_right]

/-- Joint intended-domain inhabitation on the infinite-dimensional Banach space `ℓ²(ℕ, ℝ)`:
`ell2OpenBallTwo` is nonempty, bounded, open, convex, has nonempty metric complement, and satisfies
`Dense (ell2OpenBallTwo ∪ Metric.metricCompl ell2OpenBallTwo)`, while `ell2ClosedUnitBall` is
well contained in `ell2OpenBallTwo`, is not compact, and carries a uniformly continuous boundary
crossing map on `ell2ClosedUnitBall ×ˢ Metric.metricCompl ell2OpenBallTwo`. -/
theorem uniformContinuousOn_boundaryCrossing_ell2 :
    ell2OpenBallTwo.Nonempty ∧ Bornology.IsBounded ell2OpenBallTwo ∧
      IsOpen ell2OpenBallTwo ∧ Convex ℝ ell2OpenBallTwo ∧
      (Metric.metricCompl ell2OpenBallTwo).Nonempty ∧
      Dense (ell2OpenBallTwo ∪ Metric.metricCompl ell2OpenBallTwo) ∧
      Metric.IsWellContained ell2ClosedUnitBall ell2OpenBallTwo ∧
      ¬ IsCompact ell2ClosedUnitBall ∧
      UniformContinuousOn (Function.uncurry (boundaryCrossing ell2OpenBallTwo))
        (ell2ClosedUnitBall ×ˢ Metric.metricCompl ell2OpenBallTwo) := by
  have h_open : IsOpen ell2OpenBallTwo := ell2OpenBallTwo_def ▸ Metric.isOpen_ball
  have h_conv : Convex ℝ ell2OpenBallTwo := ell2OpenBallTwo_def ▸ convex_ball 0 2
  have h_bdd : Bornology.IsBounded ell2OpenBallTwo := ell2OpenBallTwo_def ▸ Metric.isBounded_ball
  have h_wc : Metric.IsWellContained ell2ClosedUnitBall ell2OpenBallTwo :=
    ell2ClosedUnitBall_def ▸ ell2OpenBallTwo_def ▸
      Metric.closedBall_zero_one_isWellContained_ball_two_lp_two
  have h_mC : lp.single 2 0 (4 : ℝ) ∈ Metric.metricCompl ell2OpenBallTwo := by
    rw [Metric.mem_metricCompl_iff_norm]
    refine ⟨2, zero_lt_two, fun y hy ↦ ?_⟩
    have hy_norm : ‖y‖ < 2 := mem_ell2OpenBallTwo_iff.mp hy
    have h4_norm : ‖(lp.single 2 0 (4 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 4 := by simp
    linarith [norm_sub_norm_le (lp.single 2 0 (4 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) y]
  refine ⟨⟨0, by simp⟩, h_bdd, h_open, h_conv, ⟨_, h_mC⟩, Metric.dense_union_metricCompl _, h_wc,
    ell2ClosedUnitBall_def ▸ Metric.not_isCompact_closedBall_zero_one_lp_two,
    uniformContinuousOn_boundaryCrossing h_open h_conv h_bdd h_wc⟩

/-- Exact evaluation of `Convex.boundaryCrossingTime` in `ℓ²(ℕ, ℝ)` on `B(0, 2)` from `0` to
`4 e₀`. -/
theorem boundaryCrossingTime_ell2OpenBallTwo_zero_single :
    boundaryCrossingTime ell2OpenBallTwo 0 (lp.single 2 0 (4 : ℝ)) = 1 / 2 := by
  symm
  have h_open : IsOpen ell2OpenBallTwo := ell2OpenBallTwo_def ▸ Metric.isOpen_ball
  have h_conv : Convex ℝ ell2OpenBallTwo := ell2OpenBallTwo_def ▸ convex_ball 0 2
  apply eq_boundaryCrossingTime_of_combo_mem_frontier h_open h_conv (by simp)
    ⟨by norm_num, by norm_num⟩
  have h_pt : (1 / 2 : ℝ) • (0 : lp (fun _ : ℕ ↦ ℝ) 2) +
      (1 - 1 / 2 : ℝ) • (lp.single 2 0 (4 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) = lp.single 2 0 (2 : ℝ) := by
    rw [smul_zero, zero_add, ← lp.single_smul]; norm_num
  rw [h_pt]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    set c : ℝ := max (2 - ε / 2) 0
    have hc_lt : c < 2 := max_lt (by linarith) zero_lt_two
    have hc_nonneg : 0 ≤ c := le_max_right _ _
    refine ⟨lp.single 2 0 c, ?_, ?_⟩
    · have hc_norm : ‖(lp.single 2 0 c : lp (fun _ : ℕ ↦ ℝ) 2)‖ = c := by
        simp [abs_of_nonneg hc_nonneg]
      rw [mem_ell2OpenBallTwo_iff, hc_norm]
      exact hc_lt
    · set d : ℝ := 2 - c
      have hd_nonneg : 0 ≤ d := sub_nonneg.mpr hc_lt.le
      have hsub_norm : ‖(lp.single 2 0 d : lp (fun _ : ℕ ↦ ℝ) 2)‖ = d := by
        simp [abs_of_nonneg hd_nonneg]
      rw [dist_eq_norm, ← lp.single_sub, show 2 - c = d from rfl, hsub_norm]
      dsimp only [d]
      linarith [le_max_left (2 - ε / 2) 0]
  · have h2_norm : ‖(lp.single 2 0 (2 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 2 := by simp
    rw [h_open.interior_eq, mem_ell2OpenBallTwo_iff, h2_norm]
    norm_num

/-- Exact evaluation of `Convex.boundaryCrossing` in `ℓ²(ℕ, ℝ)` on `B(0, 2)` from `0` to `4 e₀`:
the segment hits the sphere at `2 e₀`. -/
theorem boundaryCrossing_ell2OpenBallTwo_zero_single :
    boundaryCrossing ell2OpenBallTwo 0 (lp.single 2 0 (4 : ℝ)) = lp.single 2 0 (2 : ℝ) := by
  rw [boundaryCrossing_def, boundaryCrossingTime_ell2OpenBallTwo_zero_single, smul_zero, zero_add,
    ← lp.single_smul]
  norm_num

end HilbertWitness

/-! ### Planar Sharpness Counterexamples in `ℝ²` -/

section PlanarSharpness

private theorem abs_coord_le_norm_two (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  fin_cases i
  · exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · exact (Real.sqrt_sq (abs_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

private theorem ext_two {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem norm_toLp_two_eq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- The open upper half-plane `{(x₁, x₂) ∈ ℝ² | 0 < x₂}` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarUpperHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1}

/-- Equational unfolding of `Convex.planarUpperHalfPlane`. -/
theorem planarUpperHalfPlane_def :
    planarUpperHalfPlane = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 1} := by rfl

/-- Membership characterization for `Convex.planarUpperHalfPlane`. -/
@[simp, grind =]
theorem mem_planarUpperHalfPlane_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarUpperHalfPlane ↔ 0 < x 1 := by rfl

/-- Canonical interior basepoint `(0, 1)` of `Convex.planarUpperHalfPlane`. -/
def planarUpperHalfPlaneBasepoint : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Equational unfolding of `Convex.planarUpperHalfPlaneBasepoint`. -/
theorem planarUpperHalfPlaneBasepoint_def :
    planarUpperHalfPlaneBasepoint = WithLp.toLp 2 ![0, 1] := by rfl

/-- First coordinate of `Convex.planarUpperHalfPlaneBasepoint`. -/
@[simp, grind =]
theorem planarUpperHalfPlaneBasepoint_zero : planarUpperHalfPlaneBasepoint 0 = 0 := by rfl

/-- Second coordinate of `Convex.planarUpperHalfPlaneBasepoint`. -/
@[simp, grind =]
theorem planarUpperHalfPlaneBasepoint_one : planarUpperHalfPlaneBasepoint 1 = 1 := by rfl

/-- The basepoint `(0, 1)` lies in `planarUpperHalfPlane`. -/
theorem planarUpperHalfPlaneBasepoint_mem :
    planarUpperHalfPlaneBasepoint ∈ planarUpperHalfPlane := by simp

/-- `planarUpperHalfPlane` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_planarUpperHalfPlane : IsOpen planarUpperHalfPlane :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)

/-- `planarUpperHalfPlane` is convex over `ℝ`. -/
theorem convex_planarUpperHalfPlane : Convex ℝ planarUpperHalfPlane := by
  intro x hx y hy a b ha hb hab
  rw [mem_planarUpperHalfPlane_iff] at hx hy ⊢
  change 0 < a * x 1 + b * y 1
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    linarith
  · have : 0 ≤ b * y 1 := mul_nonneg hb hy.le
    have : 0 < a * x 1 := mul_pos ha_pos hx
    linarith

private theorem mem_metricCompl_planarUpperHalfPlane_of_neg {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z 1 < 0) : z ∈ Metric.metricCompl planarUpperHalfPlane := by
  rw [Metric.mem_metricCompl_iff_norm]
  refine ⟨-z 1, neg_pos.mpr hz, fun y hy ↦ ?_⟩
  have hy1 : 0 < y 1 := mem_planarUpperHalfPlane_iff.mp hy
  have h1 : -z 1 ≤ |(z - y) 1| := by
    change -z 1 ≤ |z 1 - y 1|
    rw [abs_of_neg (by linarith)]
    linarith
  exact h1.trans (abs_coord_le_norm_two (z - y) 1)

private theorem axis_mem_frontier_planarUpperHalfPlane (a : ℝ) :
    (WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2)) ∈ frontier planarUpperHalfPlane := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨WithLp.toLp 2 ![a, ε / 2], ?_, ?_⟩
    · rw [mem_planarUpperHalfPlane_iff]
      exact half_pos hε
    · rw [dist_eq_norm]
      have hsub :
          (WithLp.toLp 2 ![a, 0] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![a, ε / 2] =
            WithLp.toLp 2 ![0, -(ε / 2)] :=
        ext_two (by dsimp; ring) (by dsimp; ring)
      rw [hsub, norm_toLp_two_eq]
      have hsq : (0 : ℝ) ^ 2 + (-(ε / 2)) ^ 2 = (ε / 2) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (half_pos hε).le]
      exact half_lt_self hε
  · rw [isOpen_planarUpperHalfPlane.interior_eq, mem_planarUpperHalfPlane_iff]
    simp

/-- `planarUpperHalfPlane` is unbounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isBounded_planarUpperHalfPlane : ¬ Bornology.IsBounded planarUpperHalfPlane := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  set M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  have hmem : (WithLp.toLp 2 ![0, M] : EuclideanSpace ℝ (Fin 2)) ∈ planarUpperHalfPlane := by
    simpa [mem_planarUpperHalfPlane_iff] using hM_pos
  have hle : ‖(WithLp.toLp 2 ![0, M] : EuclideanSpace ℝ (Fin 2))‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hmem
  rw [norm_toLp_two_eq] at hle
  have hsq : (0 : ℝ) ^ 2 + M ^ 2 = M ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hM_pos.le] at hle
  linarith [le_max_left R 0]

/-- Sharpness of `Bornology.IsBounded C`: `planarUpperHalfPlane` is nonempty, open, convex, has
nonempty metric complement, and satisfies `Dense (C ∪ Metric.metricCompl C)`, yet for the basepoint
`(0, 1) ∈ planarUpperHalfPlane`, the map `z ↦ boundaryCrossing planarUpperHalfPlane (0, 1) z` is
not uniformly continuous on `Metric.metricCompl planarUpperHalfPlane`. -/
theorem not_uniformContinuousOn_boundaryCrossing_planarUpperHalfPlane :
    planarUpperHalfPlane.Nonempty ∧
      IsOpen planarUpperHalfPlane ∧
      Convex ℝ planarUpperHalfPlane ∧
      (Metric.metricCompl planarUpperHalfPlane).Nonempty ∧
      Dense (planarUpperHalfPlane ∪ Metric.metricCompl planarUpperHalfPlane) ∧
      ¬ UniformContinuousOn
        (boundaryCrossing planarUpperHalfPlane planarUpperHalfPlaneBasepoint)
        (Metric.metricCompl planarUpperHalfPlane) := by
  refine ⟨⟨planarUpperHalfPlaneBasepoint, planarUpperHalfPlaneBasepoint_mem⟩,
    isOpen_planarUpperHalfPlane,
    convex_planarUpperHalfPlane,
    ⟨WithLp.toLp 2 ![0, -1], mem_metricCompl_planarUpperHalfPlane_of_neg (by simp)⟩,
    Metric.dense_union_metricCompl _,
    fun huc ↦ ?_⟩
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (1 / 7) (by norm_num)
  set η : ℝ := min (δ / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) one_pos
  have hη_le_one : η ≤ 1 := min_le_right _ _
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / η, -η]
  let z' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / η, -2 * η]
  have hz_mem : z ∈ Metric.metricCompl planarUpperHalfPlane :=
    mem_metricCompl_planarUpperHalfPlane_of_neg (by dsimp [z]; linarith)
  have hz'_mem : z' ∈ Metric.metricCompl planarUpperHalfPlane :=
    mem_metricCompl_planarUpperHalfPlane_of_neg (by dsimp [z']; linarith)
  have hzz'_dist : dist z z' < δ := by
    rw [dist_eq_norm]
    have hsub : z - z' = WithLp.toLp 2 ![0, η] :=
      ext_two (by dsimp [z, z']; ring) (by dsimp [z, z']; ring)
    rw [hsub, norm_toLp_two_eq]
    have hsq : (0 : ℝ) ^ 2 + η ^ 2 = η ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hη_pos.le]
    exact hη_lt_δ
  have h1η : 0 < 1 + η := by linarith
  have h12η : 0 < 1 + 2 * η := by linarith
  have hφ_z :
      boundaryCrossing planarUpperHalfPlane planarUpperHalfPlaneBasepoint z =
        WithLp.toLp 2 ![1 / (η * (1 + η)), 0] := by
    have h_combo :
        (η / (1 + η)) • planarUpperHalfPlaneBasepoint + (1 - η / (1 + η)) • z =
          WithLp.toLp 2 ![1 / (η * (1 + η)), 0] := by
      rw [planarUpperHalfPlaneBasepoint_def]
      exact ext_two
        (by dsimp [z]; field_simp [hη_pos.ne', h1η.ne']; ring)
        (by dsimp [z]; field_simp [h1η.ne']; ring)
    have hγ := (eq_boundaryCrossingTime_of_combo_mem_frontier isOpen_planarUpperHalfPlane
      convex_planarUpperHalfPlane planarUpperHalfPlaneBasepoint_mem
      ⟨div_nonneg hη_pos.le h1η.le, (div_le_one h1η).mpr (by linarith)⟩
      (h_combo.symm ▸ axis_mem_frontier_planarUpperHalfPlane _)).symm
    rw [boundaryCrossing_def, hγ, h_combo]
  have hφ_z' :
      boundaryCrossing planarUpperHalfPlane planarUpperHalfPlaneBasepoint z' =
        WithLp.toLp 2 ![1 / (η * (1 + 2 * η)), 0] := by
    have h_combo :
        (2 * η / (1 + 2 * η)) • planarUpperHalfPlaneBasepoint +
          (1 - 2 * η / (1 + 2 * η)) • z' =
          WithLp.toLp 2 ![1 / (η * (1 + 2 * η)), 0] := by
      rw [planarUpperHalfPlaneBasepoint_def]
      exact ext_two
        (by dsimp [z']; field_simp [hη_pos.ne', h12η.ne']; ring)
        (by dsimp [z']; field_simp [h12η.ne']; ring)
    have hγ := (eq_boundaryCrossingTime_of_combo_mem_frontier isOpen_planarUpperHalfPlane
      convex_planarUpperHalfPlane planarUpperHalfPlaneBasepoint_mem
      ⟨div_nonneg (by linarith) h12η.le, (div_le_one h12η).mpr (by linarith)⟩
      (h_combo.symm ▸ axis_mem_frontier_planarUpperHalfPlane _)).symm
    rw [boundaryCrossing_def, hγ, h_combo]
  have hlt := hδ z hz_mem z' hz'_mem hzz'_dist
  rw [hφ_z, hφ_z', dist_eq_norm] at hlt
  have hdiff :
      1 / (η * (1 + η)) - 1 / (η * (1 + 2 * η)) = 1 / ((1 + η) * (1 + 2 * η)) := by
    field_simp [hη_pos.ne', h1η.ne', h12η.ne']
    ring
  have hsub_φ :
      (WithLp.toLp 2 ![1 / (η * (1 + η)), 0] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![1 / (η * (1 + 2 * η)), 0] =
        WithLp.toLp 2 ![1 / ((1 + η) * (1 + 2 * η)), 0] :=
    ext_two (by dsimp; exact hdiff) (by dsimp; ring)
  have hpos_rhs : 0 ≤ 1 / ((1 + η) * (1 + 2 * η)) := by positivity
  rw [hsub_φ, norm_toLp_two_eq, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hpos_rhs] at hlt
  have hprod_le : (1 + η) * (1 + 2 * η) ≤ 6 := by nlinarith
  have hge_six : (1 / 6 : ℝ) ≤ 1 / ((1 + η) * (1 + 2 * η)) :=
    one_div_le_one_div_of_le (mul_pos h1η h12η) hprod_le
  linarith

/-- The bounded open rectangle `(-2, 2) × (-1, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarOpenBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | |x 0| < 2 ∧ |x 1| < 1}

/-- Equational unfolding of `Convex.planarOpenBox`. -/
theorem planarOpenBox_def :
    planarOpenBox = {x : EuclideanSpace ℝ (Fin 2) | |x 0| < 2 ∧ |x 1| < 1} := by rfl

/-- Coordinate membership characterization for `Convex.planarOpenBox`. -/
@[simp, grind =]
theorem mem_planarOpenBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarOpenBox ↔ |x 0| < 2 ∧ |x 1| < 1 := by rfl

/-- `planarOpenBox` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_planarOpenBox : IsOpen planarOpenBox :=
  (isOpen_lt (PiLp.continuous_apply 2 _ 0).abs continuous_const).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 1).abs continuous_const)

/-- `planarOpenBox` is convex over `ℝ`. -/
theorem convex_planarOpenBox : Convex ℝ planarOpenBox := by
  intro x hx y hy a b ha hb hab
  rw [mem_planarOpenBox_iff] at hx hy ⊢
  constructor
  · calc
      |(a • x + b • y) 0| = |a * x 0 + b * y 0| := rfl
      _ ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 2 + b * 2 := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · simp only [zero_add] at hab
              subst hab
              linarith [hy.1]
            · have : b * |y 0| ≤ b * 2 := mul_le_mul_of_nonneg_left hy.1.le hb
              have : a * |x 0| < a * 2 := mul_lt_mul_of_pos_left hx.1 ha_pos
              linarith
      _ = 2 := by linarith
  · calc
      |(a • x + b • y) 1| = |a * x 1 + b * y 1| := rfl
      _ ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * 1 + b * 1 := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · simp only [zero_add] at hab
              subst hab
              linarith [hy.2]
            · have : b * |y 1| ≤ b * 1 := mul_le_mul_of_nonneg_left hy.2.le hb
              have : a * |x 1| < a * 1 := mul_lt_mul_of_pos_left hx.2 ha_pos
              linarith
      _ = 1 := by linarith

/-- `planarOpenBox` is metrically bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_planarOpenBox : Bornology.IsBounded planarOpenBox := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨3, fun x hx ↦ ?_⟩
  obtain ⟨hx0, hx1⟩ := mem_planarOpenBox_iff.mp hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hsq0 : |x 0| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (x 0)]
  have hsq1 : |x 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x 1)]
  calc
    √(|x 0| ^ 2 + |x 1| ^ 2) ≤ √(3 ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = 3 := Real.sqrt_sq (by norm_num)

private theorem top_edge_mem_frontier_planarOpenBox {a : ℝ} (ha : |a| < 2) :
    (WithLp.toLp 2 ![a, 1] : EuclideanSpace ℝ (Fin 2)) ∈ frontier planarOpenBox := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    refine ⟨WithLp.toLp 2 ![a, 1 - δ], ?_, ?_⟩
    · rw [mem_planarOpenBox_iff]
      refine ⟨ha, ?_⟩
      change |1 - δ| < 1
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [dist_eq_norm]
      have hsub :
          (WithLp.toLp 2 ![a, 1] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![a, 1 - δ] =
            WithLp.toLp 2 ![0, δ] :=
        ext_two (by dsimp; ring) (by dsimp; ring)
      rw [hsub, norm_toLp_two_eq]
      have hsq : (0 : ℝ) ^ 2 + δ ^ 2 = δ ^ 2 := by ring
      rw [hsq, Real.sqrt_sq hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · rw [isOpen_planarOpenBox.interior_eq, mem_planarOpenBox_iff]
    rintro ⟨_, h1⟩
    change |(1 : ℝ)| < 1 at h1
    norm_num at h1

/-- `planarOpenBox` is not well contained in itself (`closure C` is not contained in `C`). -/
theorem not_isWellContained_planarOpenBox_self :
    ¬ Metric.IsWellContained planarOpenBox planarOpenBox := by
  intro hwc
  have hf := top_edge_mem_frontier_planarOpenBox (a := 0) (by norm_num)
  exact hf.2 (hwc.closure_subset_interior hf.1)

/-- Sharpness of `Metric.IsWellContained K C`: `planarOpenBox` is nonempty, bounded, open, convex,
and has nonempty metric complement, yet `boundaryCrossing planarOpenBox` is not uniformly
continuous on the full domain `planarOpenBox ×ˢ Metric.metricCompl planarOpenBox` (where `K = C`
fails `Metric.IsWellContained K C`). -/
theorem not_uniformContinuousOn_boundaryCrossing_planarOpenBox :
    planarOpenBox.Nonempty ∧
      Bornology.IsBounded planarOpenBox ∧
      IsOpen planarOpenBox ∧
      Convex ℝ planarOpenBox ∧
      (Metric.metricCompl planarOpenBox).Nonempty ∧
      ¬ UniformContinuousOn (Function.uncurry (boundaryCrossing planarOpenBox))
        (planarOpenBox ×ˢ Metric.metricCompl planarOpenBox) := by
  refine ⟨⟨0, by simp⟩, isBounded_planarOpenBox, isOpen_planarOpenBox, convex_planarOpenBox,
    isBounded_planarOpenBox.metricCompl_nonempty, fun huc ↦ ?_⟩
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (1 / 7) (by norm_num)
  set η : ℝ := min (δ / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by norm_num)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 - η]
  let ξ' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 - 2 * η]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 + η]
  have hξ_mem : ξ ∈ planarOpenBox := by
    rw [mem_planarOpenBox_iff]
    refine ⟨by simp [ξ], ?_⟩
    change |1 - η| < 1
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hξ'_mem : ξ' ∈ planarOpenBox := by
    rw [mem_planarOpenBox_iff]
    refine ⟨by simp [ξ'], ?_⟩
    change |1 - 2 * η| < 1
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hz_mem : z ∈ Metric.metricCompl planarOpenBox := by
    rw [Metric.mem_metricCompl_iff_norm]
    refine ⟨η, hη_pos, fun y hy ↦ ?_⟩
    have hy1 : y 1 < 1 := (abs_lt.mp (mem_planarOpenBox_iff.mp hy).2).2
    have h1 : η ≤ |(z - y) 1| := by
      change η ≤ |(1 + η) - y 1|
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact h1.trans (abs_coord_le_norm_two (z - y) 1)
  have hp_dist : dist (ξ, z) (ξ', z) < δ := by
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    refine ⟨?_, hδ_pos⟩
    rw [dist_eq_norm]
    have hsub : ξ - ξ' = WithLp.toLp 2 ![0, η] :=
      ext_two (by dsimp [ξ, ξ']; ring) (by dsimp [ξ, ξ']; ring)
    rw [hsub, norm_toLp_two_eq]
    have hsq : (0 : ℝ) ^ 2 + η ^ 2 = η ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hη_pos.le]
    exact hη_lt_δ
  have hφ₁ : boundaryCrossing planarOpenBox ξ z = WithLp.toLp 2 ![1 / 2, 1] := by
    have h_combo : (1 / 2 : ℝ) • ξ + (1 - 1 / 2 : ℝ) • z = WithLp.toLp 2 ![1 / 2, 1] :=
      ext_two (by dsimp [ξ, z]; ring) (by dsimp [ξ, z]; ring)
    have hγ := (eq_boundaryCrossingTime_of_combo_mem_frontier isOpen_planarOpenBox
      convex_planarOpenBox hξ_mem ⟨by norm_num, by norm_num⟩
      (h_combo.symm ▸ top_edge_mem_frontier_planarOpenBox (by norm_num))).symm
    rw [boundaryCrossing_def, hγ, h_combo]
  have hφ₂ : boundaryCrossing planarOpenBox ξ' z = WithLp.toLp 2 ![2 / 3, 1] := by
    have h_combo : (1 / 3 : ℝ) • ξ' + (1 - 1 / 3 : ℝ) • z = WithLp.toLp 2 ![2 / 3, 1] :=
      ext_two (by dsimp [ξ', z]; ring) (by dsimp [ξ', z]; ring)
    have hγ := (eq_boundaryCrossingTime_of_combo_mem_frontier isOpen_planarOpenBox
      convex_planarOpenBox hξ'_mem ⟨by norm_num, by norm_num⟩
      (h_combo.symm ▸ top_edge_mem_frontier_planarOpenBox (by norm_num))).symm
    rw [boundaryCrossing_def, hγ, h_combo]
  have hlt := hδ (ξ, z) ⟨hξ_mem, hz_mem⟩ (ξ', z) ⟨hξ'_mem, hz_mem⟩ hp_dist
  dsimp only [Function.uncurry] at hlt
  rw [hφ₁, hφ₂, dist_eq_norm] at hlt
  have hsub_φ :
      (WithLp.toLp 2 ![1 / 2, 1] : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![2 / 3, 1] =
        WithLp.toLp 2 ![-1 / 6, 0] :=
    ext_two (by dsimp; norm_num) (by dsimp; norm_num)
  rw [hsub_φ, norm_toLp_two_eq] at hlt
  have hsq : (-1 / 6 : ℝ) ^ 2 + 0 ^ 2 = (1 / 6) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)] at hlt
  linarith

end PlanarSharpness

end Convex
