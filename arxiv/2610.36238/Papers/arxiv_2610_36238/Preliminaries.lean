module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony R. Cappello, "An approximate inner
   ball condition characterizing $C^{1,\alpha}$ convex bodies", arXiv:2610.36238,
   https://arxiv.org/abs/2610.36238. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36238.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Section 2 Preliminaries (Part 1): Carathéodory, Projections, Inner Balls, and Convex Charts

Formalization under standard Lean axioms of the first half of Section 2 from Anthony Cappello,
*An approximate inner ball condition characterizing $C^{1,\alpha}$ convex bodies*
(`arXiv:2610.36238`), lines 227–370.

## Main declarations

- `convexHull_eq_fin_sum`: Carathéodory representation of the convex hull by $(n+1)$-tuples.
- `metricProj`, `metricProj_def`, `metricProj_mem`, `norm_sub_metricProj_eq_infDist`,
  `metricProj_of_mem`, `eq_metricProj_iff`, `inner_sub_metricProj_le_zero`: metric projection onto a
  nonempty closed convex set and its variational inequality.
- `lipschitzWith_one_metricProj`, `norm_metricProj_sub_le`, `lipschitzWith_one_id_sub_metricProj`,
  `norm_sub_metricProj_sub_le`, `norm_unit_sub_metricProj_le`: Lipschitz bounds for the metric
  projection and its normalized normal map.
- `isConvexBody_innerParallel`, `isConvexBody_innerBallUnion`,
  `isConvexBody_innerParallel_and_innerBallUnion`: inner parallel body and inner ball union of a
  convex body are convex bodies for $r \in (0, r_0)$.
- `exists_isInwardUnitNormal`, `exists_isInwardUnitNormal_entering_interior`,
  `existsUnique_supportingHyperplane_iff_existsUnique_inwardUnitNormal`,
  `exists_convex_graph_inter_openCylinder`, `exists_convex_boundaryChartAt`,
  `isConvexHypersurfaceBoundary_of_isClosedConvexDomain`: existence of interior-entering inward
  unit normals and local convex graph charts for closed convex domains.

## Source correspondence

- Section 2 (`\label{thm 14}`, lines 245–251): `convexHull_eq_fin_sum`.
- Section 2 (`\eqref{eq 17}`, `\eqref{eq16}`, lines 253–328):
  `metricProj`, `inner_sub_metricProj_le_zero`, `lipschitzWith_one_metricProj`,
  `lipschitzWith_one_id_sub_metricProj`, `norm_unit_sub_metricProj_le`.
- Section 2 (`\label{prop 9}`, lines 353–365): `isConvexBody_innerParallel_and_innerBallUnion`.
- Section 2 (`\label{prop5}`, lines 330–351):
  `exists_isInwardUnitNormal_entering_interior`, `exists_convex_boundaryChartAt`,
  `isConvexHypersurfaceBoundary_of_isClosedConvexDomain`.
-/

public section
open scoped InnerProductSpace Pointwise Topology
namespace Papers.arxiv_2610_36238

/-! ### 1. Carathéodory's Theorem -/

/-- **Carathéodory's theorem**: the convex hull of $A \subseteq \mathbb{R}^n$ is the set of convex
combinations of $(n + 1)$-tuples of points in $A$. -/
theorem convexHull_eq_fin_sum {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    convexHull ℝ A = {x | ∃ (w : Fin (n + 1) → ℝ) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin n)),
      (∑ i, w i = 1) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, z i ∈ A) ∧ x = ∑ i, w i • z i} := by
  classical
  refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨ι, _, z, w, hzs, hz, hw₀, hw₁, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
    obtain ⟨i₀⟩ : Nonempty ι := by
      by_contra h
      simp [not_nonempty_iff.mp h] at hw₁
    have hcard : Fintype.card ι ≤ Fintype.card (Fin (n + 1)) := by
      rw [Fintype.card_fin]
      calc Fintype.card ι ≤ Module.finrank ℝ ↥(vectorSpan ℝ (Set.range z)) + 1 :=
            hz.card_le_finrank_succ
        _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 :=
            Nat.add_le_add_right (Submodule.finrank_le _) 1
        _ = n + 1 := by rw [finrank_euclideanSpace_fin]
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨Function.extend g w 0, Function.extend g z fun _ ↦ z i₀, ?_, ?_, ?_, ?_⟩
    · rw [← hw₁]
      exact (Fintype.sum_of_injective g g.injective w (Function.extend g w 0)
        (fun j hj ↦ Function.extend_apply' w (0 : Fin (n + 1) → ℝ) j hj)
        fun i ↦ (g.injective.extend_apply w 0 i).symm).symm
    · intro j
      by_cases hj : ∃ i, g i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [g.injective.extend_apply]
        exact (hw₀ i).le
      · rw [Function.extend_apply' _ _ _ hj]
        exact le_rfl
    · intro j
      by_cases hj : ∃ i, g i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [g.injective.extend_apply]
        exact hzs (Set.mem_range_self i)
      · rw [Function.extend_apply' _ _ _ hj]
        exact hzs (Set.mem_range_self i₀)
    · exact Fintype.sum_of_injective g g.injective (fun i ↦ w i • z i)
        (fun j ↦ Function.extend g w 0 j • Function.extend g z (fun _ ↦ z i₀) j)
        (fun j hj ↦ by
          simp only [Function.extend_apply' w (0 : Fin (n + 1) → ℝ) j hj, Pi.zero_apply,
            zero_smul])
        fun i ↦ by simp only [g.injective.extend_apply]
  · rintro _ ⟨w, z, hw₁, hw₀, hzA, rfl⟩
    exact (convex_convexHull ℝ A).sum_mem (fun i _ ↦ hw₀ i) hw₁
      fun i _ ↦ subset_convexHull ℝ A (hzA i)

/-! ### 2. Metric Projection and Lipschitz Bounds -/

private theorem infDist_eq_iInf_norm {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x C = ⨅ w : C, ‖x - (w : EuclideanSpace ℝ (Fin n))‖ := by
  rw [Metric.infDist_eq_iInf]
  simp_rw [dist_eq_norm]

/-- Metric projection $\pi_C(x)$ of $x \in \mathbb{R}^n$ onto a nonempty closed convex set
$C \subseteq \mathbb{R}^n$. -/
noncomputable def metricProj {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x)

theorem metricProj_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) (x : EuclideanSpace ℝ (Fin n)) :
    metricProj C hne hcl hconv x =
      Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x) := by
  rfl

/-- The metric projection $\pi_C(x)$ onto a nonempty closed convex set $C$ belongs to $C$. -/
theorem metricProj_mem {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) (x : EuclideanSpace ℝ (Fin n)) :
    metricProj C hne hcl hconv x ∈ C :=
  (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x)).1

/-- The distance $\|x - \pi_C(x)\|$ to the metric projection onto $C$ equals $\mathrm{dist}(x, C)$.
-/
theorem norm_sub_metricProj_eq_infDist {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - metricProj C hne hcl hconv x‖ = Metric.infDist x C := by
  rw [infDist_eq_iInf_norm C x]
  exact (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x)).2

/-- Variational inequality for the metric projection onto a nonempty closed convex set. -/
theorem inner_sub_metricProj_le_zero {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) (x z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ C) :
    ⟪x - metricProj C hne hcl hconv x, z - metricProj C hne hcl hconv x⟫_ℝ ≤ 0 := by
  have hnorm : ‖x - metricProj C hne hcl hconv x‖ =
      ⨅ w : C, ‖x - (w : EuclideanSpace ℝ (Fin n))‖ := by
    rw [← infDist_eq_iInf_norm C x, norm_sub_metricProj_eq_infDist hne hcl hconv x]
  exact (norm_eq_iInf_iff_real_inner_le_zero hconv
    (metricProj_mem hne hcl hconv x)).mp hnorm z hz

/-- Characterization of the metric projection $\pi_C(x)$ as the unique point $p \in C$ realizing
$\mathrm{dist}(x, C)$. -/
theorem eq_metricProj_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) {x p : EuclideanSpace ℝ (Fin n)} :
    p = metricProj C hne hcl hconv x ↔ p ∈ C ∧ ‖x - p‖ = Metric.infDist x C := by
  refine ⟨fun hp ↦ hp ▸ ⟨metricProj_mem hne hcl hconv x,
    norm_sub_metricProj_eq_infDist hne hcl hconv x⟩, fun ⟨hpC, hpdist⟩ ↦ ?_⟩
  have hp_inf : ‖x - p‖ = ⨅ w : C, ‖x - (w : EuclideanSpace ℝ (Fin n))‖ := by
    rw [← infDist_eq_iInf_norm C x, hpdist]
  have h1 : ⟪x - p, metricProj C hne hcl hconv x - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hpC).mp hp_inf _ (metricProj_mem hne hcl hconv x)
  have h2 : ⟪x - metricProj C hne hcl hconv x, p - metricProj C hne hcl hconv x⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero hne hcl hconv x p hpC
  have hsq : ‖p - metricProj C hne hcl hconv x‖ ^ 2 ≤ 0 := by
    have hid : ‖p - metricProj C hne hcl hconv x‖ ^ 2 =
        ⟪x - p, metricProj C hne hcl hconv x - p⟫_ℝ +
          ⟪x - metricProj C hne hcl hconv x, p - metricProj C hne hcl hconv x⟫_ℝ := by
      have ha : p - metricProj C hne hcl hconv x =
          (x - metricProj C hne hcl hconv x) - (x - p) := by abel
      have hsub1 : ⟪x - metricProj C hne hcl hconv x, p - metricProj C hne hcl hconv x⟫_ℝ -
          ⟪x - p, p - metricProj C hne hcl hconv x⟫_ℝ =
          ‖p - metricProj C hne hcl hconv x‖ ^ 2 := by
        rw [← inner_sub_left, ← ha, real_inner_self_eq_norm_sq]
      have hneg : ⟪x - p, metricProj C hne hcl hconv x - p⟫_ℝ =
          -⟪x - p, p - metricProj C hne hcl hconv x⟫_ℝ := by
        rw [show metricProj C hne hcl hconv x - p = -(p - metricProj C hne hcl hconv x) by abel,
          inner_neg_right]
      linarith
    linarith
  have h0 : ‖p - metricProj C hne hcl hconv x‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (p - metricProj C hne hcl hconv x)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- The metric projection onto $C$ fixes every point of $C$. -/
@[simp]
theorem metricProj_of_mem {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    metricProj C hne hcl hconv x = x :=
  ((eq_metricProj_iff hne hcl hconv).mpr ⟨hx, by
    rw [sub_self, norm_zero, Metric.infDist_zero_of_mem hx]⟩).symm

/-- The metric projection onto a nonempty closed convex set is $1$-Lipschitz. -/
theorem lipschitzWith_one_metricProj {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) :
    LipschitzWith 1 (metricProj C hne hcl hconv) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set px := metricProj C hne hcl hconv x
  set py := metricProj C hne hcl hconv y
  have h1 : ⟪x - px, py - px⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero hne hcl hconv x py (metricProj_mem hne hcl hconv y)
  have h2 : ⟪y - py, px - py⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero hne hcl hconv y px (metricProj_mem hne hcl hconv x)
  have hcomb : ‖px - py‖ ^ 2 ≤ ⟪x - y, px - py⟫_ℝ := by
    have heq : ⟪x - px - (y - py), py - px⟫_ℝ = ⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ := by
      rw [inner_sub_left, ← neg_sub px py, inner_neg_right, inner_neg_right]; ring
    have hle0 : ⟪x - px - (y - py), py - px⟫_ℝ ≤ 0 := by linarith
    have hid : ⟪x - px - (y - py), py - px⟫_ℝ = ⟪x - y, py - px⟫_ℝ + ‖px - py‖ ^ 2 := by
      rw [show x - px - (y - py) = (x - y) + (py - px) by abel, inner_add_left,
        real_inner_self_eq_norm_sq, norm_sub_rev]
    have hneg : ⟪x - y, py - px⟫_ℝ = -⟪x - y, px - py⟫_ℝ := by
      rw [← neg_sub px py, inner_neg_right]
    linarith
  have hcs : ⟪x - y, px - py⟫_ℝ ≤ ‖x - y‖ * ‖px - py‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  rcases eq_or_ne (px - py) 0 with h0 | hne0
  · simp [sub_eq_zero.mp h0]
  · have hpos : 0 < ‖px - py‖ := norm_pos_iff.mpr hne0
    have hmul : ‖px - py‖ * ‖px - py‖ ≤ ‖x - y‖ * ‖px - py‖ := by
      calc ‖px - py‖ * ‖px - py‖ = ‖px - py‖ ^ 2 := by ring
        _ ≤ ⟪x - y, px - py⟫_ℝ := hcomb
        _ ≤ ‖x - y‖ * ‖px - py‖ := hcs
    exact le_of_mul_le_mul_right hmul hpos

/-- Nonexpansiveness bound $\|\pi_C(x) - \pi_C(y)\| \le \|x - y\|$ for the metric projection. -/
theorem norm_metricProj_sub_le {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖metricProj C hne hcl hconv x - metricProj C hne hcl hconv y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_metricProj hne hcl hconv).dist_le_mul x y

/-- The projection residual $x \mapsto x - \pi_C(x)$ onto a nonempty closed convex set is
$1$-Lipschitz. -/
theorem lipschitzWith_one_id_sub_metricProj {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hne : C.Nonempty) (hcl : IsClosed C) (hconv : Convex ℝ C) :
    LipschitzWith 1 (fun x ↦ x - metricProj C hne hcl hconv x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set px := metricProj C hne hcl hconv x
  set py := metricProj C hne hcl hconv y
  have h1 : ⟪x - px, py - px⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero hne hcl hconv x py (metricProj_mem hne hcl hconv y)
  have h2 : ⟪y - py, px - py⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero hne hcl hconv y px (metricProj_mem hne hcl hconv x)
  have hcomb : ‖(x - px) - (y - py)‖ ^ 2 ≤ ⟪(x - px) - (y - py), x - y⟫_ℝ := by
    have heq : ⟪(x - px) - (y - py), py - px⟫_ℝ = ⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ := by
      rw [inner_sub_left, ← neg_sub px py, inner_neg_right, inner_neg_right]; ring
    have hle0 : ⟪(x - px) - (y - py), py - px⟫_ℝ ≤ 0 := by linarith
    have hid : ⟪(x - px) - (y - py), x - y⟫_ℝ =
        ‖(x - px) - (y - py)‖ ^ 2 - ⟪(x - px) - (y - py), py - px⟫_ℝ := by
      rw [show x - y = ((x - px) - (y - py)) - (py - px) by abel, inner_sub_right,
        real_inner_self_eq_norm_sq]
    linarith
  have hcs : ⟪(x - px) - (y - py), x - y⟫_ℝ ≤ ‖(x - px) - (y - py)‖ * ‖x - y‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  rcases eq_or_ne ((x - px) - (y - py)) 0 with h0 | hne0
  · simp [h0]
  · have hpos : 0 < ‖(x - px) - (y - py)‖ := norm_pos_iff.mpr hne0
    have hmul : ‖(x - px) - (y - py)‖ * ‖(x - px) - (y - py)‖ ≤
        ‖(x - px) - (y - py)‖ * ‖x - y‖ := by
      calc ‖(x - px) - (y - py)‖ * ‖(x - px) - (y - py)‖ = ‖(x - px) - (y - py)‖ ^ 2 := by ring
        _ ≤ ⟪(x - px) - (y - py), x - y⟫_ℝ := hcomb
        _ ≤ ‖(x - px) - (y - py)‖ * ‖x - y‖ := hcs
    exact le_of_mul_le_mul_left hmul hpos

/-- Nonexpansiveness bound $\|(x - \pi_C(x)) - (y - \pi_C(y))\| \le \|x - y\|$ for the projection
residual. -/
theorem norm_sub_metricProj_sub_le {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖(x - metricProj C hne hcl hconv x) - (y - metricProj C hne hcl hconv y)‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using (lipschitzWith_one_id_sub_metricProj hne hcl hconv).dist_le_mul x y

/-- For nonzero vectors $u, v$ in a real inner product space,
$\|u\| \|v\| \|\|u\|^{-1} u - \|v\|^{-1} v\|^2 \le \|u - v\|^2$. -/
theorem mul_norm_unit_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖u‖ * ‖v‖ * ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu1 : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  have hv1 : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hdiff : ‖u - v‖ ^ 2 - ‖u‖ * ‖v‖ * ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 = (‖u‖ - ‖v‖) ^ 2 := by
    rw [norm_sub_sq_real u v, norm_sub_sq_real (‖u‖⁻¹ • u) (‖v‖⁻¹ • v), hu1, hv1,
      inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    field_simp [hu_pos.ne', hv_pos.ne']
    ring
  linarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- Normalized projection residual is $(1/R)$-Lipschitz on $\{x : \mathrm{dist}(x, C) \ge R\}$. -/
theorem norm_unit_sub_metricProj_le {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} (hne : C.Nonempty)
    (hcl : IsClosed C) (hconv : Convex ℝ C) {x y : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) (hx : R ≤ Metric.infDist x C) (hy : R ≤ Metric.infDist y C) :
    ‖‖x - metricProj C hne hcl hconv x‖⁻¹ • (x - metricProj C hne hcl hconv x) -
      ‖y - metricProj C hne hcl hconv y‖⁻¹ • (y - metricProj C hne hcl hconv y)‖ ≤
        (1 / R) * ‖x - y‖ := by
  set u := x - metricProj C hne hcl hconv x
  set v := y - metricProj C hne hcl hconv y
  have huR : R ≤ ‖u‖ := by rwa [norm_sub_metricProj_eq_infDist hne hcl hconv x]
  have hvR : R ≤ ‖v‖ := by rwa [norm_sub_metricProj_eq_infDist hne hcl hconv y]
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at huR; linarith
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hvR; linarith
  have hsq1 : R ^ 2 * ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 ≤ ‖u‖ * ‖v‖ * ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖u‖]) (sq_nonneg _)
  have hsq2 : ‖u - v‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have huv := norm_sub_metricProj_sub_le hne hcl hconv x y
    nlinarith [norm_nonneg (u - v), norm_nonneg (x - y)]
  have hsq : ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 ≤ ((1 / R) * ‖x - y‖) ^ 2 := by
    have hmul : R ^ 2 * ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2 ≤ ‖x - y‖ ^ 2 :=
      hsq1.trans ((mul_norm_unit_sub_sq_le hu0 hv0).trans hsq2)
    calc ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ^ 2
        ≤ ‖x - y‖ ^ 2 / R ^ 2 := (le_div_iff₀ (sq_pos_of_pos hR)).mpr (by linarith)
      _ = ((1 / R) * ‖x - y‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-! ### 3. Inner Parallel Body and Inner Ball Union as Convex Bodies -/

/-- The inner parallel body $K_r$ of a convex body $K$ containing an open ball of radius $r_0$ is
a convex body for every $r \in (0, r_0)$. -/
theorem isConvexBody_innerParallel {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) {r₀ r : ℝ}
    (hball : ∃ x₀, Metric.ball x₀ r₀ ⊆ K) (hr : r ∈ Set.Ioo 0 r₀) :
    IsConvexBody (innerParallel K r) := by
  rcases isConvexBody_iff.mp hK with ⟨hconv, hcomp, _⟩
  rcases hball with ⟨x₀, hx₀⟩
  have hr_pos : 0 < r := hr.1
  have hr_lt : r < r₀ := hr.2
  have hsub : Metric.ball x₀ (r₀ - r) ⊆ innerParallel K r := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    refine (mem_innerParallel_iff_subset hr_pos.le).mpr fun w hw ↦ hx₀ ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖w - x₀‖ = ‖(w - z) + (z - x₀)‖ := by abel_nf
      _ ≤ ‖w - z‖ + ‖z - x₀‖ := norm_add_le _ _
      _ < r + (r₀ - r) := add_lt_add_of_le_of_lt hw hz
      _ = r₀ := by ring
  rw [isConvexBody_iff]
  refine ⟨convex_innerParallel hconv hr_pos.le, isCompact_innerParallel hcomp, ⟨x₀, ?_⟩⟩
  exact interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (sub_pos.mpr hr_lt))

/-- The inner ball union $K(r)$ of a convex body $K$ containing an open ball of radius $r_0$ is a
convex body for every $r \in (0, r_0)$. -/
theorem isConvexBody_innerBallUnion {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) {r₀ r : ℝ}
    (hball : ∃ x₀, Metric.ball x₀ r₀ ⊆ K) (hr : r ∈ Set.Ioo 0 r₀) :
    IsConvexBody (innerBallUnion K r) := by
  rcases isConvexBody_iff.mp hK with ⟨hconv, hcomp, _⟩
  have hKr := isConvexBody_iff.mp (isConvexBody_innerParallel hK hball hr)
  have hsub : innerParallel K r ⊆ innerBallUnion K r := fun z hz ↦
    mem_innerBallUnion_iff.mpr ⟨z, hz, Metric.mem_closedBall_self hr.1.le⟩
  rw [isConvexBody_iff]
  exact ⟨convex_innerBallUnion hconv hr.1.le, isCompact_innerBallUnion hcomp,
    hKr.2.2.mono (interior_mono hsub)⟩

/-- For a convex body $K$ containing an open ball of radius $r_0$, both $K_r$ and $K(r)$ are
convex bodies for every $r \in (0, r_0)$. -/
theorem isConvexBody_innerParallel_and_innerBallUnion {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) {r₀ r : ℝ}
    (hball : ∃ x₀, Metric.ball x₀ r₀ ⊆ K) (hr : r ∈ Set.Ioo 0 r₀) :
    IsConvexBody (innerParallel K r) ∧ IsConvexBody (innerBallUnion K r) :=
  ⟨isConvexBody_innerParallel hK hball hr, isConvexBody_innerBallUnion hK hball hr⟩

/-! ### 4. Supporting Hyperplanes, Inward Normals, and Convex Charts -/

/-- For a convex domain $K \subseteq \mathbb{R}^n$, $\overline{\mathrm{int}(K)} = \overline{K}$. -/
theorem convex_closure_eq_closure_interior {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexDomain K) : closure (interior K) = closure K := by
  rcases isConvexDomain_iff.mp hK with ⟨hconv, hint⟩
  exact hconv.closure_interior_eq_closure_of_nonempty_interior hint

/-- For a convex domain $K \subseteq \mathbb{R}^n$, $\mathrm{int}(\overline{K}) = \mathrm{int}(K)$.
-/
theorem convex_interior_closure_eq_interior {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexDomain K) : interior (closure K) = interior K := by
  rcases isConvexDomain_iff.mp hK with ⟨hconv, hint⟩
  exact hconv.interior_closure_eq_interior_of_nonempty_interior hint

/-- For a convex domain $K \subseteq \mathbb{R}^n$, $\partial \overline{K} = \partial K$. -/
theorem convex_frontier_closure_eq_frontier {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexDomain K) : frontier (closure K) = frontier K := by
  rw [frontier, closure_closure, convex_interior_closure_eq_interior hK]; rfl

/-- A vector $\nu$ is an inward supporting unit normal to $\overline{K}$ at $x$ if and only if it is
an inward supporting unit normal to $K$ at $x$. -/
theorem isInwardUnitNormal_closure_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {x ν : EuclideanSpace ℝ (Fin n)} :
    IsInwardUnitNormal (closure K) x ν ↔ IsInwardUnitNormal K x ν := by
  rw [isInwardUnitNormal_iff, isInwardUnitNormal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ h y (subset_closure hy), fun h y hy ↦ ?_⟩
  have hcl : IsClosed {z : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪z - x, ν⟫_ℝ} :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  exact closure_minimal (fun z hz ↦ h z hz) hcl hy

/-- An inward supporting unit normal $\nu$ to $K$ at $x$ has strictly positive inner product with
$y - x$ for every $y \in \mathrm{int}(K)$. -/
theorem isInwardUnitNormal_mem_interior_pos {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {x ν : EuclideanSpace ℝ (Fin n)} (hν : IsInwardUnitNormal K x ν)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior K) : 0 < ⟪y - x, ν⟫_ℝ := by
  have hν_norm : ‖ν‖ = 1 := hν.norm_eq_one
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hmem : y - (δ / 2) • ν ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, show y - (δ / 2) • ν - y = (-(δ / 2)) • ν by
        rw [neg_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), hν_norm, mul_one]
    linarith
  have hge := (isInwardUnitNormal_iff.mp hν).2 _ hmem
  rw [show y - (δ / 2) • ν - x = (y - x) - (δ / 2) • ν by abel, inner_sub_left, inner_smul_left,
    real_inner_self_eq_norm_sq, hν_norm] at hge
  simp only [RCLike.conj_to_real, one_pow, mul_one] at hge
  linarith

private theorem isInwardUnitNormal_not_neg {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexDomain K) {x ν : EuclideanSpace ℝ (Fin n)}
    (h1 : IsInwardUnitNormal K x ν) (h2 : IsInwardUnitNormal K x (-ν)) : False := by
  obtain ⟨y, hy⟩ := (isConvexDomain_iff.mp hK).2
  have hp1 := isInwardUnitNormal_mem_interior_pos h1 hy
  have hp2 := isInwardUnitNormal_mem_interior_pos h2 hy
  rw [inner_neg_right] at hp2
  linarith

private theorem supportingHyperplane_eq_supportingHyperplane_iff {n : ℕ}
    {x ν₁ ν₂ : EuclideanSpace ℝ (Fin n)} (h1 : ‖ν₁‖ = 1) (h2 : ‖ν₂‖ = 1) :
    supportingHyperplane x ν₁ = supportingHyperplane x ν₂ ↔ ν₁ = ν₂ ∨ ν₁ = -ν₂ := by
  constructor
  · intro heq
    have hker : ∀ u : EuclideanSpace ℝ (Fin n), ⟪u, ν₁⟫_ℝ = 0 → ⟪u, ν₂⟫_ℝ = 0 := fun u hu ↦ by
      have hm1 : x + u ∈ supportingHyperplane x ν₁ := by
        simpa [mem_supportingHyperplane_iff] using hu
      rw [heq, mem_supportingHyperplane_iff, add_sub_cancel_left] at hm1
      exact hm1
    have hperp : ν₂ - ⟪ν₂, ν₁⟫_ℝ • ν₁ = 0 := by
      have horth : ⟪ν₂ - ⟪ν₂, ν₁⟫_ℝ • ν₁, ν₁⟫_ℝ = 0 := by
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, h1]
        simp only [RCLike.conj_to_real]; ring
      have hz := hker _ horth
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, h2,
        real_inner_comm ν₂ ν₁] at hz
      simp only [RCLike.conj_to_real, one_pow] at hz
      have hsq : ‖ν₂ - ⟪ν₂, ν₁⟫_ℝ • ν₁‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, h1, h2, mul_one,
          sq_abs, sq, sq]
        linarith [hz]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hcsq : ⟪ν₂, ν₁⟫_ℝ ^ 2 = 1 := by
      have hne : ν₂ = ⟪ν₂, ν₁⟫_ℝ • ν₁ := sub_eq_zero.mp hperp
      have := congrArg (fun z ↦ ‖z‖ ^ 2) hne
      simpa [norm_smul, h1, h2] using this.symm
    rcases sq_eq_one_iff.mp hcsq with hc | hc
    · left; rw [sub_eq_zero.mp hperp, hc, one_smul]
    · right; rw [sub_eq_zero.mp hperp, hc, neg_one_smul, neg_neg]
  · rintro (rfl | rfl)
    · rfl
    · ext y; simp [mem_supportingHyperplane_iff]

/-- Every boundary point of a closed convex domain $K$ admits an inward supporting unit normal
whose ray enters the interior of $K$. -/
theorem exists_isInwardUnitNormal_entering_interior {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosedConvexDomain K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K) :
    ∃ v : EuclideanSpace ℝ (Fin n),
      IsInwardUnitNormal K x v ∧ ∃ t : ℝ, 0 < t ∧ x + t • v ∈ interior K := by
  rcases isClosedConvexDomain_iff.mp hK with ⟨_, hK_conv, hK_int⟩
  have hx_not_int : x ∉ interior K := hx.2
  let C : Set (EuclideanSpace ℝ (Fin n)) := {z | ∃ s : ℝ, 0 < s ∧ x + s • z ∈ interior K}
  let D : Set (EuclideanSpace ℝ (Fin n)) := {v | ∀ y ∈ K, 0 ≤ ⟪y - x, v⟫_ℝ}
  have hC_eq : C = ⋃ s ∈ Set.Ioi (0 : ℝ), (fun z ↦ x + s • z) ⁻¹' interior K := by
    ext z; simp [C]
  have hC_open : IsOpen C := by
    rw [hC_eq]
    refine isOpen_biUnion fun s _ ↦ isOpen_interior.preimage ?_
    exact continuous_const.add
      ((continuous_id : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ z)).const_smul s)
  have hC_conv : Convex ℝ C := by
    rintro z₁ ⟨s₁, hs₁, hz₁⟩ z₂ ⟨s₂, hs₂, hz₂⟩ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab
      refine ⟨s₂, hs₂, ?_⟩; simpa using hz₂
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab; subst hab
        refine ⟨s₁, hs₁, ?_⟩; simpa using hz₁
      · let t : ℝ := (a / s₁ + b / s₂)⁻¹
        have ht_pos : 0 < t := inv_pos.mpr (by positivity)
        let α : ℝ := t * (a / s₁)
        let β : ℝ := t * (b / s₂)
        have hα : 0 ≤ α := by positivity
        have hβ : 0 ≤ β := by positivity
        have hαβ : α + β = 1 := by
          have hs : a / s₁ + b / s₂ ≠ 0 := by positivity
          calc α + β = t * (a / s₁ + b / s₂) := by ring
            _ = 1 := inv_mul_cancel₀ hs
        refine ⟨t, ht_pos, ?_⟩
        have hpt : x + t • (a • z₁ + b • z₂) = α • (x + s₁ • z₁) + β • (x + s₂ • z₂) := by
          have h1 : x = α • x + β • x := by rw [← add_smul, hαβ, one_smul]
          have h2 : t * a = α * s₁ := by simp only [α]; field_simp [hs₁.ne']
          have h3 : t * b = β * s₂ := by simp only [β]; field_simp [hs₂.ne']
          rw [smul_add, smul_smul, smul_smul, h2, h3]
          conv_lhs => lhs; rw [h1]
          simp only [smul_add, mul_smul]
          abel
        rw [hpt]
        exact hK_conv.interior hz₁ hz₂ hα hβ hαβ
  have hC_ne : C.Nonempty := by
    obtain ⟨y, hy⟩ := hK_int
    exact ⟨y - x, 1, one_pos, by simpa using hy⟩
  have h0C : (0 : EuclideanSpace ℝ (Fin n)) ∉ C := by
    rintro ⟨s, -, hs⟩; simp only [smul_zero, add_zero] at hs; exact hx_not_int hs
  have hD_conv : Convex ℝ D := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb _ y hy
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    exact add_nonneg (mul_nonneg ha (hv₁ y hy)) (mul_nonneg hb (hv₂ y hy))
  have h0D : (0 : EuclideanSpace ℝ (Fin n)) ∈ D := fun y _ ↦ by simp
  have hD_char : ∀ v, v ∈ D ↔ ∀ z ∈ C, 0 ≤ ⟪z, v⟫_ℝ := by
    intro v
    refine ⟨fun hv z ⟨s, hs, hzs⟩ ↦ ?_, fun hv y hy ↦ ?_⟩
    · have h0 := hv _ (interior_subset hzs)
      rw [add_sub_cancel_left, inner_smul_left] at h0
      exact nonneg_of_mul_nonneg_right h0 hs
    · have hcl : y ∈ closure (interior K) := by
        rw [convex_closure_eq_closure_interior hK.isConvexDomain]
        exact subset_closure hy
      have hseq : IsClosed {w : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪w - x, v⟫_ℝ} :=
        isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
      refine closure_minimal (fun w hw ↦ ?_) hseq hcl
      have hwC : w - x ∈ C := ⟨1, one_pos, by simpa using hw⟩
      exact hv (w - x) hwC
  have hCD : (C ∩ D).Nonempty := by
    by_contra hCD_empty
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hCD_empty
    obtain ⟨f, u, hfC, hfD⟩ := geometric_hahn_banach_open hC_conv hC_open hD_conv hCD_empty
    let w : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm f
    have hw_eq : ∀ z, f z = ⟪w, z⟫_ℝ := fun z ↦
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := z) (y := f)).symm
    have h0u : u ≤ 0 := by simpa using hfD 0 h0D
    have hw_neg : ∀ z ∈ C, ⟪z, -w⟫_ℝ > 0 := fun z hz ↦ by
      rw [inner_neg_right, real_inner_comm]
      linarith [hfC z hz, hw_eq z]
    have hwD : -w ∈ D := (hD_char (-w)).mpr fun z hz ↦ (hw_neg z hz).le
    have hw_ne : w ≠ 0 := by
      obtain ⟨z₀, hz₀⟩ := hC_ne
      have hgt := hw_neg z₀ hz₀
      intro h0; simp [h0] at hgt
    have htD : ∀ t : ℝ, 0 ≤ t → t • (-w) ∈ D := fun t ht y hy ↦ by
      rw [inner_smul_right]; exact mul_nonneg ht (hwD y hy)
    have hbd : ∀ t : ℝ, 0 ≤ t → u ≤ -t * ‖w‖ ^ 2 := fun t ht ↦ by
      have hdt := hfD (t • (-w)) (htD t ht)
      rw [hw_eq, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq] at hdt
      linarith
    have hw_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have := hbd (max 0 ((-u + 1) / ‖w‖ ^ 2)) (le_max_left _ _)
    have h1 : (-u + 1) / ‖w‖ ^ 2 ≤ max 0 ((-u + 1) / ‖w‖ ^ 2) := le_max_right _ _
    have h2 : -u + 1 ≤ max 0 ((-u + 1) / ‖w‖ ^ 2) * ‖w‖ ^ 2 := (div_le_iff₀ hw_sq).mp h1
    linarith
  obtain ⟨z, hzC, hzD⟩ := hCD
  have hz_ne : z ≠ 0 := fun h0 ↦ h0C (h0 ▸ hzC)
  have hznorm : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  rcases hzC with ⟨s, hs, hzs⟩
  refine ⟨‖z‖⁻¹ • z, isInwardUnitNormal_iff.mpr ⟨?_, fun y hy ↦ ?_⟩,
    s * ‖z‖, mul_pos hs hznorm, ?_⟩
  · simp [norm_smul, hznorm.ne']
  · rw [inner_smul_right]; exact mul_nonneg (inv_nonneg.mpr hznorm.le) (hzD y hy)
  · rw [smul_smul, mul_assoc, mul_inv_cancel₀ hznorm.ne', mul_one]; exact hzs

/-- Every boundary point of a closed convex domain has an inward supporting unit normal. -/
theorem exists_isInwardUnitNormal {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosedConvexDomain K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K) :
    ∃ ν : EuclideanSpace ℝ (Fin n), IsInwardUnitNormal K x ν :=
  let ⟨v, hv, _⟩ := exists_isInwardUnitNormal_entering_interior hK hx
  ⟨v, hv⟩

/-- For a convex domain $K$ and $x \in \mathbb{R}^n$, uniqueness of the supporting hyperplane of
$K$ at $x$ is equivalent to uniqueness of the inward supporting unit normal of $K$ at $x$. -/
theorem existsUnique_supportingHyperplane_iff_existsUnique_inwardUnitNormal {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexDomain K)
    {x : EuclideanSpace ℝ (Fin n)} :
    (∃! H, IsSupportingHyperplane K x H) ↔ (∃! ν, IsInwardUnitNormal K x ν) := by
  constructor
  · rintro ⟨H, hH, huniq⟩
    rcases isSupportingHyperplane_iff.mp hH with ⟨ν, hν, rfl⟩
    refine ⟨ν, hν, fun ν' hν' ↦ ?_⟩
    have heq := huniq (supportingHyperplane x ν')
      (isSupportingHyperplane_iff.mpr ⟨ν', hν', rfl⟩)
    rcases (supportingHyperplane_eq_supportingHyperplane_iff hν'.norm_eq_one hν.norm_eq_one).mp
        heq with h | h
    · exact h
    · exfalso; rw [h] at hν'; exact isInwardUnitNormal_not_neg hK hν hν'
  · rintro ⟨ν, hν, huniq⟩
    refine ⟨supportingHyperplane x ν, isSupportingHyperplane_iff.mpr ⟨ν, hν, rfl⟩, ?_⟩
    intro H' hH'
    rcases isSupportingHyperplane_iff.mp hH' with ⟨ν', hν', rfl⟩
    rw [huniq ν' hν']

/-! ### 5. Local Convex Graph Charts -/

private theorem mem_ball_add_mem_interior_cylinder {n : ℕ} {x v : EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} {t : ℝ} (htv : x + t • v ∈ interior K) :
    ∃ R > 0, ∀ u : ↥(ℝ ∙ v)ᗮ, ‖u‖ < R →
      x + (u : EuclideanSpace ℝ (Fin n)) + t • v ∈ interior K := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (x + t • v) htv
  refine ⟨R, hR, fun u hu ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm,
    show x + (u : EuclideanSpace ℝ (Fin n)) + t • v - (x + t • v) =
      (u : EuclideanSpace ℝ (Fin n)) by abel]
  simpa using hu

/-- For a closed convex domain $K$ and $x \in \partial K$, there exist an inward unit normal $v$,
radii $R, M > 0$, and a convex function $g : \{v\}^\perp \to \mathbb{R}$ representing
$\partial K \cap C(x, v, R, M)$ and $K \cap C(x, v, R, M)$ inside the open cylinder. -/
theorem exists_convex_graph_inter_openCylinder {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosedConvexDomain K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (R M : ℝ) (g : ↥(ℝ ∙ v)ᗮ → ℝ),
      IsInwardUnitNormal K x v ∧ 0 < R ∧ 0 < M ∧
        ConvexOn ℝ (Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R) g ∧ g 0 = 0 ∧
        (∀ u ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R, 0 ≤ g u ∧ g u < M) ∧
        (openCylinder x v R M ∩ frontier K =
          (fun u : ↥(ℝ ∙ v)ᗮ ↦ x + (u : EuclideanSpace ℝ (Fin n)) + g u • v) ''
            Metric.ball 0 R) ∧
        (openCylinder x v R M ∩ K =
          {x + (u : EuclideanSpace ℝ (Fin n)) + t • v |
            (u ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R) (t : ℝ) (_ : g u ≤ t ∧ t < M)}) := by
  rcases isClosedConvexDomain_iff.mp hK with ⟨hK_cl, hK_conv, _⟩
  obtain ⟨v, hv, M, hM, hMv⟩ := exists_isInwardUnitNormal_entering_interior hK hx
  obtain ⟨R, hR, htop_int⟩ :=
    mem_ball_add_mem_interior_cylinder (K := K) (x := x) (v := v) (t := M) hMv
  let S : ↥(ℝ ∙ v)ᗮ → Set ℝ := fun u ↦ {t | x + (u : EuclideanSpace ℝ (Fin n)) + t • v ∈ K}
  let g : ↥(ℝ ∙ v)ᗮ → ℝ := fun u ↦ sInf (S u)
  have hv_norm : ‖v‖ = 1 := hv.norm_eq_one
  have hS_bdd : ∀ u : ↥(ℝ ∙ v)ᗮ, BddBelow (S u) := fun u ↦ ⟨0, fun t ht ↦ by
    have hge := (isInwardUnitNormal_iff.mp hv).2 _ ht
    have huv : ⟪(u : EuclideanSpace ℝ (Fin n)), v⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2
    rw [show x + (u : EuclideanSpace ℝ (Fin n)) + t • v - x =
        (u : EuclideanSpace ℝ (Fin n)) + t • v by abel,
      inner_add_left, huv, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, hv_norm] at hge
    simp only [RCLike.conj_to_real, one_pow, mul_one] at hge
    linarith⟩
  have hS_ne : ∀ u ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R, (S u).Nonempty := fun u hu ↦
    ⟨M, interior_subset (s := K)
      (htop_int u (by simpa [Metric.mem_ball, dist_zero_right] using hu))⟩
  have hS_closed : ∀ u : ↥(ℝ ∙ v)ᗮ, IsClosed (S u) := fun u ↦
    hK_cl.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hg_mem : ∀ u ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R, g u ∈ S u := fun u hu ↦
    (hS_closed u).csInf_mem (hS_ne u hu) (hS_bdd u)
  have hg_nonneg : ∀ u : ↥(ℝ ∙ v)ᗮ, (S u).Nonempty → 0 ≤ g u := fun u hne ↦
    le_csInf hne fun t ht ↦ by
      have hge := (isInwardUnitNormal_iff.mp hv).2 _ ht
      have huv : ⟪(u : EuclideanSpace ℝ (Fin n)), v⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2
      rw [show x + (u : EuclideanSpace ℝ (Fin n)) + t • v - x =
          (u : EuclideanSpace ℝ (Fin n)) + t • v by abel,
        inner_add_left, huv, zero_add, inner_smul_left, real_inner_self_eq_norm_sq, hv_norm] at hge
      simp only [RCLike.conj_to_real, one_pow, mul_one] at hge
      linarith
  have hg_lt_M : ∀ u ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R, g u < M := fun u hu ↦ by
    have hM_int : x + (u : EuclideanSpace ℝ (Fin n)) + M • v ∈ interior K :=
      htop_int u (by simpa [Metric.mem_ball, dist_zero_right] using hu)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hM_int
    have hM_sub : x + (u : EuclideanSpace ℝ (Fin n)) + (M - δ / 2) • v ∈ K :=
      interior_subset <| hδ_ball <| by
        rw [Metric.mem_ball, dist_eq_norm,
          show x + (u : EuclideanSpace ℝ (Fin n)) + (M - δ / 2) • v -
            (x + (u : EuclideanSpace ℝ (Fin n)) + M • v) = (-(δ / 2)) • v by
            rw [sub_smul, neg_smul]; abel,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), hv_norm, mul_one]
        linarith
    exact lt_of_le_of_lt (csInf_le (hS_bdd u) hM_sub) (by linarith)
  have hinterval : ∀ u ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R, ∀ t, t ≤ M →
      (x + (u : EuclideanSpace ℝ (Fin n)) + t • v ∈ K ↔ g u ≤ t) := by
    intro u hu t htM
    refine ⟨fun ht ↦ csInf_le (hS_bdd u) ht, fun hgt ↦ ?_⟩
    rcases eq_or_lt_of_le hgt with rfl | hlt
    · exact hg_mem u hu
    · have hM_mem : M ∈ S u :=
        interior_subset (s := K)
          (htop_int u (by simpa [Metric.mem_ball, dist_zero_right] using hu))
      have hdenom : 0 < M - g u := sub_pos.mpr (hg_lt_M u hu)
      let α : ℝ := (M - t) / (M - g u)
      let β : ℝ := (t - g u) / (M - g u)
      have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr htM) hdenom.le
      have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hgt) hdenom.le
      have hαβ : α + β = 1 := by
        calc α + β = ((M - t) + (t - g u)) / (M - g u) := by ring
          _ = (M - g u) / (M - g u) := by ring
          _ = 1 := div_self hdenom.ne'
      have hcomb : x + (u : EuclideanSpace ℝ (Fin n)) + t • v =
          α • (x + (u : EuclideanSpace ℝ (Fin n)) + g u • v) +
            β • (x + (u : EuclideanSpace ℝ (Fin n)) + M • v) := by
        have ht_eq : t = α * g u + β * M := by
          simp only [α, β]; field_simp [hdenom.ne']; ring
        have hx_eq : x + (u : EuclideanSpace ℝ (Fin n)) =
            α • (x + (u : EuclideanSpace ℝ (Fin n))) +
              β • (x + (u : EuclideanSpace ℝ (Fin n))) := by
          rw [← add_smul, hαβ, one_smul]
        calc x + (u : EuclideanSpace ℝ (Fin n)) + t • v
            = α • (x + (u : EuclideanSpace ℝ (Fin n))) +
                β • (x + (u : EuclideanSpace ℝ (Fin n))) +
                ((α * g u) • v + (β * M) • v) := by
              conv_lhs => lhs; rw [hx_eq]
              rw [ht_eq, add_smul]
          _ = α • (x + (u : EuclideanSpace ℝ (Fin n)) + g u • v) +
                β • (x + (u : EuclideanSpace ℝ (Fin n)) + M • v) := by
              simp only [smul_add, mul_smul]; abel
      rw [hcomb]
      exact hK_conv (hg_mem u hu) hM_mem hα hβ hαβ
  have hlt_not_K : ∀ u ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R, ∀ t, t < g u →
      x + (u : EuclideanSpace ℝ (Fin n)) + t • v ∉ K := by
    intro u hu t ht hmem
    exact absurd (csInf_le (hS_bdd u) hmem) (not_le.mpr ht)
  have hgt_int : ∀ u ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R, ∀ t, g u < t → t ≤ M →
      x + (u : EuclideanSpace ℝ (Fin n)) + t • v ∈ interior K := by
    intro u hu t hgt htM
    have hM_int : x + (u : EuclideanSpace ℝ (Fin n)) + M • v ∈ interior K :=
      htop_int u (by simpa [Metric.mem_ball, dist_zero_right] using hu)
    rcases eq_or_lt_of_le htM with rfl | htltM
    · exact hM_int
    · have hdenom : 0 < M - g u := sub_pos.mpr (hg_lt_M u hu)
      let θ : ℝ := (t - g u) / (M - g u)
      have hθ : θ ∈ Set.Ioc 0 1 :=
        ⟨div_pos (sub_pos.mpr hgt) hdenom, (div_le_one hdenom).mpr (by linarith)⟩
      have hcomb : (x + (u : EuclideanSpace ℝ (Fin n)) + g u • v) +
          θ • ((x + (u : EuclideanSpace ℝ (Fin n)) + M • v) -
            (x + (u : EuclideanSpace ℝ (Fin n)) + g u • v)) =
          x + (u : EuclideanSpace ℝ (Fin n)) + t • v := by
        have hd : (x + (u : EuclideanSpace ℝ (Fin n)) + M • v) -
            (x + (u : EuclideanSpace ℝ (Fin n)) + g u • v) = (M - g u) • v := by
          rw [sub_smul]; abel
        rw [hd, smul_smul, show θ * (M - g u) = t - g u by
          simp only [θ]; field_simp [hdenom.ne']]
        rw [sub_smul]; abel
      rw [← hcomb]
      exact hK_conv.add_smul_sub_mem_interior (hg_mem u hu) hM_int hθ
  have hg_conv : ConvexOn ℝ (Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R) g := by
    refine ⟨convex_ball 0 R, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
    have hcomb : x + (↑(a • u₁ + b • u₂) : EuclideanSpace ℝ (Fin n)) +
        (a * g u₁ + b * g u₂) • v =
        a • (x + (u₁ : EuclideanSpace ℝ (Fin n)) + g u₁ • v) +
          b • (x + (u₂ : EuclideanSpace ℝ (Fin n)) + g u₂ • v) := by
      have hx_eq : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
      calc x + (↑(a • u₁ + b • u₂) : EuclideanSpace ℝ (Fin n)) + (a * g u₁ + b * g u₂) • v
          = (a • x + b • x) + (a • (u₁ : EuclideanSpace ℝ (Fin n)) +
              b • (u₂ : EuclideanSpace ℝ (Fin n))) + ((a * g u₁) • v + (b * g u₂) • v) := by
            conv_lhs => lhs; lhs; rw [hx_eq]
            rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, add_smul]
        _ = a • (x + (u₁ : EuclideanSpace ℝ (Fin n)) + g u₁ • v) +
              b • (x + (u₂ : EuclideanSpace ℝ (Fin n)) + g u₂ • v) := by
            simp only [smul_add, mul_smul]; abel
    have hmem : a * g u₁ + b * g u₂ ∈ S (a • u₁ + b • u₂) := by
      change x + (↑(a • u₁ + b • u₂) : EuclideanSpace ℝ (Fin n)) +
        (a * g u₁ + b * g u₂) • v ∈ K
      rw [hcomb]
      exact hK_conv (hg_mem u₁ hu₁) (hg_mem u₂ hu₂) ha hb hab
    simpa [smul_eq_mul] using csInf_le (hS_bdd (a • u₁ + b • u₂)) hmem
  have hg0 : g 0 = 0 := by
    refine le_antisymm ?_ (hg_nonneg 0 (hS_ne 0 (Metric.mem_ball_self hR)))
    exact csInf_le (hS_bdd 0) (by simpa [S] using hK_cl.frontier_subset hx)
  have hg_fr : ∀ u ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R,
      x + (u : EuclideanSpace ℝ (Fin n)) + g u • v ∈ frontier K := by
    intro u hu
    refine ⟨subset_closure (hg_mem u hu), fun hi ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hi
    have hlt_K : x + (u : EuclideanSpace ℝ (Fin n)) + (g u - δ / 2) • v ∈ K :=
      interior_subset <| hδ_ball <| by
        rw [Metric.mem_ball, dist_eq_norm,
          show x + (u : EuclideanSpace ℝ (Fin n)) + (g u - δ / 2) • v -
            (x + (u : EuclideanSpace ℝ (Fin n)) + g u • v) = (-(δ / 2)) • v by
            rw [sub_smul, neg_smul]; abel,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), hv_norm, mul_one]
        linarith
    exact hlt_not_K u hu (g u - δ / 2) (by linarith) hlt_K
  refine ⟨v, R, M, g, hv, hR, hM, hg_conv, hg0,
    fun u hu ↦ ⟨hg_nonneg u (hS_ne u hu), hg_lt_M u hu⟩, ?_, ?_⟩
  · ext z
    simp only [Set.mem_inter_iff, mem_openCylinder_iff, Set.mem_image, Metric.mem_ball,
      dist_zero_right]
    constructor
    · rintro ⟨⟨u, hu_ort, t, huR, htM, rfl⟩, hfr⟩
      let u' : ↥(ℝ ∙ v)ᗮ := ⟨u, hu_ort⟩
      have hu' : u' ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R := by
        simpa [Metric.mem_ball, dist_zero_right] using huR
      have hmemK : x + (u' : EuclideanSpace ℝ (Fin n)) + t • v ∈ K := hK_cl.frontier_subset hfr
      have hge : g u' ≤ t := (hinterval u' hu' t (abs_lt.mp htM).2.le).mp hmemK
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact ⟨u', huR, rfl⟩
      · exact absurd (hgt_int u' hu' t hgt (abs_lt.mp htM).2.le) hfr.2
    · rintro ⟨u, huR, rfl⟩
      have hu' : u ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R := by
        simpa [Metric.mem_ball, dist_zero_right] using huR
      have hgnn := hg_nonneg u (hS_ne u hu')
      have hglt := hg_lt_M u hu'
      refine ⟨⟨u, u.2, g u, huR, abs_lt.mpr ⟨by linarith, hglt⟩, rfl⟩, hg_fr u hu'⟩
  · ext z
    simp only [Set.mem_inter_iff, mem_openCylinder_iff, Set.mem_ofPred_eq, Metric.mem_ball,
      dist_zero_right]
    constructor
    · rintro ⟨⟨u, hu_ort, t, huR, htM, rfl⟩, hmemK⟩
      let u' : ↥(ℝ ∙ v)ᗮ := ⟨u, hu_ort⟩
      have hu' : u' ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R := by
        simpa [Metric.mem_ball, dist_zero_right] using huR
      have hge : g u' ≤ t := (hinterval u' hu' t (abs_lt.mp htM).2.le).mp hmemK
      exact ⟨u', huR, t, ⟨hge, (abs_lt.mp htM).2⟩, rfl⟩
    · rintro ⟨u, huR, t, ⟨hge, htM⟩, rfl⟩
      have hu' : u ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R := by
        simpa [Metric.mem_ball, dist_zero_right] using huR
      have hgnn := hg_nonneg u (hS_ne u hu')
      refine ⟨⟨u, u.2, t, huR, abs_lt.mpr ⟨by linarith, htM⟩, rfl⟩,
        (hinterval u hu' t htM.le).mpr hge⟩

/-- For a closed convex domain $K$ and $x \in \partial K$, there exists an orthogonal boundary
graph chart at $x$ along an inward supporting unit normal $v$ with a convex graphing function. -/
theorem exists_convex_boundaryChartAt {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosedConvexDomain K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (R M : ℝ)
      (Φ : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ),
      IsInwardUnitNormal K x v ∧ HasBoundaryChartAt K x v R M Φ f ∧
        ConvexOn ℝ (Metric.ball 0 R) f := by
  have hn : 1 ≤ n := pos_of_mem_frontier hx
  rcases isClosedConvexDomain_iff.mp hK with ⟨hK_cl, _, _⟩
  obtain ⟨v, R, M, g, hv, hR, hM, hg_conv, _, _, hfr_eq, hK_eq⟩ :=
    exists_convex_graph_inter_openCylinder hK hx
  obtain ⟨Φ, hΦ⟩ := exists_linearIsometryEquiv_toLp_zero_one hn hv.norm_eq_one
  have hΦ_orth : ∀ y' : EuclideanSpace ℝ (Fin (n - 1)),
      Φ (WithLp.toLp 2 (y', 0)) ∈ (ℝ ∙ v)ᗮ := fun y' ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ← hΦ, Φ.inner_map_map,
      WithLp.prod_inner_apply]
    simp
  let ψ : EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] ↥(ℝ ∙ v)ᗮ :=
    { toFun := fun y' ↦ ⟨Φ (WithLp.toLp 2 (y', 0)), hΦ_orth y'⟩
      map_add' := fun a b ↦ Subtype.ext <| by
        change Φ (WithLp.toLp 2 (a + b, 0)) =
          Φ (WithLp.toLp 2 (a, 0)) + Φ (WithLp.toLp 2 (b, 0))
        rw [← map_add]; congr 1
        exact WithLp.ofLp_injective 2 (Prod.ext rfl (by simp))
      map_smul' := fun c a ↦ Subtype.ext <| by
        change Φ (WithLp.toLp 2 (c • a, 0)) = c • Φ (WithLp.toLp 2 (a, 0))
        rw [← map_smul]; congr 1
        exact WithLp.ofLp_injective 2 (Prod.ext rfl (by simp))
      invFun := fun u ↦ (Φ.symm (u : EuclideanSpace ℝ (Fin n))).fst
      left_inv := fun y' ↦ by simp
      right_inv := fun u ↦ Subtype.ext <| by
        have hu_orth : ⟪(u : EuclideanSpace ℝ (Fin n)), v⟫_ℝ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2
        have hsnd : (Φ.symm (u : EuclideanSpace ℝ (Fin n))).snd = 0 := by
          have h1 : ⟪Φ (Φ.symm (u : EuclideanSpace ℝ (Fin n))),
              Φ (WithLp.toLp 2 (0, 1))⟫_ℝ = 0 := by
            rw [Φ.apply_symm_apply, hΦ]; exact hu_orth
          rw [Φ.inner_map_map, WithLp.prod_inner_apply] at h1
          simpa using h1
        change Φ (WithLp.toLp 2 ((Φ.symm (u : EuclideanSpace ℝ (Fin n))).fst, 0)) =
          (u : EuclideanSpace ℝ (Fin n))
        have hp_eq :
            WithLp.toLp 2 ((Φ.symm (u : EuclideanSpace ℝ (Fin n))).fst, (0 : ℝ)) =
              Φ.symm (u : EuclideanSpace ℝ (Fin n)) :=
          WithLp.ofLp_injective 2 (Prod.ext rfl hsnd.symm)
        rw [hp_eq, Φ.apply_symm_apply]
      norm_map' := fun y' ↦ by
        change ‖Φ (WithLp.toLp 2 (y', 0))‖ = ‖y'‖
        rw [Φ.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        simp }
  let f : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun y' ↦ g (ψ y')
  have hf_conv : ConvexOn ℝ (Metric.ball 0 R) f := by
    refine ⟨convex_ball 0 R, fun x' hx' y' hy' a b ha hb hab ↦ ?_⟩
    have hx'' : ψ x' ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R := by
      simpa [Metric.mem_ball, dist_zero_right, ψ.norm_map] using hx'
    have hy'' : ψ y' ∈ Metric.ball (0 : ↥(ℝ ∙ v)ᗮ) R := by
      simpa [Metric.mem_ball, dist_zero_right, ψ.norm_map] using hy'
    simpa [f, map_add, map_smul] using hg_conv.2 hx'' hy'' ha hb hab
  have hΦ_decomp : ∀ (y' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
      Φ (WithLp.toLp 2 (y', t)) = (ψ y' : EuclideanSpace ℝ (Fin n)) + t • v := fun y' t ↦ by
    have hsplit : WithLp.toLp 2 (y', t) =
        WithLp.toLp 2 (y', 0) + t • WithLp.toLp 2 (0, 1) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
    rw [hsplit, map_add, map_smul, hΦ]; rfl
  have hcyl_iff : ∀ z, z ∈ openCylinder x v R M ↔
      ‖(Φ.symm (z - x)).fst‖ < R ∧ |(Φ.symm (z - x)).snd| < M := fun z ↦ by
    rw [mem_openCylinder_iff_of_norm_eq_one hv.norm_eq_one]
    set p := Φ.symm (z - x)
    have hzx : z - x = Φ p := (Φ.apply_symm_apply (z - x)).symm
    have hinner : ⟪z - x, v⟫_ℝ = p.snd := by
      rw [hzx, ← hΦ, Φ.inner_map_map, WithLp.prod_inner_apply]; simp
    have hfst_decomp : p - p.snd • WithLp.toLp 2 (0, 1) = WithLp.toLp 2 (p.fst, 0) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
    have hnorm : ‖(z - x) - ⟪z - x, v⟫_ℝ • v‖ = ‖p.fst‖ := by
      rw [hinner, hzx, ← hΦ, ← map_smul, ← map_sub, Φ.norm_map, hfst_decomp,
        ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp
    rw [hnorm, hinner]
  have hchart : HasBoundaryChartAt K x v R M Φ f := by
    rw [hasBoundaryChartAt_iff]
    refine ⟨(isInwardUnitNormal_iff.mp hv).1, hR, hM, hΦ, ?_, ?_⟩
    · ext p
      constructor
      · rintro ⟨⟨hp1, hp2⟩, z, hz_fr, rfl⟩
        have hzc : z ∈ openCylinder x v R M ∩ frontier K :=
          ⟨(hcyl_iff z).mpr ⟨hp1, hp2⟩, hz_fr⟩
        rw [hfr_eq] at hzc
        rcases hzc with ⟨u, huR, rfl⟩
        refine ⟨ψ.symm u, ?_, ?_⟩
        · simpa [Metric.mem_ball, dist_zero_right, ψ.symm.norm_map] using huR
        · have hu_eq : (u : EuclideanSpace ℝ (Fin n)) + g u • v =
              Φ (WithLp.toLp 2 (ψ.symm u, f (ψ.symm u))) := by
            rw [hΦ_decomp]; simp [f]
          have heq : (x + ↑u + g u • v) - x = Φ (WithLp.toLp 2 (ψ.symm u, f (ψ.symm u))) := by
            rw [← hu_eq]; abel
          change WithLp.toLp 2 (ψ.symm u, f (ψ.symm u)) = Φ.symm ((x + ↑u + g u • v) - x)
          rw [heq, Φ.symm_apply_apply]
      · rintro ⟨y', hy', rfl⟩
        have hmem_fr : x + Φ (WithLp.toLp 2 (y', f y')) ∈ openCylinder x v R M ∩ frontier K := by
          rw [hfr_eq]
          refine ⟨ψ y', ?_, ?_⟩
          · simpa [Metric.mem_ball, dist_zero_right, ψ.norm_map] using hy'
          · rw [hΦ_decomp]; simp [f, add_assoc]
        refine ⟨?_, _, hmem_fr.2, by simp⟩
        simpa using (hcyl_iff _).mp hmem_fr.1
    · rw [hK_cl.closure_eq]
      ext p
      constructor
      · rintro ⟨⟨hp1, hp2⟩, z, hzK, rfl⟩
        have hzc : z ∈ openCylinder x v R M ∩ K := ⟨(hcyl_iff z).mpr ⟨hp1, hp2⟩, hzK⟩
        rw [hK_eq] at hzc
        rcases hzc with ⟨u, huR, t, ht, rfl⟩
        refine ⟨ψ.symm u, ?_, t, ?_, ?_⟩
        · simpa [Metric.mem_ball, dist_zero_right, ψ.symm.norm_map] using huR
        · simpa [f] using ht
        · have hu_eq : (u : EuclideanSpace ℝ (Fin n)) + t • v =
              Φ (WithLp.toLp 2 (ψ.symm u, t)) := by
            rw [hΦ_decomp]; simp
          have heq : (x + ↑u + t • v) - x = Φ (WithLp.toLp 2 (ψ.symm u, t)) := by
            rw [← hu_eq]; abel
          exact ((congrArg Φ.symm heq).trans (Φ.symm_apply_apply _)).symm
      · rintro ⟨y', hy', t, ht, rfl⟩
        have hmem_K : x + Φ (WithLp.toLp 2 (y', t)) ∈ openCylinder x v R M ∩ K := by
          rw [hK_eq]
          refine ⟨ψ y', ?_, t, ?_, ?_⟩
          · simpa [Metric.mem_ball, dist_zero_right, ψ.norm_map] using hy'
          · simpa [f] using ht
          · rw [hΦ_decomp]; simp [add_assoc]
        refine ⟨?_, _, hmem_K.2, by simp⟩
        simpa using (hcyl_iff _).mp hmem_K.1
  exact ⟨v, R, M, Φ, f, hv, hchart, hf_conv⟩

/-- The boundary of every closed convex domain is a convex hypersurface. -/
theorem isConvexHypersurfaceBoundary_of_isClosedConvexDomain {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosedConvexDomain K) :
    IsConvexHypersurfaceBoundary K := by
  rw [isConvexHypersurfaceBoundary_iff]
  intro _ hx
  let ⟨v, R, M, Φ, f, _, hchart, hf⟩ := exists_convex_boundaryChartAt hK hx
  exact ⟨v, R, M, Φ, f, hchart, hf⟩

end Papers.arxiv_2610_36238
