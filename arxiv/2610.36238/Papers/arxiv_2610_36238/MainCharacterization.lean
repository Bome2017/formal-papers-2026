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
public import Papers.arxiv_2610_36238.Preliminaries

import Papers.arxiv_2610_36238.BoundaryRegularity
import Papers.arxiv_2610_36238.ParaboloidAIB

/-!
# Approximate Inner Ball Characterization of $C^{1,\alpha}$ Convex Bodies

Formalization under standard Lean axioms of the main approximate inner ball characterization
of convex bodies with $C^{1,\alpha}$ boundary, together with the converse regularity theorem for
closed convex domains, from Anthony Cappello, *An approximate inner ball condition characterizing
$C^{1,\alpha}$ convex bodies* (`arXiv:2610.36238`).

## Main declarations

- `exists_satisfiesAIB_of_isC1AlphaHypersurfaceBoundary`: every convex body $K \subseteq
  \mathbb{R}^n$ with boundary of class $C^{1,\alpha}$ ($0 < \alpha \le 1$) satisfies
  $\mathrm{AIB}(C \varepsilon^\beta, \varepsilon)$ for all $0 < \varepsilon \le \varepsilon_0$.
- `innerParallelDist`, `innerParallelDist_def`, `innerParallelDist_eq_norm_sub_metricProj`,
  `innerParallelUnitVec`, `innerParallelUnitVec_def`: distance $d_x = \mathrm{dist}(x, K_R)$ and
  unit projection direction $v_x = (\pi_{K_R}(x) - x) / d_x$ toward the inner parallel body $K_R$.
- `le_innerParallelDist_of_mem_frontier`, `infDist_innerBallUnion_eq_innerParallelDist_sub`,
  `innerParallelDist_bounds_of_satisfiesAIB`, `norm_innerParallelUnitVec_sub_le`: boundary bounds
  for $d_x$, the identity $\mathrm{dist}(x, K(R)) = d_x - R$, and the $(1/R)$-Lipschitz estimate
  for $x \mapsto v_x$ on $\partial K$.
- `norm_inwardUnitNormal_sub_innerParallelUnitVec_sq_le_of_infDist_le`,
  `norm_inwardUnitNormal_sub_innerParallelUnitVec_sq_le`: quantitative alignment bound
  $\|\nu - v_x\|^2 \le 2 \varepsilon / R$ for inward supporting unit normals.
- `eq_of_isInwardUnitNormal_of_forall_infDist_le`,
  `norm_inwardUnitNormal_sub_le_of_forall_infDist_le`,
  `unique_and_holder_inwardUnitNormal_on_subset_of_infDist_le`: pointwise normal uniqueness and
  reusable local $\alpha$-Hölder estimate on boundary subsets under local approximate inner ball
  distance bounds.
- `isC1AlphaHypersurfaceBoundary_of_exists_satisfiesAIB`: converse $C^{1,\alpha}$ boundary
  regularity theorem for closed convex domains ($\alpha > 0$).
- `isC1AlphaHypersurfaceBoundary_iff_exists_satisfiesAIB`: full equivalence between $C^{1,\alpha}$
  boundary regularity and $\mathrm{AIB}(C \varepsilon^\beta, \varepsilon)$ for convex bodies.

## Source correspondence

- Section 1 (`\label{thm1}`, lines 170–182):
  `isC1AlphaHypersurfaceBoundary_iff_exists_satisfiesAIB`,
  `isC1AlphaHypersurfaceBoundary_of_exists_satisfiesAIB`.
- Section 3 (lines 557–618, forward proof of Theorem 1.1):
  `exists_satisfiesAIB_of_isC1AlphaHypersurfaceBoundary`.
- Section 4 (`\eqref{eq 51}`, `\eqref{eq10}`, lines 621–635): `innerParallelDist`,
  `innerParallelUnitVec`, `le_innerParallelDist_of_mem_frontier`,
  `infDist_innerBallUnion_eq_innerParallelDist_sub`, `innerParallelDist_bounds_of_satisfiesAIB`,
  `norm_innerParallelUnitVec_sub_le`.
- Section 4 (`\label{lem6}`, `\eqref{eq11}`, lines 636–655):
  `norm_inwardUnitNormal_sub_innerParallelUnitVec_sq_le_of_infDist_le`,
  `norm_inwardUnitNormal_sub_innerParallelUnitVec_sq_le`.
- Section 4 (`\eqref{eq 52}`, `\eqref{eq 54}`, lines 657–677, converse proof of Theorem 1.1):
  `eq_of_isInwardUnitNormal_of_forall_infDist_le`,
  `norm_inwardUnitNormal_sub_le_of_forall_infDist_le`,
  `unique_and_holder_inwardUnitNormal_on_subset_of_infDist_le`,
  `isC1AlphaHypersurfaceBoundary_of_exists_satisfiesAIB`.
-/

public section
open scoped InnerProductSpace Pointwise Topology
namespace Papers.arxiv_2610_36238

/-! ### 1. Forward Direction: $C^{1,\alpha}$ Convex Bodies Satisfy $\mathrm{AIB}$ -/

/-- Homothetic shrinking of a closed ball inside a proper normed space preserving the distance to a
reference point and bounding the diameter relative to that point. -/
private theorem exists_shrunk_closedBall_of_infDist_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {p h : E} {R₁ R₂ ε : ℝ}
    (hR₂ : 0 < R₂) (hR : R₂ ≤ R₁) (hdist : Metric.infDist p (Metric.closedBall h R₁) ≤ ε) :
    ∃ h' : E, Metric.closedBall h' R₂ ⊆ Metric.closedBall h R₁ ∧
      (∃ w ∈ Metric.closedBall h' R₂, ‖w - p‖ ≤ ε) ∧
      ∀ z ∈ Metric.closedBall h' R₂, ‖z - p‖ ≤ ε + 2 * R₂ := by
  have hR₁ : 0 < R₁ := hR₂.trans_le hR
  obtain ⟨w, hw_mem, hw_dist⟩ :=
    Metric.isClosed_closedBall.exists_infDist_eq_dist (Metric.nonempty_closedBall.mpr hR₁.le) p
  have hwp : ‖w - p‖ ≤ ε := by
    rw [← dist_eq_norm, dist_comm, ← hw_dist]
    exact hdist
  rw [Metric.mem_closedBall, dist_eq_norm] at hw_mem
  let h' : E := h + (1 - R₂ / R₁) • (w - h)
  have h1_nonneg : 0 ≤ 1 - R₂ / R₁ := sub_nonneg.mpr ((div_le_one hR₁).mpr hR)
  have hdiv_nonneg : 0 ≤ R₂ / R₁ := div_nonneg hR₂.le hR₁.le
  have hsub : Metric.closedBall h' R₂ ⊆ Metric.closedBall h R₁ := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have hsplit : z - h = (z - h') + (1 - R₂ / R₁) • (w - h) := by simp only [h']; abel
    calc ‖z - h‖ ≤ ‖z - h'‖ + ‖(1 - R₂ / R₁) • (w - h)‖ := hsplit ▸ norm_add_le _ _
      _ = ‖z - h'‖ + (1 - R₂ / R₁) * ‖w - h‖ := by
          rw [norm_smul, Real.norm_of_nonneg h1_nonneg]
      _ ≤ R₂ + (1 - R₂ / R₁) * R₁ :=
          add_le_add hz (mul_le_mul_of_nonneg_left hw_mem h1_nonneg)
      _ = R₁ := by field_simp [hR₁.ne']; ring
  have hw_mem' : w ∈ Metric.closedBall h' R₂ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hwh' : w - h' = (R₂ / R₁) • (w - h) := by
      calc w - h' = (1 : ℝ) • (w - h) - (1 - R₂ / R₁) • (w - h) := by
            simp only [h', one_smul]; abel
        _ = (R₂ / R₁) • (w - h) := by rw [← sub_smul]; ring_nf
    calc ‖w - h'‖ = (R₂ / R₁) * ‖w - h‖ := by
          rw [hwh', norm_smul, Real.norm_of_nonneg hdiv_nonneg]
      _ ≤ (R₂ / R₁) * R₁ := mul_le_mul_of_nonneg_left hw_mem hdiv_nonneg
      _ = R₂ := div_mul_cancel₀ R₂ hR₁.ne'
  refine ⟨h', hsub, ⟨w, hw_mem', hwp⟩, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz hw_mem'
  have hzw : ‖z - w‖ ≤ 2 * R₂ := by
    calc ‖z - w‖ = ‖(z - h') - (w - h')‖ := by abel_nf
      _ ≤ ‖z - h'‖ + ‖w - h'‖ := norm_sub_le _ _
      _ ≤ R₂ + R₂ := add_le_add hz hw_mem'
      _ = 2 * R₂ := by ring
  calc ‖z - p‖ = ‖(z - w) + (w - p)‖ := by abel_nf
    _ ≤ ‖z - w‖ + ‖w - p‖ := norm_add_le _ _
    _ ≤ 2 * R₂ + ε := add_le_add hzw hwp
    _ = ε + 2 * R₂ := by ring

/-- Local cylinder inner ball construction near a boundary point $x \in \partial K$ of a closed
$C^{1,\alpha}$ domain ($0 < \alpha \le 1$). -/
private theorem exists_local_cylinder_innerBall_of_c1AlphaChart {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcl : IsClosed K)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K)
    (hc1a : IsC1AlphaHypersurfaceBoundary α K) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (r M C_x ε_x : ℝ),
      ‖v‖ = 1 ∧ 0 < r ∧ 0 < M ∧ 0 < C_x ∧ 0 < ε_x ∧
      ∀ ε, 0 < ε → ε ≤ ε_x →
        (innerParallel K (C_x * ε ^ holderDualExp α)).Nonempty ∧
        ∀ y ∈ openCylinder x v r M ∩ frontier K,
          Metric.infDist y (innerBallUnion K (C_x * ε ^ holderDualExp α)) ≤ ε := by
  obtain ⟨v, R₀, M, Φ, f, hchart₀, hf₀⟩ := (isC1AlphaHypersurfaceBoundary_iff.mp hc1a) x hx
  rcases hasBoundaryChartAt_iff.mp hchart₀ with ⟨hv_sph, hR₀, hM, _, _, _⟩
  have hv_norm : ‖v‖ = 1 := by simpa using hv_sph
  have hf0 : f 0 = 0 := hchart₀.apply_zero hx
  have hf_cont : ContinuousAt f 0 :=
    (isC1AlphaOn_iff.mp hf₀).1.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR₀))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.continuousAt_iff.mp hf_cont (M / 2) (half_pos hM)
  let r : ℝ := min (R₀ / 4) (r₁ / 2)
  have hr : 0 < r := lt_min (by linarith) (half_pos hr₁)
  have h2r_lt : 2 * r < R₀ := by
    have hle : r ≤ R₀ / 4 := min_le_left _ _
    linarith
  have hr_lt_2r : r < 2 * r := by linarith
  have hchart_r : HasBoundaryChartAt K x v r M Φ f :=
    hchart₀.mono_radius hr (hr_lt_2r.trans h2r_lt).le
  have hchart_2r : HasBoundaryChartAt K x v (2 * r) M Φ f :=
    hchart₀.mono_radius (by positivity) h2r_lt.le
  have hf_le_half : ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r, f y' ≤ M / 2 := by
    intro y' hy'
    have hy'_r₁ : dist y' 0 < r₁ := by
      have h1 : dist y' 0 < r := Metric.mem_ball.mp hy'
      have h2 : r ≤ r₁ / 2 := min_le_right _ _
      linarith
    have hdist := Real.dist_eq (f y') (f 0) ▸ hr₁_sub hy'_r₁
    linarith [(abs_lt.mp hdist).2, hf0]
  have hf_2r : IsC1AlphaOn α f (Metric.ball 0 (2 * r)) :=
    hf₀.mono (Metric.ball_subset_ball h2r_lt.le)
  obtain ⟨C₁, hC₁, ε₁, hε₁, hloc⟩ :=
    exists_closedBall_epigraph_and_norm_sub_le_of_isC1AlphaOn_ball hα₀ hα₁ hr hf_2r
  let δ : ℝ := min r (M / 2)
  have hδ : 0 < δ := lt_min hr (half_pos hM)
  let C_x : ℝ := min C₁ (δ / 8)
  have hC_x : 0 < C_x := lt_min hC₁ (by positivity)
  let ε_x : ℝ := min ε₁ (min (δ / 4) 1)
  have hε_x : 0 < ε_x := lt_min hε₁ (lt_min (by positivity) one_pos)
  refine ⟨v, r, M, C_x, ε_x, hv_norm, hr, hM, hC_x, hε_x, fun ε hε hε_le ↦ ?_⟩
  let β : ℝ := holderDualExp α
  have hβ_nonneg : 0 ≤ β := holderDualExp_nonneg hα₀ hα₁
  have hε_pow_pos : 0 < ε ^ β := Real.rpow_pos_of_pos hε β
  let R₁ : ℝ := C₁ * ε ^ β
  let R₂ : ℝ := C_x * ε ^ β
  have hR₂ : 0 < R₂ := mul_pos hC_x hε_pow_pos
  have hR₂_le : R₂ ≤ R₁ := mul_le_mul_of_nonneg_right (min_le_left _ _) hε_pow_pos.le
  have hε_le_ε₁ : ε ≤ ε₁ := hε_le.trans (min_le_left _ _)
  have hε_le_one : ε ≤ 1 := hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrad_lt_M2 : ε + 2 * R₂ < M / 2 := by
    have hpow_le_one : ε ^ β ≤ 1 := by
      calc ε ^ β ≤ (1 : ℝ) ^ β := Real.rpow_le_rpow hε.le hε_le_one hβ_nonneg
        _ = 1 := Real.one_rpow β
    have hC_le : C_x ≤ δ / 8 := min_le_right _ _
    have hε_le_d4 : ε ≤ δ / 4 := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_le : δ ≤ M / 2 := min_le_right _ _
    have h2R₂ : 2 * R₂ ≤ δ / 4 := by
      calc 2 * R₂ = 2 * C_x * ε ^ β := by simp only [R₂]; ring
        _ ≤ 2 * (δ / 8) * 1 :=
            mul_le_mul (by linarith) hpow_le_one hε_pow_pos.le (by positivity)
        _ = δ / 4 := by ring
    linarith
  have hpt : ∀ y' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
      ∃ c ∈ innerParallel K R₂,
        Metric.infDist (x + Φ (graphPoint f y')) (innerBallUnion K R₂) ≤ ε := by
    intro y' hy'
    obtain ⟨h₀, hh₀_sub, hh₀_dist, -⟩ := hloc ε hε hε_le_ε₁ y' hy'
    obtain ⟨h', hh'_sub, ⟨w, hw_mem, hwp⟩, hnorm_z⟩ :=
      exists_shrunk_closedBall_of_infDist_le hR₂ hR₂_le hh₀_dist
    have hh'_epi : Metric.closedBall h' R₂ ⊆ epigraph (Metric.ball 0 (2 * r)) f :=
      hh'_sub.trans hh₀_sub
    let c : EuclideanSpace ℝ (Fin n) := x + Φ h'
    have hc_par : c ∈ innerParallel K R₂ := by
      refine (mem_innerParallel_iff_subset hR₂.le).mpr fun u hu ↦ ?_
      let z : WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) := Φ.symm (u - x)
      have hz_ball : z ∈ Metric.closedBall h' R₂ := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        have heq : z - h' = Φ.symm (u - c) := by
          simp only [z, c, map_sub, map_add, Φ.symm_apply_apply]; abel
        rw [heq, Φ.symm.norm_map]
        exact hu
      have hz_epi := mem_epigraph_iff.mp (hh'_epi hz_ball)
      have hz_norm := hnorm_z z hz_ball
      have hzsnd_sub : |z.snd - f y'| ≤ ‖z - graphPoint f y'‖ := by
        have hsq : |z.snd - f y'| ^ 2 ≤ ‖z - graphPoint f y'‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_snd, graphPoint_snd,
            Real.norm_eq_abs, sq_abs]
          linarith [sq_nonneg ‖(z - graphPoint f y').fst‖]
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      have hz_lt_M : z.snd < M := by
        have hfy' := hf_le_half y' hy'
        have habs := (abs_le.mp (hzsnd_sub.trans hz_norm)).2
        linarith
      have hu_eq : u = x + Φ (WithLp.toLp 2 (z.fst, z.snd)) := by
        have hz_pair : WithLp.toLp 2 (z.fst, z.snd) = z := WithLp.ofLp_injective 2 rfl
        rw [hz_pair]; simp [z]
      rw [hu_eq, ← hcl.closure_eq]
      exact hchart_2r.mem_closure hz_epi.1 hz_epi.2 hz_lt_M
    let w' : EuclideanSpace ℝ (Fin n) := x + Φ w
    have hw'_union : w' ∈ innerBallUnion K R₂ := by
      refine mem_innerBallUnion_iff.mpr ⟨c, hc_par, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hw_mem ⊢
      have heq : w' - c = Φ (w - h') := by
        change (x + Φ w) - (x + Φ h') = Φ (w - h')
        rw [add_sub_add_left_eq_sub, ← map_sub]
      rw [heq, Φ.norm_map]
      exact hw_mem
    have hdist_le : Metric.infDist (x + Φ (graphPoint f y')) (innerBallUnion K R₂) ≤ ε := by
      calc Metric.infDist (x + Φ (graphPoint f y')) (innerBallUnion K R₂)
          ≤ dist (x + Φ (graphPoint f y')) w' := Metric.infDist_le_dist_of_mem hw'_union
        _ = ‖w - graphPoint f y'‖ := by
            have heq : w' - (x + Φ (graphPoint f y')) = Φ (w - graphPoint f y') := by
              change (x + Φ w) - (x + Φ (graphPoint f y')) = Φ (w - graphPoint f y')
              rw [add_sub_add_left_eq_sub, ← map_sub]
            rw [dist_comm, dist_eq_norm, heq, Φ.norm_map]
        _ ≤ ε := hwp
    exact ⟨c, hc_par, hdist_le⟩
  obtain ⟨c₀, hc₀, -⟩ := hpt 0 (Metric.mem_ball_self hr)
  refine ⟨⟨c₀, hc₀⟩, fun y hy ↦ ?_⟩
  rw [hchart_r.openCylinder_inter_frontier] at hy
  rcases hy with ⟨y', hy', rfl⟩
  change Metric.infDist (x + Φ (WithLp.toLp 2 (y', f y'))) (innerBallUnion K R₂) ≤ ε
  rw [← graphPoint_def]
  exact (hpt y' hy').choose_spec.2

/-- Every convex body $K \subseteq \mathbb{R}^n$ whose boundary is a $C^{1,\alpha}$ hypersurface
($0 < \alpha \le 1$) satisfies $\mathrm{AIB}(C \varepsilon^\beta, \varepsilon)$ for all
$0 < \varepsilon \le \varepsilon_0$, where $\beta = (1 - \alpha)/(1 + \alpha)$. -/
theorem exists_satisfiesAIB_of_isC1AlphaHypersurfaceBoundary {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hc1a : IsC1AlphaHypersurfaceBoundary α K) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      SatisfiesAIB K (C * ε ^ holderDualExp α) ε := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · obtain ⟨x₀, hx₀⟩ := (isConvexBody_iff.mp hK).2.2
    have hx₀_K : x₀ ∈ K := interior_subset hx₀
    have hK_univ : K = Set.univ := by
      ext y; simp [Subsingleton.elim y x₀, hx₀_K]
    refine ⟨1, one_pos, 1, one_pos, fun ε hε _ ↦ ?_⟩
    let R : ℝ := 1 * ε ^ holderDualExp α
    have hR_pos : 0 < R := mul_pos one_pos (Real.rpow_pos_of_pos hε _)
    have h0_par : (0 : EuclideanSpace ℝ (Fin 0)) ∈ innerParallel K R := by
      rw [hK_univ, mem_innerParallel_iff_subset hR_pos.le]
      exact Set.subset_univ _
    have h0_union : (0 : EuclideanSpace ℝ (Fin 0)) ∈ innerBallUnion K R :=
      mem_innerBallUnion_iff.mpr ⟨0, h0_par, Metric.mem_closedBall_self hR_pos.le⟩
    rw [satisfiesAIB_iff]
    refine ⟨⟨0, h0_par⟩, fun y _ ↦ ?_⟩
    rw [Subsingleton.elim y 0, Metric.infDist_zero_of_mem h0_union]
    exact hε.le
  · have : NeZero n := ⟨hn_pos.ne'⟩
    have hcomp : IsCompact K := (isConvexBody_iff.mp hK).2.1
    have hcl : IsClosed K := hcomp.isClosed
    have hloc_all : ∀ p : ↥(frontier K),
        ∃ (v : EuclideanSpace ℝ (Fin n)) (r M C_x ε_x : ℝ),
          ‖v‖ = 1 ∧ 0 < r ∧ 0 < M ∧ 0 < C_x ∧ 0 < ε_x ∧
          ∀ ε, 0 < ε → ε ≤ ε_x →
            (innerParallel K (C_x * ε ^ holderDualExp α)).Nonempty ∧
            ∀ y ∈ openCylinder (p : EuclideanSpace ℝ (Fin n)) v r M ∩ frontier K,
              Metric.infDist y (innerBallUnion K (C_x * ε ^ holderDualExp α)) ≤ ε :=
      fun p ↦ exists_local_cylinder_innerBall_of_c1AlphaChart hcl hα₀ hα₁ p.2 hc1a
    let v : ↥(frontier K) → EuclideanSpace ℝ (Fin n) := fun p ↦ (hloc_all p).choose
    let r : ↥(frontier K) → ℝ := fun p ↦ (hloc_all p).choose_spec.choose
    let M : ↥(frontier K) → ℝ := fun p ↦ (hloc_all p).choose_spec.choose_spec.choose
    let C_loc : ↥(frontier K) → ℝ :=
      fun p ↦ (hloc_all p).choose_spec.choose_spec.choose_spec.choose
    let ε_loc : ↥(frontier K) → ℝ :=
      fun p ↦ (hloc_all p).choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hspec := fun p : ↥(frontier K) ↦
      (hloc_all p).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hcomp_fr : IsCompact (frontier K) :=
      hcomp.of_isClosed_subset isClosed_frontier (frontier_subset_iff_isClosed.mpr hcl)
    obtain ⟨s, hcover⟩ := hcomp_fr.elim_finite_subcover
      (fun p : ↥(frontier K) ↦ openCylinder (p : EuclideanSpace ℝ (Fin n)) (v p) (r p) (M p))
      (fun p ↦ isOpen_openCylinder (hspec p).1)
      (fun y hy ↦ Set.mem_iUnion.mpr
        ⟨⟨y, hy⟩, self_mem_openCylinder y _ (hspec ⟨y, hy⟩).2.1 (hspec ⟨y, hy⟩).2.2.1⟩)
    obtain ⟨y₀, hy₀⟩ := frontier_nonempty_of_isConvexBody hK
    have hs_ne : s.Nonempty := by
      have hy₀_mem := hcover hy₀
      rw [Set.mem_iUnion₂] at hy₀_mem
      rcases hy₀_mem with ⟨i, hi, -⟩
      exact ⟨i, hi⟩
    let C : ℝ := s.inf' hs_ne C_loc
    let ε₀ : ℝ := s.inf' hs_ne ε_loc
    have hC_pos : 0 < C := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ (hspec p).2.2.2.1
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ (hspec p).2.2.2.2.1
    refine ⟨C, hC_pos, ε₀, hε₀_pos, fun ε hε hε_le ↦ ?_⟩
    let β : ℝ := holderDualExp α
    have hε_pow_pos : 0 < ε ^ β := Real.rpow_pos_of_pos hε β
    let R : ℝ := C * ε ^ β
    have hR_pos : 0 < R := mul_pos hC_pos hε_pow_pos
    obtain ⟨i₀, hi₀⟩ := hs_ne
    have hne_i₀ : (innerParallel K (C_loc i₀ * ε ^ β)).Nonempty :=
      ((hspec i₀).2.2.2.2.2 ε hε (hε_le.trans (Finset.inf'_le ε_loc hi₀))).1
    have hne_R : (innerParallel K R).Nonempty :=
      hne_i₀.mono (innerParallel_anti
        (mul_le_mul_of_nonneg_right (Finset.inf'_le C_loc hi₀) hε_pow_pos.le))
    refine satisfiesAIB_of_frontier_infDist_le hK hR_pos hne_R (fun y hy ↦ ?_)
    have hy_cov := hcover hy
    rw [Set.mem_iUnion₂] at hy_cov
    rcases hy_cov with ⟨p, hp_s, hy_cyl⟩
    let Rp : ℝ := C_loc p * ε ^ β
    have hR_le_Rp : R ≤ Rp :=
      mul_le_mul_of_nonneg_right (Finset.inf'_le C_loc hp_s) hε_pow_pos.le
    have hε_le_p : ε ≤ ε_loc p := hε_le.trans (Finset.inf'_le ε_loc hp_s)
    rcases (hspec p).2.2.2.2.2 ε hε hε_le_p with ⟨hne_p, hdist_p⟩
    have hne_union_p : (innerBallUnion K Rp).Nonempty :=
      (innerBallUnion_nonempty_iff (hR_pos.trans_le hR_le_Rp).le).mpr hne_p
    exact (Metric.infDist_le_infDist_of_subset
      (innerBallUnion_anti hR_pos hR_le_Rp) hne_union_p).trans (hdist_p y ⟨hy_cyl, hy⟩)

/-! ### 2. Inner Parallel Distance and Normalized Projection Direction -/

/-- Distance $d_x = \mathrm{dist}(x, K_R)$ from $x \in \mathbb{R}^n$ to the inner parallel body
$K_R$. -/
noncomputable def innerParallelDist {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Metric.infDist x (innerParallel K R)

theorem innerParallelDist_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    innerParallelDist K R x = Metric.infDist x (innerParallel K R) := by rfl

/-- For a closed convex set $K$ with $K_R \neq \emptyset$ ($R \ge 0$), the inner parallel distance
equals $\|x - \pi_{K_R}(x)\|$. -/
theorem innerParallelDist_eq_norm_sub_metricProj {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hne : (innerParallel K R).Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin n)) :
    innerParallelDist K R x =
      ‖x - metricProj (innerParallel K R) hne (isClosed_innerParallel hcl)
        (convex_innerParallel hconv hR) x‖ :=
  (norm_sub_metricProj_eq_infDist hne (isClosed_innerParallel hcl)
    (convex_innerParallel hconv hR) x).symm

/-- Normalized projection direction $v_x = (\pi_{K_R}(x) - x) / d_x$ toward the inner parallel body
$K_R$. -/
noncomputable def innerParallelUnitVec {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (hne : (innerParallel K R).Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (innerParallelDist K R x)⁻¹ •
    (metricProj (innerParallel K R) hne (isClosed_innerParallel hcl)
      (convex_innerParallel hconv hR) x - x)

theorem innerParallelUnitVec_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ)
    (hne : (innerParallel K R).Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin n)) :
    innerParallelUnitVec K R hne hcl hconv hR x =
      (innerParallelDist K R x)⁻¹ •
        (metricProj (innerParallel K R) hne (isClosed_innerParallel hcl)
          (convex_innerParallel hconv hR) x - x) := by rfl

/-- Every boundary point $x \in \partial K$ has distance at least $R$ from a nonempty inner
parallel body $K_R$. -/
theorem le_innerParallelDist_of_mem_frontier {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hne : (innerParallel K R).Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K) :
    R ≤ innerParallelDist K R x := by
  rw [innerParallelDist_def, Metric.le_infDist hne]
  intro z hz
  by_contra hlt
  push Not at hlt
  have hx_int : x ∈ interior K :=
    interior_maximal (Metric.ball_subset_closedBall.trans (mem_innerParallel_iff.mp hz).2)
      Metric.isOpen_ball hlt
  exact hx.2 hx_int

/-- For $x \in \partial K$ and $R > 0$ with $K_R \neq \emptyset$, the vector $v_x$ has unit norm. -/
theorem norm_innerParallelUnitVec {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hne : (innerParallel K R).Nonempty) (hcl : IsClosed K) (hconv : Convex ℝ K)
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K) :
    ‖innerParallelUnitVec K R hne hcl hconv hR.le x‖ = 1 := by
  have hd_pos : 0 < innerParallelDist K R x :=
    hR.trans_le (le_innerParallelDist_of_mem_frontier hne hx)
  rw [innerParallelUnitVec_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
    norm_sub_rev, ← innerParallelDist_eq_norm_sub_metricProj hne hcl hconv hR.le x]
  exact inv_mul_cancel₀ hd_pos.ne'

/-- For a closed convex set $K$, $R > 0$ with $K_R \neq \emptyset$, and $x \in \partial K$,
$\mathrm{dist}(x, K(R)) = \mathrm{dist}(x, K_R) - R$. -/
theorem infDist_innerBallUnion_eq_innerParallelDist_sub {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcl : IsClosed K) (hconv : Convex ℝ K)
    {R : ℝ} (hR : 0 < R) (hne : (innerParallel K R).Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K) :
    Metric.infDist x (innerBallUnion K R) = innerParallelDist K R x - R := by
  set d := innerParallelDist K R x
  set p := metricProj (innerParallel K R) hne (isClosed_innerParallel hcl)
    (convex_innerParallel hconv hR.le) x
  have hd_ge : R ≤ d := le_innerParallelDist_of_mem_frontier hne hx
  have hd_pos : 0 < d := hR.trans_le hd_ge
  have hp_mem : p ∈ innerParallel K R :=
    metricProj_mem hne (isClosed_innerParallel hcl) (convex_innerParallel hconv hR.le) x
  have hxp_norm : ‖x - p‖ = d :=
    (innerParallelDist_eq_norm_sub_metricProj hne hcl hconv hR.le x).symm
  refine le_antisymm ?_ ?_
  · let w : EuclideanSpace ℝ (Fin n) := p + (R / d) • (x - p)
    have hw_union : w ∈ innerBallUnion K R := by
      refine mem_innerBallUnion_iff.mpr ⟨p, hp_mem, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hwp : w - p = (R / d) • (x - p) := by simp [w]
      rw [hwp, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hd_pos.le), hxp_norm,
        div_mul_cancel₀ R hd_pos.ne']
    have h1_nonneg : 0 ≤ 1 - R / d := sub_nonneg.mpr ((div_le_one hd_pos).mpr hd_ge)
    calc Metric.infDist x (innerBallUnion K R) ≤ dist x w :=
          Metric.infDist_le_dist_of_mem hw_union
      _ = ‖x - w‖ := dist_eq_norm x w
      _ = ‖(1 - R / d) • (x - p)‖ := by
          congr 1; simp only [w, sub_smul, one_smul]; abel
      _ = (1 - R / d) * d := by
          rw [norm_smul, Real.norm_of_nonneg h1_nonneg, hxp_norm]
      _ = d - R := by field_simp [hd_pos.ne']
  · have hne_u : (innerBallUnion K R).Nonempty := (innerBallUnion_nonempty_iff hR.le).mpr hne
    rw [Metric.le_infDist hne_u]
    intro w hw
    rcases mem_innerBallUnion_iff.mp hw with ⟨z, hz, hwz⟩
    rw [Metric.mem_closedBall] at hwz
    have hdz : d ≤ dist x z := Metric.infDist_le_dist_of_mem hz
    have htri : dist x z ≤ dist x w + dist w z := dist_triangle x w z
    linarith

/-- Two-sided bounds $R \le d_x \le R + \varepsilon$ on $\partial K$ when $K$ satisfies
$\mathrm{AIB}(R, \varepsilon)$. -/
theorem innerParallelDist_bounds_of_satisfiesAIB {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcl : IsClosed K) (hconv : Convex ℝ K)
    {R ε : ℝ} (hR : 0 < R) (haib : SatisfiesAIB K R ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K) :
    R ≤ innerParallelDist K R x ∧ innerParallelDist K R x ≤ R + ε := by
  rcases satisfiesAIB_iff.mp haib with ⟨hne, hdist_all⟩
  have hd_ge : R ≤ innerParallelDist K R x := le_innerParallelDist_of_mem_frontier hne hx
  have hdist : Metric.infDist x (innerBallUnion K R) ≤ ε := hdist_all x (hcl.frontier_subset hx)
  rw [infDist_innerBallUnion_eq_innerParallelDist_sub hcl hconv hR hne hx] at hdist
  exact ⟨hd_ge, by linarith⟩

/-- The normalized inner parallel direction $x \mapsto v_x$ is $(1/R)$-Lipschitz on $\partial K$. -/
theorem norm_innerParallelUnitVec_sub_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcl : IsClosed K) (hconv : Convex ℝ K)
    {R : ℝ} (hR : 0 < R) (hne : (innerParallel K R).Nonempty)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K) (hy : y ∈ frontier K) :
    ‖innerParallelUnitVec K R hne hcl hconv hR.le x -
      innerParallelUnitVec K R hne hcl hconv hR.le y‖ ≤ (1 / R) * ‖x - y‖ := by
  set px := metricProj (innerParallel K R) hne (isClosed_innerParallel hcl)
    (convex_innerParallel hconv hR.le) x
  set py := metricProj (innerParallel K R) hne (isClosed_innerParallel hcl)
    (convex_innerParallel hconv hR.le) y
  have hdx : R ≤ Metric.infDist x (innerParallel K R) :=
    le_innerParallelDist_of_mem_frontier hne hx
  have hdy : R ≤ Metric.infDist y (innerParallel K R) :=
    le_innerParallelDist_of_mem_frontier hne hy
  have hvx : innerParallelUnitVec K R hne hcl hconv hR.le x = -(‖x - px‖⁻¹ • (x - px)) := by
    rw [innerParallelUnitVec_def,
      innerParallelDist_eq_norm_sub_metricProj hne hcl hconv hR.le x, ← smul_neg, neg_sub]
  have hvy : innerParallelUnitVec K R hne hcl hconv hR.le y = -(‖y - py‖⁻¹ • (y - py)) := by
    rw [innerParallelUnitVec_def,
      innerParallelDist_eq_norm_sub_metricProj hne hcl hconv hR.le y, ← smul_neg, neg_sub]
  rw [hvx, hvy, neg_sub_neg, norm_sub_rev]
  exact norm_unit_sub_metricProj_le hne (isClosed_innerParallel hcl)
    (convex_innerParallel hconv hR.le) hR hdx hdy

/-! ### 3. Quantitative Alignment of Inward Unit Normals with $v_x$ -/

/-- Pointwise quantitative alignment bound: if $x \in \partial K$ satisfies
$\mathrm{dist}(x, K(R)) \le \varepsilon$ ($R > 0$, $K_R \neq \emptyset$), then every inward
supporting unit normal $\nu$ to $K$ at $x$ satisfies $\|\nu - v_x\|^2 \le 2 \varepsilon / R$. -/
theorem norm_inwardUnitNormal_sub_innerParallelUnitVec_sq_le_of_infDist_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcl : IsClosed K) (hconv : Convex ℝ K)
    {R ε : ℝ} (hR : 0 < R) (hne : (innerParallel K R).Nonempty)
    {x ν : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K)
    (hdist : Metric.infDist x (innerBallUnion K R) ≤ ε)
    (hν : IsInwardUnitNormal K x ν) :
    ‖ν - innerParallelUnitVec K R hne hcl hconv hR.le x‖ ^ 2 ≤ 2 * ε / R := by
  set d := innerParallelDist K R x
  set p := metricProj (innerParallel K R) hne (isClosed_innerParallel hcl)
    (convex_innerParallel hconv hR.le) x
  set vx := innerParallelUnitVec K R hne hcl hconv hR.le x
  have hd_ge : R ≤ d := le_innerParallelDist_of_mem_frontier hne hx
  have hd_pos : 0 < d := hR.trans_le hd_ge
  have hd_sub : d - R ≤ ε := by
    rwa [infDist_innerBallUnion_eq_innerParallelDist_sub hcl hconv hR hne hx] at hdist
  have hν_norm : ‖ν‖ = 1 := hν.norm_eq_one
  have hvx_norm : ‖vx‖ = 1 := norm_innerParallelUnitVec hne hcl hconv hR hx
  have hp_mem : p ∈ innerParallel K R :=
    metricProj_mem hne (isClosed_innerParallel hcl) (convex_innerParallel hconv hR.le) x
  have hp_sub_mem : p - R • ν ∈ K := by
    refine (mem_innerParallel_iff.mp hp_mem).2 ?_
    rw [Metric.mem_closedBall, dist_eq_norm, show p - R • ν - p = -(R • ν) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hR.le, hν_norm, mul_one]
  have hsupp := (isInwardUnitNormal_iff.mp hν).2 (p - R • ν) hp_sub_mem
  have hpx_ge : R ≤ ⟪p - x, ν⟫_ℝ := by
    rw [show p - R • ν - x = (p - x) - R • ν by abel, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, hν_norm] at hsupp
    simp only [RCLike.conj_to_real, one_pow, mul_one] at hsupp
    linarith
  have hinner_ge : R / d ≤ ⟪ν, vx⟫_ℝ := by
    have hvx_eq : vx = d⁻¹ • (p - x) := rfl
    rw [real_inner_comm, hvx_eq, inner_smul_left]
    simp only [RCLike.conj_to_real]
    calc R / d = d⁻¹ * R := by ring
      _ ≤ d⁻¹ * ⟪p - x, ν⟫_ℝ := mul_le_mul_of_nonneg_left hpx_ge (inv_nonneg.mpr hd_pos.le)
  have hsq_eq : ‖ν - vx‖ ^ 2 = 2 * (1 - ⟪ν, vx⟫_ℝ) := by
    rw [norm_sub_sq_real, hν_norm, hvx_norm]; ring
  calc ‖ν - vx‖ ^ 2 = 2 * (1 - ⟪ν, vx⟫_ℝ) := hsq_eq
    _ ≤ 2 * (1 - R / d) := by linarith
    _ = 2 * (d - R) / d := by field_simp [hd_pos.ne']
    _ ≤ 2 * (d - R) / R := div_le_div_of_nonneg_left (by linarith) hR hd_ge
    _ ≤ 2 * ε / R := div_le_div_of_nonneg_right (by linarith) hR.le

/-- Quantitative alignment bound for closed convex domains satisfying $\mathrm{AIB}(R, \varepsilon)$
($R > 0$): every inward supporting unit normal $\nu$ to $K$ at $x \in \partial K$ satisfies
$\|\nu - v_x\|^2 \le 2 \varepsilon / R$. -/
theorem norm_inwardUnitNormal_sub_innerParallelUnitVec_sq_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosedConvexDomain K)
    {R ε : ℝ} (hR : 0 < R) (haib : SatisfiesAIB K R ε)
    {x ν : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K)
    (hν : IsInwardUnitNormal K x ν) :
    ‖ν - innerParallelUnitVec K R (satisfiesAIB_iff.mp haib).1
      (isClosedConvexDomain_iff.mp hK).1 (isClosedConvexDomain_iff.mp hK).2.1 hR.le x‖ ^ 2 ≤
      2 * ε / R :=
  norm_inwardUnitNormal_sub_innerParallelUnitVec_sq_le_of_infDist_le
    (isClosedConvexDomain_iff.mp hK).1 (isClosedConvexDomain_iff.mp hK).2.1 hR
    (satisfiesAIB_iff.mp haib).1 hx
    ((satisfiesAIB_iff.mp haib).2 x ((isClosedConvexDomain_iff.mp hK).1.frontier_subset hx)) hν

/-! ### 4. Converse Regularity Theorem and Full Equivalence -/

/-- Norm bound $\|\nu - v_x\| \le \sqrt{2/C}\, \varepsilon^{\alpha/(1+\alpha)}$ for $R =
C \varepsilon^\beta$ ($\alpha > 0$, $C > 0$, $\varepsilon > 0$). -/
private theorem norm_inwardUnitNormal_sub_innerParallelUnitVec_le_rpow {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcl : IsClosed K) (hconv : Convex ℝ K)
    {α C ε : ℝ} (hα₀ : 0 < α) (hC : 0 < C) (hε : 0 < ε)
    (hne : (innerParallel K (C * ε ^ holderDualExp α)).Nonempty)
    {x ν : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K)
    (hdist : Metric.infDist x (innerBallUnion K (C * ε ^ holderDualExp α)) ≤ ε)
    (hν : IsInwardUnitNormal K x ν) :
    ‖ν - innerParallelUnitVec K (C * ε ^ holderDualExp α) hne hcl hconv
      (mul_pos hC (Real.rpow_pos_of_pos hε _)).le x‖ ≤
      Real.sqrt (2 / C) * ε ^ (α / (1 + α)) := by
  let β : ℝ := holderDualExp α
  have hR : 0 < C * ε ^ β := mul_pos hC (Real.rpow_pos_of_pos hε β)
  have hsq := norm_inwardUnitNormal_sub_innerParallelUnitVec_sq_le_of_infDist_le
    hcl hconv hR hne hx hdist hν
  have hrhs_eq : 2 * ε / (C * ε ^ β) = (Real.sqrt (2 / C) * ε ^ (α / (1 + α))) ^ 2 := by
    have hpow_sub : ε / ε ^ β = ε ^ (2 * α / (1 + α)) := by
      have h1 : ε / ε ^ β = ε ^ (1 : ℝ) / ε ^ β := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_sub hε, one_sub_holderDualExp hα₀]
    have hpow_sq : (ε ^ (α / (1 + α))) ^ 2 = ε ^ (2 * α / (1 + α)) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hε.le]
      congr 1; ring
    calc 2 * ε / (C * ε ^ β) = (2 / C) * (ε / ε ^ β) := by ring
      _ = (2 / C) * ε ^ (2 * α / (1 + α)) := by rw [hpow_sub]
      _ = (Real.sqrt (2 / C)) ^ 2 * (ε ^ (α / (1 + α))) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), hpow_sq]
      _ = (Real.sqrt (2 / C) * ε ^ (α / (1 + α))) ^ 2 := by ring
  rw [hrhs_eq] at hsq
  exact le_of_sq_le_sq hsq (by positivity)

/-- Pointwise uniqueness of the inward supporting unit normal at $x \in \partial K$ under local
approximate inner ball distance bounds $\mathrm{dist}(x, K(C \varepsilon^\beta)) \le \varepsilon$
for $0 < \varepsilon \le \varepsilon_0$ ($\alpha > 0$). -/
theorem eq_of_isInwardUnitNormal_of_forall_infDist_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcl : IsClosed K) (hconv : Convex ℝ K)
    {α C ε₀ : ℝ} (hα₀ : 0 < α) (hC : 0 < C) (hε₀ : 0 < ε₀)
    (hne : ∀ ε, 0 < ε → ε ≤ ε₀ → (innerParallel K (C * ε ^ holderDualExp α)).Nonempty)
    {x ν₁ ν₂ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K)
    (hdist : ∀ ε, 0 < ε → ε ≤ ε₀ →
      Metric.infDist x (innerBallUnion K (C * ε ^ holderDualExp α)) ≤ ε)
    (hν₁ : IsInwardUnitNormal K x ν₁) (hν₂ : IsInwardUnitNormal K x ν₂) :
    ν₁ = ν₂ := by
  by_contra hne_ν
  have hd_pos : 0 < ‖ν₁ - ν₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_ν)
  let γ : ℝ := α / (1 + α)
  have hγ_pos : 0 < γ := div_pos hα₀ (by linarith)
  let K₀ : ℝ := 2 * Real.sqrt (2 / C)
  have hK₀_pos : 0 < K₀ := mul_pos two_pos (Real.sqrt_pos.mpr (div_pos two_pos hC))
  let ε : ℝ := min ε₀ ((‖ν₁ - ν₂‖ / (2 * K₀)) ^ (1 / γ))
  have hε_pos : 0 < ε :=
    lt_min hε₀ (Real.rpow_pos_of_pos (div_pos hd_pos (mul_pos two_pos hK₀_pos)) _)
  have hε_le : ε ≤ ε₀ := min_le_left _ _
  have hb₁ := norm_inwardUnitNormal_sub_innerParallelUnitVec_le_rpow
    hcl hconv hα₀ hC hε_pos (hne ε hε_pos hε_le) hx (hdist ε hε_pos hε_le) hν₁
  have hb₂ := norm_inwardUnitNormal_sub_innerParallelUnitVec_le_rpow
    hcl hconv hα₀ hC hε_pos (hne ε hε_pos hε_le) hx (hdist ε hε_pos hε_le) hν₂
  set vx := innerParallelUnitVec K (C * ε ^ holderDualExp α) (hne ε hε_pos hε_le) hcl hconv
    (mul_pos hC (Real.rpow_pos_of_pos hε_pos _)).le x
  have htri : ‖ν₁ - ν₂‖ ≤ K₀ * ε ^ γ := by
    calc ‖ν₁ - ν₂‖ = ‖(ν₁ - vx) - (ν₂ - vx)‖ := by abel_nf
      _ ≤ ‖ν₁ - vx‖ + ‖ν₂ - vx‖ := norm_sub_le _ _
      _ ≤ Real.sqrt (2 / C) * ε ^ γ + Real.sqrt (2 / C) * ε ^ γ := add_le_add hb₁ hb₂
      _ = K₀ * ε ^ γ := by simp only [K₀]; ring
  have hpow_le : ε ^ γ ≤ ‖ν₁ - ν₂‖ / (2 * K₀) := by
    have hle : ε ≤ (‖ν₁ - ν₂‖ / (2 * K₀)) ^ (1 / γ) := min_le_right _ _
    calc ε ^ γ ≤ (((‖ν₁ - ν₂‖ / (2 * K₀)) ^ (1 / γ))) ^ γ :=
          Real.rpow_le_rpow hε_pos.le hle hγ_pos.le
      _ = (‖ν₁ - ν₂‖ / (2 * K₀)) ^ ((1 / γ) * γ) :=
          (Real.rpow_mul (by positivity) _ _).symm
      _ = ‖ν₁ - ν₂‖ / (2 * K₀) := by rw [one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
  have hmul : K₀ * ε ^ γ ≤ ‖ν₁ - ν₂‖ / 2 := by
    calc K₀ * ε ^ γ ≤ K₀ * (‖ν₁ - ν₂‖ / (2 * K₀)) :=
          mul_le_mul_of_nonneg_left hpow_le hK₀_pos.le
      _ = ‖ν₁ - ν₂‖ / 2 := by field_simp [hK₀_pos.ne']
  linarith

/-- Pairwise $\alpha$-Hölder bound between inward supporting unit normals at $x, y \in \partial K$
satisfying $\mathrm{dist}(\cdot, K(C \varepsilon^\beta)) \le \varepsilon$ for
$0 < \varepsilon \le \varepsilon_0$ ($\alpha > 0$). -/
theorem norm_inwardUnitNormal_sub_le_of_forall_infDist_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hcl : IsClosed K) (hconv : Convex ℝ K)
    {α C ε₀ : ℝ} (hα₀ : 0 < α) (hC : 0 < C) (hε₀ : 0 < ε₀)
    (hne : ∀ ε, 0 < ε → ε ≤ ε₀ → (innerParallel K (C * ε ^ holderDualExp α)).Nonempty)
    {x y νx νy : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier K) (hy : y ∈ frontier K)
    (hx_dist : ∀ ε, 0 < ε → ε ≤ ε₀ →
      Metric.infDist x (innerBallUnion K (C * ε ^ holderDualExp α)) ≤ ε)
    (hy_dist : ∀ ε, 0 < ε → ε ≤ ε₀ →
      Metric.infDist y (innerBallUnion K (C * ε ^ holderDualExp α)) ≤ ε)
    (hνx : IsInwardUnitNormal K x νx) (hνy : IsInwardUnitNormal K y νy) :
    ‖νx - νy‖ ≤
      max (2 * Real.sqrt (2 / C) + 1 / C) (2 / ε₀ ^ (α / (1 + α))) * ‖x - y‖ ^ α := by
  let L₁ : ℝ := 2 * Real.sqrt (2 / C) + 1 / C
  let L₂ : ℝ := 2 / ε₀ ^ (α / (1 + α))
  let L : ℝ := max L₁ L₂
  have h1α_pos : 0 < 1 + α := by linarith
  have hγ_pos : 0 < α / (1 + α) := div_pos hα₀ h1α_pos
  have hL_nonneg : 0 ≤ L := le_trans (by positivity : 0 ≤ L₁) (le_max_left _ _)
  by_cases hxy : x = y
  · subst hxy
    have heq := eq_of_isInwardUnitNormal_of_forall_infDist_le
      hcl hconv hα₀ hC hε₀ hne hx hx_dist hνx hνy
    rw [heq, sub_self, norm_zero]
    exact mul_nonneg hL_nonneg (Real.rpow_nonneg (norm_nonneg _) α)
  · set t := ‖x - y‖
    have ht_pos : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have htα_nonneg : 0 ≤ t ^ α := Real.rpow_nonneg ht_pos.le α
    by_cases hsmall : t ^ (1 + α) ≤ ε₀
    · let ε : ℝ := t ^ (1 + α)
      have hε_pos : 0 < ε := Real.rpow_pos_of_pos ht_pos (1 + α)
      let β : ℝ := holderDualExp α
      let R : ℝ := C * ε ^ β
      have hR_pos : 0 < R := mul_pos hC (Real.rpow_pos_of_pos hε_pos β)
      have hbx := norm_inwardUnitNormal_sub_innerParallelUnitVec_le_rpow
        hcl hconv hα₀ hC hε_pos (hne ε hε_pos hsmall) hx (hx_dist ε hε_pos hsmall) hνx
      have hby := norm_inwardUnitNormal_sub_innerParallelUnitVec_le_rpow
        hcl hconv hα₀ hC hε_pos (hne ε hε_pos hsmall) hy (hy_dist ε hε_pos hsmall) hνy
      have hlip := norm_innerParallelUnitVec_sub_le
        hcl hconv hR_pos (hne ε hε_pos hsmall) hx hy
      set vx := innerParallelUnitVec K R (hne ε hε_pos hsmall) hcl hconv hR_pos.le x
      set vy := innerParallelUnitVec K R (hne ε hε_pos hsmall) hcl hconv hR_pos.le y
      have hε_γ : ε ^ (α / (1 + α)) = t ^ α := by
        rw [show ε = t ^ (1 + α) from rfl, ← Real.rpow_mul ht_pos.le]
        congr 1
        field_simp [h1α_pos.ne']
      have hRt : (1 / R) * t = (1 / C) * t ^ α := by
        have hε_β : ε ^ β = t ^ (1 - α) := by
          rw [show ε = t ^ (1 + α) from rfl, ← Real.rpow_mul ht_pos.le]
          congr 1
          rw [show β = holderDualExp α from rfl, holderDualExp_def]
          field_simp [h1α_pos.ne']
        have ht_split : t = t ^ (1 - α) * t ^ α := by
          rw [← Real.rpow_add ht_pos, show (1 - α) + α = (1 : ℝ) by ring, Real.rpow_one]
        have ht1α_ne : t ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos ht_pos (1 - α)).ne'
        calc (1 / R) * t = (1 / (C * t ^ (1 - α))) * (t ^ (1 - α) * t ^ α) := by
              rw [show R = C * ε ^ β from rfl, hε_β]
              conv_lhs => rhs; rw [ht_split]
          _ = (1 / C) * t ^ α := by field_simp [hC.ne', ht1α_ne]
      calc ‖νx - νy‖ = ‖(νx - vx) + (vx - vy) + (vy - νy)‖ := by abel_nf
        _ ≤ ‖νx - vx‖ + ‖vx - vy‖ + ‖νy - vy‖ := by
            have h1 := norm_add_le ((νx - vx) + (vx - vy)) (vy - νy)
            have h2 := norm_add_le (νx - vx) (vx - vy)
            rw [norm_sub_rev vy νy] at h1
            linarith
        _ ≤ Real.sqrt (2 / C) * t ^ α + (1 / C) * t ^ α + Real.sqrt (2 / C) * t ^ α := by
            rw [hε_γ] at hbx hby
            rw [hRt] at hlip
            linarith
        _ = L₁ * t ^ α := by simp only [L₁]; ring
        _ ≤ L * t ^ α := mul_le_mul_of_nonneg_right (le_max_left _ _) htα_nonneg
    · push Not at hsmall
      have hε₀_pow_pos : 0 < ε₀ ^ (α / (1 + α)) := Real.rpow_pos_of_pos hε₀ _
      have hpow_ge : ε₀ ^ (α / (1 + α)) ≤ t ^ α := by
        calc ε₀ ^ (α / (1 + α)) ≤ (t ^ (1 + α)) ^ (α / (1 + α)) :=
              Real.rpow_le_rpow hε₀.le hsmall.le hγ_pos.le
          _ = t ^ α := by
              rw [← Real.rpow_mul ht_pos.le]
              congr 1; field_simp [h1α_pos.ne']
      have hratio : 1 ≤ t ^ α / ε₀ ^ (α / (1 + α)) := (one_le_div hε₀_pow_pos).mpr hpow_ge
      calc ‖νx - νy‖ ≤ ‖νx‖ + ‖νy‖ := norm_sub_le νx νy
        _ = 2 := by rw [hνx.norm_eq_one, hνy.norm_eq_one]; norm_num
        _ ≤ 2 * (t ^ α / ε₀ ^ (α / (1 + α))) := by linarith
        _ = L₂ * t ^ α := by simp only [L₂]; ring
        _ ≤ L * t ^ α := mul_le_mul_of_nonneg_right (le_max_right _ _) htα_nonneg

/-- Reusable local converse regularity lemma on a boundary subset $S \subseteq \partial K$ of a
closed convex domain: if $\mathrm{dist}(y, K(C \varepsilon^\beta)) \le \varepsilon$ and
$K_{C \varepsilon^\beta} \neq \emptyset$ hold for all $y \in S$ and $0 < \varepsilon \le
\varepsilon_0$ ($\alpha > 0$), then every point of $S$ admits a unique inward supporting unit
normal and the inward unit normal is uniformly $\alpha$-Hölder continuous across $S$. -/
theorem unique_and_holder_inwardUnitNormal_on_subset_of_infDist_le {n : ℕ}
    {K S : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosedConvexDomain K)
    (hS : S ⊆ frontier K) {α C ε₀ : ℝ} (hα₀ : 0 < α) (hC : 0 < C) (hε₀ : 0 < ε₀)
    (hne : ∀ ε, 0 < ε → ε ≤ ε₀ → (innerParallel K (C * ε ^ holderDualExp α)).Nonempty)
    (hdist : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ y ∈ S,
      Metric.infDist y (innerBallUnion K (C * ε ^ holderDualExp α)) ≤ ε) :
    (∀ x ∈ S, ∃! ν, IsInwardUnitNormal K x ν) ∧
      ∃ L > 0, ∀ x ∈ S, ∀ y ∈ S, ∀ νx νy,
        IsInwardUnitNormal K x νx → IsInwardUnitNormal K y νy →
          ‖νx - νy‖ ≤ L * ‖x - y‖ ^ α := by
  rcases isClosedConvexDomain_iff.mp hK with ⟨hcl, hconv, _⟩
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨ν, hν⟩ := exists_isInwardUnitNormal hK (hS hx)
    exact ⟨ν, hν, fun ν' hν' ↦ eq_of_isInwardUnitNormal_of_forall_infDist_le
      hcl hconv hα₀ hC hε₀ hne (hS hx) (fun ε hε hε_le ↦ hdist ε hε hε_le x hx) hν' hν⟩
  · let L : ℝ := max (2 * Real.sqrt (2 / C) + 1 / C) (2 / ε₀ ^ (α / (1 + α)))
    have hL_pos : 0 < L :=
      lt_of_lt_of_le (by positivity : 0 < 2 * Real.sqrt (2 / C) + 1 / C) (le_max_left _ _)
    refine ⟨L, hL_pos, fun x hx y hy νx νy hνx hνy ↦ ?_⟩
    exact norm_inwardUnitNormal_sub_le_of_forall_infDist_le hcl hconv hα₀ hC hε₀ hne
      (hS hx) (hS hy) (fun ε hε hε_le ↦ hdist ε hε hε_le x hx)
      (fun ε hε hε_le ↦ hdist ε hε hε_le y hy) hνx hνy

/-- Converse characterization for closed convex domains: if $K \subseteq \mathbb{R}^n$ is a closed
convex domain, $\alpha > 0$, and there exist $C, \varepsilon_0 > 0$ such that $K$ satisfies
$\mathrm{AIB}(C \varepsilon^\beta, \varepsilon)$ for all $0 < \varepsilon \le \varepsilon_0$, then
$\partial K$ is a $C^{1,\alpha}$ hypersurface. -/
theorem isC1AlphaHypersurfaceBoundary_of_exists_satisfiesAIB {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosedConvexDomain K)
    {α : ℝ} (hα₀ : 0 < α)
    (haib : ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      SatisfiesAIB K (C * ε ^ holderDualExp α) ε) :
    IsC1AlphaHypersurfaceBoundary α K := by
  classical
  have hcl : IsClosed K := (isClosedConvexDomain_iff.mp hK).1
  rcases haib with ⟨C, hC, ε₀, hε₀, hε_aib⟩
  obtain ⟨huniq, L, hL, hhold⟩ :=
    unique_and_holder_inwardUnitNormal_on_subset_of_infDist_le hK Set.Subset.rfl hα₀ hC hε₀
      (fun ε hε hε_le ↦ (satisfiesAIB_iff.mp (hε_aib ε hε hε_le)).1)
      (fun ε hε hε_le y hy ↦
        (satisfiesAIB_iff.mp (hε_aib ε hε hε_le)).2 y (hcl.frontier_subset hy))
  let ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ if hx : x ∈ frontier K then Classical.choose (huniq x hx) else 0
  have hν_spec : ∀ x ∈ frontier K,
      IsInwardUnitNormal K x (ν x) ∧ ∀ w, IsInwardUnitNormal K x w → w = ν x := by
    intro x hx
    dsimp only [ν]
    split_ifs
    exact Classical.choose_spec (huniq x hx)
  refine (isC1AlphaHypersurfaceBoundary_iff_unique_locallyHolder_inwardNormal hK hα₀).mpr
    ⟨ν, hν_spec, isLocallyHolderOnBoundary_iff.mpr fun x _ ↦ ⟨1, one_pos, L, hL, ?_⟩⟩
  intro y hy z hz
  exact hhold y hy.1 z hz.1 (ν y) (ν z) (hν_spec y hy.1).1 (hν_spec z hz.1).1

/-- Main approximate inner ball characterization of $C^{1,\alpha}$ convex bodies: for a convex body
$K \subseteq \mathbb{R}^n$, $0 < \alpha \le 1$, and $\beta = (1 - \alpha)/(1 + \alpha)$, the
boundary $\partial K$ is a $C^{1,\alpha}$ hypersurface if and only if there exist $C, \varepsilon_0
> 0$ such that $K$ satisfies $\mathrm{AIB}(C \varepsilon^\beta, \varepsilon)$ for every
$0 < \varepsilon \le \varepsilon_0$. -/
theorem isC1AlphaHypersurfaceBoundary_iff_exists_satisfiesAIB {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    IsC1AlphaHypersurfaceBoundary α K ↔
      ∃ C > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
        SatisfiesAIB K (C * ε ^ holderDualExp α) ε :=
  ⟨exists_satisfiesAIB_of_isC1AlphaHypersurfaceBoundary hK hα₀ hα₁,
    isC1AlphaHypersurfaceBoundary_of_exists_satisfiesAIB hK.isClosedConvexDomain hα₀⟩

end Papers.arxiv_2610_36238
