module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Fabien Feschet,
   Yan Gerard, "Shadoks Approach to Parallel Reconfiguration of Triangulations",
   arXiv:2603.21293, https://arxiv.org/abs/2603.21293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21293.CrossingBound

/-!
# Empty-Triangle and Convex-Quadrilateral Crossing Bounds (Theorem 7 Helpers)

This module proves the three geometric local lemmas (empty-triangle ray crossing bound,
flippability of max-crossing edges, and opposite-edge propagation across convex quadrilaterals)
underlying Theorem 7 (`\label{t:crossdec}`, `main.tex:408-410`).

## Main results

* `Papers.arxiv_2603_21293.empty_tri_ray_crossing_lt`: ray crossing bound in an empty triangle.
* `Papers.arxiv_2603_21293.flippable_of_maxCross`: every max-crossing edge is flippable.
* `Papers.arxiv_2603_21293.convexQuad_maxCrossEdges_pair`: opposite-edge propagation across a
  convex quadrilateral when flipping does not decrease crossings.
-/

public section

namespace Papers.arxiv_2603_21293

open EuclideanGeometry Set
/-! ### Lemma 0: Empty-Triangle Ray Crossing Bound -/

/-- Auxiliary barycentric coordinate lemma: if `a, x, y` is a positively oriented empty triangle of
`S`, `s(a, z) ∈ T'.edges` crosses `s(x, y)` at parameter `λ ∈ (0, 1)`, and `s(p, q) ∈ T'.edges`
crosses `s(a, x)`, then `s(p, q)` crosses `s(x, y)` with `edgeCrossParam x y s(p, q) < λ`. -/
private lemma empty_tri_ray_cross_left {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T' : PlanarTriangulation S)
    {a x y z p q : EuclideanSpace ℝ (Fin 2)}
    (haS : a ∈ S) (hxS : x ∈ S) (hyS : y ∈ S) (hzS : z ∈ S)
    (hΔ : 0 < orient a x y)
    (hempty : ∀ s ∈ S, s ∈ convexHull ℝ ({a, x, y} : Set _) → s = a ∨ s = x ∨ s = y)
    (haz_in : s(a, z) ∈ T'.edges) (haz_cr : SegmentsCross a z x y)
    (hpq_in : s(p, q) ∈ T'.edges) (hpq_cr : SegmentsCross a x p q) :
    SegmentsCross x y p q ∧
      edgeCrossParam x y s(p, q) < edgeCrossParam x y s(a, z) := by
  obtain ⟨hpS, hqS, hpq⟩ := T'.endpoints_of_mem_edges hpq_in
  have hax : a ≠ x := by rintro rfl; simp at hΔ
  have hxy : x ≠ y := by rintro rfl; simp at hΔ
  have haz : a ≠ z := (T'.endpoints_of_mem_edges haz_in).2.2
  suffices hmain : ∀ {p q : EuclideanSpace ℝ (Fin 2)},
      p ∈ S → q ∈ S → p ≠ q → s(p, q) ∈ T'.edges → SegmentsCross a x p q →
      0 < orient a x p → orient a x q < 0 →
      SegmentsCross x y p q ∧ edgeCrossParam x y s(p, q) < edgeCrossParam x y s(a, z) by
    obtain ⟨h1, _⟩ := (segmentsCross_iff_orient hgp haS hxS hpS hqS hax hpq).mp hpq_cr
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul h1.ne) with hp_neg | hp_pos
    · have hq_pos : 0 < orient a x q := by nlinarith
      have ⟨hcr, hlt⟩ := hmain hqS hpS hpq.symm (Sym2.eq_swap ▸ hpq_in) hpq_cr.swap_right
        hq_pos hp_neg
      exact ⟨hcr.swap_right, by simpa [Sym2.eq_swap] using hlt⟩
    · exact hmain hpS hqS hpq hpq_in hpq_cr hp_pos (by nlinarith)
  clear hpS hqS hpq hpq_in hpq_cr p q
  intro p q hpS hqS hpq hpq_in hpq_cr hp_pos hq_neg
  obtain ⟨h1_az, h2_az⟩ := (segmentsCross_iff_orient hgp hxS hyS haS hzS hxy haz).mp haz_cr.symm
  obtain ⟨h1_pq, h2_pq⟩ := (segmentsCross_iff_orient hgp haS hxS hpS hqS hax hpq).mp hpq_cr
  set lam := crossParam x y a z
  have hlam := crossParam_mem_openSegment h1_az h2_az
  have hlam0 : 0 < lam := hlam.1
  have hlam1 : lam < 1 := hlam.2.1
  set p₀ := (1 - lam) • x + lam • y
  have hμ_eq := pt_crossParam_eq_uv (a := x) (b := y) (u := a) (v := z) h2_az
  set μ := orient x y a / (orient x y a - orient x y z)
  have hxy_a : 0 < orient x y a := by rwa [orient_cyclic] at hΔ
  have hxy_z : orient x y z < 0 := neg_of_mul_neg_right h1_az hxy_a.le
  have hμ0 : 0 < μ := div_pos hxy_a (by linarith [hxy_a, hxy_z])
  have hμ1 : μ < 1 := by rw [div_lt_one (by linarith [hxy_a, hxy_z])]; linarith [hxy_z]
  have hp₀_az : p₀ = (1 - μ) • a + μ • z := hμ_eq
  set t := crossParam a x p q
  have ht := crossParam_mem_openSegment h1_pq h2_pq
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2.1
  set r₁ := (1 - t) • a + t • x
  have hr₁_pq : r₁ ∈ openSegment ℝ p q := by simpa [r₁, t] using ht.2.2
  set Δ := orient a x y
  set α := orient y a p / Δ
  set β := orient a x p / Δ
  have hβ0 : 0 < β := div_pos hp_pos hΔ
  have hp_bary : p = (1 - α - β) • a + α • x + β • y := by
    have hsum : orient x y p + orient y a p + orient a x p = Δ := orient_bary_sum a x y p
    have hsmul : Δ • p = Δ • ((1 - α - β) • a + α • x + β • y) := by
      have h1 : (1 - α - β) = orient x y p / Δ := by
        dsimp only [α, β]; field_simp [hΔ.ne']; linarith
      rw [h1, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      dsimp only [α, β]
      rw [mul_div_cancel₀ _ hΔ.ne', mul_div_cancel₀ _ hΔ.ne', mul_div_cancel₀ _ hΔ.ne']
      exact (orient_bary_smul a x y p).symm
    exact smul_right_injective _ hΔ.ne' hsmul
  have hor_ap0 : ∀ u, orient a p₀ u = (1 - lam) * orient a x u + lam * orient a y u := by
    intro u
    rw [orient_cyclic, orient_cyclic, orient_affine_comb u a x y (1 - lam) lam (by ring)]
    have h1 : orient u a x = orient a x u := by simp only [orient_eq]; ring
    have h2 : orient u a y = orient a y u := by simp only [orient_eq]; ring
    rw [h1, h2]
  have hor_ap0_eq_az : ∀ u, orient a p₀ u = μ * orient a z u := by
    intro u
    rw [hp₀_az, orient_cyclic, orient_cyclic, orient_affine_comb u a a z (1 - μ) μ (by ring)]
    have h1 : orient u a z = orient a z u := by simp only [orient_eq]; ring
    simp [h1]
  have hor_ap0_r1 : orient a p₀ r₁ = -t * lam * Δ := by
    rw [hor_ap0, orient_affine_comb a x a x (1 - t) t (by ring),
      orient_affine_comb a y a x (1 - t) t (by ring)]
    have hyx : orient a y x = -Δ := by simp only [Δ, orient_eq]; ring
    simp only [orient_self_13, orient_self_23, hyx, mul_zero, zero_add]; ring
  have hor_ap0_p : orient a p₀ p = ((1 - lam) * β - lam * α) * Δ := by
    rw [hor_ap0]
    have h1 : orient a x p = β * Δ := (div_eq_iff hΔ.ne').mp rfl
    have h2 : orient a y p = -α * Δ := by
      have : orient y a p = α * Δ := (div_eq_iff hΔ.ne').mp rfl
      rw [orient_swap_12]; linarith
    rw [h1, h2]; ring
  have hor_r1p_a : orient r₁ p a = t * β * Δ := by
    have hstep : orient r₁ p a = -orient a p r₁ := by simp only [orient_eq]; ring
    rw [hstep, orient_affine_comb a p a x (1 - t) t (by ring)]
    have h1 : orient a p x = -orient a x p := by simp only [orient_eq]; ring
    have h2 : orient a x p = β * Δ := (div_eq_iff hΔ.ne').mp rfl
    simp only [orient_self_13, mul_zero, zero_add, h1, h2]; ring
  have hor_r1p_p0 : orient r₁ p p₀ = (lam * α - (1 - lam) * β + t * (β - lam)) * Δ := by
    have h1 : orient r₁ p p₀ = (1 - lam) * orient r₁ p x + lam * orient r₁ p y :=
      orient_affine_comb r₁ p x y (1 - lam) lam (by ring)
    have hx' : orient r₁ p x = -(1 - t) * β * Δ := by
      have hstep : orient r₁ p x = -orient x p r₁ := by simp only [orient_eq]; ring
      rw [hstep, orient_affine_comb x p a x (1 - t) t (by ring)]
      have : orient x p a = orient a x p := by simp only [orient_eq]; ring
      have h2 : orient a x p = β * Δ := (div_eq_iff hΔ.ne').mp rfl
      simp only [orient_self_13, mul_zero, add_zero, this, h2]; ring
    have hy' : orient r₁ p y = ((1 - t) * α - t * (1 - α - β)) * Δ := by
      have hstep : orient r₁ p y = -orient y p r₁ := by simp only [orient_eq]; ring
      rw [hstep, orient_affine_comb y p a x (1 - t) t (by ring)]
      have hya : orient y p a = -α * Δ := by
        have h' : orient y p a = -orient y a p := by simp only [orient_eq]; ring
        have : orient y a p = α * Δ := (div_eq_iff hΔ.ne').mp rfl; linarith
      have hyx : orient y p x = (1 - α - β) * Δ := by
        have h' : orient y p x = orient x y p := by simp only [orient_eq]; ring
        have hsum := orient_bary_sum a x y p
        have h1' : orient y a p = α * Δ := (div_eq_iff hΔ.ne').mp rfl
        have h2' : orient a x p = β * Δ := (div_eq_iff hΔ.ne').mp rfl
        linarith
      rw [hya, hyx]; ring
    rw [h1, hx', hy']; ring
  have hno_cross_az : ∀ (hA : 0 < (1 - lam) * β - lam * α)
      (hB : lam * α - (1 - lam) * β + t * (β - lam) < 0), False := by
    intro hA hB
    have hr1p_z : orient r₁ p z < 0 := by
      have h0 : orient r₁ p p₀ = (1 - μ) * orient r₁ p a + μ * orient r₁ p z := by
        rw [hp₀_az]; exact orient_affine_comb r₁ p a z (1 - μ) μ (by ring)
      have ha_pos : 0 < orient r₁ p a := by rw [hor_r1p_a]; positivity
      have hp0_neg : orient r₁ p p₀ < 0 := by rw [hor_r1p_p0]; exact mul_neg_of_neg_of_pos hB hΔ
      have h1m : 0 ≤ (1 - μ) * orient r₁ p a := mul_nonneg (sub_nonneg.mpr hμ1.le) ha_pos.le
      exact neg_of_mul_neg_right (by linarith [h0, h1m, hp0_neg]) hμ0.le
    have haz_r1 : orient a z r₁ < 0 := by
      have hmul : μ * orient a z r₁ = -t * lam * Δ := by rw [← hor_ap0_eq_az, hor_ap0_r1]
      have hneg : -t * lam * Δ < 0 := by
        have := mul_pos (mul_pos ht0 hlam0) hΔ; linarith
      exact neg_of_mul_neg_right (by linarith [hmul, hneg]) hμ0.le
    have haz_p : 0 < orient a z p := by
      have hmul : μ * orient a z p = ((1 - lam) * β - lam * α) * Δ := by
        rw [← hor_ap0_eq_az, hor_ap0_p]
      have hpos : 0 < ((1 - lam) * β - lam * α) * Δ := mul_pos hA hΔ
      exact pos_of_mul_pos_right (by linarith [hmul, hpos]) hμ0.le
    have hcr_r1p : SegmentsCross r₁ p a z :=
      segmentsCross_of_orient (mul_neg_of_pos_of_neg (by rw [hor_r1p_a]; positivity) hr1p_z)
        (mul_neg_of_neg_of_pos haz_r1 haz_p)
    obtain ⟨w, hw1, hw2⟩ := hcr_r1p.exists_inter
    have hw_pq : w ∈ openSegment ℝ p q := by
      rw [openSegment_eq_image] at hr₁_pq hw1 ⊢
      rcases hr₁_pq with ⟨s₁, ⟨hs1_0, hs1_1⟩, hr1_eq⟩
      rcases hw1 with ⟨s₂, ⟨hs2_0, hs2_1⟩, hw_eq⟩
      have hprod_lt : (1 - s₂) * s₁ < 1 := by
        calc (1 - s₂) * s₁ < (1 - s₂) * 1 := mul_lt_mul_of_pos_left hs1_1 (sub_pos.mpr hs2_1)
          _ < 1 := by linarith [hs2_0]
      refine ⟨(1 - s₂) * s₁, ⟨mul_pos (sub_pos.mpr hs2_1) hs1_0, hprod_lt⟩, ?_⟩
      dsimp only at hr1_eq hw_eq ⊢
      rw [← hw_eq, ← hr1_eq]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hne_edges : s(p, q) ≠ s(a, z) := by
      intro heq
      obtain ⟨h1', h2', _, _⟩ :=
        disjoint_endpoints_of_segmentsCross hgp haS hxS hpS hqS hax hpq hpq_cr
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact h1' rfl
      · exact h2' rfl
    exact T'.edges_noncrossing hpq_in haz_in
      ((edgeCrosses_mk ..).mpr (segmentsCross_intro hne_edges ⟨w, hw_pq, hw2⟩))
  have hab_gt : 1 < α + β := by
    by_contra hle; push Not at hle
    have hα_le : α ≤ 0 := by
      by_contra hα_pos; push Not at hα_pos
      have hp_in : p ∈ convexHull ℝ ({a, x, y} : Set _) :=
        mem_convexHull_triple_iff_bary.mpr
          ⟨1 - α - β, α, β, by linarith, hα_pos.le, hβ0.le, by ring, hp_bary⟩
      rcases hempty p hpS hp_in with rfl | rfl | rfl
      · simp at hp_pos
      · simp at hp_pos
      · simp [α] at hα_pos
    have hA : 0 < (1 - lam) * β - lam * α := by
      have h1 : 0 < (1 - lam) * β := mul_pos (sub_pos.mpr hlam1) hβ0
      have h2 : lam * α ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam0.le hα_le
      linarith [h1, h2]
    have hB : lam * α - (1 - lam) * β + t * (β - lam) < 0 := by
      rcases lt_or_ge β lam with hlt | hge
      · have h1 : t * (β - lam) < 0 := mul_neg_of_pos_of_neg ht0 (sub_neg.mpr hlt)
        linarith [hA, h1]
      · rcases eq_or_lt_of_le hge with heq | hgt
        · rw [← heq] at hA ⊢; linarith [hA]
        · have h1 : t * (β - lam) < 1 * (β - lam) := mul_lt_mul_of_pos_right ht1 (sub_pos.mpr hgt)
          have h2 : lam * (α + β - 1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hlam0.le (by linarith [hle])
          linarith [h1, h2]
    exact hno_cross_az hA hB
  have hkey : (1 - t) * β < lam * (α + β - t) := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · set s := (1 - t) / (α + β - t)
      have hden_pos' : 0 < α + β - t := by linarith [hab_gt, ht1]
      have hs_pos : 0 < s := div_pos (sub_pos.mpr ht1) hden_pos'
      have hs_lt1 : s < 1 := (div_lt_one hden_pos').mpr (by linarith [hab_gt])
      have hp0_eq : (1 - s) • r₁ + s • p = p₀ := by
        have hden : α + β - t ≠ 0 := hden_pos'.ne'
        have hs_b : s * β = lam := by
          dsimp only [s]; rw [div_mul_eq_mul_div, div_eq_iff hden]; linarith [heq]
        have hs_a : (1 - s) * t + s * α = 1 - lam := by
          have htot : (1 - s) * t + s * α + s * β = 1 := by
            dsimp only [s]; field_simp [hden]; ring
          linarith [htot, hs_b]
        have h0_c : (1 - s) * (1 - t) + s * (1 - α - β) = 0 := by
          dsimp only [s]; field_simp [hden]; ring
        rw [hp_bary]
        ext i; simp only [r₁, p₀, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h1' := congrArg (· * a i) h0_c
        have h2' := congrArg (· * x i) hs_a
        have h3' := congrArg (· * y i) hs_b
        linarith [h1', h2', h3']
      have hp0_pq : p₀ ∈ openSegment ℝ p q := by
        rw [openSegment_eq_image] at hr₁_pq ⊢
        rcases hr₁_pq with ⟨s₁, ⟨hs1_0, hs1_1⟩, hr1_eq⟩
        have hprod_lt : (1 - s) * s₁ < 1 := by
          calc (1 - s) * s₁ < (1 - s) * 1 := mul_lt_mul_of_pos_left hs1_1 (sub_pos.mpr hs_lt1)
            _ < 1 := by linarith [hs_pos]
        refine ⟨(1 - s) * s₁, ⟨mul_pos (sub_pos.mpr hs_lt1) hs1_0, hprod_lt⟩, ?_⟩
        dsimp only at hr1_eq ⊢
        rw [← hp0_eq, ← hr1_eq]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hp0_az' : p₀ ∈ openSegment ℝ a z := by
        rw [openSegment_eq_image]; exact ⟨μ, ⟨hμ0, hμ1⟩, hp₀_az.symm⟩
      have hne_edges : s(p, q) ≠ s(a, z) := by
        intro heq'
        obtain ⟨h1', h2', _, _⟩ :=
          disjoint_endpoints_of_segmentsCross hgp haS hxS hpS hqS hax hpq hpq_cr
        rcases Sym2.eq_iff.mp heq' with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact h1' rfl
        · exact h2' rfl
      exact T'.edges_noncrossing hpq_in haz_in
        ((edgeCrosses_mk ..).mpr (segmentsCross_intro hne_edges ⟨p₀, hp0_pq, hp0_az'⟩))
    · have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have hβ_gt_lam : lam < β := by
        have hlt_mul : lam * (1 - t) < (1 - t) * β := by
          have hstep : lam * (1 - t) < lam * (α + β - t) :=
            mul_lt_mul_of_pos_left (by linarith [hab_gt]) hlam0
          linarith [hstep, hgt]
        have hprod : (1 - t) * lam < (1 - t) * β := by linarith [hlt_mul]
        exact lt_of_mul_lt_mul_left hprod h1t.le
      have hpos_tb : 0 < t * (β - lam) := mul_pos ht0 (sub_pos.mpr hβ_gt_lam)
      exact hno_cross_az (by linarith [hgt, hpos_tb]) (by linarith [hgt])
  set s := (1 - t) / (α + β - t)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hden_pos : 0 < α + β - t := by linarith [hab_gt, ht1]
  have hden : α + β - t ≠ 0 := hden_pos.ne'
  have hs0 : 0 < s := div_pos h1t_pos hden_pos
  have hs1 : s < 1 := (div_lt_one hden_pos).mpr (by linarith [hab_gt])
  set w_y := s * β
  have hwy0 : 0 < w_y := mul_pos hs0 hβ0
  have hwy_lt : w_y < lam := by
    dsimp only [w_y, s]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]; linarith [hkey]
  have hwy1 : w_y < 1 := lt_trans hwy_lt hlam1
  set w := (1 - w_y) • x + w_y • y
  have hw_r1p : (1 - s) • r₁ + s • p = w := by
    have h0_c : (1 - s) * (1 - t) + s * (1 - α - β) = 0 := by
      dsimp only [s]; field_simp [hden]; ring
    have hs_a : (1 - s) * t + s * α = 1 - w_y := by
      dsimp only [w_y, s]; field_simp [hden]; ring
    rw [hp_bary]
    ext i; simp only [r₁, w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1' := congrArg (· * a i) h0_c
    have h2' := congrArg (· * x i) hs_a
    linarith [h1', h2']
  have hw_pq : w ∈ openSegment ℝ p q := by
    rw [openSegment_eq_image] at hr₁_pq ⊢
    rcases hr₁_pq with ⟨s₁, ⟨hs1_0, hs1_1⟩, hr1_eq⟩
    have hprod_lt : (1 - s) * s₁ < 1 := by
      calc (1 - s) * s₁ < (1 - s) * 1 := mul_lt_mul_of_pos_left hs1_1 (sub_pos.mpr hs1)
        _ < 1 := by linarith [hs0]
    refine ⟨(1 - s) * s₁, ⟨mul_pos (sub_pos.mpr hs1) hs1_0, hprod_lt⟩, ?_⟩
    dsimp only at hr1_eq ⊢
    rw [← hw_r1p, ← hr1_eq]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hw_xy : w ∈ openSegment ℝ x y := by
    rw [openSegment_eq_image]; exact ⟨w_y, ⟨hwy0, hwy1⟩, rfl⟩
  have hne_xy_pq : s(x, y) ≠ s(p, q) := by
    intro heq
    obtain ⟨_, _, hxp, hxq⟩ :=
      disjoint_endpoints_of_segmentsCross hgp haS hxS hpS hqS hax hpq hpq_cr
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hxp rfl
    · exact hxq rfl
  have hcr_xy : SegmentsCross x y p q := segmentsCross_intro hne_xy_pq ⟨w, hw_xy, hw_pq⟩
  refine ⟨hcr_xy, ?_⟩
  simp only [edgeCrossParam_mk]
  obtain ⟨_, h2_xy⟩ := (segmentsCross_iff_orient hgp hxS hyS hpS hqS hxy hpq).mp hcr_xy
  have h0_w : orient p q w = 0 := orient_eq_zero_of_mem_convexHull_pair
    (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ p q hw_pq)
  have hcp_eq : w_y = crossParam x y p q := eq_crossParam_of_orient_zero h2_xy h0_w
  linarith [hwy_lt, hcp_eq]

/-- **Lemma 0 (Empty-triangle ray crossing inequality)**: if `{a, x, y}` is an empty non-degenerate
triangle of `S` and `s(a, z) ∈ T'.edges` crosses the opposite edge `s(x, y)`, then
`T'.crossingCount s(a, x) + T'.crossingCount s(a, y) + 1 ≤ T'.crossingCount s(x, y)`. -/
theorem empty_tri_ray_crossing_lt {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T' : PlanarTriangulation S)
    {a x y z : EuclideanSpace ℝ (Fin 2)}
    (haS : a ∈ S) (hxS : x ∈ S) (hyS : y ∈ S) (hzS : z ∈ S)
    (hne : orient a x y ≠ 0)
    (hempty : ∀ s ∈ S, s ∈ convexHull ℝ ({a, x, y} : Set _) → s = a ∨ s = x ∨ s = y)
    (haz_in : s(a, z) ∈ T'.edges) (haz_cr : SegmentsCross a z x y) :
    T'.crossingCount s(a, x) + T'.crossingCount s(a, y) + 1 ≤ T'.crossingCount s(x, y) := by
  classical
  suffices hpos : ∀ {x y : EuclideanSpace ℝ (Fin 2)},
      x ∈ S → y ∈ S → 0 < orient a x y →
      (∀ s ∈ S, s ∈ convexHull ℝ ({a, x, y} : Set _) → s = a ∨ s = x ∨ s = y) →
      SegmentsCross a z x y →
      T'.crossingCount s(a, x) + T'.crossingCount s(a, y) + 1 ≤ T'.crossingCount s(x, y) by
    rcases lt_or_gt_of_ne hne with hneg | hp
    · have h1 := hpos hyS hxS (by rw [orient_swap_23]; linarith)
        (fun s hs hm ↦ by
          have hm' : s ∈ convexHull ℝ ({a, x, y} : Set _) := by rwa [Set.pair_comm y x] at hm
          rcases hempty s hs hm' with rfl | rfl | rfl <;> simp)
        haz_cr.swap_right
      rw [Sym2.eq_swap (a := y) (b := x)] at h1
      omega
    · exact hpos hxS hyS hp hempty haz_cr
  clear hxS hyS hne hempty haz_cr x y
  intro x y hxS hyS hΔ hempty haz_cr
  set Ex := T'.crossingEdges s(a, x)
  set Ey := T'.crossingEdges s(a, y)
  set Exy := T'.crossingEdges s(x, y)
  have hxy : x ≠ y := by rintro rfl; simp at hΔ
  have haz : a ≠ z := (T'.endpoints_of_mem_edges haz_in).2.2
  have hsub_x : Ex ⊆ Exy := by
    intro f hf; rcases f with ⟨p, q⟩
    obtain ⟨hf_in, hf_cr⟩ := T'.mem_crossingEdges_iff.mp hf
    have ⟨hcr, _⟩ := empty_tri_ray_cross_left hgp T' haS hxS hyS hzS hΔ hempty haz_in haz_cr
      hf_in ((edgeCrosses_mk ..).mp hf_cr)
    exact T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr hcr⟩
  have hlt_x : ∀ f ∈ Ex, edgeCrossParam x y f < edgeCrossParam x y s(a, z) := by
    intro f hf; rcases f with ⟨p, q⟩
    obtain ⟨hf_in, hf_cr⟩ := T'.mem_crossingEdges_iff.mp hf
    exact (empty_tri_ray_cross_left hgp T' haS hxS hyS hzS hΔ hempty haz_in haz_cr
      hf_in ((edgeCrosses_mk ..).mp hf_cr)).2
  let ry : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 ![p 0, -p 1]
  have hry_inv : ∀ p, ry (ry p) = p := fun p ↦ by ext i; fin_cases i <;> simp [ry]
  have hry_inj : Function.Injective ry := Function.LeftInverse.injective hry_inv
  have hry_or : ∀ p q r, orient (ry p) (ry q) (ry r) = -orient p q r := fun p q r ↦ by
    simp only [orient_eq, ry]; norm_num; ring
  have hry_aff : ∀ p q (s t : ℝ), ry (s • p + t • q) = s • ry p + t • ry q := fun p q s t ↦ by
    ext i; fin_cases i <;> simp [ry]; ring
  have hry_sc : ∀ {p q r s}, SegmentsCross p q r s → SegmentsCross (ry p) (ry q) (ry r) (ry s) := by
    intro p q r s h
    have hne' : s(ry p, ry q) ≠ s(ry r, ry s) := by
      intro heq; apply h.ne_pair
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hry_inj h1, hry_inj h2]
      · rw [hry_inj h1, hry_inj h2, Sym2.eq_swap]
    rcases h.exists_inter with ⟨w, hw1, hw2⟩
    rw [openSegment_eq_image] at hw1 hw2
    rcases hw1 with ⟨t₁, ht1, rfl⟩; rcases hw2 with ⟨t₂, ht2, hwt⟩
    dsimp only at hwt
    refine segmentsCross_intro hne' ⟨ry ((1 - t₁) • p + t₁ • q), ?_, ?_⟩
    · rw [openSegment_eq_image]; exact ⟨t₁, ht1, (hry_aff p q (1 - t₁) t₁).symm⟩
    · rw [openSegment_eq_image]; exact ⟨t₂, ht2, by dsimp only; rw [← hry_aff, hwt]⟩
  have hry_hull : ∀ (A : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)),
      p ∈ convexHull ℝ A ↔ ry p ∈ convexHull ℝ (ry '' A) := by
    intro A p
    let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := ry
        linear :=
          { toFun := ry
            map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [ry]; ring
            map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [ry] }
        map_vadd' := fun u v ↦ by ext i; fin_cases i <;> simp [ry]; ring }
    have hf_img : ry '' convexHull ℝ A = convexHull ℝ (ry '' A) := f.image_convexHull A
    constructor
    · intro hp; rw [← hf_img]; exact ⟨p, hp, rfl⟩
    · intro hp; rw [← hf_img] at hp
      rcases hp with ⟨q, hq, hqp⟩; exact (hry_inj hqp) ▸ hq
  let S' := S.image ry
  have hgp' : EuclideanSpace.InAffineGeneralPosition (S' : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [inAffineGeneralPosition_iff_orient_ne_zero]
    intro p hp q hq r hr hpq hpr hqr h0
    simp only [S', Finset.coe_image, Set.mem_image] at hp hq hr
    rcases hp with ⟨p', hp', rfl⟩; rcases hq with ⟨q', hq', rfl⟩; rcases hr with ⟨r', hr', rfl⟩
    rw [hry_or, neg_eq_zero] at h0
    exact (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp p' hp' q' hq' r' hr'
      (fun h ↦ hpq (congrArg ry h)) (fun h ↦ hpr (congrArg ry h))
      (fun h ↦ hqr (congrArg ry h)) h0
  let T'' : PlanarTriangulation S' :=
    { tris := T'.tris.image (Finset.image ry)
      subset_pts := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
        exact Finset.image_subset_image (T'.subset_pts t₀ ht₀)
      card_eq_three := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
        rw [Finset.card_image_of_injective _ hry_inj, T'.card_eq_three t₀ ht₀]
      not_collinear := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
        obtain ⟨u, v, w, _, _, _, ht₀_eq⟩ := T'.exists_triple_of_mem_tris ht₀
        have hne₀ : orient u v w ≠ 0 := T'.orient_ne_zero_of_mem_tris (ht₀_eq ▸ ht₀)
        have hcoe : ((t₀.image ry : Finset _) : Set _) = {ry u, ry v, ry w} := by
          rw [ht₀_eq]; simp
        rw [hcoe, ← orient_ne_zero_iff_not_collinear, hry_or]
        exact neg_ne_zero.mpr hne₀
      empty_tri := by
        intro t ht p hpS hpm
        rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
        rcases Finset.mem_image.mp hpS with ⟨p₀, hp₀, rfl⟩
        rw [Finset.coe_image, ← hry_hull] at hpm
        exact Finset.mem_image_of_mem ry (T'.empty_tri t₀ ht₀ p₀ hp₀ hpm)
      inter_eq := by
        intro t₁ ht₁ t₂ ht₂
        rcases Finset.mem_image.mp ht₁ with ⟨u₁, hu₁, rfl⟩
        rcases Finset.mem_image.mp ht₂ with ⟨u₂, hu₂, rfl⟩
        ext p
        rw [← hry_inv p, Finset.coe_image, Finset.coe_image, Set.mem_inter_iff,
          ← hry_hull, ← hry_hull, ← Set.mem_inter_iff, T'.inter_eq u₁ hu₁ u₂ hu₂,
          ← Finset.image_inter _ _ hry_inj, Finset.coe_image, ← hry_hull]
      union_eq := by
        ext p
        rw [Set.mem_iUnion₂]
        constructor
        · rintro ⟨t, ht, hpt⟩
          rcases Finset.mem_image.mp ht with ⟨t₀, ht₀, rfl⟩
          rw [← hry_inv p, Finset.coe_image, ← hry_hull] at hpt
          have hpS : ry p ∈ convexHull ℝ (S : Set _) := by
            rw [← T'.union_eq]; exact Set.mem_iUnion₂.mpr ⟨t₀, ht₀, hpt⟩
          rw [← hry_inv p, Finset.coe_image, ← hry_hull]; exact hpS
        · intro hp
          rw [← hry_inv p, Finset.coe_image, ← hry_hull, ← T'.union_eq] at hp
          rcases Set.mem_iUnion₂.mp hp with ⟨t₀, ht₀, hpt⟩
          refine ⟨t₀.image ry, Finset.mem_image_of_mem _ ht₀, ?_⟩
          rw [← hry_inv p, Finset.coe_image, ← hry_hull]; exact hpt }
  have hmem_T'' : ∀ {p q}, s(p, q) ∈ T'.edges → s(ry p, ry q) ∈ T''.edges := by
    intro p q h
    obtain ⟨hpq, t, ht, hp, hq⟩ := T'.mk_mem_edges_iff.mp h
    exact T''.mk_mem_edges_iff.mpr ⟨fun h' ↦ hpq (hry_inj h'), t.image ry,
      Finset.mem_image_of_mem _ ht, Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩
  have hry_triple : ry '' ({a, x, y} : Set _) = {ry a, ry y, ry x} := by
    ext u; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨v, rfl | rfl | rfl, rfl⟩ <;> simp,
      by rintro (rfl | rfl | rfl)
         · exact ⟨a, by simp, rfl⟩
         · exact ⟨y, by simp, rfl⟩
         · exact ⟨x, by simp, rfl⟩⟩
  have hsub_y : Ey ⊆ Exy := by
    intro f hf; rcases f with ⟨p, q⟩
    obtain ⟨hf_in, hf_cr⟩ := T'.mem_crossingEdges_iff.mp hf
    have hcr' := (empty_tri_ray_cross_left hgp' T''
      (Finset.mem_image_of_mem ry haS) (Finset.mem_image_of_mem ry hyS)
      (Finset.mem_image_of_mem ry hxS) (Finset.mem_image_of_mem ry hzS)
      (by rw [hry_or, orient_swap_23]; linarith)
      (fun s hs hm ↦ by
        rcases Finset.mem_image.mp hs with ⟨s₀, hs₀, rfl⟩
        have hm' : ry s₀ ∈ convexHull ℝ (ry '' ({a, x, y} : Set _)) := by rwa [hry_triple]
        rw [← hry_hull] at hm'
        rcases hempty s₀ hs₀ hm' with rfl | rfl | rfl <;> simp)
      (hmem_T'' haz_in) (hry_sc haz_cr.swap_right)
      (hmem_T'' hf_in) (hry_sc ((edgeCrosses_mk ..).mp hf_cr))).1
    have hcr : SegmentsCross x y p q := by
      have := hry_sc hcr'.swap_left
      rwa [hry_inv, hry_inv, hry_inv, hry_inv] at this
    exact T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr hcr⟩
  have hgt_y : ∀ f ∈ Ey, edgeCrossParam x y s(a, z) < edgeCrossParam x y f := by
    intro f hf; rcases f with ⟨p, q⟩
    obtain ⟨hf_in, hf_cr⟩ := T'.mem_crossingEdges_iff.mp hf
    have hlt' := (empty_tri_ray_cross_left hgp' T''
      (Finset.mem_image_of_mem ry haS) (Finset.mem_image_of_mem ry hyS)
      (Finset.mem_image_of_mem ry hxS) (Finset.mem_image_of_mem ry hzS)
      (by rw [hry_or, orient_swap_23]; linarith)
      (fun s hs hm ↦ by
        rcases Finset.mem_image.mp hs with ⟨s₀, hs₀, rfl⟩
        have hm' : ry s₀ ∈ convexHull ℝ (ry '' ({a, x, y} : Set _)) := by rwa [hry_triple]
        rw [← hry_hull] at hm'
        rcases hempty s₀ hs₀ hm' with rfl | rfl | rfl <;> simp)
      (hmem_T'' haz_in) (hry_sc haz_cr.swap_right)
      (hmem_T'' hf_in) (hry_sc ((edgeCrosses_mk ..).mp hf_cr))).2
    simp only [edgeCrossParam_mk] at hlt' ⊢
    have hcp_ry : ∀ {c d : EuclideanSpace ℝ (Fin 2)},
        orient y x c * orient y x d < 0 → orient c d y * orient c d x < 0 →
        crossParam (ry y) (ry x) (ry c) (ry d) = crossParam y x c d := by
      intro c d h1' h2'
      obtain ⟨_, _, hm⟩ := crossParam_mem_openSegment h1' h2'
      have h0 : orient c d ((1 - crossParam y x c d) • y + crossParam y x c d • x) = 0 :=
        orient_eq_zero_of_mem_convexHull_pair
          (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ c d hm)
      have h0' : orient (ry c) (ry d)
          ((1 - crossParam y x c d) • ry y + crossParam y x c d • ry x) = 0 := by
        rw [← hry_aff, hry_or, h0, neg_zero]
      exact (eq_crossParam_of_orient_zero
        (by rw [hry_or, hry_or, neg_mul_neg]; exact h2') h0').symm
    obtain ⟨hpS, hqS, hpq⟩ := T'.endpoints_of_mem_edges hf_in
    have hcr_xy : SegmentsCross x y p q :=
      (edgeCrosses_mk ..).mp (T'.mem_crossingEdges_iff.mp (hsub_y hf)).2
    obtain ⟨h1_pq, h2_pq⟩ := (segmentsCross_iff_orient hgp hxS hyS hpS hqS hxy hpq).mp hcr_xy
    obtain ⟨h1_az, h2_az⟩ := (segmentsCross_iff_orient hgp hxS hyS haS hzS hxy haz).mp haz_cr.symm
    have h1_pq' : orient y x p * orient y x q < 0 := by
      rw [orient_swap_12 x y p, orient_swap_12 x y q, neg_mul_neg]; exact h1_pq
    have h1_az' : orient y x a * orient y x z < 0 := by
      rw [orient_swap_12 x y a, orient_swap_12 x y z, neg_mul_neg]; exact h1_az
    rw [hcp_ry h1_pq' (by rwa [mul_comm]), hcp_ry h1_az' (by rwa [mul_comm])] at hlt'
    have hd1 : orient p q x - orient p q y ≠ 0 := by
      intro h0; have := sub_eq_zero.mp h0; rw [this] at h2_pq; nlinarith [sq_nonneg (orient p q y)]
    have hd2 : orient a z x - orient a z y ≠ 0 := by
      intro h0; have := sub_eq_zero.mp h0; rw [this] at h2_az; nlinarith [sq_nonneg (orient a z y)]
    rw [crossParam_swap_left hd1, crossParam_swap_left hd2] at hlt'
    linarith
  have hdisj : Disjoint Ex Ey := Finset.disjoint_left.mpr fun f hfx hfy ↦
    lt_asymm (hlt_x f hfx) (hgt_y f hfy)
  have haz_mem : s(a, z) ∈ Exy :=
    T'.mem_crossingEdges_iff.mpr ⟨haz_in, (edgeCrosses_mk ..).mpr haz_cr.symm⟩
  have haz_not : s(a, z) ∉ Ex ∪ Ey := by
    simp only [Finset.mem_union, not_or]
    exact ⟨fun h ↦ lt_irrefl _ (hlt_x _ h), fun h ↦ lt_irrefl _ (hgt_y _ h)⟩
  have hsub_all : insert s(a, z) (Ex ∪ Ey) ⊆ Exy := by
    rw [Finset.insert_subset_iff]
    exact ⟨haz_mem, Finset.union_subset hsub_x hsub_y⟩
  have hcard := Finset.card_le_card hsub_all
  rw [Finset.card_insert_of_notMem haz_not, Finset.card_union_of_disjoint hdisj] at hcard
  simp only [PlanarTriangulation.crossingCount_eq_card_crossingEdges]
  exact hcard

/-! ### Lemma 1: Non-Flippable Edges Cannot Attain Maximum Crossings -/

/-- **Lemma 1**: If `s(u, v) ∈ T.edges` has `T'.crossingCount s(u, v) = M ≥ 1` where `M` bounds
`T'.crossingCount` on all edges of `T`, then `s(u, v)` is flippable: its two incident triangles
`{u, v, x}, {u, v, y} ∈ T.tris` form an empty convex quadrilateral (`SegmentsCross u v x y`). -/
theorem flippable_of_maxCross {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} {u v : EuclideanSpace ℝ (Fin 2)} {M : ℕ}
    (hM_pos : 1 ≤ M) (hM_max : ∀ e ∈ T.edges, T'.crossingCount e ≤ M)
    (huv_in : s(u, v) ∈ T.edges) (huv_max : T'.crossingCount s(u, v) = M) :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris ∧
      0 < orient u v x ∧ orient u v y < 0 ∧ SegmentsCross u v x y := by
  have huv_not_T' : s(u, v) ∉ T'.edges := fun h ↦ by
    have := T'.crossingCount_eq_zero_of_mem_edges h; omega
  have hnh : ¬ IsHullEdge S u v := fun hh ↦ huv_not_T' (T'.mem_edges_of_isHullEdge hgp hh)
  obtain ⟨x, y, hx_tri, hy_tri, hx_pos, hy_neg⟩ :=
    T.exists_two_tris_of_not_isHullEdge huv_in hnh
  refine ⟨x, y, hx_tri, hy_tri, hx_pos, hy_neg, ?_⟩
  by_contra hnot_cr
  obtain ⟨huS, hvS, huv⟩ := T.endpoints_of_mem_edges huv_in
  have hxS : x ∈ S := T.subset_pts _ hx_tri (by simp)
  have hyS : y ∈ S := T.subset_pts _ hy_tri (by simp)
  have hxy : x ≠ y := by rintro rfl; linarith
  have hxu : x ≠ u := by rintro rfl; simp at hx_pos
  have hxv : x ≠ v := by rintro rfl; simp at hx_pos
  have hyu : y ≠ u := by rintro rfl; simp at hy_neg
  have hyv : y ≠ v := by rintro rfl; simp at hy_neg
  have hxy_prod : 0 < orient x y u * orient x y v := by
    have hle : 0 ≤ orient x y u * orient x y v := by
      by_contra hlt; push Not at hlt
      exact hnot_cr ((segmentsCross_iff_orient hgp huS hvS hxS hyS huv hxy).mpr
        ⟨mul_neg_of_pos_of_neg hx_pos hy_neg, hlt⟩)
    have hne1 : orient x y u ≠ 0 :=
      (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp x hxS y hyS u huS hxy hxu hyu
    have hne2 : orient x y v ≠ 0 :=
      (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp x hxS y hyS v hvS hxy hxv hyv
    exact lt_of_le_of_ne hle (Ne.symm (mul_ne_zero hne1 hne2))
  have hcore : ∀ {u v x y : EuclideanSpace ℝ (Fin 2)},
      u ∈ S → v ∈ S → x ∈ S → y ∈ S → u ≠ v →
      ({u, v, x} : Finset _) ∈ T.tris → ({u, v, y} : Finset _) ∈ T.tris →
      s(u, v) ∉ T'.edges → T'.crossingCount s(u, v) = M →
      0 < orient u v x → orient u v y < 0 → 0 < orient x y u → 0 < orient x y v → False := by
    clear huS hvS hxS hyS huv hx_tri hy_tri huv_not_T' huv_max hx_pos hy_neg hxy_prod
      hxy hxu hxv hyu hyv hnh hnot_cr huv_in u v x y
    intro u v x y huS hvS hxS hyS huv hx_tri hy_tri huv_not huv_max hx_pos hy_neg hxyu hxyv
    have hdiff : orient x y v - orient x y u = orient u v x - orient u v y := by
      simp only [orient_eq]; ring
    obtain ⟨a, b, hab_tri, hcr_ab⟩ :=
      T'.exists_tri_with_vertex_crossing_opp hgp huS hvS huv huv_not
    have haS : a ∈ S := T'.subset_pts _ hab_tri (by simp)
    have hbS : b ∈ S := T'.subset_pts _ hab_tri (by simp)
    have hab : a ≠ b := by rintro rfl; exact T'.orient_ne_zero_of_mem_tris hab_tri (by simp)
    have hua : u ≠ a := by rintro rfl; exact T'.orient_ne_zero_of_mem_tris hab_tri (by simp)
    have hub : u ≠ b := by rintro rfl; exact T'.orient_ne_zero_of_mem_tris hab_tri (by simp)
    have hua_in : s(u, a) ∈ T'.edges :=
      T'.mk_mem_edges_iff.mpr ⟨hua, _, hab_tri, by simp, by simp⟩
    have hub_in : s(u, b) ∈ T'.edges :=
      T'.mk_mem_edges_iff.mpr ⟨hub, _, hab_tri, by simp, by simp⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ orient x y w - orient x y u
    have hf_aff : ∀ p q (s t : ℝ), s + t = 1 → f (s • p + t • q) = s * f p + t * f q := by
      intro p q s t hst; dsimp only [f]; rw [orient_affine_comb x y p q s t hst]
      have : (s + t) * orient x y u = orient x y u := by rw [hst, one_mul]
      linarith
    obtain ⟨p, hp_uv, hp_ab⟩ := hcr_ab.exists_inter
    rw [openSegment_eq_image] at hp_uv hp_ab
    rcases hp_uv with ⟨t₁, ⟨ht1_0, ht1_1⟩, hp1⟩
    rcases hp_ab with ⟨t₂, ⟨ht2_0, ht2_1⟩, hp2⟩
    dsimp only at hp1 hp2
    have hfp : 0 < f p := by
      rw [← hp1, hf_aff u v (1 - t₁) t₁ (by ring)]
      have hfu : f u = 0 := by simp [f]
      have hfv : 0 < f v := by dsimp only [f]; linarith
      rw [hfu]; nlinarith
    have hfab : 0 < f a ∨ 0 < f b := by
      rw [← hp2, hf_aff a b (1 - t₂) t₂ (by ring)] at hfp
      by_contra h; push Not at h; nlinarith
    obtain ⟨h1_ab, _⟩ := (segmentsCross_iff_orient hgp huS hvS haS hbS huv hab).mp hcr_ab
    have hray_contra : ∀ {w z : EuclideanSpace ℝ (Fin 2)},
        w ∈ S → z ∈ S → s(u, w) ∈ T'.edges →
        ({u, v, z} : Finset _) ∈ T.tris →
        0 < f w → f z < 0 → 0 < orient u v z * orient u v w → False := by
      intro w z hwS hzS huw_in hz_tri hfw hfz hsame
      have hΔ : orient u v z ≠ 0 := left_ne_zero_of_mul hsame.ne'
      set α := orient z u w / orient u v z
      set β := orient u v w / orient u v z
      have hβ0 : 0 < β := by
        dsimp only [β]
        rcases lt_or_gt_of_ne hΔ with hn | hp
        · exact div_pos_of_neg_of_neg (by nlinarith) hn
        · exact div_pos (by nlinarith) hp
      have hw_bary : w = (1 - α - β) • u + α • v + β • z := by
        have hsum := orient_bary_sum u v z w
        have hsmul : orient u v z • w =
            orient u v z • ((1 - α - β) • u + α • v + β • z) := by
          have h1 : 1 - α - β = orient v z w / orient u v z := by
            dsimp only [α, β]; field_simp [hΔ]; linarith
          rw [h1, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
          dsimp only [α, β]
          rw [mul_div_cancel₀ _ hΔ, mul_div_cancel₀ _ hΔ, mul_div_cancel₀ _ hΔ]
          exact (orient_bary_smul u v z w).symm
        exact smul_right_injective _ hΔ hsmul
      have hfw_bary : f w = α * f v + β * f z := by
        have h3 : orient x y w =
            (1 - α - β) * orient x y u + α * orient x y v + β * orient x y z := by
          conv_lhs => rw [hw_bary]
          exact orient_bary3 x y u v z (by ring)
        dsimp only [f]; linarith
      have hfv : 0 < f v := by dsimp only [f]; linarith
      have hα0 : 0 < α := by nlinarith
      have hαβ : 1 < α + β := by
        by_contra hle; push Not at hle
        have hwm : w ∈ convexHull ℝ ({u, v, z} : Set _) :=
          mem_convexHull_triple_iff_bary.mpr
            ⟨1 - α - β, α, β, by linarith, hα0.le, hβ0.le, by ring, hw_bary⟩
        have hwt := T.empty_tri _ hz_tri w hwS (by simpa using hwm)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
        rcases hwt with rfl | rfl | rfl
        · simp [f] at hfw
        · simp [β] at hβ0
        · linarith
      set s := (α + β)⁻¹
      have hs0 : 0 < s := inv_pos.mpr (by linarith)
      have hs1 : s < 1 := inv_lt_one_of_one_lt₀ hαβ
      have hr0 : 0 < β / (α + β) := div_pos hβ0 (by linarith)
      have hr1 : β / (α + β) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hpt : (1 - s) • u + s • w = (1 - β / (α + β)) • v + (β / (α + β)) • z := by
        rw [hw_bary]
        have hpos : α + β ≠ 0 := by linarith
        ext i; simp only [s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hpos]; ring
      have hne_uw_vz : s(u, w) ≠ s(v, z) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact huv rfl
        · simp [f] at hfz
      have hcr_uw : SegmentsCross u w v z :=
        segmentsCross_intro hne_uw_vz ⟨(1 - s) • u + s • w,
          by rw [openSegment_eq_image]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩,
          by rw [openSegment_eq_image]; exact ⟨β / (α + β), ⟨hr0, hr1⟩, hpt.symm⟩⟩
      have hlt := empty_tri_ray_crossing_lt hgp T' huS hvS hzS hwS hΔ
        (fun s' hs' hm' ↦ by
          have := T.empty_tri _ hz_tri s' hs' (by simpa using hm')
          simpa using this)
        huw_in hcr_uw
      have hvz_ne : v ≠ z := by rintro rfl; exact hΔ (by simp)
      have hvz_in : s(v, z) ∈ T.edges :=
        T.mk_mem_edges_iff.mpr ⟨hvz_ne, _, hz_tri, by simp, by simp⟩
      have hle_M := hM_max _ hvz_in
      omega
    have hfx : f x < 0 := by dsimp only [f]; simp; linarith
    have hfy : f y < 0 := by dsimp only [f]; simp; linarith
    rcases hfab with hfa | hfb
    · rcases lt_or_gt_of_ne (left_ne_zero_of_mul h1_ab.ne) with han | hap
      · exact hray_contra haS hyS hua_in hy_tri hfa hfy (mul_pos_of_neg_of_neg hy_neg han)
      · exact hray_contra haS hxS hua_in hx_tri hfa hfx (mul_pos hx_pos hap)
    · rcases lt_or_gt_of_ne (right_ne_zero_of_mul h1_ab.ne) with hbn | hbp
      · exact hray_contra hbS hyS hub_in hy_tri hfb hfy (mul_pos_of_neg_of_neg hy_neg hbn)
      · exact hray_contra hbS hxS hub_in hx_tri hfb hfx (mul_pos hx_pos hbp)
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hxy_prod.ne') with hxyu_neg | hxyu_pos
  · have hxyv_neg : orient x y v < 0 := by nlinarith
    have hy_tri' : ({v, u, y} : Finset _) ∈ T.tris := by rwa [Finset.insert_comm v u]
    have hx_tri' : ({v, u, x} : Finset _) ∈ T.tris := by rwa [Finset.insert_comm v u]
    exact hcore hvS huS hyS hxS huv.symm hy_tri' hx_tri' (Sym2.eq_swap ▸ huv_not_T')
      (Sym2.eq_swap ▸ huv_max) (by rw [orient_swap_12]; linarith)
      (by rw [orient_swap_12]; linarith) (by rw [orient_swap_12]; linarith)
      (by rw [orient_swap_12]; linarith)
  · exact hcore huS hvS hxS hyS huv hx_tri hy_tri huv_not_T' huv_max hx_pos hy_neg
      hxyu_pos (by nlinarith)

/-! ### Lemma 2: Opposite-Edge Max-Crossing Propagation Across a Convex Quadrilateral -/

/-- Elementary boundary exit lemma for a triangle: if `a, b, c` is an empty triangle of `S`,
`s(p, q)` crosses `s(a, b)` with `p` on the `c`-side of `a b`, then either `p = c` or `s(p, q)`
crosses `s(a, c)` or `s(b, c)`. -/
private lemma cross_base_exits_side {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b c p q : EuclideanSpace ℝ (Fin 2)}
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hpS : p ∈ S) (hqS : q ∈ S) (hpq : p ≠ q)
    (hΔ : orient a b c ≠ 0)
    (hempty : ∀ s ∈ S, s ∈ convexHull ℝ ({a, b, c} : Set _) → s = a ∨ s = b ∨ s = c)
    (hcr : SegmentsCross a b p q) (hsame : 0 < orient a b c * orient a b p) :
    p = c ∨ SegmentsCross a c p q ∨ SegmentsCross b c p q := by
  by_cases hpc : p = c
  · exact Or.inl hpc
  right
  have hab : a ≠ b := by rintro rfl; exact hΔ (by simp)
  obtain ⟨h1, h2⟩ := (segmentsCross_iff_orient hgp haS hbS hpS hqS hab hpq).mp hcr
  obtain ⟨hpa, hqa, hpb, hqb⟩ :=
    disjoint_endpoints_of_segmentsCross hgp haS hbS hpS hqS hab hpq hcr
  set t := crossParam a b p q
  have ht := crossParam_mem_openSegment h1 h2
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2.1
  set r := (1 - t) • a + t • b
  have hr_pq : r ∈ openSegment ℝ p q := by simpa [r, t] using ht.2.2
  set α := orient b c p / orient a b c
  set β := orient c a p / orient a b c
  set γ := orient a b p / orient a b c
  have hγ0 : 0 < γ := by
    dsimp only [γ]
    rcases lt_or_gt_of_ne hΔ with hn | hp
    · exact div_pos_of_neg_of_neg (by nlinarith) hn
    · exact div_pos (by nlinarith) hp
  have hsum : α + β + γ = 1 := by
    dsimp only [α, β, γ]
    rw [← add_div, ← add_div, orient_bary_sum, div_self hΔ]
  have hp_bary : p = α • a + β • b + γ • c := by
    have hsmul : orient a b c • p = orient a b c • (α • a + β • b + γ • c) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      dsimp only [α, β, γ]
      rw [mul_div_cancel₀ _ hΔ, mul_div_cancel₀ _ hΔ, mul_div_cancel₀ _ hΔ]
      exact (orient_bary_smul a b c p).symm
    exact smul_right_injective _ hΔ hsmul
  have hα_or_β : α < 0 ∨ β < 0 := by
    by_contra h; push Not at h
    have hm : p ∈ convexHull ℝ ({a, b, c} : Set _) :=
      mem_convexHull_triple_iff_bary.mpr ⟨α, β, γ, h.1, h.2, hγ0.le, hsum, hp_bary⟩
    rcases hempty p hpS hm with rfl | rfl | rfl
    · exact hpa rfl
    · exact hpb rfl
    · exact hpc rfl
  have hmk : ∀ {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1),
      (1 - s) • r + s • p ∈ openSegment ℝ p q := by
    intro s hs0 hs1
    rw [openSegment_eq_image] at hr_pq ⊢
    rcases hr_pq with ⟨s₁, ⟨hs1_0, hs1_1⟩, hr_eq⟩
    refine ⟨(1 - s) * s₁, ⟨by positivity, by nlinarith⟩, ?_⟩
    dsimp only at hr_eq ⊢; rw [← hr_eq]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hexit_bc : ∀ (hα : α < 0),
      let sA := (1 - t) / (1 - t - α)
      0 < (1 - sA) * t + sA * β → SegmentsCross b c p q := by
    intro hα sA hβA
    have hs0 : 0 < sA := div_pos (by linarith) (by linarith)
    have hs1 : sA < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hdenA : 1 - t - α ≠ 0 := by linarith
    have h0A : (1 - sA) * (1 - t) + sA * α = 0 := by
      dsimp only [sA]; field_simp [hdenA]; ring
    have hγA : 0 < sA * γ := mul_pos hs0 hγ0
    have hsumA : ((1 - sA) * t + sA * β) + sA * γ = 1 := by nlinarith
    have hpt : (1 - sA) • r + sA • p = (1 - sA * γ) • b + (sA * γ) • c := by
      rw [hp_bary]; ext i; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have := congrArg (· * a i) h0A
      have := congrArg (· * b i) hsumA
      linarith
    have hne_bc : s(b, c) ≠ s(p, q) := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hpb rfl
      · exact hqb rfl
    exact segmentsCross_intro hne_bc ⟨(1 - sA) • r + sA • p,
      by rw [hpt, openSegment_eq_image]; exact ⟨sA * γ, ⟨hγA, by linarith⟩, rfl⟩, hmk hs0 hs1⟩
  have hexit_ac : ∀ (hβ : β < 0),
      let sB := t / (t - β)
      0 < (1 - sB) * (1 - t) + sB * α → SegmentsCross a c p q := by
    intro hβ sB hαB
    have hs0 : 0 < sB := div_pos ht0 (by linarith)
    have hs1 : sB < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hdenB : t - β ≠ 0 := by linarith
    have h0B : (1 - sB) * t + sB * β = 0 := by
      dsimp only [sB]; field_simp [hdenB]; ring
    have hγB : 0 < sB * γ := mul_pos hs0 hγ0
    have hsumB : ((1 - sB) * (1 - t) + sB * α) + sB * γ = 1 := by nlinarith
    have hpt : (1 - sB) • r + sB • p = (1 - sB * γ) • a + (sB * γ) • c := by
      rw [hp_bary]; ext i; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have := congrArg (· * b i) h0B
      have := congrArg (· * a i) hsumB
      linarith
    have hne_ac : s(a, c) ≠ s(p, q) := by
      intro heq; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hpa rfl
      · exact hqa rfl
    exact segmentsCross_intro hne_ac ⟨(1 - sB) • r + sB • p,
      by rw [hpt, openSegment_eq_image]; exact ⟨sB * γ, ⟨hγB, by linarith⟩, rfl⟩, hmk hs0 hs1⟩
  by_cases hα_neg : α < 0
  · by_cases hβ_neg : β < 0
    · set sA := (1 - t) / (1 - t - α)
      set sB := t / (t - β)
      by_cases hle : sA ≤ sB
      · right
        apply hexit_bc hα_neg
        have hne_s : sA ≠ sB := by
          intro heq
          have hs0 : 0 < sA := div_pos (by linarith) (by linarith)
          have hs1 : sA < 1 := by rw [div_lt_one (by linarith)]; linarith
          have hdenA : 1 - t - α ≠ 0 := by linarith
          have hdenB : t - β ≠ 0 := by linarith
          have h1' : (1 - sA) * (1 - t) + sA * α = 0 := by
            dsimp only [sA]; field_simp [hdenA]; ring
          have h2' : (1 - sA) * t + sA * β = 0 := by
            rw [heq]; dsimp only [sB]; field_simp [hdenB]; ring
          have h3' : sA * γ = 1 := by nlinarith
          have hc_eq : (1 - sA) • r + sA • p = c := by
            rw [hp_bary]; ext i; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have := congrArg (· * a i) h1'
            have := congrArg (· * b i) h2'
            have := congrArg (· * c i) h3'
            linarith
          have hc_pq : c ∈ openSegment ℝ p q := hc_eq ▸ hmk hs0 hs1
          have hc0 : orient p q c = 0 := orient_eq_zero_of_mem_convexHull_pair
            (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ p q hc_pq)
          have hqc' : q ≠ c := by
            rintro rfl
            rw [openSegment_eq_image] at hc_pq
            rcases hc_pq with ⟨u, ⟨hu0, hu1⟩, hu_eq⟩
            dsimp only at hu_eq
            apply hpq
            have : (1 - u) • (p - q) = 0 := by
              rw [smul_sub, sub_eq_zero]
              have := congrArg (· - u • q) hu_eq
              simp only [add_sub_cancel_right] at this
              rw [this, sub_smul, one_smul]
            rcases smul_eq_zero.mp this with h0 | h0
            · linarith
            · exact sub_eq_zero.mp h0
          exact (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp p hpS q hqS c hcS
            hpq hpc hqc' hc0
        have hlt : sA < sB := lt_of_le_of_ne hle hne_s
        have hpos_tb : 0 < t - β := by linarith
        have : sA * (t - β) < t := by
          calc sA * (t - β) < sB * (t - β) := mul_lt_mul_of_pos_right hlt hpos_tb
            _ = t := div_mul_cancel₀ t hpos_tb.ne'
        linarith
      · left
        apply hexit_ac hβ_neg
        have hlt : sB < sA := not_le.mp hle
        have hpos_a : 0 < 1 - t - α := by linarith
        have : sB * (1 - t - α) < 1 - t := by
          calc sB * (1 - t - α) < sA * (1 - t - α) := mul_lt_mul_of_pos_right hlt hpos_a
            _ = 1 - t := div_mul_cancel₀ (1 - t) hpos_a.ne'
        linarith
    · push Not at hβ_neg
      right; exact hexit_bc hα_neg (by
        have hs0 : 0 < (1 - t) / (1 - t - α) := div_pos (by linarith) (by linarith)
        have hs1 : (1 - t) / (1 - t - α) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith)
  · push Not at hα_neg
    have hβ_neg : β < 0 := hα_or_β.resolve_left (not_lt.mpr hα_neg)
    left; exact hexit_ac hβ_neg (by
      have hs0 : 0 < t / (t - β) := div_pos ht0 (by linarith)
      have hs1 : t / (t - β) < 1 := by rw [div_lt_one (by linarith)]; linarith
      nlinarith)

/-- Opposite-side chords of a convex quadrilateral `(u, y, v, x)` must cross each other. -/
private lemma quad_opposite_chords_cross {u v x y p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 2)}
    (huvx : 0 < orient u v x) (huvy : orient u v y < 0)
    (hxyu : orient x y u < 0) (hxyv : 0 < orient x y v)
    (h1 : SegmentsCross u x p₁ q₁) (h3 : SegmentsCross v y p₁ q₁)
    (h2 : SegmentsCross x v p₂ q₂) (h4 : SegmentsCross y u p₂ q₂) :
    SegmentsCross p₁ q₁ p₂ q₂ := by
  obtain ⟨a₁, ha1_b, ha1_1⟩ := h1.exists_inter
  obtain ⟨a₃, ha3_b, ha3_1⟩ := h3.exists_inter
  obtain ⟨a₂, ha2_b, ha2_2⟩ := h2.exists_inter
  obtain ⟨a₄, ha4_b, ha4_2⟩ := h4.exists_inter
  rw [openSegment_eq_image] at ha1_b ha3_b ha2_b ha4_b
  rcases ha1_b with ⟨t₁, ⟨ht1_0, ht1_1⟩, rfl⟩
  rcases ha3_b with ⟨t₃, ⟨ht3_0, ht3_1⟩, rfl⟩
  rcases ha2_b with ⟨t₂, ⟨ht2_0, ht2_1⟩, rfl⟩
  rcases ha4_b with ⟨t₄, ⟨ht4_0, ht4_1⟩, rfl⟩
  dsimp only at ha1_1 ha3_1 ha2_2 ha4_2
  set A₁ := (1 - t₁) • u + t₁ • x
  set A₃ := (1 - t₃) • v + t₃ • y
  set A₂ := (1 - t₂) • x + t₂ • v
  set A₄ := (1 - t₄) • y + t₄ • u
  -- Helper for bilinear expansion of `orient ((1-a)•P + a•Q) ((1-b)•R + b•S) W`
  have hbilin : ∀ (P Q R S W : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      orient ((1 - a) • P + a • Q) ((1 - b) • R + b • S) W =
        (1 - a) * (1 - b) * orient P R W + (1 - a) * b * orient P S W +
        a * (1 - b) * orient Q R W + a * b * orient Q S W := by
    intro P Q R S W a b
    simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have huyx : 0 < orient u y x := by
    have : orient u y x = -orient x y u := by simp only [orient_eq]; ring
    linarith
  have huyv : 0 < orient u y v := by
    have : orient u y v = -orient u v y := by simp only [orient_eq]; ring
    linarith
  have hxvy : orient x v y < 0 := by
    have : orient x v y = -orient x y v := by simp only [orient_eq]; ring
    linarith
  have hxvu : orient x v u < 0 := by
    have : orient x v u = -orient u v x := by simp only [orient_eq]; ring
    linarith
  have h13_x : 0 < orient A₁ A₃ x := by
    rw [hbilin]; simp only [orient_self_13, mul_zero, add_zero]
    exact add_pos (mul_pos (mul_pos (sub_pos.mpr ht1_1) (sub_pos.mpr ht3_1)) huvx)
      (mul_pos (mul_pos (sub_pos.mpr ht1_1) ht3_0) huyx)
  have h13_v : 0 < orient A₁ A₃ v := by
    rw [hbilin]; simp only [orient_self_23, mul_zero, zero_add, add_zero]
    exact add_pos (mul_pos (mul_pos (sub_pos.mpr ht1_1) ht3_0) huyv)
      (mul_pos (mul_pos ht1_0 ht3_0) hxyv)
  have h13_A2 : 0 < orient A₁ A₃ A₂ := by
    rw [orient_affine_comb A₁ A₃ x v (1 - t₂) t₂ (by ring)]
    exact add_pos (mul_pos (sub_pos.mpr ht2_1) h13_x) (mul_pos ht2_0 h13_v)
  have h13_y : orient A₁ A₃ y < 0 := by
    rw [hbilin]; simp only [orient_self_23, mul_zero, add_zero]
    exact add_neg (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr ht1_1) (sub_pos.mpr ht3_1)) huvy)
      (mul_neg_of_pos_of_neg (mul_pos ht1_0 (sub_pos.mpr ht3_1)) hxvy)
  have h13_u : orient A₁ A₃ u < 0 := by
    rw [hbilin]; simp only [orient_self_13, mul_zero, zero_add]
    exact add_neg (mul_neg_of_pos_of_neg (mul_pos ht1_0 (sub_pos.mpr ht3_1)) hxvu)
      (mul_neg_of_pos_of_neg (mul_pos ht1_0 ht3_0) hxyu)
  have h13_A4 : orient A₁ A₃ A₄ < 0 := by
    rw [orient_affine_comb A₁ A₃ y u (1 - t₄) t₄ (by ring)]
    exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr ht4_1) h13_y)
      (mul_neg_of_pos_of_neg ht4_0 h13_u)
  have h24_u : orient A₂ A₄ u < 0 := by
    rw [hbilin]; simp only [orient_self_23, mul_zero, add_zero]
    have hvyu : orient v y u < 0 := by
      have : orient v y u = orient u v y := by simp only [orient_eq]; ring
      linarith
    exact add_neg (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr ht2_1) (sub_pos.mpr ht4_1)) hxyu)
      (mul_neg_of_pos_of_neg (mul_pos ht2_0 (sub_pos.mpr ht4_1)) hvyu)
  have h24_x : orient A₂ A₄ x < 0 := by
    rw [hbilin]; simp only [orient_self_13, mul_zero, zero_add]
    have hvux : orient v u x < 0 := by
      have : orient v u x = -orient u v x := by simp only [orient_eq]; ring
      linarith
    have hvyx : orient v y x < 0 := by
      have : orient v y x = -orient x y v := by simp only [orient_eq]; ring
      linarith
    exact add_neg (mul_neg_of_pos_of_neg (mul_pos ht2_0 (sub_pos.mpr ht4_1)) hvyx)
      (mul_neg_of_pos_of_neg (mul_pos ht2_0 ht4_0) hvux)
  have h24_A1 : orient A₂ A₄ A₁ < 0 := by
    rw [orient_affine_comb A₂ A₄ u x (1 - t₁) t₁ (by ring)]
    exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr ht1_1) h24_u)
      (mul_neg_of_pos_of_neg ht1_0 h24_x)
  have h24_v : 0 < orient A₂ A₄ v := by
    rw [hbilin]; simp only [orient_self_13, mul_zero, add_zero]
    have hxuv : 0 < orient x u v := by
      have : orient x u v = orient u v x := by simp only [orient_eq]; ring
      linarith
    exact add_pos (mul_pos (mul_pos (sub_pos.mpr ht2_1) (sub_pos.mpr ht4_1)) hxyv)
      (mul_pos (mul_pos (sub_pos.mpr ht2_1) ht4_0) hxuv)
  have h24_y : 0 < orient A₂ A₄ y := by
    rw [hbilin]; simp only [orient_self_23, mul_zero, zero_add, add_zero]
    have hxuy : 0 < orient x u y := by
      have : orient x u y = -orient x y u := by simp only [orient_eq]; ring
      linarith
    have hvuy : 0 < orient v u y := by
      have : orient v u y = -orient u v y := by simp only [orient_eq]; ring
      linarith
    exact add_pos (mul_pos (mul_pos (sub_pos.mpr ht2_1) ht4_0) hxuy)
      (mul_pos (mul_pos ht2_0 ht4_0) hvuy)
  have h24_A3 : 0 < orient A₂ A₄ A₃ := by
    rw [orient_affine_comb A₂ A₄ v y (1 - t₃) t₃ (by ring)]
    exact add_pos (mul_pos (sub_pos.mpr ht3_1) h24_v) (mul_pos ht3_0 h24_y)
  have hcrA : SegmentsCross A₁ A₃ A₂ A₄ :=
    segmentsCross_of_orient (mul_neg_of_pos_of_neg h13_A2 h13_A4)
      (mul_neg_of_neg_of_pos h24_A1 h24_A3)
  obtain ⟨w, hw1, hw2⟩ := hcrA.exists_inter
  have hne : s(p₁, q₁) ≠ s(p₂, q₂) := by
    intro heq
    have hsub : openSegment ℝ p₂ q₂ = openSegment ℝ p₁ q₁ := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (openSegment_symm ℝ p₁ q₁).symm
    have hA2_1 : A₂ ∈ segment ℝ p₁ q₁ := openSegment_subset_segment ℝ p₁ q₁ (hsub ▸ ha2_2)
    have hA1_1 : A₁ ∈ segment ℝ p₁ q₁ := openSegment_subset_segment ℝ p₁ q₁ ha1_1
    have hA3_1 : A₃ ∈ segment ℝ p₁ q₁ := openSegment_subset_segment ℝ p₁ q₁ ha3_1
    rw [segment_eq_image] at hA1_1 hA3_1 hA2_1
    rcases hA1_1 with ⟨r₁, _, hr1⟩; rcases hA3_1 with ⟨r₃, _, hr3⟩
    rcases hA2_1 with ⟨r₂, _, hr2⟩
    dsimp only at hr1 hr3 hr2
    have h0 : orient A₁ A₃ A₂ = 0 := by
      rw [← hr1, ← hr3, ← hr2]
      simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    linarith
  have hos_sub : ∀ {P Q X Y Z : EuclideanSpace ℝ (Fin 2)},
      X ∈ openSegment ℝ P Q → Y ∈ openSegment ℝ P Q → Z ∈ openSegment ℝ X Y →
      Z ∈ openSegment ℝ P Q := by
    intro P Q X Y Z hX hY hZ
    rw [openSegment_eq_image] at hX hY hZ ⊢
    rcases hX with ⟨a, ⟨ha0, ha1⟩, rfl⟩
    rcases hY with ⟨b, ⟨hb0, hb1⟩, rfl⟩
    rcases hZ with ⟨c, ⟨hc0, hc1⟩, rfl⟩
    refine ⟨(1 - c) * a + c * b, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    dsimp only; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  exact segmentsCross_intro hne ⟨w, hos_sub ha1_1 ha3_1 hw1, hos_sub ha2_2 ha4_2 hw2⟩

/-- **Lemma 2**: In an empty convex quadrilateral `{u, v, x}, {u, v, y} ∈ T.tris`
(`SegmentsCross u v x y`), if `T'.crossingCount s(u, v) = M ≥ 1`, `M ≤ T'.crossingCount s(x, y)`,
and `T'.crossingCount e ≤ M` for all four boundary edges, then either both `s(u, x)` and `s(v, y)`
attain `M` crossings, or both `s(x, v)` and `s(y, u)` attain `M` crossings. -/
theorem convexQuad_maxCrossEdges_pair {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} {u v x y : EuclideanSpace ℝ (Fin 2)} {M : ℕ}
    (hM_pos : 1 ≤ M)
    (hx_tri : ({u, v, x} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (hy_tri : ({u, v, y} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ T.tris)
    (hx_pos : 0 < orient u v x) (hy_neg : orient u v y < 0)
    (hcr_q : SegmentsCross u v x y)
    (hM_bdry : T'.crossingCount s(u, x) ≤ M ∧ T'.crossingCount s(x, v) ≤ M ∧
      T'.crossingCount s(v, y) ≤ M ∧ T'.crossingCount s(y, u) ≤ M)
    (hD1 : T'.crossingCount s(u, v) = M)
    (hD2 : M ≤ T'.crossingCount s(x, y)) :
    (T'.crossingCount s(u, x) = M ∧ T'.crossingCount s(v, y) = M) ∨
    (T'.crossingCount s(x, v) = M ∧ T'.crossingCount s(y, u) = M) := by
  classical
  have huS : u ∈ S := T.subset_pts _ hx_tri (by simp)
  have hvS : v ∈ S := T.subset_pts _ hx_tri (by simp)
  have hxS : x ∈ S := T.subset_pts _ hx_tri (by simp)
  have hyS : y ∈ S := T.subset_pts _ hy_tri (by simp)
  have huv : u ≠ v := by rintro rfl; simp at hx_pos
  have hxy : x ≠ y := by rintro rfl; linarith
  obtain ⟨_, h2_q⟩ := (segmentsCross_iff_orient hgp huS hvS hxS hyS huv hxy).mp hcr_q
  have hdiff : orient x y v - orient x y u = orient u v x - orient u v y := by
    simp only [orient_eq]; ring
  have hxyu : orient x y u < 0 := by nlinarith
  have hxyv : 0 < orient x y v := by nlinarith
  -- All four triangles of the empty convex quad are empty in `S`
  have hempty_uvx : ∀ s ∈ S, s ∈ convexHull ℝ ({u, v, x} : Set _) → s = u ∨ s = v ∨ s = x := by
    intro s hs hm; simpa using T.empty_tri _ hx_tri s hs (by simpa using hm)
  have hempty_uvy : ∀ s ∈ S, s ∈ convexHull ℝ ({u, v, y} : Set _) → s = u ∨ s = v ∨ s = y := by
    intro s hs hm; simpa using T.empty_tri _ hy_tri s hs (by simpa using hm)
  have hquad_u : convexHull ℝ ({u, v, x} : Set _) ∪ convexHull ℝ ({u, v, y} : Set _) =
      convexHull ℝ ({x, y, u} : Set _) ∪ convexHull ℝ ({x, y, v} : Set _) :=
    convexQuad_union_eq (mul_neg_of_pos_of_neg hx_pos hy_neg) h2_q
  have hempty_xyu : ∀ s ∈ S, s ∈ convexHull ℝ ({x, y, u} : Set _) → s = x ∨ s = y ∨ s = u := by
    intro s hs hm
    have hm' : s ∈ convexHull ℝ ({u, v, x} : Set _) ∪ convexHull ℝ ({u, v, y} : Set _) := by
      rw [hquad_u]; exact Or.inl hm
    rcases hm' with h1 | h2
    · rcases hempty_uvx s hs h1 with rfl | rfl | rfl
      · simp
      · exfalso
        have := (mem_convexHull_triple_iff_orient hxyu.ne).mp hm
        rcases this with ⟨h, _⟩ | ⟨_, _, _, h⟩ <;> linarith
      · simp
    · rcases hempty_uvy s hs h2 with rfl | rfl | rfl
      · simp
      · exfalso
        have := (mem_convexHull_triple_iff_orient hxyu.ne).mp hm
        rcases this with ⟨h, _⟩ | ⟨_, _, _, h⟩ <;> linarith
      · simp
  have hempty_xyv : ∀ s ∈ S, s ∈ convexHull ℝ ({x, y, v} : Set _) → s = x ∨ s = y ∨ s = v := by
    intro s hs hm
    have hm' : s ∈ convexHull ℝ ({u, v, x} : Set _) ∪ convexHull ℝ ({u, v, y} : Set _) := by
      rw [hquad_u]; exact Or.inr hm
    rcases hm' with h1 | h2
    · rcases hempty_uvx s hs h1 with rfl | rfl | rfl
      · exfalso
        have := (mem_convexHull_triple_iff_orient hxyv.ne').mp hm
        rcases this with ⟨_, _, _, h⟩ | ⟨h, _⟩ <;> linarith
      · simp
      · simp
    · rcases hempty_uvy s hs h2 with rfl | rfl | rfl
      · exfalso
        have := (mem_convexHull_triple_iff_orient hxyv.ne').mp hm
        rcases this with ⟨_, _, _, h⟩ | ⟨h, _⟩ <;> linarith
      · simp
      · simp
  -- Neither diagonal is in `T'.edges`
  have hxy_not : s(x, y) ∉ T'.edges := fun h ↦ by
    have := T'.crossingCount_eq_zero_of_mem_edges h; omega
  have huv_not : s(u, v) ∉ T'.edges := fun h ↦ by
    have := T'.crossingCount_eq_zero_of_mem_edges h; omega
  -- Helper: any edge `f ∈ T'.edges` crossing `s(u, v)` cannot have `x` or `y` as endpoint
  -- (by Lemma 0 applied to empty `△(x, v, y)` / `△(x, y, u)` / `△(y, u, x)` / `△(y, x, v)`!)
  have hno_vert_D1 : ∀ {p q}, s(p, q) ∈ T'.edges → SegmentsCross u v p q →
      (SegmentsCross u x p q ∨ SegmentsCross x v p q) ∧
      (SegmentsCross v y p q ∨ SegmentsCross y u p q) := by
    intro p q hf_in hcr
    obtain ⟨hpS, hqS, hpq⟩ := T'.endpoints_of_mem_edges hf_in
    obtain ⟨h1, _⟩ := (segmentsCross_iff_orient hgp huS hvS hpS hqS huv hpq).mp hcr
    -- Helper: given `0 < orient u v a`, `s(a, b) ∈ T'.edges` crossing `u v` exits `{u, v, x}`
    -- (cannot equal `x`!)
    have hside_x : ∀ {a b}, a ∈ S → b ∈ S → a ≠ b → s(a, b) ∈ T'.edges →
        SegmentsCross u v a b → 0 < orient u v a →
        SegmentsCross u x a b ∨ SegmentsCross x v a b := by
      intro a b haS hbS hab hab_in hcr' ha_pos
      rcases cross_base_exits_side hgp huS hvS hxS haS hbS hab hx_pos.ne' hempty_uvx hcr'
          (mul_pos hx_pos ha_pos) with hax_eq | hux | hvx
      · exfalso
        have hb_neg : orient u v b < 0 := by
          obtain ⟨h1', _⟩ := (segmentsCross_iff_orient hgp huS hvS haS hbS huv hab).mp hcr'
          nlinarith
        rcases cross_base_exits_side hgp huS hvS hyS hbS haS hab.symm hy_neg.ne hempty_uvy
            hcr'.swap_right (mul_pos_of_neg_of_neg hy_neg hb_neg) with hby_eq | huy | hvy
        · exact hxy_not (hax_eq ▸ hby_eq ▸ hab_in)
        · have hlt := empty_tri_ray_crossing_lt hgp T' hxS hyS huS hbS hxyu.ne hempty_xyu
            (hax_eq ▸ hab_in) (hax_eq ▸ huy.swap_left.swap_right.symm)
          omega
        · have hlt := empty_tri_ray_crossing_lt hgp T' hxS hyS hvS hbS hxyv.ne' hempty_xyv
            (hax_eq ▸ hab_in) (hax_eq ▸ hvy.swap_left.swap_right.symm)
          rw [Sym2.eq_swap (a := y) (b := v)] at hlt
          omega
      · exact Or.inl hux
      · exact Or.inr hvx.swap_left
    have hside_y : ∀ {a b}, a ∈ S → b ∈ S → a ≠ b → s(a, b) ∈ T'.edges →
        SegmentsCross u v a b → orient u v a < 0 →
        SegmentsCross v y a b ∨ SegmentsCross y u a b := by
      intro a b haS hbS hab hab_in hcr' ha_neg
      rcases cross_base_exits_side hgp huS hvS hyS haS hbS hab hy_neg.ne hempty_uvy hcr'
          (mul_pos_of_neg_of_neg hy_neg ha_neg) with hay_eq | huy | hvy
      · exfalso
        have hb_pos : 0 < orient u v b := by
          obtain ⟨h1', _⟩ := (segmentsCross_iff_orient hgp huS hvS haS hbS huv hab).mp hcr'
          nlinarith
        rcases cross_base_exits_side hgp huS hvS hxS hbS haS hab.symm hx_pos.ne' hempty_uvx
            hcr'.swap_right (mul_pos hx_pos hb_pos) with hbx_eq | hux | hvx
        · exact hxy_not (Sym2.eq_swap ▸ (hay_eq ▸ hbx_eq ▸ hab_in))
        · have hlt := empty_tri_ray_crossing_lt hgp T' hyS huS hxS hbS
            (by rw [orient_cyclic, orient_cyclic]; exact hxyu.ne)
            (fun s hs hm ↦ by
              have hset : ({y, u, x} : Set (EuclideanSpace ℝ (Fin 2))) = {x, y, u} := by
                ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
              rw [hset] at hm
              rcases hempty_xyu s hs hm with rfl | rfl | rfl <;> simp)
            (hay_eq ▸ hab_in) (hay_eq ▸ hux.swap_right.symm)
          rw [Sym2.eq_swap (a := y) (b := x)] at hlt
          omega
        · have hlt := empty_tri_ray_crossing_lt hgp T' hyS hvS hxS hbS
            (by rw [orient_cyclic, orient_cyclic]; exact hxyv.ne')
            (fun s hs hm ↦ by
              have hset : ({y, v, x} : Set (EuclideanSpace ℝ (Fin 2))) = {x, y, v} := by
                ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
                exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
              rw [hset] at hm
              rcases hempty_xyv s hs hm with rfl | rfl | rfl <;> simp)
            (hay_eq ▸ hab_in) (hay_eq ▸ hvx.swap_right.symm)
          rw [Sym2.eq_swap (a := y) (b := x), Sym2.eq_swap (a := v) (b := x)] at hlt
          omega
      · exact Or.inr huy.swap_left
      · exact Or.inl hvy
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul h1.ne) with hp_neg | hp_pos
    · have hq_pos : 0 < orient u v q := by nlinarith
      refine ⟨?_, hside_y hpS hqS hpq hf_in hcr hp_neg⟩
      rcases hside_x hqS hpS hpq.symm (Sym2.eq_swap ▸ hf_in) hcr.swap_right hq_pos with h | h
      · exact Or.inl h.swap_right
      · exact Or.inr h.swap_right
    · have hq_neg : orient u v q < 0 := by nlinarith
      refine ⟨hside_x hpS hqS hpq hf_in hcr hp_pos, ?_⟩
      rcases hside_y hqS hpS hpq.symm (Sym2.eq_swap ▸ hf_in) hcr.swap_right hq_neg with h | h
      · exact Or.inl h.swap_right
      · exact Or.inr h.swap_right
  -- Symmetrically, any edge `f ∈ T'.edges` crossing `s(x, y)` exits both `△(x, y, u)` and
  -- `△(x, y, v)` without hitting `u` or `v`!
  have hno_vert_D2 : ∀ {p q}, s(p, q) ∈ T'.edges → SegmentsCross x y p q →
      (SegmentsCross u x p q ∨ SegmentsCross y u p q) ∧
      (SegmentsCross x v p q ∨ SegmentsCross v y p q) := by
    intro p q hf_in hcr
    obtain ⟨hpS, hqS, hpq⟩ := T'.endpoints_of_mem_edges hf_in
    obtain ⟨h1, _⟩ := (segmentsCross_iff_orient hgp hxS hyS hpS hqS hxy hpq).mp hcr
    have hside_u : ∀ {a b}, a ∈ S → b ∈ S → a ≠ b → s(a, b) ∈ T'.edges →
        SegmentsCross x y a b → orient x y a < 0 →
        SegmentsCross u x a b ∨ SegmentsCross y u a b := by
      intro a b haS hbS hab hab_in hcr' ha_neg
      rcases cross_base_exits_side hgp hxS hyS huS haS hbS hab hxyu.ne hempty_xyu hcr'
          (mul_pos_of_neg_of_neg hxyu ha_neg) with hau_eq | hxu | hyu
      · exfalso
        have hb_pos : 0 < orient x y b := by
          obtain ⟨h1', _⟩ := (segmentsCross_iff_orient hgp hxS hyS haS hbS hxy hab).mp hcr'
          nlinarith
        rcases cross_base_exits_side hgp hxS hyS hvS hbS haS hab.symm hxyv.ne' hempty_xyv
            hcr'.swap_right (mul_pos hxyv hb_pos) with hbv_eq | hxv | hyv
        · exact huv_not (hau_eq ▸ hbv_eq ▸ hab_in)
        · have hlt := empty_tri_ray_crossing_lt hgp T' huS hvS hxS hbS hx_pos.ne' hempty_uvx
            (hau_eq ▸ hab_in) (hau_eq ▸ hxv.swap_left.swap_right.symm)
          rw [Sym2.eq_swap (a := v) (b := x)] at hlt
          omega
        · have hlt := empty_tri_ray_crossing_lt hgp T' huS hvS hyS hbS hy_neg.ne hempty_uvy
            (hau_eq ▸ hab_in) (hau_eq ▸ hyv.swap_left.swap_right.symm)
          omega
      · exact Or.inl hxu.swap_left
      · exact Or.inr hyu
    have hside_v : ∀ {a b}, a ∈ S → b ∈ S → a ≠ b → s(a, b) ∈ T'.edges →
        SegmentsCross x y a b → 0 < orient x y a →
        SegmentsCross x v a b ∨ SegmentsCross v y a b := by
      intro a b haS hbS hab hab_in hcr' ha_pos
      rcases cross_base_exits_side hgp hxS hyS hvS haS hbS hab hxyv.ne' hempty_xyv hcr'
          (mul_pos hxyv ha_pos) with hav_eq | hxv | hyv
      · exfalso
        have hb_neg : orient x y b < 0 := by
          obtain ⟨h1', _⟩ := (segmentsCross_iff_orient hgp hxS hyS haS hbS hxy hab).mp hcr'
          nlinarith
        rcases cross_base_exits_side hgp hxS hyS huS hbS haS hab.symm hxyu.ne hempty_xyu
            hcr'.swap_right (mul_pos_of_neg_of_neg hxyu hb_neg) with hbu_eq | hxu | hyu
        · exact huv_not (Sym2.eq_swap ▸ (hav_eq ▸ hbu_eq ▸ hab_in))
        · have hlt := empty_tri_ray_crossing_lt hgp T' hvS huS hxS hbS
            (by rw [orient_swap_12]; linarith)
            (fun s hs hm ↦ by
              have hm' : s ∈ convexHull ℝ ({u, v, x} : Set _) := by
                rwa [Set.insert_comm v u] at hm
              rcases hempty_uvx s hs hm' with rfl | rfl | rfl <;> simp)
            (hav_eq ▸ hab_in) (hav_eq ▸ hxu.swap_left.swap_right.symm)
          rw [Sym2.eq_swap (a := v) (b := u)] at hlt
          omega
        · have hlt := empty_tri_ray_crossing_lt hgp T' hvS huS hyS hbS
            (by rw [orient_swap_12]; linarith)
            (fun s hs hm ↦ by
              have hm' : s ∈ convexHull ℝ ({u, v, y} : Set _) := by
                rwa [Set.insert_comm v u] at hm
              rcases hempty_uvy s hs hm' with rfl | rfl | rfl <;> simp)
            (hav_eq ▸ hab_in) (hav_eq ▸ hyu.swap_left.swap_right.symm)
          rw [Sym2.eq_swap (a := v) (b := u), Sym2.eq_swap (a := u) (b := y)] at hlt
          omega
      · exact Or.inl hxv
      · exact Or.inr hyv.swap_left
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul h1.ne) with hp_neg | hp_pos
    · have hq_pos : 0 < orient x y q := by nlinarith
      refine ⟨hside_u hpS hqS hpq hf_in hcr hp_neg, ?_⟩
      rcases hside_v hqS hpS hpq.symm (Sym2.eq_swap ▸ hf_in) hcr.swap_right hq_pos with h | h
      · exact Or.inl h.swap_right
      · exact Or.inr h.swap_right
    · have hq_neg : orient x y q < 0 := by nlinarith
      refine ⟨?_, hside_v hpS hqS hpq hf_in hcr hp_pos⟩
      rcases hside_u hqS hpS hpq.symm (Sym2.eq_swap ▸ hf_in) hcr.swap_right hq_neg with h | h
      · exact Or.inl h.swap_right
      · exact Or.inr h.swap_right
  -- Now set up the 6 crossing finsets and apply indicator counting!
  set E1 := T'.crossingEdges s(u, x)
  set E2 := T'.crossingEdges s(x, v)
  set E3 := T'.crossingEdges s(v, y)
  set E4 := T'.crossingEdges s(y, u)
  set D1 := T'.crossingEdges s(u, v)
  set D2 := T'.crossingEdges s(x, y)
  -- At least one of `E1 ∩ E3` or `E2 ∩ E4` is empty (opposite chords cross!)
  have hnot_both : ¬ ((∃ f, f ∈ E1 ∧ f ∈ E3) ∧ (∃ g, g ∈ E2 ∧ g ∈ E4)) := by
    rintro ⟨⟨f, hf1, hf3⟩, ⟨g, hg2, hg4⟩⟩
    rcases f with ⟨p₁, q₁⟩; rcases g with ⟨p₂, q₂⟩
    obtain ⟨hf_in, hcr1⟩ := T'.mem_crossingEdges_iff.mp hf1
    obtain ⟨_, hcr3⟩ := T'.mem_crossingEdges_iff.mp hf3
    obtain ⟨hg_in, hcr2⟩ := T'.mem_crossingEdges_iff.mp hg2
    obtain ⟨_, hcr4⟩ := T'.mem_crossingEdges_iff.mp hg4
    exact T'.edges_noncrossing hf_in hg_in ((edgeCrosses_mk ..).mpr
      (quad_opposite_chords_cross hx_pos hy_neg hxyu hxyv
        ((edgeCrosses_mk ..).mp hcr1) ((edgeCrosses_mk ..).mp hcr3)
        ((edgeCrosses_mk ..).mp hcr2) ((edgeCrosses_mk ..).mp hcr4)))
  -- Indicator sum helper: for any `A, B, X, Y ⊆ T'.edges`, if pointwise
  -- `𝟙_A + 𝟙_B ≤ 𝟙_X + 𝟙_Y`, then `A.card + B.card ≤ X.card + Y.card`.
  have hind_sum : ∀ {X Y : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))},
      X ⊆ T'.edges → Y ⊆ T'.edges →
      (∀ f ∈ T'.edges, (if f ∈ D1 then 1 else 0) + (if f ∈ D2 then 1 else 0) ≤
        (if f ∈ X then 1 else 0) + (if f ∈ Y then 1 else 0)) →
      D1.card + D2.card ≤ X.card + Y.card := by
    intro X Y hX hY hpt
    have hsum_card : ∀ Z ⊆ T'.edges,
        (∑ f ∈ T'.edges, if f ∈ Z then (1 : ℕ) else 0) = Z.card := by
      intro Z hZ
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext f; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h ↦ hZ h
    have hD1_sub : D1 ⊆ T'.edges := fun f hf ↦ (T'.mem_crossingEdges_iff.mp hf).1
    have hD2_sub : D2 ⊆ T'.edges := fun f hf ↦ (T'.mem_crossingEdges_iff.mp hf).1
    rw [← hsum_card D1 hD1_sub, ← hsum_card D2 hD2_sub, ← hsum_card X hX, ← hsum_card Y hY,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hpt
  by_cases h24 : ∃ g, g ∈ E2 ∧ g ∈ E4
  · -- Then `E1 ∩ E3` is empty → use `(E2, E4)`!
    have hno13 : ∀ f, ¬ (f ∈ E1 ∧ f ∈ E3) := fun f hf ↦ hnot_both ⟨⟨f, hf⟩, h24⟩
    have hsum : D1.card + D2.card ≤ E2.card + E4.card := by
      apply hind_sum (fun f hf ↦ (T'.mem_crossingEdges_iff.mp hf).1)
        (fun f hf ↦ (T'.mem_crossingEdges_iff.mp hf).1)
      intro f hf_in
      rcases f with ⟨p, q⟩
      by_cases h1 : s(p, q) ∈ D1 <;> by_cases h2 : s(p, q) ∈ D2
      · obtain ⟨hc1, hc2⟩ :=
          hno_vert_D1 hf_in ((edgeCrosses_mk ..).mp (T'.mem_crossingEdges_iff.mp h1).2)
        have hm1 : s(p, q) ∈ E1 ∨ s(p, q) ∈ E2 := hc1.imp
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
        have hm2 : s(p, q) ∈ E3 ∨ s(p, q) ∈ E4 := hc2.imp
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
        obtain ⟨hd1, hd2⟩ :=
          hno_vert_D2 hf_in ((edgeCrosses_mk ..).mp (T'.mem_crossingEdges_iff.mp h2).2)
        have hm3 : s(p, q) ∈ E1 ∨ s(p, q) ∈ E4 := hd1.imp
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
        have hm4 : s(p, q) ∈ E2 ∨ s(p, q) ∈ E3 := hd2.imp
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
        have hE2 : s(p, q) ∈ E2 := by
          rcases hm1 with h | h
          · rcases hm4 with h' | h'
            · exact h'
            · exact absurd ⟨h, h'⟩ (hno13 _)
          · exact h
        have hE4 : s(p, q) ∈ E4 := by
          rcases hm2 with h | h
          · rcases hm3 with h' | h'
            · exact absurd ⟨h', h⟩ (hno13 _)
            · exact h'
          · exact h
        split_ifs <;> omega
      · obtain ⟨hc1, hc2⟩ :=
          hno_vert_D1 hf_in ((edgeCrosses_mk ..).mp (T'.mem_crossingEdges_iff.mp h1).2)
        have h24' : s(p, q) ∈ E2 ∨ s(p, q) ∈ E4 := by
          rcases hc1 with h | h
          · rcases hc2 with h' | h'
            · exact absurd ⟨T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩,
                T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h'⟩⟩ (hno13 _)
            · exact Or.inr (T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h'⟩)
          · exact Or.inl (T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
        rcases h24' with hE2 | hE4 <;> (simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega)
      · obtain ⟨hd1, hd2⟩ :=
          hno_vert_D2 hf_in ((edgeCrosses_mk ..).mp (T'.mem_crossingEdges_iff.mp h2).2)
        have h24' : s(p, q) ∈ E2 ∨ s(p, q) ∈ E4 := by
          rcases hd1 with h | h
          · rcases hd2 with h' | h'
            · exact Or.inl (T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h'⟩)
            · exact absurd ⟨T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩,
                T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h'⟩⟩ (hno13 _)
          · exact Or.inr (T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
        rcases h24' with hE2 | hE4 <;> (simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega)
      · simp only [h1, h2, ↓reduceIte]; omega
    right
    simp only [PlanarTriangulation.crossingCount_eq_card_crossingEdges] at hM_bdry hD1 hD2 ⊢
    dsimp only [D1, D2, E2, E4] at hsum
    omega
  · -- `E2 ∩ E4` is empty → use `(E1, E3)`!
    have hno24 : ∀ f, ¬ (f ∈ E2 ∧ f ∈ E4) := fun f hf ↦ h24 ⟨f, hf⟩
    have hsum : D1.card + D2.card ≤ E1.card + E3.card := by
      apply hind_sum (fun f hf ↦ (T'.mem_crossingEdges_iff.mp hf).1)
        (fun f hf ↦ (T'.mem_crossingEdges_iff.mp hf).1)
      intro f hf_in
      rcases f with ⟨p, q⟩
      by_cases h1 : s(p, q) ∈ D1 <;> by_cases h2 : s(p, q) ∈ D2
      · obtain ⟨hc1, hc2⟩ :=
          hno_vert_D1 hf_in ((edgeCrosses_mk ..).mp (T'.mem_crossingEdges_iff.mp h1).2)
        have hm1 : s(p, q) ∈ E1 ∨ s(p, q) ∈ E2 := hc1.imp
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
        have hm2 : s(p, q) ∈ E3 ∨ s(p, q) ∈ E4 := hc2.imp
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
        obtain ⟨hd1, hd2⟩ :=
          hno_vert_D2 hf_in ((edgeCrosses_mk ..).mp (T'.mem_crossingEdges_iff.mp h2).2)
        have hm3 : s(p, q) ∈ E1 ∨ s(p, q) ∈ E4 := hd1.imp
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
        have hm4 : s(p, q) ∈ E2 ∨ s(p, q) ∈ E3 := hd2.imp
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
          (fun h ↦ T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
        have hE1 : s(p, q) ∈ E1 := by
          rcases hm1 with h | h
          · exact h
          · rcases hm3 with h' | h'
            · exact h'
            · exact absurd ⟨h, h'⟩ (hno24 _)
        have hE3 : s(p, q) ∈ E3 := by
          rcases hm2 with h | h
          · exact h
          · rcases hm4 with h' | h'
            · exact absurd ⟨h', h⟩ (hno24 _)
            · exact h'
        split_ifs <;> omega
      · obtain ⟨hc1, hc2⟩ :=
          hno_vert_D1 hf_in ((edgeCrosses_mk ..).mp (T'.mem_crossingEdges_iff.mp h1).2)
        have h13' : s(p, q) ∈ E1 ∨ s(p, q) ∈ E3 := by
          rcases hc1 with h | h
          · exact Or.inl (T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
          · rcases hc2 with h' | h'
            · exact Or.inr (T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h'⟩)
            · exact absurd ⟨T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩,
                T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h'⟩⟩ (hno24 _)
        rcases h13' with hE1 | hE3 <;> (split_ifs <;> omega)
      · obtain ⟨hd1, hd2⟩ :=
          hno_vert_D2 hf_in ((edgeCrosses_mk ..).mp (T'.mem_crossingEdges_iff.mp h2).2)
        have h13' : s(p, q) ∈ E1 ∨ s(p, q) ∈ E3 := by
          rcases hd1 with h | h
          · exact Or.inl (T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩)
          · rcases hd2 with h' | h'
            · exact absurd ⟨T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h'⟩,
                T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h⟩⟩ (hno24 _)
            · exact Or.inr (T'.mem_crossingEdges_iff.mpr ⟨hf_in, (edgeCrosses_mk ..).mpr h'⟩)
        rcases h13' with hE1 | hE3 <;> (simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega)
      · simp only [h1, h2, ↓reduceIte]; omega
    left
    simp only [PlanarTriangulation.crossingCount_eq_card_crossingEdges] at hM_bdry hD1 hD2 ⊢
    dsimp only [D1, D2, E1, E3] at hsum
    omega

end Papers.arxiv_2603_21293
