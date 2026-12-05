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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_21293.CrossingBound

/-!
# Dual-Cycle Extraction and Half-Strip Parity (Theorem 7 Helpers)

This module proves finite dual-cycle extraction, centroid-segment crossing characterization, and the
elementary `ZMod 2` half-strip parity lemma used to establish acyclicity of max-crossing dual edges
in the proof of Theorem 7 (`\label{t:crossdec}`, `main.tex:408-410`).

## Main results

* `Papers.arxiv_2603_21293.centroid_seg_properties`: centroid segment crosses only the shared
  diagonal of a convex quadrilateral.
* `Papers.arxiv_2603_21293.strip_parity_geom`: elementary 1-segment half-strip parity in `ZMod 2`.
* `Papers.arxiv_2603_21293.exists_simple_dual_cycle`: simple dual cycle of length `≥ 3` from
  minimum dual degree `≥ 2`.
-/

public section

namespace Papers.arxiv_2603_21293

open EuclideanGeometry Set
/-- Centroid of a triangle finset `t`. -/
noncomputable def triCentroid (t : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanSpace ℝ (Fin 2) :=
  ((1 : ℝ) / 3) • ∑ p ∈ t, p

private lemma triCentroid_triple {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triCentroid ({a, b, c} : Finset _) = ((1 : ℝ) / 3) • a + ((1 : ℝ) / 3) • b +
      ((1 : ℝ) / 3) • c := by
  simp only [triCentroid]
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, smul_add, smul_add, add_assoc]

/-- Any strictly interior point of a triangle `t ∈ T.tris` cannot lie on `segment ℝ a b` for any
edge `s(a, b) ∈ T.edges`. -/
private lemma int_tri_not_mem_edge_segment {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    {p q r a b z : EuclideanSpace ℝ (Fin 2)}
    (ht : ({p, q, r} : Finset _) ∈ T.tris)
    {w₀ w₁ w₂ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (hz : z = w₀ • p + w₁ • q + w₂ • r)
    (he : s(a, b) ∈ T.edges) :
    z ∉ segment ℝ a b := by
  intro hz_seg
  have hΔ : orient p q r ≠ 0 := T.orient_ne_zero_of_mem_tris ht
  have hpq : orient p q z ≠ 0 := by
    rw [hz, orient_bary3 p q p q r hsum]; simp [hΔ, hw₂.ne']
  have hqr : orient q r z ≠ 0 := by
    rw [hz, orient_bary3 q r p q r hsum]
    simp only [orient_self_13, orient_self_23, mul_zero, add_zero]
    rw [orient_cyclic, orient_cyclic]; exact mul_ne_zero hw₀.ne' hΔ
  have hrp : orient r p z ≠ 0 := by
    rw [hz, orient_bary3 r p p q r hsum]
    simp only [orient_self_23, orient_self_13, mul_zero, zero_add, add_zero]
    rw [orient_cyclic]; exact mul_ne_zero hw₁.ne' hΔ
  obtain ⟨hab, t', ht', ha', hb'⟩ := T.mk_mem_edges_iff.mp he
  have hz_t : z ∈ convexHull ℝ (({p, q, r} : Finset _) : Set _) := by
    simpa using mem_convexHull_triple_iff_bary.mpr ⟨w₀, w₁, w₂, hw₀.le, hw₁.le, hw₂.le, hsum, hz⟩
  have hz_t' : z ∈ convexHull ℝ (t' : Set _) := by
    have hsub : ({a, b} : Set _) ⊆ (t' : Set _) := by
      rintro x (rfl | rfl) <;> assumption
    exact convexHull_mono hsub (by rwa [convexHull_pair])
  by_cases hteq : t' = {p, q, r}
  · subst hteq
    have ha_in : a = p ∨ a = q ∨ a = r := by simpa using ha'
    have hb_in : b = p ∨ b = q ∨ b = r := by simpa using hb'
    have h0 : orient a b z = 0 := orient_eq_zero_of_mem_convexHull_pair (by rwa [convexHull_pair])
    rcases ha_in with rfl | rfl | rfl <;> rcases hb_in with rfl | rfl | rfl
    · exact hab rfl
    · exact hpq h0
    · exact hrp (by rw [orient_swap_12]; linarith)
    · exact hpq (by rw [orient_swap_12]; linarith)
    · exact hab rfl
    · exact hqr h0
    · exact hrp h0
    · exact hqr (by rw [orient_swap_12]; linarith)
    · exact hab rfl
  · have hz_inter : z ∈ convexHull ℝ ((({p, q, r} : Finset _) ∩ t' : Finset _) : Set _) := by
      rw [← T.inter_eq _ ht _ ht']; exact ⟨hz_t, hz_t'⟩
    have hnot_sub : ¬ (({p, q, r} : Finset _) ⊆ t') := fun hsub ↦ by
      have hcard := T.card_eq_three _ ht
      have hcard' := T.card_eq_three _ ht'
      exact hteq (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨v, hv_in, hv_not⟩ := Finset.not_subset.mp hnot_sub
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_in
    rcases hv_in with hvp | hvq | hvr
    · have hsub : ({p, q, r} : Finset _) ∩ t' ⊆ {q, r} := by
        intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with hxp | hxq | hxr
        · exact absurd (hvp ▸ hxp ▸ hx.2) hv_not
        · exact Or.inl hxq
        · exact Or.inr hxr
      exact hqr (orient_eq_zero_of_mem_convexHull_subset_pair hsub hz_inter)
    · have hsub : ({p, q, r} : Finset _) ∩ t' ⊆ {r, p} := by
        intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with hxp | hxq | hxr
        · exact Or.inr hxp
        · exact absurd (hvq ▸ hxq ▸ hx.2) hv_not
        · exact Or.inl hxr
      exact hrp (orient_eq_zero_of_mem_convexHull_subset_pair hsub hz_inter)
    · have hsub : ({p, q, r} : Finset _) ∩ t' ⊆ {p, q} := by
        intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx.1 with hxp | hxq | hxr
        · exact Or.inl hxp
        · exact Or.inr hxq
        · exact absurd (hvr ▸ hxr ▸ hx.2) hv_not
      exact hpq (orient_eq_zero_of_mem_convexHull_subset_pair hsub hz_inter)

/-- For an empty convex quad `{u, v, x}, {u, v, y} ∈ T.tris` (`SegmentsCross u v x y`), the segment
joining their centroids crosses an edge `s(a, b) ∈ T.edges` iff `s(a, b) = s(u, v)`, and neither
centroid nor `a, b` creates a degenerate endpoint/segment incidence. -/
theorem centroid_seg_properties {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T : PlanarTriangulation S) {u v x y : EuclideanSpace ℝ (Fin 2)}
    (hx_tri : ({u, v, x} : Finset _) ∈ T.tris) (hy_tri : ({u, v, y} : Finset _) ∈ T.tris)
    (hcr_q : SegmentsCross u v x y) :
    let c₁ := triCentroid ({u, v, x} : Finset _)
    let c₂ := triCentroid ({u, v, y} : Finset _)
    c₁ ∈ convexHull ℝ (S : Set _) ∧ c₂ ∈ convexHull ℝ (S : Set _) ∧ c₁ ≠ c₂ ∧
    ∀ {a b : EuclideanSpace ℝ (Fin 2)}, s(a, b) ∈ T.edges →
      c₁ ∉ segment ℝ a b ∧ c₂ ∉ segment ℝ a b ∧
      a ∉ openSegment ℝ c₁ c₂ ∧ b ∉ openSegment ℝ c₁ c₂ ∧
      (SegmentsCross a b c₁ c₂ ↔ s(a, b) = s(u, v)) := by
  intro c₁ c₂
  have hΔx : orient u v x ≠ 0 := T.orient_ne_zero_of_mem_tris hx_tri
  have hΔy : orient u v y ≠ 0 := T.orient_ne_zero_of_mem_tris hy_tri
  have huv : u ≠ v := by rintro rfl; exact hΔx (by simp)
  have hux : u ≠ x := by rintro rfl; exact hΔx (by simp)
  have hvx : v ≠ x := by rintro rfl; exact hΔx (by simp)
  have huy : u ≠ y := by rintro rfl; exact hΔy (by simp)
  have hvy : v ≠ y := by rintro rfl; exact hΔy (by simp)
  have hc1_eq : c₁ = ((1 : ℝ) / 3) • u + ((1 : ℝ) / 3) • v + ((1 : ℝ) / 3) • x :=
    triCentroid_triple huv hux hvx
  have hc2_eq : c₂ = ((1 : ℝ) / 3) • u + ((1 : ℝ) / 3) • v + ((1 : ℝ) / 3) • y :=
    triCentroid_triple huv huy hvy
  have huS : u ∈ S := T.subset_pts _ hx_tri (by simp)
  have hvS : v ∈ S := T.subset_pts _ hx_tri (by simp)
  have hxS : x ∈ S := T.subset_pts _ hx_tri (by simp)
  have hyS : y ∈ S := T.subset_pts _ hy_tri (by simp)
  have hxy : x ≠ y := by
    rintro rfl
    rcases hcr_q.exists_inter with ⟨z, hz1, hz2⟩
    rw [openSegment_same] at hz2
    have hzx : z = x := by simpa using hz2
    exact hΔx (orient_eq_zero_of_mem_convexHull_pair
      (by rw [convexHull_pair, ← hzx]; exact openSegment_subset_segment ℝ u v hz1))
  obtain ⟨h1_q, h2_q⟩ := (segmentsCross_iff_orient hgp huS hvS hxS hyS huv hxy).mp hcr_q
  have hc1_S : c₁ ∈ convexHull ℝ (S : Set _) := by
    have hm : c₁ ∈ convexHull ℝ (({u, v, x} : Finset _) : Set _) := by
      simpa using mem_convexHull_triple_iff_bary.mpr
        ⟨1/3, 1/3, 1/3, by norm_num, by norm_num, by norm_num, by norm_num, hc1_eq⟩
    exact convexHull_mono (by exact_mod_cast T.subset_pts _ hx_tri) hm
  have hc2_S : c₂ ∈ convexHull ℝ (S : Set _) := by
    have hm : c₂ ∈ convexHull ℝ (({u, v, y} : Finset _) : Set _) := by
      simpa using mem_convexHull_triple_iff_bary.mpr
        ⟨1/3, 1/3, 1/3, by norm_num, by norm_num, by norm_num, by norm_num, hc2_eq⟩
    exact convexHull_mono (by exact_mod_cast T.subset_pts _ hy_tri) hm
  have hc1_ne_c2 : c₁ ≠ c₂ := by
    intro heq
    have : orient u v c₁ = orient u v c₂ := congrArg (orient u v) heq
    rw [hc1_eq, hc2_eq, orient_bary3 u v u v x (by norm_num),
      orient_bary3 u v u v y (by norm_num)] at this
    simp only [orient_self_13, orient_self_23, mul_zero, zero_add] at this
    have : orient u v x = orient u v y := by linarith
    rw [this] at h1_q; nlinarith [sq_nonneg (orient u v y)]
  -- Compute exact intersection of `openSegment c₁ c₂` with `openSegment u v`
  set s := crossParam u v x y
  have hs := crossParam_mem_openSegment h1_q h2_q
  have ht_eq := pt_crossParam_eq_uv (a := u) (b := v) (u := x) (v := y) h2_q
  set t := orient u v x / (orient u v x - orient u v y)
  have ht0 : 0 < t := by
    dsimp only [t]
    rcases lt_or_gt_of_ne hΔx with hx_n | hx_p
    · exact div_pos_of_neg_of_neg hx_n (by nlinarith)
    · exact div_pos hx_p (by nlinarith)
  have ht1 : t < 1 := by
    dsimp only [t]
    rcases lt_or_gt_of_ne hΔx with hx_n | hx_p
    · rw [div_lt_one_of_neg (by nlinarith)]; nlinarith
    · rw [div_lt_one (by nlinarith)]; nlinarith
  have hmid : (1 - t) • c₁ + t • c₂ = ((2 - s) / 3) • u + ((1 + s) / 3) • v := by
    have hxy_pt : (1 - t) • x + t • y = (1 - s) • u + s • v := ht_eq.symm
    rw [hc1_eq, hc2_eq]
    ext i
    have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) hxy_pt
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  -- Every point `z = (1-r)•c₁ + r•c₂` (`0 < r < 1`) lies in `int(t₁)` (if `r < t`),
  -- on `openSegment u v` (if `r = t`), or in `int(t₂)` (if `r > t`)!
  have hz_cls : ∀ {z : EuclideanSpace ℝ (Fin 2)}, z ∈ openSegment ℝ c₁ c₂ →
      (∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        z = w₀ • u + w₁ • v + w₂ • x) ∨
      (∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        z = w₀ • u + w₁ • v + w₂ • y) ∨
      z ∈ openSegment ℝ u v := by
    intro z hz
    rw [openSegment_eq_image] at hz
    rcases hz with ⟨r, ⟨hr0, hr1⟩, rfl⟩
    dsimp only
    rcases lt_trichotomy r t with hrt | rfl | htr
    · left
      -- `(1-r)•c₁ + r•c₂ = (1 - r/t)•c₁ + (r/t)•((1-t)•c₁ + t•c₂)`
      set α := r / t
      have hα0 : 0 < α := div_pos hr0 ht0
      have hα1 : α < 1 := (div_lt_one ht0).mpr hrt
      refine ⟨(1 - α) * (1/3) + α * ((2 - s) / 3), (1 - α) * (1/3) + α * ((1 + s) / 3),
        (1 - α) * (1/3), by nlinarith [hs.1, hs.2.1], by nlinarith [hs.1, hs.2.1],
        by linarith, by ring, ?_⟩
      have hlin : (1 - r) • c₁ + r • c₂ = (1 - α) • c₁ + α • ((1 - t) • c₁ + t • c₂) := by
        ext i; simp only [α, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [ht0.ne']; ring
      rw [hlin, hmid, hc1_eq]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · right; right
      rw [hmid, openSegment_eq_image]
      refine ⟨(1 + s) / 3, ⟨by linarith [hs.1], by linarith [hs.2.1]⟩, ?_⟩
      dsimp only; congr 1; congr 1; ring
    · right; left
      set α := (1 - r) / (1 - t)
      have hα0 : 0 < α := div_pos (by linarith) (by linarith)
      have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      refine ⟨(1 - α) * (1/3) + α * ((2 - s) / 3), (1 - α) * (1/3) + α * ((1 + s) / 3),
        (1 - α) * (1/3), by nlinarith [hs.1, hs.2.1], by nlinarith [hs.1, hs.2.1],
        by linarith, by ring, ?_⟩
      have hlin : (1 - r) • c₁ + r • c₂ = (1 - α) • c₂ + α • ((1 - t) • c₁ + t • c₂) := by
        have h1t : 1 - t ≠ 0 := by linarith
        ext i; simp only [α, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1t]; ring
      rw [hlin, hmid, hc2_eq]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨hc1_S, hc2_S, hc1_ne_c2, ?_⟩
  intro a b hab_in
  have hc1_not : c₁ ∉ segment ℝ a b :=
    int_tri_not_mem_edge_segment T hx_tri (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hc1_eq hab_in
  have hc2_not : c₂ ∉ segment ℝ a b :=
    int_tri_not_mem_edge_segment T hy_tri (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hc2_eq hab_in
  have hpt_not : ∀ p ∈ S, p ∉ openSegment ℝ c₁ c₂ := by
    intro p hpS hp_os
    rcases hz_cls hp_os with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hp_eq⟩ |
      ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hp_eq⟩ | hp_uv
    · have hp_t := T.empty_tri _ hx_tri p hpS (by
        simpa using mem_convexHull_triple_iff_bary.mpr
          ⟨w₀, w₁, w₂, hw₀.le, hw₁.le, hw₂.le, hsum, hp_eq⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_t
      rcases hp_t with hpu | hpv | hpx
      · have h0 : orient v x u = w₀ * orient u v x := by
          have hc := congrArg (orient v x) (hpu.symm.trans hp_eq)
          rw [orient_bary3 v x u v x hsum] at hc
          have h1 : orient v x u = orient u v x := by simp only [orient_eq]; ring
          simp only [orient_self_13, orient_self_23, mul_zero, add_zero, h1] at hc
          linarith
        have h1 : orient v x u = orient u v x := by simp only [orient_eq]; ring
        have : w₀ = 1 := by
          have : (w₀ - 1) * orient u v x = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact absurd h hΔx
        linarith
      · have h0 : orient x u v = w₁ * orient u v x := by
          have hc := congrArg (orient x u) (hpv.symm.trans hp_eq)
          rw [orient_bary3 x u u v x hsum] at hc
          have h1 : orient x u v = orient u v x := by simp only [orient_eq]; ring
          simp only [orient_self_13, orient_self_23, mul_zero, zero_add, add_zero, h1] at hc
          linarith
        have h1 : orient x u v = orient u v x := by simp only [orient_eq]; ring
        have : w₁ = 1 := by
          have : (w₁ - 1) * orient u v x = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact absurd h hΔx
        linarith
      · have h0 : orient u v x = w₂ * orient u v x := by
          have hc := congrArg (orient u v) (hpx.symm.trans hp_eq)
          rw [orient_bary3 u v u v x hsum] at hc
          simp only [orient_self_13, orient_self_23, mul_zero, zero_add] at hc
          exact hc
        have : w₂ = 1 := by
          have : (w₂ - 1) * orient u v x = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact absurd h hΔx
        linarith
    · have hp_t := T.empty_tri _ hy_tri p hpS (by
        simpa using mem_convexHull_triple_iff_bary.mpr
          ⟨w₀, w₁, w₂, hw₀.le, hw₁.le, hw₂.le, hsum, hp_eq⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_t
      rcases hp_t with hpu | hpv | hpy
      · have h0 : orient v y u = w₀ * orient u v y := by
          have hc := congrArg (orient v y) (hpu.symm.trans hp_eq)
          rw [orient_bary3 v y u v y hsum] at hc
          have h1 : orient v y u = orient u v y := by simp only [orient_eq]; ring
          simp only [orient_self_13, orient_self_23, mul_zero, add_zero, h1] at hc
          linarith
        have h1 : orient v y u = orient u v y := by simp only [orient_eq]; ring
        have : w₀ = 1 := by
          have : (w₀ - 1) * orient u v y = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact absurd h hΔy
        linarith
      · have h0 : orient y u v = w₁ * orient u v y := by
          have hc := congrArg (orient y u) (hpv.symm.trans hp_eq)
          rw [orient_bary3 y u u v y hsum] at hc
          have h1 : orient y u v = orient u v y := by simp only [orient_eq]; ring
          simp only [orient_self_13, orient_self_23, mul_zero, zero_add, add_zero, h1] at hc
          linarith
        have h1 : orient y u v = orient u v y := by simp only [orient_eq]; ring
        have : w₁ = 1 := by
          have : (w₁ - 1) * orient u v y = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact absurd h hΔy
        linarith
      · have h0 : orient u v y = w₂ * orient u v y := by
          have hc := congrArg (orient u v) (hpy.symm.trans hp_eq)
          rw [orient_bary3 u v u v y hsum] at hc
          simp only [orient_self_13, orient_self_23, mul_zero, zero_add] at hc
          exact hc
        have : w₂ = 1 := by
          have : (w₂ - 1) * orient u v y = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact absurd h hΔy
        linarith
    · have hp0 : orient u v p = 0 := orient_eq_zero_of_mem_convexHull_pair
        (by rw [convexHull_pair]; exact openSegment_subset_segment ℝ u v hp_uv)
      have hpu : p ≠ u := by
        intro h; rw [h, openSegment_eq_image] at hp_uv
        rcases hp_uv with ⟨r, ⟨hr0, _⟩, hr_eq⟩
        dsimp only at hr_eq
        have : r • (v - u) = 0 := by
          rw [smul_sub, sub_eq_zero]
          have := congrArg (· - (1 - r) • u) hr_eq
          simp only [add_sub_cancel_left] at this
          rw [this, sub_smul, one_smul, sub_sub_cancel]
        rcases smul_eq_zero.mp this with h0 | h0
        · linarith
        · exact huv (sub_eq_zero.mp h0).symm
      have hpv : p ≠ v := by
        intro h; rw [h, openSegment_eq_image] at hp_uv
        rcases hp_uv with ⟨r, ⟨_, hr1⟩, hr_eq⟩
        dsimp only at hr_eq
        have : (1 - r) • (u - v) = 0 := by
          rw [smul_sub, sub_eq_zero]
          have := congrArg (· - r • v) hr_eq
          simp only [add_sub_cancel_right] at this
          rw [this, sub_smul, one_smul]
        rcases smul_eq_zero.mp this with h0 | h0
        · linarith
        · exact huv (sub_eq_zero.mp h0)
      exact (inAffineGeneralPosition_iff_orient_ne_zero _).mp hgp u huS v hvS p hpS huv hpu.symm
        hpv.symm hp0
  obtain ⟨haS, hbS, hab⟩ := T.endpoints_of_mem_edges hab_in
  refine ⟨hc1_not, hc2_not, hpt_not a haS, hpt_not b hbS, ?_⟩
  constructor
  · intro hcr
    by_contra hne_uv
    obtain ⟨z, hz_ab, hz_c⟩ := hcr.exists_inter
    rcases hz_cls hz_c with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hz_eq⟩ |
      ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hz_eq⟩ | hz_uv
    · exact int_tri_not_mem_edge_segment T hx_tri hw₀ hw₁ hw₂ hsum hz_eq hab_in
        (openSegment_subset_segment ℝ a b hz_ab)
    · exact int_tri_not_mem_edge_segment T hy_tri hw₀ hw₁ hw₂ hsum hz_eq hab_in
        (openSegment_subset_segment ℝ a b hz_ab)
    · have huv_in : s(u, v) ∈ T.edges :=
        T.mk_mem_edges_iff.mpr ⟨huv, _, hx_tri, by simp, by simp⟩
      exact T.edges_noncrossing hab_in huv_in
        ((edgeCrosses_mk ..).mpr (segmentsCross_intro hne_uv ⟨z, hz_ab, hz_uv⟩))
  · intro heq
    have hne_c : s(a, b) ≠ s(c₁, c₂) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact hc1_not (ha ▸ left_mem_segment ℝ a b)
      · exact hc1_not (hb ▸ right_mem_segment ℝ a b)
    have hseg_eq : openSegment ℝ a b = openSegment ℝ u v := by
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]
      · rw [ha, hb]; exact (openSegment_symm ℝ u v).symm
    refine segmentsCross_intro hne_c ⟨(1 - t) • c₁ + t • c₂, ?_, ?_⟩
    · rw [hseg_eq, hmid, openSegment_eq_image]
      refine ⟨(1 + s) / 3, ⟨by linarith [hs.1], by linarith [hs.2.1]⟩, ?_⟩
      dsimp only; congr 1; congr 1; ring
    · rw [openSegment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

/-- Elementary 1-segment half-strip parity lemma in coordinates `(λ, τ) ∈ ℝ²`:
for a segment between `(λ₁, τ₁)` and `(λ₂, τ₂)` avoiding `{0, 1} × ℝ`, `[0, 1] × {0}`, and the
corners `(0, 0), (1, 0)`, the total number of crossings of `{0} × (0, ∞)`, `{1} × (0, ∞)`, and
`(0, 1) × {0}` has the same parity in `ZMod 2` as `𝟙[(λ₁, τ₁) ∈ U] + 𝟙[(λ₂, τ₂) ∈ U]`. -/
private lemma strip_parity_coords {lam1 tau1 lam2 tau2 : ℝ}
    (h1 : lam1 ≠ 0 ∧ lam1 ≠ 1) (h2 : lam2 ≠ 0 ∧ lam2 ≠ 1)
    (hB1 : tau1 = 0 → lam1 < 0 ∨ 1 < lam1) (hB2 : tau2 = 0 → lam2 < 0 ∨ 1 < lam2)
    (hC0 : lam1 * lam2 < 0 → lam2 * tau1 - lam1 * tau2 ≠ 0)
    (hC1 : (lam1 - 1) * (lam2 - 1) < 0 → (lam2 - 1) * tau1 - (lam1 - 1) * tau2 ≠ 0) :
    ((if lam1 * lam2 < 0 ∧ 0 < (lam2 * tau1 - lam1 * tau2) / (lam2 - lam1)
        then (1 : ZMod 2) else 0) +
     (if (lam1 - 1) * (lam2 - 1) < 0 ∧ 0 < ((lam2 - 1) * tau1 - (lam1 - 1) * tau2) / (lam2 - lam1)
       then (1 : ZMod 2) else 0) +
     (if tau1 * tau2 < 0 ∧ 0 < (tau2 * lam1 - tau1 * lam2) / (tau2 - tau1) ∧
       (tau2 * lam1 - tau1 * lam2) / (tau2 - tau1) < 1 then (1 : ZMod 2) else 0)) =
    ((if 0 < lam1 ∧ lam1 < 1 ∧ 0 < tau1 then (1 : ZMod 2) else 0) +
     (if 0 < lam2 ∧ lam2 < 1 ∧ 0 < tau2 then (1 : ZMod 2) else 0)) := by
  classical
  -- Symmetry under swapping endpoints `(lam1, tau1) ↔ (lam2, tau2)`: reduce to `lam1 ≤ lam2`
  suffices hord : ∀ {l1 t1 l2 t2 : ℝ}, l1 ≤ l2 →
      (l1 ≠ 0 ∧ l1 ≠ 1) → (l2 ≠ 0 ∧ l2 ≠ 1) →
      (t1 = 0 → l1 < 0 ∨ 1 < l1) → (t2 = 0 → l2 < 0 ∨ 1 < l2) →
      (l1 * l2 < 0 → l2 * t1 - l1 * t2 ≠ 0) →
      ((l1 - 1) * (l2 - 1) < 0 → (l2 - 1) * t1 - (l1 - 1) * t2 ≠ 0) →
      ((if l1 * l2 < 0 ∧ 0 < (l2 * t1 - l1 * t2) / (l2 - l1) then (1 : ZMod 2) else 0) +
       (if (l1 - 1) * (l2 - 1) < 0 ∧ 0 < ((l2 - 1) * t1 - (l1 - 1) * t2) / (l2 - l1)
         then (1 : ZMod 2) else 0) +
       (if t1 * t2 < 0 ∧ 0 < (t2 * l1 - t1 * l2) / (t2 - t1) ∧
         (t2 * l1 - t1 * l2) / (t2 - t1) < 1 then (1 : ZMod 2) else 0)) =
      ((if 0 < l1 ∧ l1 < 1 ∧ 0 < t1 then (1 : ZMod 2) else 0) +
       (if 0 < l2 ∧ l2 < 1 ∧ 0 < t2 then (1 : ZMod 2) else 0)) by
    rcases le_total lam1 lam2 with hle | hle
    · exact hord hle h1 h2 hB1 hB2 hC0 hC1
    · have hsw := hord hle h2 h1 hB2 hB1
        (fun h ↦ by
          have := hC0 (by linarith); intro h0; apply this; linarith)
        (fun h ↦ by
          have := hC1 (by linarith); intro h0; apply this; linarith)
      have heq1 : (lam1 * tau2 - lam2 * tau1) / (lam1 - lam2) =
          (lam2 * tau1 - lam1 * tau2) / (lam2 - lam1) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      have heq2 : ((lam1 - 1) * tau2 - (lam2 - 1) * tau1) / (lam1 - lam2) =
          ((lam2 - 1) * tau1 - (lam1 - 1) * tau2) / (lam2 - lam1) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      have heq3 : (tau1 * lam2 - tau2 * lam1) / (tau1 - tau2) =
          (tau2 * lam1 - tau1 * lam2) / (tau2 - tau1) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [heq1, heq2, heq3, mul_comm lam2 lam1, mul_comm (lam2 - 1) (lam1 - 1),
        mul_comm tau2 tau1] at hsw
      rw [add_comm (if 0 < lam1 ∧ lam1 < 1 ∧ 0 < tau1 then (1 : ZMod 2) else 0)]
      exact hsw
  clear lam1 tau1 lam2 tau2 h1 h2 hB1 hB2 hC0 hC1
  intro l1 t1 l2 t2 hle h1 h2 hB1 hB2 hC0 hC1
  have hdiv_neg : ∀ {a b : ℝ}, b < 0 → (0 < a / b ↔ a < 0) := by
    intro a b hb
    constructor
    · intro h; by_contra ha; push Not at ha
      exact not_lt.mpr (div_nonpos_of_nonneg_of_nonpos ha hb.le) h
    · intro ha; exact div_pos_of_neg_of_neg ha hb
  -- Helper for `(L, M)`: `l1 < 0 < l2 < 1`
  have hLM : ∀ {a1 b1 a2 b2 : ℝ}, a1 < 0 → 0 < a2 → a2 < 1 →
      (b2 = 0 → a2 < 0 ∨ 1 < a2) → (a1 * a2 < 0 → a2 * b1 - a1 * b2 ≠ 0) →
      ((if a1 * a2 < 0 ∧ 0 < (a2 * b1 - a1 * b2) / (a2 - a1) then (1 : ZMod 2) else 0) +
       (if (a1 - 1) * (a2 - 1) < 0 ∧ 0 < ((a2 - 1) * b1 - (a1 - 1) * b2) / (a2 - a1)
         then (1 : ZMod 2) else 0) +
       (if b1 * b2 < 0 ∧ 0 < (b2 * a1 - b1 * a2) / (b2 - b1) ∧
         (b2 * a1 - b1 * a2) / (b2 - b1) < 1 then (1 : ZMod 2) else 0)) =
      ((if 0 < a1 ∧ a1 < 1 ∧ 0 < b1 then (1 : ZMod 2) else 0) +
       (if 0 < a2 ∧ a2 < 1 ∧ 0 < b2 then (1 : ZMod 2) else 0)) := by
    intro a1 b1 a2 b2 ha1 ha20 ha21 hb2 hD0
    have ha12 : a1 * a2 < 0 := mul_neg_of_neg_of_pos ha1 ha20
    have hDne : a2 * b1 - a1 * b2 ≠ 0 := hD0 ha12
    have hpos_da : 0 < a2 - a1 := by linarith
    have hR : ¬ ((a1 - 1) * (a2 - 1) < 0) := by nlinarith
    have hb2_ne : b2 ≠ 0 := fun h0 ↦ by rcases hb2 h0 with h | h <;> linarith
    have hL_iff : (a1 * a2 < 0 ∧ 0 < (a2 * b1 - a1 * b2) / (a2 - a1)) ↔ 0 < a2 * b1 - a1 * b2 := by
      simp only [ha12, true_and, div_pos_iff_of_pos_right hpos_da]
    rcases lt_or_gt_of_ne hb2_ne with hb2_neg | hb2_pos
    · -- `b2 < 0`: RHS = 0
      have hU1 : ¬ (0 < a1 ∧ a1 < 1 ∧ 0 < b1) := by intro h; linarith
      have hU2 : ¬ (0 < a2 ∧ a2 < 1 ∧ 0 < b2) := by intro h; linarith
      rcases le_or_gt b1 0 with hb1_le | hb1_pos
      · have hDneg : a2 * b1 - a1 * b2 < 0 := lt_of_le_of_ne (by nlinarith) hDne
        have hB : ¬ (b1 * b2 < 0) := by nlinarith
        simp only [hL_iff, hR, false_and, hB, hU1, hU2, not_lt.mpr hDneg.le, ↓reduceIte, add_zero]
      · have hbt : b1 * b2 < 0 := mul_neg_of_pos_of_neg hb1_pos hb2_neg
        have hden : b2 - b1 < 0 := by linarith
        have hlt1 : (b2 * a1 - b1 * a2) / (b2 - b1) < 1 := by
          rw [div_lt_one_of_neg hden]; nlinarith
        have hB_iff : (b1 * b2 < 0 ∧ 0 < (b2 * a1 - b1 * a2) / (b2 - b1) ∧
            (b2 * a1 - b1 * a2) / (b2 - b1) < 1) ↔ 0 < a2 * b1 - a1 * b2 := by
          simp only [hbt, hlt1, true_and, and_true, hdiv_neg hden]
          constructor <;> intro h <;> linarith
        by_cases hD : 0 < a2 * b1 - a1 * b2
        · simp only [hL_iff, hR, false_and, hB_iff, hU1, hU2, hD, ↓reduceIte, add_zero]; decide
        · simp only [hL_iff, hR, false_and, hB_iff, hU1, hU2, hD, ↓reduceIte, add_zero]
    · -- `b2 > 0`: RHS = 1
      have hU1 : ¬ (0 < a1 ∧ a1 < 1 ∧ 0 < b1) := by intro h; linarith
      have hU2 : 0 < a2 ∧ a2 < 1 ∧ 0 < b2 := ⟨ha20, ha21, hb2_pos⟩
      rcases le_or_gt 0 b1 with hb1_ge | hb1_neg
      · have hDpos : 0 < a2 * b1 - a1 * b2 := by nlinarith
        have hB : ¬ (b1 * b2 < 0) := by nlinarith
        simp only [hL_iff, hR, false_and, hB, hU1, hU2, hDpos, true_and, ↓reduceIte,
          add_zero, zero_add]
      · have hbt : b1 * b2 < 0 := mul_neg_of_neg_of_pos hb1_neg hb2_pos
        have hden : 0 < b2 - b1 := by linarith
        have hlt1 : (b2 * a1 - b1 * a2) / (b2 - b1) < 1 := by
          rw [div_lt_one hden]; nlinarith
        have hB_iff : (b1 * b2 < 0 ∧ 0 < (b2 * a1 - b1 * a2) / (b2 - b1) ∧
            (b2 * a1 - b1 * a2) / (b2 - b1) < 1) ↔ a2 * b1 - a1 * b2 < 0 := by
          simp only [hbt, hlt1, true_and, and_true, div_pos_iff_of_pos_right hden]
          constructor <;> intro h <;> linarith
        rcases lt_or_gt_of_ne hDne with hDn | hDp
        · simp only [hL_iff, hR, false_and, hB_iff, hU1, hU2, hDn, not_lt.mpr hDn.le, true_and,
            ↓reduceIte, add_zero, zero_add]
        · simp only [hL_iff, hR, false_and, hB_iff, hU1, hU2, hDp, not_lt.mpr hDp.le, true_and,
            ↓reduceIte, add_zero, zero_add]
  -- Split on the 3 intervals for `l1` and `l2` (`l1 ≤ l2`)
  rcases lt_or_gt_of_ne h1.1 with hl1_neg | hl1_pos
  · rcases lt_or_gt_of_ne h2.1 with hl2_neg | hl2_pos
    · -- (L, L)
      have hL : ¬ (l1 * l2 < 0) := by nlinarith
      have hR : ¬ ((l1 - 1) * (l2 - 1) < 0) := by nlinarith
      have hB : ¬ (t1 * t2 < 0 ∧ 0 < (t2 * l1 - t1 * l2) / (t2 - t1) ∧
          (t2 * l1 - t1 * l2) / (t2 - t1) < 1) := by
        rintro ⟨ht, hpos, _⟩
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul ht.ne) with ht1n | ht1p
        · have ht2p : 0 < t2 := by nlinarith
          rw [div_pos_iff_of_pos_right (by linarith)] at hpos; nlinarith
        · have ht2n : t2 < 0 := by nlinarith
          rw [hdiv_neg (by linarith)] at hpos; nlinarith
      have hU1 : ¬ (0 < l1 ∧ l1 < 1 ∧ 0 < t1) := by intro h; linarith
      have hU2 : ¬ (0 < l2 ∧ l2 < 1 ∧ 0 < t2) := by intro h; linarith
      simp [hL, hR, hB, hU1, hU2]
    · rcases lt_or_gt_of_ne h2.2 with hl2_lt1 | hl2_gt1
      · -- (L, M)
        exact hLM hl1_neg hl2_pos hl2_lt1 hB2 hC0
      · -- (L, R): `l1 < 0` and `1 < l2`
        have hl12 : l1 * l2 < 0 := mul_neg_of_neg_of_pos hl1_neg (by linarith)
        have hr12 : (l1 - 1) * (l2 - 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
        have hD0_ne : l2 * t1 - l1 * t2 ≠ 0 := hC0 hl12
        have hD1_ne : (l2 - 1) * t1 - (l1 - 1) * t2 ≠ 0 := hC1 hr12
        have hpos_dl : 0 < l2 - l1 := by linarith
        have hL_iff : (l1 * l2 < 0 ∧ 0 < (l2 * t1 - l1 * t2) / (l2 - l1)) ↔
            0 < l2 * t1 - l1 * t2 := by
          simp only [hl12, true_and, div_pos_iff_of_pos_right hpos_dl]
        have hR_iff : ((l1 - 1) * (l2 - 1) < 0 ∧
            0 < ((l2 - 1) * t1 - (l1 - 1) * t2) / (l2 - l1)) ↔
            0 < (l2 - 1) * t1 - (l1 - 1) * t2 := by
          simp only [hr12, true_and, div_pos_iff_of_pos_right hpos_dl]
        have hU1 : ¬ (0 < l1 ∧ l1 < 1 ∧ 0 < t1) := by intro h; linarith
        have hU2 : ¬ (0 < l2 ∧ l2 < 1 ∧ 0 < t2) := by intro h; linarith
        have hDdiff : ((l2 - 1) * t1 - (l1 - 1) * t2) - (l2 * t1 - l1 * t2) = t2 - t1 := by ring
        by_cases ht : t1 * t2 < 0
        · rcases lt_or_gt_of_ne (left_ne_zero_of_mul ht.ne) with ht1n | ht1p
          · have ht2p : 0 < t2 := by nlinarith
            have hden : 0 < t2 - t1 := by linarith
            have hB_iff : (t1 * t2 < 0 ∧ 0 < (t2 * l1 - t1 * l2) / (t2 - t1) ∧
                (t2 * l1 - t1 * l2) / (t2 - t1) < 1) ↔
                l2 * t1 - l1 * t2 < 0 ∧ 0 < (l2 - 1) * t1 - (l1 - 1) * t2 := by
              simp only [ht, true_and, div_pos_iff_of_pos_right hden, div_lt_one hden]
              constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
            rcases lt_or_gt_of_ne hD0_ne with h0n | h0p <;>
              rcases lt_or_gt_of_ne hD1_ne with h1n | h1p
            · simp only [hL_iff, hR_iff, hB_iff, hU1, hU2, not_lt.mpr h0n.le, not_lt.mpr h1n.le,
                and_false, ↓reduceIte, add_zero]
            · simp only [hL_iff, hR_iff, hB_iff, hU1, hU2, h0n, h1p, not_lt.mpr h0n.le,
                and_self, ↓reduceIte, zero_add, add_zero]; decide
            · linarith
            · simp only [hL_iff, hR_iff, hB_iff, hU1, hU2, h0p, h1p, not_lt.mpr h0p.le,
                false_and, ↓reduceIte, add_zero]; decide
          · have ht2n : t2 < 0 := by nlinarith
            have hden : t2 - t1 < 0 := by linarith
            have hB_iff : (t1 * t2 < 0 ∧ 0 < (t2 * l1 - t1 * l2) / (t2 - t1) ∧
                (t2 * l1 - t1 * l2) / (t2 - t1) < 1) ↔
                0 < l2 * t1 - l1 * t2 ∧ (l2 - 1) * t1 - (l1 - 1) * t2 < 0 := by
              simp only [ht, true_and, hdiv_neg hden, div_lt_one_of_neg hden]
              constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
            rcases lt_or_gt_of_ne hD0_ne with h0n | h0p <;>
              rcases lt_or_gt_of_ne hD1_ne with h1n | h1p
            · simp only [hL_iff, hR_iff, hB_iff, hU1, hU2, not_lt.mpr h0n.le, not_lt.mpr h1n.le,
                false_and, ↓reduceIte, add_zero]
            · linarith
            · simp only [hL_iff, hR_iff, hB_iff, hU1, hU2, h0p, h1n, not_lt.mpr h1n.le,
                and_self, ↓reduceIte, add_zero]; decide
            · simp only [hL_iff, hR_iff, hB_iff, hU1, hU2, h0p, h1p, not_lt.mpr h1p.le,
                and_false, ↓reduceIte, add_zero]; decide
        · have hB : ¬ (t1 * t2 < 0 ∧ 0 < (t2 * l1 - t1 * l2) / (t2 - t1) ∧
              (t2 * l1 - t1 * l2) / (t2 - t1) < 1) := fun h ↦ ht h.1
          have ht_ge : 0 ≤ t1 * t2 := not_lt.mp ht
          rcases mul_nonneg_iff.mp ht_ge with ⟨ht1_ge, ht2_ge⟩ | ⟨ht1_le, ht2_le⟩
          · have h0p : 0 < l2 * t1 - l1 * t2 := lt_of_le_of_ne (by nlinarith) hD0_ne.symm
            have h1p : 0 < (l2 - 1) * t1 - (l1 - 1) * t2 :=
              lt_of_le_of_ne (by nlinarith) hD1_ne.symm
            simp only [hL_iff, hR_iff, hB, hU1, hU2, h0p, h1p, ↓reduceIte, add_zero]; decide
          · have h0n : l2 * t1 - l1 * t2 < 0 := lt_of_le_of_ne (by nlinarith) hD0_ne
            have h1n : (l2 - 1) * t1 - (l1 - 1) * t2 < 0 :=
              lt_of_le_of_ne (by nlinarith) hD1_ne
            simp only [hL_iff, hR_iff, hB, hU1, hU2, not_lt.mpr h0n.le, not_lt.mpr h1n.le,
              ↓reduceIte, add_zero]
  · rcases lt_or_gt_of_ne h1.2 with hl1_lt1 | hl1_gt1
    · rcases lt_or_gt_of_ne h2.2 with hl2_lt1 | hl2_gt1
      · -- (M, M): `0 < l1 ≤ l2 < 1`
        have hl2_pos : 0 < l2 := by linarith
        have hL : ¬ (l1 * l2 < 0) := by nlinarith
        have hR : ¬ ((l1 - 1) * (l2 - 1) < 0) := by nlinarith
        have ht1_ne : t1 ≠ 0 := fun h0 ↦ by rcases hB1 h0 with h | h <;> linarith
        have ht2_ne : t2 ≠ 0 := fun h0 ↦ by rcases hB2 h0 with h | h <;> linarith
        have hB_iff : (t1 * t2 < 0 ∧ 0 < (t2 * l1 - t1 * l2) / (t2 - t1) ∧
            (t2 * l1 - t1 * l2) / (t2 - t1) < 1) ↔ t1 * t2 < 0 := by
          constructor
          · exact fun h ↦ h.1
          · intro ht
            refine ⟨ht, ?_, ?_⟩
            · rcases lt_or_gt_of_ne ht1_ne with ht1n | ht1p
              · have ht2p : 0 < t2 := by nlinarith
                rw [div_pos_iff_of_pos_right (by linarith)]; nlinarith
              · have ht2n : t2 < 0 := by nlinarith
                rw [hdiv_neg (by linarith)]; nlinarith
            · rcases lt_or_gt_of_ne ht1_ne with ht1n | ht1p
              · have ht2p : 0 < t2 := by nlinarith
                rw [div_lt_one (by linarith)]; nlinarith
              · have ht2n : t2 < 0 := by nlinarith
                rw [div_lt_one_of_neg (by linarith)]; nlinarith
        rcases lt_or_gt_of_ne ht1_ne with ht1n | ht1p <;>
          rcases lt_or_gt_of_ne ht2_ne with ht2n | ht2p
        · have hno : ¬ (t1 * t2 < 0) := by nlinarith
          simp only [hL, hR, false_and, hno, not_lt.mpr ht1n.le, not_lt.mpr ht2n.le,
            and_false, ↓reduceIte, add_zero]
        · have hyes : t1 * t2 < 0 := mul_neg_of_neg_of_pos ht1n ht2p
          simp only [hB_iff]
          simp only [hL, hR, false_and, hyes, hl2_pos, hl2_lt1, not_lt.mpr ht1n.le,
            ht2p, and_false, true_and, ↓reduceIte, zero_add]
        · have hyes : t1 * t2 < 0 := mul_neg_of_pos_of_neg ht1p ht2n
          simp only [hB_iff]
          simp only [hL, hR, false_and, hyes, hl1_pos, hl1_lt1, ht1p, not_lt.mpr ht2n.le,
            and_false, true_and, ↓reduceIte, zero_add, add_zero]
        · have hno : ¬ (t1 * t2 < 0) := by nlinarith
          simp only [hL, hR, false_and, hno, hl1_pos, hl1_lt1, hl2_pos, hl2_lt1,
            ht1p, ht2p, true_and, ↓reduceIte, add_zero]; decide
      · -- (M, R): `0 < l1 < 1 < l2` — mirror image of `(L, M)` via `l ↦ 1 - l`!
        have hm := hLM (a1 := 1 - l2) (b1 := t2) (a2 := 1 - l1) (b2 := t1)
          (by linarith) (by linarith) (by linarith)
          (fun h0 ↦ by rcases hB1 h0 with h | h <;> [right; left] <;> linarith)
          (fun _ ↦ by
            have := hC1 (mul_neg_of_neg_of_pos (by linarith) (by linarith))
            intro h0; apply this; linarith)
        have hL0 : ¬ (l1 * l2 < 0) := by nlinarith
        have hR0 : ¬ ((1 - l2 - 1) * (1 - l1 - 1) < 0) := by nlinarith
        have hmul1 : (1 - l2) * (1 - l1) = (l1 - 1) * (l2 - 1) := by ring
        have hdiv1 : ((1 - l1) * t2 - (1 - l2) * t1) / (1 - l1 - (1 - l2)) =
            ((l2 - 1) * t1 - (l1 - 1) * t2) / (l2 - l1) := by congr 1 <;> ring
        have hB_eq : (t2 * t1 < 0 ∧ 0 < (t1 * (1 - l2) - t2 * (1 - l1)) / (t1 - t2) ∧
            (t1 * (1 - l2) - t2 * (1 - l1)) / (t1 - t2) < 1) ↔
            (t1 * t2 < 0 ∧ 0 < (t2 * l1 - t1 * l2) / (t2 - t1) ∧
            (t2 * l1 - t1 * l2) / (t2 - t1) < 1) := by
          constructor
          · rintro ⟨ht, ha, hb⟩
            have hne' : t1 - t2 ≠ 0 := by
              intro h0; have : t1 = t2 := sub_eq_zero.mp h0; rw [this] at ht
              nlinarith [sq_nonneg t2]
            have hne'' : t2 - t1 ≠ 0 := by intro h; apply hne'; linarith
            have heq' : (t1 * (1 - l2) - t2 * (1 - l1)) / (t1 - t2) =
                1 - (t2 * l1 - t1 * l2) / (t2 - t1) := by field_simp [hne', hne'']; ring
            rw [heq'] at ha hb
            exact ⟨by linarith, by linarith, by linarith⟩
          · rintro ⟨ht, ha, hb⟩
            have hne' : t1 - t2 ≠ 0 := by
              intro h0; have : t1 = t2 := sub_eq_zero.mp h0; rw [this] at ht
              nlinarith [sq_nonneg t2]
            have hne'' : t2 - t1 ≠ 0 := by intro h; apply hne'; linarith
            have heq' : (t1 * (1 - l2) - t2 * (1 - l1)) / (t1 - t2) =
                1 - (t2 * l1 - t1 * l2) / (t2 - t1) := by field_simp [hne', hne'']; ring
            rw [heq']
            exact ⟨by linarith, by linarith, by linarith⟩
        have hU1_eq : (0 < 1 - l1 ∧ 1 - l1 < 1 ∧ 0 < t1) ↔ (0 < l1 ∧ l1 < 1 ∧ 0 < t1) := by
          constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by linarith, by linarith, c⟩
        have hU2_a : ¬ (0 < 1 - l2 ∧ 1 - l2 < 1 ∧ 0 < t2) := by intro h; linarith
        have hU2_b : ¬ (0 < l2 ∧ l2 < 1 ∧ 0 < t2) := by intro h; linarith
        rw [hmul1, hdiv1] at hm
        simp only [hR0, false_and, ↓reduceIte, add_zero, hU2_a, zero_add, hB_eq, hU1_eq] at hm
        simp only [hL0, false_and, ↓reduceIte, zero_add, hU2_b, add_zero]
        exact hm
    · -- (R, R): `1 < l1 ≤ l2`
      have hL : ¬ (l1 * l2 < 0) := by nlinarith
      have hR : ¬ ((l1 - 1) * (l2 - 1) < 0) := by nlinarith
      have hB : ¬ (t1 * t2 < 0 ∧ 0 < (t2 * l1 - t1 * l2) / (t2 - t1) ∧
          (t2 * l1 - t1 * l2) / (t2 - t1) < 1) := by
        rintro ⟨ht, _, hlt1⟩
        rcases lt_or_gt_of_ne (left_ne_zero_of_mul ht.ne) with ht1n | ht1p
        · have ht2p : 0 < t2 := by nlinarith
          rw [div_lt_one (by linarith)] at hlt1; nlinarith
        · have ht2n : t2 < 0 := by nlinarith
          rw [div_lt_one_of_neg (by linarith)] at hlt1; nlinarith
      have hU1 : ¬ (0 < l1 ∧ l1 < 1 ∧ 0 < t1) := by intro h; linarith
      have hU2 : ¬ (0 < l2 ∧ l2 < 1 ∧ 0 < t2) := by intro h; linarith
      simp [hL, hR, hB, hU1, hU2]

/-- Open ray `x + t • d` (`t > 0`) intersects `openSegment ℝ P Q`. -/
@[expose] def RayCrossesSeg (x d P Q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ t : ℝ, 0 < t ∧ x + t • d ∈ openSegment ℝ P Q

/-- 2D determinant helper for ray-strip coordinate changes. -/
def det2 (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a 0 * b 1 - a 1 * b 0

/-- Membership in the open half-strip `{ u + λ(v - u) + τ d | 0 < λ < 1, τ > 0 }`. -/
def inHalfStrip (u v d X : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < det2 (X - u) d / det2 (v - u) d ∧
  det2 (X - u) d / det2 (v - u) d < 1 ∧
  0 < det2 (v - u) (X - u) / det2 (v - u) d

private lemma rayCrossesSeg_coords_iff {u v d P Q : EuclideanSpace ℝ (Fin 2)}
    {l1 t1 l2 t2 c : ℝ}
    (hcomb : ∀ s : ℝ, (1 - s) • P + s • Q =
      u + ((1 - s) * l1 + s * l2) • (v - u) + ((1 - s) * t1 + s * t2) • d)
    (huniq : ∀ a₁ b₁ a₂ b₂ : ℝ,
      u + a₁ • (v - u) + b₁ • d = u + a₂ • (v - u) + b₂ • d → a₁ = a₂ ∧ b₁ = b₂)
    (h1c : l1 ≠ c) (h2c : l2 ≠ c) :
    RayCrossesSeg (u + c • (v - u)) d P Q ↔
      (l1 - c) * (l2 - c) < 0 ∧ 0 < ((l2 - c) * t1 - (l1 - c) * t2) / (l2 - l1) := by
  constructor
  · rintro ⟨t, ht0, hmem⟩
    rw [openSegment_eq_image] at hmem
    rcases hmem with ⟨s, ⟨hs0, hs1⟩, hs_eq⟩
    dsimp only at hs_eq
    rw [hcomb s] at hs_eq
    obtain ⟨hlc, ht_eq⟩ := huniq _ _ c t hs_eq
    have hl12 : (l1 - c) * (l2 - c) < 0 := by
      have h1' : (1 - s) * (l1 - c) = -(s * (l2 - c)) := by linarith
      have hsq : (1 - s) * s * ((l1 - c) * (l2 - c)) = -(s * (l2 - c)) ^ 2 := by
        calc (1 - s) * s * ((l1 - c) * (l2 - c))
            = ((1 - s) * (l1 - c)) * (s * (l2 - c)) := by ring
          _ = -(s * (l2 - c)) * (s * (l2 - c)) := by rw [h1']
          _ = -(s * (l2 - c)) ^ 2 := by ring
      have hne_l2 : s * (l2 - c) ≠ 0 := mul_ne_zero hs0.ne' (sub_ne_zero.mpr h2c)
      have hpos_ss : 0 < (1 - s) * s := mul_pos (sub_pos.mpr hs1) hs0
      have hneg_sq : -(s * (l2 - c)) ^ 2 < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero hne_l2)
      exact neg_of_mul_neg_right (hsq.symm ▸ hneg_sq) hpos_ss.le
    have hden : l2 - l1 ≠ 0 := by
      intro h; have := sub_eq_zero.mp h; rw [this] at hl12
      exact (lt_irrefl 0) (lt_of_le_of_lt (mul_self_nonneg (l1 - c)) hl12)
    have hs_val : s = -(l1 - c) / (l2 - l1) := by rw [eq_div_iff hden]; linarith
    have ht_val : ((l2 - c) * t1 - (l1 - c) * t2) / (l2 - l1) = t := by
      rw [← ht_eq, hs_val]; field_simp [hden]; ring
    exact ⟨hl12, ht_val.symm ▸ ht0⟩
  · rintro ⟨hl12, hpos⟩
    have hden : l2 - l1 ≠ 0 := by
      intro h; have := sub_eq_zero.mp h; rw [this] at hl12
      exact (lt_irrefl 0) (lt_of_le_of_lt (mul_self_nonneg (l1 - c)) hl12)
    set s := -(l1 - c) / (l2 - l1)
    have hs0 : 0 < s := by
      dsimp only [s]
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr h1c) with h1n | h1p
      · have h2p : 0 < l2 - c := pos_of_mul_neg_right hl12 h1n.le
        exact div_pos (by linarith) (by linarith)
      · have h2n : l2 - c < 0 := neg_of_mul_neg_right hl12 h1p.le
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have hs1 : s < 1 := by
      dsimp only [s]
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr h1c) with h1n | h1p
      · have h2p : 0 < l2 - c := pos_of_mul_neg_right hl12 h1n.le
        rw [div_lt_one (by linarith)]; linarith
      · have h2n : l2 - c < 0 := neg_of_mul_neg_right hl12 h1p.le
        rw [div_lt_one_of_neg (by linarith)]; linarith
    refine ⟨((l2 - c) * t1 - (l1 - c) * t2) / (l2 - l1), hpos, ?_⟩
    rw [openSegment_eq_image]
    refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
    dsimp only; rw [hcomb s]
    have h_l : (1 - s) * l1 + s * l2 = c := by dsimp only [s]; field_simp [hden]; ring
    have h_t : (1 - s) * t1 + s * t2 = ((l2 - c) * t1 - (l1 - c) * t2) / (l2 - l1) := by
      dsimp only [s]; field_simp [hden]; ring
    rw [h_l, h_t]

private lemma segmentsCross_coords_iff {u v d P Q : EuclideanSpace ℝ (Fin 2)}
    {l1 t1 l2 t2 : ℝ}
    (hcomb : ∀ s : ℝ, (1 - s) • P + s • Q =
      u + ((1 - s) * l1 + s * l2) • (v - u) + ((1 - s) * t1 + s * t2) • d)
    (huniq : ∀ a₁ b₁ a₂ b₂ : ℝ,
      u + a₁ • (v - u) + b₁ • d = u + a₂ • (v - u) + b₂ • d → a₁ = a₂ ∧ b₁ = b₂)
    (hP_seg : P ∉ segment ℝ u v)
    (hB1 : t1 = 0 → l1 < 0 ∨ 1 < l1) (hB2 : t2 = 0 → l2 < 0 ∨ 1 < l2)
    (hC0 : l1 * l2 < 0 → l2 * t1 - l1 * t2 ≠ 0) :
    SegmentsCross u v P Q ↔
      t1 * t2 < 0 ∧ 0 < (t2 * l1 - t1 * l2) / (t2 - t1) ∧
      (t2 * l1 - t1 * l2) / (t2 - t1) < 1 := by
  constructor
  · intro hcr
    obtain ⟨w, hw1, hw2⟩ := hcr.exists_inter
    rw [openSegment_eq_image] at hw1 hw2
    rcases hw1 with ⟨r, ⟨hr0, hr1⟩, rfl⟩
    rcases hw2 with ⟨s, ⟨hs0, hs1⟩, hs_eq⟩
    dsimp only at hs_eq
    rw [hcomb s] at hs_eq
    have heq' : u + ((1 - s) * l1 + s * l2) • (v - u) + ((1 - s) * t1 + s * t2) • d =
        u + r • (v - u) + (0 : ℝ) • d := by
      rw [hs_eq]; ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    obtain ⟨hl_eq, ht_eq⟩ := huniq _ _ _ _ heq'
    have ht_ne0 : t2 ≠ 0 := by
      intro h0
      have ht10 : t1 = 0 := by
        have : (1 - s) * t1 = 0 := by rw [h0, mul_zero, add_zero] at ht_eq; exact ht_eq
        exact (mul_eq_zero.mp this).resolve_left (by linarith)
      rcases hB1 ht10 with h1l | h1g <;> rcases hB2 h0 with h2l | h2g
      · have hneg : (1 - s) * l1 + s * l2 < 0 := add_neg
          (mul_neg_of_pos_of_neg (by linarith) h1l) (mul_neg_of_pos_of_neg hs0 h2l)
        linarith
      · exact hC0 (mul_neg_of_neg_of_pos h1l (by linarith)) (by simp [ht10, h0])
      · exact hC0 (mul_neg_of_pos_of_neg (by linarith) h2l) (by simp [ht10, h0])
      · have hgt : 1 < (1 - s) * l1 + s * l2 := by
          have ha : 1 - s < (1 - s) * l1 := lt_mul_of_one_lt_right (sub_pos.mpr hs1) h1g
          have hb : s < s * l2 := lt_mul_of_one_lt_right hs0 h2g
          linarith
        linarith
    have ht12 : t1 * t2 < 0 := by
      have h1' : (1 - s) * t1 = -(s * t2) := by linarith
      have hsq : (1 - s) * s * (t1 * t2) = -(s * t2) ^ 2 := by
        calc (1 - s) * s * (t1 * t2) = ((1 - s) * t1) * (s * t2) := by ring
          _ = -(s * t2) * (s * t2) := by rw [h1']
          _ = -(s * t2) ^ 2 := by ring
      have hne_t2 : s * t2 ≠ 0 := mul_ne_zero hs0.ne' ht_ne0
      have hpos_ss : 0 < (1 - s) * s := mul_pos (sub_pos.mpr hs1) hs0
      have hneg_sq : -(s * t2) ^ 2 < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero hne_t2)
      exact neg_of_mul_neg_right (hsq.symm ▸ hneg_sq) hpos_ss.le
    have hden : t2 - t1 ≠ 0 := by
      intro h; have := sub_eq_zero.mp h; rw [this] at ht12
      exact (lt_irrefl 0) (lt_of_le_of_lt (mul_self_nonneg t1) ht12)
    have hs_val : s = -t1 / (t2 - t1) := by rw [eq_div_iff hden]; linarith
    have hr_val : (t2 * l1 - t1 * l2) / (t2 - t1) = r := by
      rw [← hl_eq, hs_val]; field_simp [hden]; ring
    exact ⟨ht12, hr_val.symm ▸ hr0, hr_val.symm ▸ hr1⟩
  · rintro ⟨ht12, hr0, hr1⟩
    have hden : t2 - t1 ≠ 0 := by
      intro h; have := sub_eq_zero.mp h; rw [this] at ht12
      exact (lt_irrefl 0) (lt_of_le_of_lt (mul_self_nonneg t1) ht12)
    set s := -t1 / (t2 - t1)
    have hs0 : 0 < s := by
      dsimp only [s]
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul ht12.ne) with h1n | h1p
      · have h2p : 0 < t2 := pos_of_mul_neg_right ht12 h1n.le
        exact div_pos (by linarith) (by linarith)
      · have h2n : t2 < 0 := neg_of_mul_neg_right ht12 h1p.le
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have hs1 : s < 1 := by
      dsimp only [s]
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul ht12.ne) with h1n | h1p
      · have h2p : 0 < t2 := pos_of_mul_neg_right ht12 h1n.le
        rw [div_lt_one (by linarith)]; linarith
      · have h2n : t2 < 0 := neg_of_mul_neg_right ht12 h1p.le
        rw [div_lt_one_of_neg (by linarith)]; linarith
    have hne_pair : s(u, v) ≠ s(P, Q) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact hP_seg (hu ▸ left_mem_segment ℝ u v)
      · exact hP_seg (hv ▸ right_mem_segment ℝ u v)
    refine segmentsCross_intro hne_pair ⟨(1 - s) • P + s • Q, ?_, ?_⟩
    · rw [openSegment_eq_image]
      refine ⟨(t2 * l1 - t1 * l2) / (t2 - t1), ⟨hr0, hr1⟩, ?_⟩
      dsimp only; rw [hcomb s]
      have h_t : (1 - s) * t1 + s * t2 = 0 := by dsimp only [s]; field_simp [hden]; ring
      have h_l : (1 - s) * l1 + s * l2 = (t2 * l1 - t1 * l2) / (t2 - t1) := by
        dsimp only [s]; field_simp [hden]; ring
      rw [h_t, h_l, zero_smul, add_zero]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · rw [openSegment_eq_image]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩

/-- `ZMod 2` indicator of a proposition. -/
noncomputable def propParity (p : Prop) : ZMod 2 := by
  classical exact if p then 1 else 0

/-- `propParity p = 1` when `p` holds. -/
theorem propParity_of_true {p : Prop} (hp : p) : propParity p = 1 := by
  classical simp [propParity, hp]

/-- `propParity p = 0` when `p` fails. -/
theorem propParity_of_false {p : Prop} (hp : ¬ p) : propParity p = 0 := by
  classical simp [propParity, hp]

/-- `propParity` respects logical equivalence. -/
theorem propParity_congr {p q : Prop} (h : p ↔ q) : propParity p = propParity q := by
  by_cases hp : p
  · rw [propParity_of_true hp, propParity_of_true (h.mp hp)]
  · rw [propParity_of_false hp, propParity_of_false (mt h.mpr hp)]

/-- 1-segment geometric strip parity lemma in `ZMod 2`. -/
theorem strip_parity_geom {u v d P Q : EuclideanSpace ℝ (Fin 2)}
    (hΔ : det2 (v - u) d ≠ 0)
    (hPu : det2 (P - u) d ≠ 0) (hPv : det2 (P - v) d ≠ 0)
    (hQu : det2 (Q - u) d ≠ 0) (hQv : det2 (Q - v) d ≠ 0)
    (hP_seg : P ∉ segment ℝ u v) (hQ_seg : Q ∉ segment ℝ u v)
    (hu_os : u ∉ openSegment ℝ P Q) (hv_os : v ∉ openSegment ℝ P Q) :
    propParity (RayCrossesSeg u d P Q) +
    propParity (RayCrossesSeg v d P Q) +
    propParity (SegmentsCross u v P Q) =
    propParity (inHalfStrip u v d P) +
    propParity (inHalfStrip u v d Q) := by
  classical
  set Δ := det2 (v - u) d
  set l1 := det2 (P - u) d / Δ
  set t1 := det2 (v - u) (P - u) / Δ
  set l2 := det2 (Q - u) d / Δ
  set t2 := det2 (v - u) (Q - u) / Δ
  have hrecon : ∀ X : EuclideanSpace ℝ (Fin 2),
      X = u + (det2 (X - u) d / Δ) • (v - u) + (det2 (v - u) (X - u) / Δ) • d := by
    intro X
    apply smul_right_injective (EuclideanSpace ℝ (Fin 2)) hΔ
    dsimp only
    rw [smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hΔ, mul_div_cancel₀ _ hΔ]
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, det2, Δ, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul] <;> ring
  have huniq : ∀ (a₁ b₁ a₂ b₂ : ℝ),
      u + a₁ • (v - u) + b₁ • d = u + a₂ • (v - u) + b₂ • d → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ heq
    have h0 : (a₁ - a₂) • (v - u) + (b₁ - b₂) • d = 0 := by
      have := congrArg (· - (u + a₂ • (v - u) + b₂ • d)) heq
      ext i
      have hi := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) this
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
        smul_eq_mul] at hi ⊢
      linarith
    have h00 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
    have h01 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h0
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul] at h00 h01
    have ha : (a₁ - a₂) * Δ = 0 := by
      have hid : (a₁ - a₂) * Δ =
          ((a₁ - a₂) * (v 0 - u 0) + (b₁ - b₂) * d 0) * d 1 -
          ((a₁ - a₂) * (v 1 - u 1) + (b₁ - b₂) * d 1) * d 0 := by
        simp only [Δ, det2, PiLp.sub_apply]; ring
      rw [hid, h00, h01]; ring
    have hb : (b₁ - b₂) * Δ = 0 := by
      have hid : (b₁ - b₂) * Δ =
          (v 0 - u 0) * ((a₁ - a₂) * (v 1 - u 1) + (b₁ - b₂) * d 1) -
          (v 1 - u 1) * ((a₁ - a₂) * (v 0 - u 0) + (b₁ - b₂) * d 0) := by
        simp only [Δ, det2, PiLp.sub_apply]; ring
      rw [hid, h00, h01]; ring
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hΔ),
      sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hΔ)⟩
  have hP_eq : P = u + l1 • (v - u) + t1 • d := hrecon P
  have hQ_eq : Q = u + l2 • (v - u) + t2 • d := hrecon Q
  have hcomb : ∀ s : ℝ, (1 - s) • P + s • Q =
      u + ((1 - s) * l1 + s * l2) • (v - u) + ((1 - s) * t1 + s * t2) • d := by
    intro s; rw [hP_eq, hQ_eq]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hl1_sub : l1 - 1 = det2 (P - v) d / Δ := by
    dsimp only [l1]; rw [div_sub_one hΔ]; congr 1; simp only [Δ, det2, PiLp.sub_apply]; ring
  have hl2_sub : l2 - 1 = det2 (Q - v) d / Δ := by
    dsimp only [l2]; rw [div_sub_one hΔ]; congr 1; simp only [Δ, det2, PiLp.sub_apply]; ring
  have h1_ne : l1 ≠ 0 ∧ l1 ≠ 1 :=
    ⟨div_ne_zero hPu hΔ, fun h ↦ div_ne_zero hPv hΔ (by linarith [hl1_sub])⟩
  have h2_ne : l2 ≠ 0 ∧ l2 ≠ 1 :=
    ⟨div_ne_zero hQu hΔ, fun h ↦ div_ne_zero hQv hΔ (by linarith [hl2_sub])⟩
  have hB1 : t1 = 0 → l1 < 0 ∨ 1 < l1 := by
    intro ht0; by_contra h; push Not at h
    apply hP_seg
    rw [segment_eq_image]
    refine ⟨l1, h, ?_⟩
    dsimp only; rw [hP_eq, ht0, zero_smul, add_zero]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hB2 : t2 = 0 → l2 < 0 ∨ 1 < l2 := by
    intro ht0; by_contra h; push Not at h
    apply hQ_seg
    rw [segment_eq_image]
    refine ⟨l2, h, ?_⟩
    dsimp only; rw [hQ_eq, ht0, zero_smul, add_zero]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hC0 : l1 * l2 < 0 → l2 * t1 - l1 * t2 ≠ 0 := by
    intro hlt h0; apply hu_os
    have hden : l2 - l1 ≠ 0 := by
      intro heq; have := sub_eq_zero.mp heq; rw [this] at hlt
      exact (lt_irrefl 0) (lt_of_le_of_lt (mul_self_nonneg l1) hlt)
    set s := -l1 / (l2 - l1)
    have hs0 : 0 < s := by
      dsimp only [s]
      rcases lt_or_gt_of_ne h1_ne.1 with h1n | h1p
      · have h2p : 0 < l2 := pos_of_mul_neg_right hlt h1n.le
        exact div_pos (by linarith) (by linarith)
      · have h2n : l2 < 0 := neg_of_mul_neg_right hlt h1p.le
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have hs1 : s < 1 := by
      dsimp only [s]
      rcases lt_or_gt_of_ne h1_ne.1 with h1n | h1p
      · have h2p : 0 < l2 := pos_of_mul_neg_right hlt h1n.le
        rw [div_lt_one (by linarith)]; linarith
      · have h2n : l2 < 0 := neg_of_mul_neg_right hlt h1p.le
        rw [div_lt_one_of_neg (by linarith)]; linarith
    rw [openSegment_eq_image]
    refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
    dsimp only; rw [hcomb s]
    have h_l : (1 - s) * l1 + s * l2 = 0 := by dsimp only [s]; field_simp [hden]; ring
    have h_t : (1 - s) * t1 + s * t2 = 0 := by dsimp only [s]; field_simp [hden]; linarith
    rw [h_l, h_t]; simp
  have hC1 : (l1 - 1) * (l2 - 1) < 0 → (l2 - 1) * t1 - (l1 - 1) * t2 ≠ 0 := by
    intro hlt h0; apply hv_os
    have hden : l2 - l1 ≠ 0 := by
      intro heq; have := sub_eq_zero.mp heq; rw [this] at hlt
      exact (lt_irrefl 0) (lt_of_le_of_lt (mul_self_nonneg (l1 - 1)) hlt)
    set s := -(l1 - 1) / (l2 - l1)
    have hs0 : 0 < s := by
      dsimp only [s]
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr h1_ne.2) with h1n | h1p
      · have h2p : 0 < l2 - 1 := pos_of_mul_neg_right hlt h1n.le
        exact div_pos (by linarith) (by linarith)
      · have h2n : l2 - 1 < 0 := neg_of_mul_neg_right hlt h1p.le
        exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have hs1 : s < 1 := by
      dsimp only [s]
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr h1_ne.2) with h1n | h1p
      · have h2p : 0 < l2 - 1 := pos_of_mul_neg_right hlt h1n.le
        rw [div_lt_one (by linarith)]; linarith
      · have h2n : l2 - 1 < 0 := neg_of_mul_neg_right hlt h1p.le
        rw [div_lt_one_of_neg (by linarith)]; linarith
    rw [openSegment_eq_image]
    refine ⟨s, ⟨hs0, hs1⟩, ?_⟩
    dsimp only; rw [hcomb s]
    have h_l : (1 - s) * l1 + s * l2 = 1 := by dsimp only [s]; field_simp [hden]; ring
    have h_t : (1 - s) * t1 + s * t2 = 0 := by dsimp only [s]; field_simp [hden]; linarith
    rw [h_l, h_t]; simp
  have hRu_iff : RayCrossesSeg u d P Q ↔ l1 * l2 < 0 ∧ 0 < (l2 * t1 - l1 * t2) / (l2 - l1) := by
    simpa only [zero_smul, add_zero, sub_zero] using
      rayCrossesSeg_coords_iff (c := 0) hcomb huniq h1_ne.1 h2_ne.1
  have hRv_iff : RayCrossesSeg v d P Q ↔
      (l1 - 1) * (l2 - 1) < 0 ∧ 0 < ((l2 - 1) * t1 - (l1 - 1) * t2) / (l2 - l1) := by
    simpa only [one_smul, add_sub_cancel] using
      rayCrossesSeg_coords_iff (c := 1) hcomb huniq h1_ne.2 h2_ne.2
  have hB_iff : SegmentsCross u v P Q ↔
      t1 * t2 < 0 ∧ 0 < (t2 * l1 - t1 * l2) / (t2 - t1) ∧
      (t2 * l1 - t1 * l2) / (t2 - t1) < 1 :=
    segmentsCross_coords_iff hcomb huniq hP_seg hB1 hB2 hC0
  have hite : ∀ (A B : Prop) [Decidable B], (A ↔ B) →
      propParity A = (if B then (1 : ZMod 2) else 0) := by
    intro A B _ h
    by_cases hA : A
    · rw [propParity_of_true hA, ite_eq_left (h.mp hA)]
    · rw [propParity_of_false hA, ite_eq_right (mt h.mpr hA)]
  have hP_iff : inHalfStrip u v d P ↔ 0 < l1 ∧ l1 < 1 ∧ 0 < t1 := Iff.rfl
  have hQ_iff : inHalfStrip u v d Q ↔ 0 < l2 ∧ l2 < 1 ∧ 0 < t2 := Iff.rfl
  rw [hite _ _ hRu_iff, hite _ _ hRv_iff, hite _ _ hB_iff, hite _ _ hP_iff, hite _ _ hQ_iff]
  exact strip_parity_coords h1_ne h2_ne hB1 hB2 hC0 hC1

/-- Finite-graph cycle finder: if `E` is a nonempty subset of edges of `T` such that every `e ∈ E`
is shared by two distinct triangles of `T` and every triangle incident to `E` has at least two
edges in `E`, then there exists a simple dual cycle of length `k ≥ 3` whose edges all lie in `E`. -/
theorem exists_simple_dual_cycle {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S) (E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))))
    (hE_ne : E.Nonempty)
    (hE_two : ∀ e ∈ E, ∃ t₁ ∈ T.tris, ∃ t₂ ∈ T.tris, t₁ ≠ t₂ ∧ e ∈ triEdges t₁ ∧ e ∈ triEdges t₂)
    (hE_unique : ∀ e ∈ E, ∀ t₁ ∈ T.tris, ∀ t₂ ∈ T.tris, ∀ t₃ ∈ T.tris,
      e ∈ triEdges t₁ → e ∈ triEdges t₂ → e ∈ triEdges t₃ → t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃)
    (hE_deg : ∀ t ∈ T.tris, ∀ e ∈ E, e ∈ triEdges t → ∃ e' ∈ E, e' ≠ e ∧ e' ∈ triEdges t) :
    ∃ (k : ℕ) (hk : 3 ≤ k) (ts : Fin k → Finset (EuclideanSpace ℝ (Fin 2)))
      (es : Fin k → Sym2 (EuclideanSpace ℝ (Fin 2))),
      Function.Injective ts ∧ Function.Injective es ∧
      (∀ i, ts i ∈ T.tris) ∧ (∀ i, es i ∈ E) ∧
      (∀ i : Fin k, es i ∈ triEdges (ts i) ∧
        es i ∈ triEdges (ts ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) := by
  classical
  -- Build an infinite non-backtracking walk `(W n, F n)` with `F n ∈ triEdges (W n)` and `W (n+1)`
  obtain ⟨e₀, he₀⟩ := hE_ne
  obtain ⟨t₀, ht₀, t₁, ht₁, ht01, he0_t0, he0_t1⟩ := hE_two e₀ he₀
  let step : { p : Finset (EuclideanSpace ℝ (Fin 2)) × Sym2 (EuclideanSpace ℝ (Fin 2)) //
      p.1 ∈ T.tris ∧ p.2 ∈ E ∧ p.2 ∈ triEdges p.1 } →
      { p : Finset (EuclideanSpace ℝ (Fin 2)) × Sym2 (EuclideanSpace ℝ (Fin 2)) //
      p.1 ∈ T.tris ∧ p.2 ∈ E ∧ p.2 ∈ triEdges p.1 } := fun ⟨⟨t, e⟩, ht, he, het⟩ ↦
    let hnext_t : ∃ t' ∈ T.tris, t' ≠ t ∧ e ∈ triEdges t' := by
      obtain ⟨a, ha, b, hb, hab, hea, heb⟩ := hE_two e he
      by_cases hta : t = a
      · exact ⟨b, hb, hta ▸ hab.symm, heb⟩
      · exact ⟨a, ha, Ne.symm hta, hea⟩
    let t' := Classical.choose hnext_t
    let ht'_spec := Classical.choose_spec hnext_t
    let hnext_e := hE_deg t' ht'_spec.1 e he ht'_spec.2.2
    ⟨(t', Classical.choose hnext_e), ht'_spec.1, (Classical.choose_spec hnext_e).1,
      (Classical.choose_spec hnext_e).2.2⟩
  let init : { p : Finset (EuclideanSpace ℝ (Fin 2)) × Sym2 (EuclideanSpace ℝ (Fin 2)) //
      p.1 ∈ T.tris ∧ p.2 ∈ E ∧ p.2 ∈ triEdges p.1 } := ⟨(t₀, e₀), ht₀, he₀, he0_t0⟩
  let walk : ℕ → _ := fun n ↦ step^[n] init
  let W : ℕ → Finset (EuclideanSpace ℝ (Fin 2)) := fun n ↦ (walk n).1.1
  let F : ℕ → Sym2 (EuclideanSpace ℝ (Fin 2)) := fun n ↦ (walk n).1.2
  have hW_mem : ∀ n, W n ∈ T.tris := fun n ↦ (walk n).2.1
  have hF_mem : ∀ n, F n ∈ E := fun n ↦ (walk n).2.2.1
  have hF_left : ∀ n, F n ∈ triEdges (W n) := fun n ↦ (walk n).2.2.2
  have hstep_prop : ∀ n, W (n + 1) ≠ W n ∧ F n ∈ triEdges (W (n + 1)) ∧ F (n + 1) ≠ F n := by
    intro n
    have hwn : walk (n + 1) = step (walk n) := Function.iterate_succ_apply' step n init
    rcases hwn_eq : walk n with ⟨⟨t, e⟩, ht, he, het⟩
    have h1 : W (n + 1) = (step ⟨(t, e), ht, he, het⟩).1.1 := by simp [W, hwn, hwn_eq]
    have h2 : F (n + 1) = (step ⟨(t, e), ht, he, het⟩).1.2 := by simp [F, hwn, hwn_eq]
    have hW0 : W n = t := by simp [W, hwn_eq]
    have hF0 : F n = e := by simp [F, hwn_eq]
    rw [h1, h2, hW0, hF0]
    dsimp only [step]
    let hnext_t : ∃ t' ∈ T.tris, t' ≠ t ∧ e ∈ triEdges t' := by
      obtain ⟨a, ha, b, hb, hab, hea, heb⟩ := hE_two e he
      by_cases hta : t = a
      · exact ⟨b, hb, hta ▸ hab.symm, heb⟩
      · exact ⟨a, ha, Ne.symm hta, hea⟩
    let ht'_spec := Classical.choose_spec hnext_t
    let hnext_e := hE_deg (Classical.choose hnext_t) ht'_spec.1 e he ht'_spec.2.2
    exact ⟨ht'_spec.2.1, ht'_spec.2.2, (Classical.choose_spec hnext_e).2.1⟩
  -- By pigeonhole on `T.tris`, `W` repeats within `T.tris.card + 1` steps!
  have hrep : ∃ d > 0, ∃ a, W (a + d) = W a := by
    let f : Fin (T.tris.card + 1) → T.tris := fun i ↦ ⟨W i.val, hW_mem i.val⟩
    have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
      have := Fintype.card_le_of_injective f hinj
      simp at this
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, hij, hne⟩
    have hval : W i.val = W j.val := congrArg Subtype.val hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j.val - i.val, by omega, i.val, by convert hval.symm using 2; omega⟩
    · exact ⟨i.val - j.val, by omega, j.val, by convert hval using 2; omega⟩
  -- Choose the MINIMUM `k > 0` such that `∃ a, W (a + k) = W a`
  let k := Nat.find hrep
  have hk_spec : k > 0 ∧ ∃ a, W (a + k) = W a := Nat.find_spec hrep
  have hk_min : ∀ d, 0 < d → d < k → ∀ a, W (a + d) ≠ W a := fun d hd hlt a heq ↦
    Nat.find_min hrep hlt ⟨hd, a, heq⟩
  obtain ⟨a, ha_eq⟩ := hk_spec.2
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt; have hk1 : k = 1 := by omega
    rw [hk1] at ha_eq; exact (hstep_prop a).1 ha_eq
  have hk_ge3 : 3 ≤ k := by
    by_contra hlt; have hk2 : k = 2 := by omega
    rw [hk2] at ha_eq
    have hne01 : W (a + 1) ≠ W a := (hstep_prop a).1
    have hneF : F (a + 1) ≠ F a := (hstep_prop a).2.2
    have hsub1 : F a ∈ triEdges (W a) ∧ F a ∈ triEdges (W (a + 1)) :=
      ⟨hF_left a, (hstep_prop a).2.1⟩
    have hsub2 : F (a + 1) ∈ triEdges (W a) ∧ F (a + 1) ∈ triEdges (W (a + 1)) :=
      ⟨ha_eq ▸ (hstep_prop (a + 1)).2.1, hF_left (a + 1)⟩
    rcases hFa : F a with ⟨u₁, v₁⟩
    rcases hFb : F (a + 1) with ⟨u₂, v₂⟩
    rw [hFa] at hsub1 hneF; rw [hFb] at hsub2 hneF
    obtain ⟨hu1, hv1, huv1⟩ := mk_mem_triEdges_iff.mp hsub1.1
    obtain ⟨hu1', hv1', _⟩ := mk_mem_triEdges_iff.mp hsub1.2
    obtain ⟨hu2, hv2, huv2⟩ := mk_mem_triEdges_iff.mp hsub2.1
    obtain ⟨hu2', hv2', _⟩ := mk_mem_triEdges_iff.mp hsub2.2
    have hcard_inter : (W a ∩ W (a + 1)).card ≤ 2 := by
      have hss : W a ∩ W (a + 1) ⊂ W a := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun heq ↦ by
          have hsub : W a ⊆ W (a + 1) := heq ▸ Finset.inter_subset_right
          exact hne01 (Finset.eq_of_subset_of_card_le hsub
            (by rw [T.card_eq_three _ (hW_mem a), T.card_eq_three _ (hW_mem (a + 1))])).symm⟩
      have := Finset.card_lt_card hss
      rw [T.card_eq_three _ (hW_mem a)] at this; omega
    have hpair_sub : ({u₁, v₁} : Finset _) ⊆ W a ∩ W (a + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
    have hpair_eq : W a ∩ W (a + 1) = {u₁, v₁} :=
      (Finset.eq_of_subset_of_card_le hpair_sub
        (by rw [Finset.card_pair huv1]; exact hcard_inter)).symm
    have hu2_in : u₂ ∈ ({u₁, v₁} : Finset _) := hpair_eq ▸ Finset.mem_inter.mpr ⟨hu2, hu2'⟩
    have hv2_in : v₂ ∈ ({u₁, v₁} : Finset _) := hpair_eq ▸ Finset.mem_inter.mpr ⟨hv2, hv2'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_in hv2_in
    rcases hu2_in with rfl | rfl <;> rcases hv2_in with rfl | rfl
    · exact huv2 rfl
    · exact hneF rfl
    · exact hneF Sym2.eq_swap
    · exact huv2 rfl
  let ts : Fin k → Finset (EuclideanSpace ℝ (Fin 2)) := fun i ↦ W (a + i.val)
  let es : Fin k → Sym2 (EuclideanSpace ℝ (Fin 2)) := fun i ↦ F (a + i.val)
  have hts_inj : Function.Injective ts := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hk_min (j.val - i.val) (by omega) (by omega) (a + i.val)
        (by convert hij.symm using 2; omega)
    · exact hk_min (i.val - j.val) (by omega) (by omega) (a + j.val)
        (by convert hij using 2; omega)
  have hes_adj : ∀ i : Fin k, es i ∈ triEdges (ts i) ∧
      es i ∈ triEdges (ts ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    refine ⟨hF_left (a + i.val), ?_⟩
    by_cases hlast : i.val + 1 = k
    · have hmod : (i.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
      change F (a + i.val) ∈ triEdges (W (a + (i.val + 1) % k))
      have hW : W (a + (i.val + 1) % k) = W (a + i.val + 1) := by
        rw [hmod, add_zero, ← ha_eq]; congr 1; omega
      rw [hW]
      exact (hstep_prop (a + i.val)).2.1
    · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      change F (a + i.val) ∈ triEdges (W (a + (i.val + 1) % k))
      rw [hmod, ← add_assoc]
      exact (hstep_prop (a + i.val)).2.1
  have hes_inj : Function.Injective es := by
    intro i j hij
    by_contra hne
    let i1 : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    let j1 : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hi1 : i ≠ i1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i1] at this
      by_cases hl : i.val + 1 = k
      · rw [hl, Nat.mod_self] at this; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    have hj1 : j ≠ j1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [j1] at this
      by_cases hl : j.val + 1 = k
      · rw [hl, Nat.mod_self] at this; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    have htj_eq : ts j = ts i ∨ ts j = ts i1 := by
      have h3 := hE_unique (es i) (hF_mem _) (ts j) (hW_mem _) (ts i) (hW_mem _) (ts i1) (hW_mem _)
        (hij ▸ (hes_adj j).1) (hes_adj i).1 (hes_adj i).2
      rcases h3 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hts_inj h) hi1
    have htj1_eq : ts j1 = ts i ∨ ts j1 = ts i1 := by
      have h3 := hE_unique (es i) (hF_mem _) (ts j1) (hW_mem _) (ts i) (hW_mem _) (ts i1) (hW_mem _)
        (hij ▸ (hes_adj j).2) (hes_adj i).1 (hes_adj i).2
      rcases h3 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hts_inj h) hi1
    rcases htj_eq with h1 | h1
    · exact hne (hts_inj h1).symm
    · rcases htj1_eq with h2 | h2
      · have hj_eq : j = i1 := hts_inj h1
        have hj1_eq : j1 = i := hts_inj h2
        have hv1 : j.val = (i.val + 1) % k := congrArg Fin.val hj_eq
        have hv2 : (j.val + 1) % k = i.val := congrArg Fin.val hj1_eq
        by_cases hl : i.val + 1 = k
        · rw [hl, Nat.mod_self] at hv1
          rw [hv1, zero_add, Nat.mod_eq_of_lt (by omega)] at hv2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv1
          rw [hv1] at hv2
          by_cases hl2 : i.val + 1 + 1 = k
          · rw [hl2, Nat.mod_self] at hv2; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
      · exact hj1 (hts_inj (h1.trans h2.symm))
  exact ⟨k, hk_ge3, ts, es, hts_inj, hes_inj, fun i ↦ hW_mem _, fun i ↦ hF_mem _, hes_adj⟩

/-- Existence of a generic unit-x direction `d = ![1, m]` avoiding all finitely many forbidden
parallel and perpendicular slopes. -/
theorem exists_generic_dir (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ m : ℝ,
      let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, m]
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → det2 (q - p) d ≠ 0) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → (p 0 + m * p 1) ≠ (q 0 + m * q 1)) := by
  classical
  let bad1 : Finset ℝ := (P ×ˢ P).image (fun pq ↦ (pq.2 1 - pq.1 1) / (pq.2 0 - pq.1 0))
  let bad2 : Finset ℝ := (P ×ˢ P).image (fun pq ↦ -(pq.2 0 - pq.1 0) / (pq.2 1 - pq.1 1))
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  refine ⟨m, ?_, ?_⟩
  · intro p hp q hq hpq h0
    simp only [det2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h0
    by_cases hx : q 0 - p 0 = 0
    · rw [hx, zero_mul, zero_sub, neg_eq_zero] at h0
      apply hpq; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    · apply hm
      refine Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩)
      dsimp only; rw [div_eq_iff hx]; linarith
  · intro p hp q hq hpq h0
    by_cases hy : q 1 - p 1 = 0
    · have hp1 : p 1 = q 1 := by linarith
      have hp0 : p 0 = q 0 := by rw [hp1] at h0; linarith
      apply hpq; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> assumption
    · apply hm
      refine Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩)
      dsimp only; rw [div_eq_iff hy]; linarith

end Papers.arxiv_2603_21293
