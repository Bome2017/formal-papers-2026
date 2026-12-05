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

import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2603_21293.CrossingDecreaseBase
import Papers.arxiv_2603_21293.CrossingDecreaseParity

/-!
# Crossing-Decreasing Unit Flips and Greedy Termination (Theorem 7)

This module proves Theorem 7 (`\label{t:crossdec}`, `main.tex:408-410`, originally due to
Hanke–Ottmann–Schuierer 1996): whenever two triangulations `T ≠ T'` of the same point set `S` in
affine general position differ, there exists a unit flip of `T` replacing an edge `e ∈ T.edges` by
an edge `e'` that crosses strictly fewer edges of `T'` than `e` does. As immediate consequences,
greedy crossing-decreasing flips terminate in at most `∑ e ∈ T.edges, T'.crossingCount e` steps
(`O(n²)`, `main.tex:406`), and the flip graph is connected.

## Main definitions

* `Papers.arxiv_2603_21293.totalCrossings`: total number of edge crossings
  `∑ e ∈ T.edges, T'.crossingCount e` between two triangulations `T` and `T'`.

## Main results

* `Papers.arxiv_2603_21293.exists_unitFlip_crossing_lt`: **Theorem 7**.
* `Papers.arxiv_2603_21293.exists_flipPath_le_totalCrossings`: greedy termination in at most
  `totalCrossings T T'` unit flips (hence `≤ T.edges.card * T'.edges.card`, `O(n²)`).
* `Papers.arxiv_2603_21293.exists_flipPath`: unconditional existence of a parallel flip path
  between any two triangulations of a point set in affine general position.
* `Papers.arxiv_2603_21293.flipDist_triangle_of_generalPosition`: unconditional triangle
  inequality for `flipDist`.
-/

public section

namespace Papers.arxiv_2603_21293

open EuclideanGeometry Set

/-- **Theorem 7 (`\label{t:crossdec}`, Hanke–Ottmann–Schuierer 1996, `main.tex:409-412`)**: if `T`
and `T'` are two distinct triangulations of a finite planar point set `S` in affine general
position, then there exists a unit flip of `T` replacing an edge `e ∈ T.edges` by an edge `e'`
such that `e` crosses strictly more edges of `T'` than `e'` does. -/
theorem exists_unitFlip_crossing_lt {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hne : T ≠ T') :
    ∃ (T₁ : PlanarTriangulation S) (e e' : Sym2 (EuclideanSpace ℝ (Fin 2))),
      IsUnitFlip T T₁ e e' ∧ T'.crossingCount e' < T'.crossingCount e := by
  classical
  -- Step 1: find an edge of `T` not in `T'`, hence `M := max_{e ∈ T.edges} χ(e, T') ≥ 1`
  have hex_not : ∃ e ∈ T.edges, e ∉ T'.edges := by
    by_contra hall; push Not at hall
    have heq_edges : T.edges = T'.edges := by
      apply Finset.Subset.antisymm hall
      intro f hf
      by_contra hf_not
      rcases f with ⟨a, b⟩
      obtain ⟨haS, hbS, hab⟩ := T'.endpoints_of_mem_edges hf
      obtain ⟨g, hg_in, hg_cr⟩ := T.exists_crossing_of_not_mem_edges hgp haS hbS hab hf_not
      exact T'.edges_noncrossing (hall g hg_in) hf hg_cr.symm
    exact hne (PlanarTriangulation.ext_edges hgp heq_edges)
  obtain ⟨e_init, he_init_T, he_init_not⟩ := hex_not
  have he_init_pos : 0 < T'.crossingCount e_init := by
    rcases e_init with ⟨a, b⟩
    obtain ⟨haS, hbS, hab⟩ := T.endpoints_of_mem_edges he_init_T
    obtain ⟨g, hg_in, hg_cr⟩ := T'.exists_crossing_of_not_mem_edges hgp haS hbS hab he_init_not
    rw [PlanarTriangulation.crossingCount_eq_card_crossingEdges]
    exact Finset.card_pos.mpr ⟨g, T'.mem_crossingEdges_iff.mpr ⟨hg_in, hg_cr⟩⟩
  have himg_ne : (T.edges.image (fun e ↦ T'.crossingCount e)).Nonempty :=
    ⟨T'.crossingCount e_init, Finset.mem_image_of_mem _ he_init_T⟩
  set M := (T.edges.image (fun e ↦ T'.crossingCount e)).max' himg_ne
  have hM_max : ∀ e ∈ T.edges, T'.crossingCount e ≤ M := fun e he ↦
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)
  have hM_pos : 1 ≤ M := by have := hM_max e_init he_init_T; omega
  -- Assume for contradiction no unit flip decreases crossings
  by_contra hno_dec
  push Not at hno_dec
  set E_max := T.edges.filter (fun e ↦ T'.crossingCount e = M)
  have hEmax_ne : E_max.Nonempty := by
    obtain ⟨e, he, hMe⟩ := Finset.mem_image.mp (Finset.max'_mem _ himg_ne)
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hMe⟩⟩
  have hEmax_sub : E_max ⊆ T.edges := Finset.filter_subset _ _
  -- Every edge in `E_max` is flippable (Lemma 1) and both adjacent triangles have a second edge
  -- in `E_max` (Lemma 2)!
  have hEmax_quad : ∀ e ∈ E_max, ∃ u v x y : EuclideanSpace ℝ (Fin 2),
      e = s(u, v) ∧ ({u, v, x} : Finset _) ∈ T.tris ∧ ({u, v, y} : Finset _) ∈ T.tris ∧
      0 < orient u v x ∧ orient u v y < 0 ∧ SegmentsCross u v x y := by
    intro e he
    rcases e with ⟨u, v⟩
    obtain ⟨he_T, he_M⟩ := Finset.mem_filter.mp he
    obtain ⟨x, y, hx, hy, hxp, hyn, hcr⟩ := flippable_of_maxCross hgp hM_pos hM_max he_T he_M
    exact ⟨u, v, x, y, rfl, hx, hy, hxp, hyn, hcr⟩
  have hEmax_two : ∀ e ∈ E_max,
      ∃ t₁ ∈ T.tris, ∃ t₂ ∈ T.tris, t₁ ≠ t₂ ∧ e ∈ triEdges t₁ ∧ e ∈ triEdges t₂ := by
    intro e he
    obtain ⟨u, v, x, y, rfl, hx, hy, hxp, hyn, _⟩ := hEmax_quad e he
    have huv : u ≠ v := by rintro rfl; simp at hxp
    refine ⟨{u, v, x}, hx, {u, v, y}, hy, ?_, mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩,
      mk_mem_triEdges_iff.mpr ⟨by simp, by simp, huv⟩⟩
    intro heq
    have hx_in : x ∈ ({u, v, y} : Finset _) := heq ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
    rcases hx_in with rfl | rfl | rfl <;> [simp at hxp; simp at hxp; linarith]
  have hEmax_uniq : ∀ e ∈ E_max, ∀ t₁ ∈ T.tris, ∀ t₂ ∈ T.tris, ∀ t₃ ∈ T.tris,
      e ∈ triEdges t₁ → e ∈ triEdges t₂ → e ∈ triEdges t₃ → t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
    intro e he t₁ ht₁ t₂ ht₂ t₃ ht₃ h1 h2 h3
    obtain ⟨u, v, x, y, rfl, hx, hy, hxp, hyn, _⟩ := hEmax_quad e he
    have hside : orient u v x * orient u v y < 0 := mul_neg_of_pos_of_neg hxp hyn
    obtain ⟨hu1, hv1, _⟩ := mk_mem_triEdges_iff.mp h1
    obtain ⟨hu2, hv2, _⟩ := mk_mem_triEdges_iff.mp h2
    obtain ⟨hu3, hv3, _⟩ := mk_mem_triEdges_iff.mp h3
    rcases T.eq_of_mem_tris_containing_edge hx hy hside ht₁ hu1 hv1 with rfl | rfl <;>
      rcases T.eq_of_mem_tris_containing_edge hx hy hside ht₂ hu2 hv2 with rfl | rfl <;>
      rcases T.eq_of_mem_tris_containing_edge hx hy hside ht₃ hu3 hv3 with rfl | rfl <;> simp
  have hEmax_deg : ∀ t ∈ T.tris, ∀ e ∈ E_max, e ∈ triEdges t →
      ∃ e' ∈ E_max, e' ≠ e ∧ e' ∈ triEdges t := by
    intro t ht e he het
    obtain ⟨u, v, x, y, rfl, hx, hy, hxp, hyn, hcr⟩ := hEmax_quad e he
    have huv : u ≠ v := by rintro rfl; simp at hxp
    have hux_ne : u ≠ x := by rintro rfl; simp at hxp
    have hxv_ne : x ≠ v := by rintro rfl; simp at hxp
    have hvy_ne : v ≠ y := by rintro rfl; simp at hyn
    have hyu_ne : y ≠ u := by rintro rfl; simp at hyn
    have hux_T : s(u, x) ∈ T.edges := T.mk_mem_edges_iff.mpr ⟨hux_ne, _, hx, by simp, by simp⟩
    have hxv_T : s(x, v) ∈ T.edges := T.mk_mem_edges_iff.mpr ⟨hxv_ne, _, hx, by simp, by simp⟩
    have hvy_T : s(v, y) ∈ T.edges := T.mk_mem_edges_iff.mpr ⟨hvy_ne, _, hy, by simp, by simp⟩
    have hyu_T : s(y, u) ∈ T.edges := T.mk_mem_edges_iff.mpr ⟨hyu_ne, _, hy, by simp, by simp⟩
    have hflip : IsUnitFlip T (T.unitFlip hgp hx hy hcr) s(u, v) s(x, y) :=
      (isUnitFlip_iff_quad hgp).mpr ⟨u, v, x, y, rfl, rfl, hx, hy, hcr, rfl⟩
    have hD1 : T'.crossingCount s(u, v) = M := (Finset.mem_filter.mp he).2
    have hD2 : M ≤ T'.crossingCount s(x, y) := hD1 ▸ hno_dec _ _ _ hflip
    have hpair := convexQuad_maxCrossEdges_pair hgp hM_pos hx hy hxp hyn hcr
      ⟨hM_max _ hux_T, hM_max _ hxv_T, hM_max _ hvy_T, hM_max _ hyu_T⟩ hD1 hD2
    obtain ⟨hu_t, hv_t, _⟩ := mk_mem_triEdges_iff.mp het
    rcases T.eq_of_mem_tris_containing_edge hx hy (mul_neg_of_pos_of_neg hxp hyn) ht hu_t hv_t with
      rfl | rfl
    · rcases hpair with ⟨huxM, _⟩ | ⟨hxvM, _⟩
      · refine ⟨s(u, x), Finset.mem_filter.mpr ⟨hux_T, huxM⟩, ?_,
          mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hux_ne⟩⟩
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hxv_ne h2; exact huv h1]
      · refine ⟨s(x, v), Finset.mem_filter.mpr ⟨hxv_T, hxvM⟩, ?_,
          mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hxv_ne⟩⟩
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hux_ne h1.symm; exact huv h2.symm]
    · rcases hpair with ⟨_, hvyM⟩ | ⟨_, hyuM⟩
      · refine ⟨s(v, y), Finset.mem_filter.mpr ⟨hvy_T, hvyM⟩, ?_,
          mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hvy_ne⟩⟩
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact huv h1.symm; exact hyu_ne h2]
      · refine ⟨s(y, u), Finset.mem_filter.mpr ⟨hyu_T, hyuM⟩, ?_,
          mk_mem_triEdges_iff.mpr ⟨by simp, by simp, hyu_ne⟩⟩
        intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact huv h2; exact hvy_ne h1.symm]
  -- Step 2: extract a simple dual cycle `ts : Fin k → T.tris`, `es : Fin k → E_max` (`k ≥ 3`)
  obtain ⟨k, hk3, ts, es, hts_inj, hes_inj, hts_mem, hes_mem, hes_adj⟩ :=
    exists_simple_dual_cycle T E_max hEmax_ne hEmax_two hEmax_uniq hEmax_deg
  let nextIdx : Fin k → Fin k := fun i ↦ ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hnext_bij : Function.Bijective nextIdx := by
    refine (Fintype.bijective_iff_injective_and_card nextIdx).mpr ⟨?_, rfl⟩
    intro i j hij
    have hval : (i.val + 1) % k = (j.val + 1) % k := congrArg Fin.val hij
    ext
    by_cases hi : i.val + 1 = k <;> by_cases hj : j.val + 1 = k
    · omega
    · rw [hi, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [hj, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  let cs : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ triCentroid (ts i)
  -- For each cycle index `i`, `(ts i, ts (nextIdx i))` is the convex quad across `es i`
  have hcyc_prop : ∀ i : Fin k,
      cs i ∈ convexHull ℝ (S : Set _) ∧ cs (nextIdx i) ∈ convexHull ℝ (S : Set _) ∧
      ∀ {a b : EuclideanSpace ℝ (Fin 2)}, s(a, b) ∈ T.edges →
        cs i ∉ segment ℝ a b ∧ cs (nextIdx i) ∉ segment ℝ a b ∧
        a ∉ openSegment ℝ (cs i) (cs (nextIdx i)) ∧
        b ∉ openSegment ℝ (cs i) (cs (nextIdx i)) ∧
        (SegmentsCross a b (cs i) (cs (nextIdx i)) ↔ s(a, b) = es i) := by
    intro i
    obtain ⟨u, v, x, y, hei_eq, hx, hy, hxp, hyn, hcr⟩ := hEmax_quad (es i) (hes_mem i)
    have hside : orient u v x * orient u v y < 0 := mul_neg_of_pos_of_neg hxp hyn
    obtain ⟨hu1, hv1, _⟩ := mk_mem_triEdges_iff.mp (hei_eq ▸ (hes_adj i).1)
    obtain ⟨hu2, hv2, _⟩ := mk_mem_triEdges_iff.mp (hei_eq ▸ (hes_adj i).2)
    have hne_i : i ≠ nextIdx i := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only [nextIdx] at hv
      by_cases hl : i.val + 1 = k
      · rw [hl, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hts_ne : ts i ≠ ts (nextIdx i) := fun h ↦ hne_i (hts_inj h)
    rcases T.eq_of_mem_tris_containing_edge hx hy hside (hts_mem i) hu1 hv1 with ht1 | ht1 <;>
      rcases T.eq_of_mem_tris_containing_edge hx hy hside (hts_mem (nextIdx i)) hu2 hv2 with
        ht2 | ht2
    · exact absurd (ht1.trans ht2.symm) hts_ne
    · have hp := centroid_seg_properties hgp T hx hy hcr
      dsimp only [cs]; rw [ht1, ht2, hei_eq]
      exact ⟨hp.1, hp.2.1, hp.2.2.2⟩
    · have hp := centroid_seg_properties hgp T hx hy hcr
      dsimp only [cs]; rw [ht1, ht2, hei_eq]
      refine ⟨hp.2.1, hp.1, ?_⟩
      intro a b hab
      obtain ⟨h1, h2, h3, h4, h5⟩ := hp.2.2.2 hab
      rw [openSegment_symm ℝ] at h3 h4
      exact ⟨h2, h1, h3, h4, ⟨fun h ↦ h5.mp h.swap_right, fun h ↦ (h5.mpr h).swap_right⟩⟩
    · exact absurd (ht1.trans ht2.symm) hts_ne
  -- Step 3: choose generic direction `d = ![1, m]` for `S ∪ {cs i}`
  let P_all : Finset (EuclideanSpace ℝ (Fin 2)) := S ∪ Finset.univ.image cs
  obtain ⟨m, hm_det, hm_lin⟩ := exists_generic_dir P_all
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, m]
  let ell : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p 0 + m * p 1
  -- Ray-crossing parity `α : ℝ² → ZMod 2`
  let α : EuclideanSpace ℝ (Fin 2) → ZMod 2 := fun x ↦
    ∑ i : Fin k, propParity (RayCrossesSeg x d (cs i) (cs (nextIdx i)))
  let C : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := Finset.univ.image es
  -- Key parity identity: for every edge `s(u, v) ∈ T.edges`, `α u + α v = 𝟙[s(u, v) ∈ C]`!
  have hα_edge : ∀ {u v : EuclideanSpace ℝ (Fin 2)}, s(u, v) ∈ T.edges →
      α u + α v = if s(u, v) ∈ C then (1 : ZMod 2) else 0 := by
    intro u v huv_in
    obtain ⟨huS, hvS, huv⟩ := T.endpoints_of_mem_edges huv_in
    have hΔ : det2 (v - u) d ≠ 0 :=
      hm_det u (Finset.mem_union_left _ huS) v (Finset.mem_union_left _ hvS) huv
    let inU := inHalfStrip u v d
    have hterm : ∀ i : Fin k,
        propParity (RayCrossesSeg u d (cs i) (cs (nextIdx i))) +
        propParity (RayCrossesSeg v d (cs i) (cs (nextIdx i))) +
        propParity (s(u, v) = es i) =
        propParity (inU (cs i)) +
        propParity (inU (cs (nextIdx i))) := by
      intro i
      obtain ⟨h1, h2, h3, h4, h5⟩ := (hcyc_prop i).2.2 huv_in
      have hne_u1 : u ≠ cs i := fun h ↦ h1 (h ▸ left_mem_segment ℝ u v)
      have hne_v1 : v ≠ cs i := fun h ↦ h1 (h ▸ right_mem_segment ℝ u v)
      have hne_u2 : u ≠ cs (nextIdx i) := fun h ↦ h2 (h ▸ left_mem_segment ℝ u v)
      have hne_v2 : v ≠ cs (nextIdx i) := fun h ↦ h2 (h ▸ right_mem_segment ℝ u v)
      have hci_P : cs i ∈ P_all :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem cs (Finset.mem_univ i))
      have hcn_P : cs (nextIdx i) ∈ P_all :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem cs (Finset.mem_univ (nextIdx i)))
      have hsp := strip_parity_geom hΔ
        (hm_det u (Finset.mem_union_left _ huS) (cs i) hci_P hne_u1)
        (hm_det v (Finset.mem_union_left _ hvS) (cs i) hci_P hne_v1)
        (hm_det u (Finset.mem_union_left _ huS) (cs (nextIdx i)) hcn_P hne_u2)
        (hm_det v (Finset.mem_union_left _ hvS) (cs (nextIdx i)) hcn_P hne_v2)
        h1 h2 h3 h4
      rwa [propParity_congr h5] at hsp
    have hsum_all : α u + α v + (∑ i : Fin k, propParity (s(u, v) = es i)) =
        (∑ i : Fin k, propParity (inU (cs i))) +
        (∑ i : Fin k, propParity (inU (cs (nextIdx i)))) := by
      simp only [α, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ hterm i
    have hbi : (∑ i : Fin k, propParity (inU (cs (nextIdx i)))) =
        (∑ i : Fin k, propParity (inU (cs i))) :=
      Fintype.sum_bijective nextIdx hnext_bij _ _ (fun _ ↦ rfl)
    have hzero : (∑ i : Fin k, propParity (inU (cs i))) +
        (∑ i : Fin k, propParity (inU (cs i))) = 0 := by
      have : ∀ x : ZMod 2, x + x = 0 := by decide
      exact this _
    rw [hbi, hzero] at hsum_all
    have hC_sum : (∑ i : Fin k, propParity (s(u, v) = es i)) =
        if s(u, v) ∈ C then (1 : ZMod 2) else 0 := by
      by_cases hmC : s(u, v) ∈ C
      · simp only [hmC, ↓reduceIte]
        rcases Finset.mem_image.mp hmC with ⟨i₀, _, hi0⟩
        rw [Finset.sum_eq_single i₀]
        · exact propParity_of_true hi0.symm
        · intro j _ hne
          have hne_eq : s(u, v) ≠ es j := fun h ↦ hne (hes_inj (h.symm.trans hi0.symm))
          exact propParity_of_false hne_eq
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · simp only [hmC, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro i _
        have hne : s(u, v) ≠ es i := fun h ↦
          hmC (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
        exact propParity_of_false hne
    rw [hC_sum] at hsum_all
    have hcancel : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
    exact hcancel _ _ hsum_all
  -- Step 4: find `v₀ ∈ S` maximizing `ell`, showing `α v₀ = 0`
  have hS_ne : S.Nonempty := by
    rcases e_init with ⟨a₀, b₀⟩
    obtain ⟨ha, _, _⟩ := T.endpoints_of_mem_edges he_init_T
    exact ⟨a₀, ha⟩
  obtain ⟨v₀, hv₀_S, hv₀_max⟩ := S.exists_max_image ell hS_ne
  have hell_hull : ∀ x ∈ convexHull ℝ (S : Set _), ell x ≤ ell v₀ := by
    intro x hx
    have hsub : (S : Set _) ⊆ { p | ell p ≤ ell v₀ } := fun p hp ↦ hv₀_max p hp
    have hconv : Convex ℝ { p : EuclideanSpace ℝ (Fin 2) | ell p ≤ ell v₀ } := by
      intro p hp q hq a b ha hb hab
      change ell (a • p + b • q) ≤ ell v₀
      have hp' : ell p ≤ ell v₀ := hp
      have hq' : ell q ≤ ell v₀ := hq
      have hlin : ell (a • p + b • q) = a * ell p + b * ell q := by
        simp only [ell, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hlin]
      calc a * ell p + b * ell q
          ≤ a * ell v₀ + b * ell v₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hp' ha) (mul_le_mul_of_nonneg_left hq' hb)
        _ = ell v₀ := by rw [← add_mul, hab, one_mul]
    exact convexHull_min hsub hconv hx
  have hα_v0 : α v₀ = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hno : ¬ RayCrossesSeg v₀ d (cs i) (cs (nextIdx i)) := by
      rintro ⟨t, ht0, hmem⟩
      have hseg_S : openSegment ℝ (cs i) (cs (nextIdx i)) ⊆ convexHull ℝ (S : Set _) := by
        intro q hq
        exact (convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))).segment_subset
          (hcyc_prop i).1 (hcyc_prop i).2.1 (openSegment_subset_segment ℝ _ _ hq)
      have hle := hell_hull _ (hseg_S hmem)
      have hgt : ell v₀ < ell (v₀ + t • d) := by
        have hd0 : d 0 = 1 := rfl
        have hd1 : d 1 = m := rfl
        have : ell (v₀ + t • d) = ell v₀ + t * (1 + m * m) := by
          simp only [ell, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hd0, hd1]; ring
        rw [this]; nlinarith [mul_self_nonneg m]
      linarith
    exact propParity_of_false hno
  -- Step 5: `V_in = {v ∈ S | α v = 1}` is nonempty; pick `w ∈ V_in` maximizing `ell`
  let V_in := S.filter (fun x ↦ α x = 1)
  have hVin_ne : V_in.Nonempty := by
    let i₀ : Fin k := ⟨0, by omega⟩
    have hei_T : es i₀ ∈ T.edges := hEmax_sub (hes_mem i₀)
    rcases hei_eq : es i₀ with ⟨u, v⟩
    rw [hei_eq] at hei_T
    obtain ⟨huS, hvS, _⟩ := T.endpoints_of_mem_edges hei_T
    have hC_in : s(u, v) ∈ C :=
      Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, hei_eq⟩
    have hsum1 : α u + α v = 1 := by rw [hα_edge hei_T]; simp [hC_in]
    have hor1 : α u = 1 ∨ α v = 1 := by
      have h : ∀ a b : ZMod 2, a + b = 1 → a = 1 ∨ b = 1 := by decide
      exact h _ _ hsum1
    rcases hor1 with h | h
    · exact ⟨u, Finset.mem_filter.mpr ⟨huS, h⟩⟩
    · exact ⟨v, Finset.mem_filter.mpr ⟨hvS, h⟩⟩
  obtain ⟨w, hw_in, hw_max⟩ := V_in.exists_max_image ell hVin_ne
  obtain ⟨hwS, hα_w⟩ := Finset.mem_filter.mp hw_in
  have hw_ne_v0 : w ≠ v₀ := fun h ↦ by
    have : (1 : ZMod 2) = 0 := hα_w.symm.trans ((congrArg α h).trans hα_v0)
    exact absurd this (by decide)
  have hell_w_lt_v0 : ell w < ell v₀ :=
    lt_of_le_of_ne (hv₀_max w hwS)
      (hm_lin w (Finset.mem_union_left _ hwS) v₀ (Finset.mem_union_left _ hv₀_S) hw_ne_v0)
  have hα_zero_of_gt : ∀ p ∈ S, ell w < ell p → α p = 0 := by
    intro p hpS hlt
    have hne1 : α p ≠ 1 := fun h1 ↦ by
      have := hw_max p (Finset.mem_filter.mpr ⟨hpS, h1⟩); linarith
    have h : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
    exact h _ hne1
  -- Step 6: find `z ∈ S` with `s(w, z) ∈ T'.edges` and `ell w < ell z`
  have hex_z : ∃ z ∈ S, s(w, z) ∈ T'.edges ∧ ell w < ell z := by
    by_cases hwv0 : s(w, v₀) ∈ T'.edges
    · exact ⟨v₀, hv₀_S, hwv0, hell_w_lt_v0⟩
    · obtain ⟨a, b, hab_tri, hcr⟩ :=
        T'.exists_tri_with_vertex_crossing_opp hgp hwS hv₀_S hw_ne_v0 hwv0
      have haS : a ∈ S := T'.subset_pts _ hab_tri (by simp)
      have hbS : b ∈ S := T'.subset_pts _ hab_tri (by simp)
      have hwa : w ≠ a := by rintro rfl; exact T'.orient_ne_zero_of_mem_tris hab_tri (by simp)
      have hwb : w ≠ b := by rintro rfl; exact T'.orient_ne_zero_of_mem_tris hab_tri (by simp)
      obtain ⟨p, hp1, hp2⟩ := hcr.exists_inter
      rw [openSegment_eq_image] at hp1 hp2
      rcases hp1 with ⟨t₁, ⟨ht1_0, ht1_1⟩, rfl⟩
      rcases hp2 with ⟨t₂, ⟨ht2_0, ht2_1⟩, hp_eq⟩
      dsimp only at hp_eq
      have hell_aff : ∀ p q (s : ℝ), ell ((1 - s) • p + s • q) = (1 - s) * ell p + s * ell q := by
        intro p q s; simp only [ell, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hgt : ell w < ell ((1 - t₁) • w + t₁ • v₀) := by rw [hell_aff]; nlinarith
      rw [← hp_eq, hell_aff] at hgt
      have hor : ell w < ell a ∨ ell w < ell b := by
        by_contra h; push Not at h; nlinarith
      rcases hor with ha_gt | hb_gt
      · exact ⟨a, haS, T'.mk_mem_edges_iff.mpr ⟨hwa, _, hab_tri, by simp, by simp⟩, ha_gt⟩
      · exact ⟨b, hbS, T'.mk_mem_edges_iff.mpr ⟨hwb, _, hab_tri, by simp, by simp⟩, hb_gt⟩
  obtain ⟨z, hzS, hwz_T', hell_z⟩ := hex_z
  have hwz_ne : w ≠ z := fun h ↦ by subst h; exact lt_irrefl _ hell_z
  have hα_z : α z = 0 := hα_zero_of_gt z hzS hell_z
  -- Step 7: `s(w, z) ∉ T.edges`, so `T` has `{w, x, y} ∈ T.tris` with `s(w, z)` crossing `s(x, y)`
  have hwz_not_T : s(w, z) ∉ T.edges := by
    intro hwz_T
    have h1 : α w + α z = 1 := by rw [hα_w, hα_z]; decide
    rw [hα_edge hwz_T] at h1
    have hC_in : s(w, z) ∈ C := by
      by_contra hnot; simp [hnot] at h1
    rcases Finset.mem_image.mp hC_in with ⟨i, _, hi⟩
    have hmem_wz : s(w, z) ∈ E_max := hi ▸ hes_mem i
    have hM_wz : T'.crossingCount s(w, z) = M := (Finset.mem_filter.mp hmem_wz).2
    have h0_wz : T'.crossingCount s(w, z) = 0 := T'.crossingCount_eq_zero_of_mem_edges hwz_T'
    omega
  obtain ⟨x, y, hxy_tri, hcr_wz⟩ :=
    T.exists_tri_with_vertex_crossing_opp hgp hwS hzS hwz_ne hwz_not_T
  have hxS : x ∈ S := T.subset_pts _ hxy_tri (by simp)
  have hyS : y ∈ S := T.subset_pts _ hxy_tri (by simp)
  have hwx : w ≠ x := by rintro rfl; exact T.orient_ne_zero_of_mem_tris hxy_tri (by simp)
  have hwy : w ≠ y := by rintro rfl; exact T.orient_ne_zero_of_mem_tris hxy_tri (by simp)
  have hxy : x ≠ y := by rintro rfl; exact T.orient_ne_zero_of_mem_tris hxy_tri (by simp)
  have hlt_ray := empty_tri_ray_crossing_lt hgp T' hwS hxS hyS hzS
    (T.orient_ne_zero_of_mem_tris hxy_tri)
    (fun s hs hm ↦ by simpa using T.empty_tri _ hxy_tri s hs (by simpa using hm))
    hwz_T' hcr_wz
  have hxy_T : s(x, y) ∈ T.edges := T.mk_mem_edges_iff.mpr ⟨hxy, _, hxy_tri, by simp, by simp⟩
  have hle_M := hM_max _ hxy_T
  -- One of `x, y` has `ell > ell w`, hence `α = 0`, forcing `s(w, x) ∈ C ⊆ E_max` or `s(w, y) ∈ C`!
  obtain ⟨p, hp1, hp2⟩ := hcr_wz.exists_inter
  rw [openSegment_eq_image] at hp1 hp2
  rcases hp1 with ⟨t₁, ⟨ht1_0, ht1_1⟩, rfl⟩
  rcases hp2 with ⟨t₂, ⟨ht2_0, ht2_1⟩, hp_eq⟩
  dsimp only at hp_eq
  have hell_aff : ∀ p q (s : ℝ), ell ((1 - s) • p + s • q) = (1 - s) * ell p + s * ell q := by
    intro p q s; simp only [ell, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hgt : ell w < ell ((1 - t₁) • w + t₁ • z) := by rw [hell_aff]; nlinarith
  rw [← hp_eq, hell_aff] at hgt
  have hor : ell w < ell x ∨ ell w < ell y := by by_contra h; push Not at h; nlinarith
  rcases hor with hx_gt | hy_gt
  · have hα_x : α x = 0 := hα_zero_of_gt x hxS hx_gt
    have hwx_T : s(w, x) ∈ T.edges := T.mk_mem_edges_iff.mpr ⟨hwx, _, hxy_tri, by simp, by simp⟩
    have h1 : α w + α x = 1 := by rw [hα_w, hα_x]; decide
    rw [hα_edge hwx_T] at h1
    have hC_in : s(w, x) ∈ C := by by_contra hnot; simp [hnot] at h1
    rcases Finset.mem_image.mp hC_in with ⟨i, _, hi⟩
    have hmem_wx : s(w, x) ∈ E_max := hi ▸ hes_mem i
    have hM_wx : T'.crossingCount s(w, x) = M := (Finset.mem_filter.mp hmem_wx).2
    omega
  · have hα_y : α y = 0 := hα_zero_of_gt y hyS hy_gt
    have hwy_T : s(w, y) ∈ T.edges := T.mk_mem_edges_iff.mpr ⟨hwy, _, hxy_tri, by simp, by simp⟩
    have h1 : α w + α y = 1 := by rw [hα_w, hα_y]; decide
    rw [hα_edge hwy_T] at h1
    have hC_in : s(w, y) ∈ C := by by_contra hnot; simp [hnot] at h1
    rcases Finset.mem_image.mp hC_in with ⟨i, _, hi⟩
    have hmem_wy : s(w, y) ∈ E_max := hi ▸ hes_mem i
    have hM_wy : T'.crossingCount s(w, y) = M := (Finset.mem_filter.mp hmem_wy).2
    omega

/-- Total number of edge crossings `∑ e ∈ T.edges, T'.crossingCount e` between `T` and `T'`. -/
noncomputable def totalCrossings {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T T' : PlanarTriangulation S) : ℕ :=
  ∑ e ∈ T.edges, T'.crossingCount e

/-- Upper bound `totalCrossings T T' ≤ T.edges.card * T'.edges.card` (`O(n²)`). -/
theorem totalCrossings_le_mul {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T T' : PlanarTriangulation S) :
    totalCrossings T T' ≤ T.edges.card * T'.edges.card := by
  calc totalCrossings T T'
      ≤ ∑ _e ∈ T.edges, T'.edges.card := by
        apply Finset.sum_le_sum
        intro e _
        rw [PlanarTriangulation.crossingCount_eq_card_crossingEdges]
        exact Finset.card_le_card (fun f hf ↦ (T'.mem_crossingEdges_iff.mp hf).1)
    _ = T.edges.card * T'.edges.card := by simp

/-- A crossing-decreasing unit flip strictly decreases `totalCrossings · T'`. -/
theorem totalCrossings_lt_of_unitFlip {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T T₁ T' : PlanarTriangulation S} {e e' : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (hflip : IsUnitFlip T T₁ e e')
    (hlt : T'.crossingCount e' < T'.crossingCount e) :
    totalCrossings T₁ T' < totalCrossings T T' := by
  classical
  rcases hflip with ⟨he, he', _, hed⟩
  have hnot_er : e' ∉ T.edges.erase e := fun h ↦ he' (Finset.mem_of_mem_erase h)
  have h1 : totalCrossings T₁ T' =
      T'.crossingCount e' + ∑ f ∈ T.edges.erase e, T'.crossingCount f := by
    simp only [totalCrossings, hed, Finset.sum_insert hnot_er]
  have h2 : totalCrossings T T' =
      T'.crossingCount e + ∑ f ∈ T.edges.erase e, T'.crossingCount f := by
    simp only [totalCrossings]
    exact (Finset.add_sum_erase T.edges (fun f ↦ T'.crossingCount f) he).symm
  omega

/-- **Greedy termination (`main.tex:406`)**: starting from any triangulation `T`, repeatedly
performing crossing-decreasing unit flips reaches `T'` in at most `totalCrossings T T'` parallel
(in fact unit) flip steps. -/
theorem exists_flipPath_le_totalCrossings {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T T' : PlanarTriangulation S) :
    ∃ ℓ ≤ totalCrossings T T', Nonempty (FlipPath T T' ℓ) := by
  suffices h : ∀ (n : ℕ) (T : PlanarTriangulation S),
      totalCrossings T T' ≤ n → ∃ ℓ ≤ totalCrossings T T', Nonempty (FlipPath T T' ℓ) from
    h (totalCrossings T T') T le_rfl
  intro n
  induction n with
  | zero =>
    intro T hle
    by_cases heq : T = T'
    · subst heq; exact ⟨0, Nat.zero_le _, ⟨FlipPath.refl T⟩⟩
    · exfalso
      obtain ⟨T₁, e, e', hflip, hlt⟩ := exists_unitFlip_crossing_lt hgp heq
      have := totalCrossings_lt_of_unitFlip hflip hlt
      omega
  | succ n ih =>
    intro T hle
    by_cases heq : T = T'
    · subst heq; exact ⟨0, Nat.zero_le _, ⟨FlipPath.refl T⟩⟩
    · obtain ⟨T₁, e, e', hflip, hlt⟩ := exists_unitFlip_crossing_lt hgp heq
      have hdec := totalCrossings_lt_of_unitFlip hflip hlt
      obtain ⟨ℓ, hℓ_le, ⟨P⟩⟩ := ih T₁ (by omega)
      exact ⟨1 + ℓ, by omega, ⟨(FlipPath.single hflip.isParallelFlip).trans P⟩⟩

/-- **Unconditional flip connectivity**: under affine general position, any two triangulations of
`S` are connected by a parallel flip path of length at most `T.edges.card * T'.edges.card`. -/
theorem exists_flipPath {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T T' : PlanarTriangulation S) :
    ∃ ℓ, Nonempty (FlipPath T T' ℓ) := by
  obtain ⟨ℓ, _, hP⟩ := exists_flipPath_le_totalCrossings hgp T T'
  exact ⟨ℓ, hP⟩

/-- Unconditional upper bound `flipDist T T' ≤ T.edges.card * T'.edges.card`. -/
theorem flipDist_le_edges_mul {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T T' : PlanarTriangulation S) :
    flipDist T T' ≤ T.edges.card * T'.edges.card := by
  obtain ⟨ℓ, hℓ, ⟨P⟩⟩ := exists_flipPath_le_totalCrossings hgp T T'
  exact le_trans (flipDist_le P) (le_trans hℓ (totalCrossings_le_mul T T'))

/-- Unconditional triangle inequality for `flipDist` under affine general position. -/
theorem flipDist_triangle_of_generalPosition {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    (T₁ T₂ T₃ : PlanarTriangulation S) :
    flipDist T₁ T₃ ≤ flipDist T₁ T₂ + flipDist T₂ T₃ :=
  flipDist_triangle (exists_flipPath hgp T₁ T₂) (exists_flipPath hgp T₂ T₃)

end Papers.arxiv_2603_21293
