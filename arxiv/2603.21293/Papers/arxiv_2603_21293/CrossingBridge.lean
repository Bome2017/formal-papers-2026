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

public import Papers.arxiv_2603_21293.CrossingBridgeBase

/-!
# Geometric Crossing-String Rewriting Bridge

This module proves that every parallel flip `T → T'` induces a valid parallel crossing-string
rewriting `ParallelRewrite (T.crossingString a b) (T'.crossingString a b)` whenever
`s(a, b) ∉ T.edges`, establishing the geometric lower bound `b(s(uv, T₀)) ≤ b(uv, T₀)` from
Section 3.2 (`main.tex:303-307`) of Guilherme D. da Fonseca, Fabien Feschet, and Yan Gerard,
*Shadoks Approach to Parallel Reconfiguration of Triangulations* (`arXiv:2603.21293`).

## Main results

* `Papers.arxiv_2603_21293.parallelFlip_crossingString_rewrite`: any parallel flip `T → T'`
  with `s(a, b) ∉ T.edges` induces `ParallelRewrite (T.crossingString a b) (T'.crossingString a b)`.
* `Papers.arxiv_2603_21293.minRewriteLen_crossingString_le_of_flipPath`: any length-`ℓ`
  parallel flip path inserting `s(a, b)` satisfies `minRewriteLen (T₀.crossingString a b) ≤ ℓ`.
* `Papers.arxiv_2603_21293.minRewriteLen_crossingString_le_edgeInsertionDist` (`main.tex:307`):
  `minRewriteLen (T₀.crossingString a b) ≤ edgeInsertionDist T₀ s(a, b)`.
-/

public section

namespace Papers.arxiv_2603_21293

open EuclideanGeometry Set

/-! ### Prefix Gap Lemmas -/

/-- Prefix Gap Type 0: first sleeve triangle `{a, u, v}` has its crossing edge `s(u, v)` kept in
`T'`. Emits `.stay .left`, `.rule .revLeftUp`, or `.rule .revLeftDown`. -/
private lemma prefix_gap_zero {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {a b u v : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hu_pos : 0 < orient a b u) (hv_neg : orient a b v < 0)
    (ht : ({a, u, v} : Finset _) ∈ T.tris)
    (hcov : ∀ θ : ℝ, 0 ≤ θ → θ ≤ edgeCrossParam a b s(u, v) →
      (1 - θ) • a + θ • b ∈ convexHull ℝ (({a, u, v} : Finset _) : Set _))
    (huv_cr : s(u, v) ∈ T.crossingEdges s(a, b))
    (huv_kept : s(u, v) ∈ T'.edges) :
    ∃ ch : StepChunk,
      ch.lhs = [.left] ∧
      ch.rhs = .left ::
        crossingInteriorSyms a b
          (crossingSeqBetween T' a b 0 (edgeCrossParam a b s(u, v)) ++ [s(u, v)]) := by
  have huS : u ∈ S := T.subset_pts _ ht (by simp)
  have hvS : v ∈ S := T.subset_pts _ ht (by simp)
  have hau : a ≠ u := by rintro rfl; simp at hu_pos
  have hav : a ≠ v := by rintro rfl; simp at hv_neg
  obtain ⟨hua_neg, hub_pos⟩ : orient u v a < 0 ∧ 0 < orient u v b := by
    obtain ⟨u', v', heq, _, _, _, hu'p, _, ha'n, hb'p⟩ :=
      crossing_signed_endpoints hgp ha hb hab huv_cr
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha'n, hb'p⟩
    · linarith
  by_cases hau_in : s(a, u) ∈ T'.edges
  · by_cases hav_in : s(a, v) ∈ T'.edges
    · have ht' : ({a, u, v} : Finset _) ∈ T'.tris :=
        PlanarTriangulation.mem_tris_of_edges_subset hgp ht hau_in huv_kept
          (Sym2.eq_swap ▸ hav_in)
      have hnil : crossingSeqBetween T' a b 0 (edgeCrossParam a b s(u, v)) = [] := by
        apply crossingSeqBetween_eq_nil
        intro e he ⟨hgt, hlt⟩
        have he_tri : e ∈ triEdges ({a, u, v} : Finset _) := by
          rcases mem_triEdges_of_crossParam_in_covered_interval hgp ha hb hab ht' ht'
            (fun θ h1 h2 ↦ Or.inl (hcov θ h1.le h2.le)) he hgt hlt with h | h <;> exact h
        rcases triEdges_triple_mem he_tri with rfl | rfl | rfl
        · exact not_crossing_of_same_side hgp ha hb hab (by simp) he
        · exact lt_irrefl _ hlt
        · exact not_crossing_of_same_side hgp ha hb hab (by simp) he
      exact ⟨.stay .left, rfl, by rw [hnil]; simp⟩
    · have ht_avu : ({a, v, u} : Finset _) ∈ T.tris := by
        convert ht using 1; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨z, hz_tri, hsc_uz, huz_in, ht1', ht2'⟩ := hpf.other_tri_of_removed hgp ht_avu hav_in
      have hzS : z ∈ S := T.subset_pts _ hz_tri (by simp)
      obtain ⟨hz_neg, hcr_uz, hparam_lt⟩ :=
        rev_left_down_crossing hgp ha hb huS hzS hab hu_pos hv_neg hua_neg hub_pos hsc_uz
      have hcr_uz_mem : s(u, z) ∈ T'.crossingEdges s(a, b) :=
        T'.mem_crossingEdges_iff.mpr ⟨huz_in, (edgeCrosses_mk ..).mpr hcr_uz⟩
      have huz_ne : u ≠ z := by rintro rfl; linarith
      have hpos_uz : 0 < edgeCrossParam a b s(u, z) := by
        obtain ⟨h1', h2'⟩ := (segmentsCross_iff_orient hgp ha hb huS hzS hab huz_ne).mp hcr_uz
        simpa using (crossParam_mem_openSegment h1' h2').1
      have hcov' : ∀ θ : ℝ, 0 < θ → θ < edgeCrossParam a b s(u, v) →
          (1 - θ) • a + θ • b ∈ convexHull ℝ (({u, z, a} : Finset _) : Set _) ∪
            convexHull ℝ (({u, z, v} : Finset _) : Set _) := by
        intro θ h1' h2'
        have hm : (1 - θ) • a + θ • b ∈ convexHull ℝ ({a, v, u} : Set _) := by
          have := hcov θ h1'.le h2'.le
          simpa only [Finset.coe_insert, Finset.coe_singleton, Set.pair_comm v u] using
            (show (1 - θ) • a + θ • b ∈ convexHull ℝ ({a, u, v} : Set _) by simpa using this)
        obtain ⟨q1, q2⟩ := (segmentsCross_iff_orient hgp ha hvS huS hzS hav huz_ne).mp hsc_uz
        have hun : (1 - θ) • a + θ • b ∈
            convexHull ℝ ({u, z, a} : Set _) ∪ convexHull ℝ ({u, z, v} : Set _) := by
          rw [← convexQuad_union_eq q1 q2]; exact Or.inl hm
        simpa using hun
      have hsing : crossingSeqBetween T' a b 0 (edgeCrossParam a b s(u, v)) = [s(u, z)] := by
        apply crossingSeqBetween_eq_singleton hcr_uz_mem hpos_uz hparam_lt
        intro e he hgt hlt
        rcases mem_triEdges_of_crossParam_in_covered_interval hgp ha hb hab ht1' ht2' hcov' he
          hgt hlt with h1' | h2'
        · rcases triEdges_triple_mem h1' with rfl | rfl | rfl
          · rfl
          · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by simp))
          · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by simp))
        · rcases triEdges_triple_mem h2' with rfl | rfl | rfl
          · rfl
          · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by nlinarith))
          · rw [Sym2.eq_swap] at hlt; exact absurd hlt (lt_irrefl _)
      have hzv : z ≠ v := by rintro rfl; have := T.orient_ne_zero_of_mem_tris hz_tri; simp at this
      refine ⟨.rule .revLeftDown, rfl, ?_⟩
      rw [hsing]
      change [CrossingSym.left, CrossingSym.down] = _
      simp only [List.cons_append, List.nil_append,
        crossingInteriorSyms_cons_cons, crossingInteriorSyms_singleton]
      rw [crossingPairSym_eq_down hu_pos hz_neg hv_neg hzv]
  · obtain ⟨z, hz_tri, hsc_vz, hvz_in, ht1', ht2'⟩ := hpf.other_tri_of_removed hgp ht hau_in
    have hzS : z ∈ S := T.subset_pts _ hz_tri (by simp)
    obtain ⟨hz_pos, hcr_vz, hparam_lt⟩ :=
      rev_left_up_crossing hgp ha hb hvS hzS hab hu_pos hv_neg hua_neg hub_pos hsc_vz
    have hcr_vz_mem : s(v, z) ∈ T'.crossingEdges s(a, b) :=
      T'.mem_crossingEdges_iff.mpr ⟨hvz_in, (edgeCrosses_mk ..).mpr hcr_vz⟩
    have hvz_ne : v ≠ z := by rintro rfl; linarith
    have hpos_vz : 0 < edgeCrossParam a b s(v, z) := by
      obtain ⟨h1', h2'⟩ := (segmentsCross_iff_orient hgp ha hb hvS hzS hab hvz_ne).mp hcr_vz
      simpa using (crossParam_mem_openSegment h1' h2').1
    have hcov' : ∀ θ : ℝ, 0 < θ → θ < edgeCrossParam a b s(u, v) →
        (1 - θ) • a + θ • b ∈ convexHull ℝ (({v, z, a} : Finset _) : Set _) ∪
          convexHull ℝ (({v, z, u} : Finset _) : Set _) := by
      intro θ h1' h2'
      have hm : (1 - θ) • a + θ • b ∈ convexHull ℝ ({a, u, v} : Set _) := by
        simpa using hcov θ h1'.le h2'.le
      obtain ⟨q1, q2⟩ := (segmentsCross_iff_orient hgp ha huS hvS hzS hau hvz_ne).mp hsc_vz
      have hun : (1 - θ) • a + θ • b ∈
          convexHull ℝ ({v, z, a} : Set _) ∪ convexHull ℝ ({v, z, u} : Set _) := by
        rw [← convexQuad_union_eq q1 q2]; exact Or.inl hm
      simpa using hun
    have hsing : crossingSeqBetween T' a b 0 (edgeCrossParam a b s(u, v)) = [s(v, z)] := by
      apply crossingSeqBetween_eq_singleton hcr_vz_mem hpos_vz hparam_lt
      intro e he hgt hlt
      rcases mem_triEdges_of_crossParam_in_covered_interval hgp ha hb hab ht1' ht2' hcov' he
        hgt hlt with h1' | h2'
      · rcases triEdges_triple_mem h1' with rfl | rfl | rfl
        · rfl
        · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by simp))
        · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by simp))
      · rcases triEdges_triple_mem h2' with rfl | rfl | rfl
        · rfl
        · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by nlinarith))
        · exact absurd hlt (lt_irrefl _)
    refine ⟨.rule .revLeftUp, rfl, ?_⟩
    rw [hsing]
    change [CrossingSym.left, CrossingSym.up] = _
    simp only [List.cons_append, List.nil_append,
      crossingInteriorSyms_cons_cons, crossingInteriorSyms_singleton]
    rw [Sym2.eq_swap (a := v) (b := z), crossingPairSym_eq_up hv_neg]

/-- Prefix Gap Type 1: first crossing edge `s(u, v)` is removed and second crossing edge `e₁` is
kept in `T'`. Emits `.rule .extLeftUp` or `.rule .extLeftDown`. -/
private lemma prefix_gap_one {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {a b u v : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hu_pos : 0 < orient a b u) (hv_neg : orient a b v < 0)
    (ht0 : ({a, u, v} : Finset _) ∈ T.tris)
    (hcov0 : ∀ θ : ℝ, 0 ≤ θ → θ ≤ edgeCrossParam a b s(u, v) →
      (1 - θ) • a + θ • b ∈ convexHull ℝ (({a, u, v} : Finset _) : Set _))
    (huv_cr : s(u, v) ∈ T.crossingEdges s(a, b))
    (huv_rem : s(u, v) ∉ T'.edges)
    {e₁ : Sym2 (EuclideanSpace ℝ (Fin 2))} (he₁_cr : e₁ ∈ T.crossingEdges s(a, b))
    (hlt01 : edgeCrossParam a b s(u, v) < edgeCrossParam a b e₁)
    {t₁ : Finset (EuclideanSpace ℝ (Fin 2))} (ht₁ : t₁ ∈ T.tris)
    (h0t₁ : s(u, v) ∈ triEdges t₁) (h1t₁ : e₁ ∈ triEdges t₁) :
    ∃ ch : StepChunk,
      ch.lhs = [.left, crossingPairSym a b s(u, v) e₁] ∧
      ch.rhs = .left ::
        crossingInteriorSyms a b
          (crossingSeqBetween T' a b 0 (edgeCrossParam a b e₁) ++ [e₁]) := by
  have huS : u ∈ S := T.subset_pts _ ht0 (by simp)
  have hvS : v ∈ S := T.subset_pts _ ht0 (by simp)
  have huv : u ≠ v := by rintro rfl; linarith
  obtain ⟨hu_t₁, hv_t₁, _⟩ := mk_mem_triEdges_iff.mp h0t₁
  obtain ⟨w, hwu, hwv, ht₁_eq⟩ := T.exists_third_vertex ht₁ hu_t₁ hv_t₁ huv
  have ht₁' : ({u, v, w} : Finset _) ∈ T.tris := ht₁_eq ▸ ht₁
  have hwS : w ∈ S := T.subset_pts _ ht₁' (by simp)
  have ha_ne_w : a ≠ w := by
    intro haw; subst haw
    have h1_in : e₁ ∈ triEdges ({a, u, v} : Finset _) := by
      have heq : t₁ = {a, u, v} := by rw [ht₁_eq]; ext p; simp [or_comm, or_left_comm]
      rwa [heq] at h1t₁
    rcases triEdges_triple_mem h1_in with rfl | rfl | rfl
    · exact not_crossing_of_same_side hgp ha hb hab (by simp) he₁_cr
    · exact lt_irrefl _ hlt01
    · exact not_crossing_of_same_side hgp ha hb hab (by simp) he₁_cr
  have ht0' : ({u, v, a} : Finset _) ∈ T.tris := by
    convert ht0 using 1; ext p; simp [or_comm, or_left_comm]
  obtain ⟨hsc_aw, _, ht_awu, ht_awv⟩ :=
    hpf.quad_of_two_tris_removed hgp ht0' ht₁' ha_ne_w huv_rem
  have he₁_cases : (e₁ = s(w, v) ∧ 0 < orient a b w) ∨ (e₁ = s(u, w) ∧ orient a b w < 0) := by
    have h1t₁' : e₁ ∈ triEdges ({u, v, w} : Finset _) := ht₁_eq ▸ h1t₁
    rcases triEdges_triple_mem h1t₁' with rfl | rfl | rfl
    · exact absurd hlt01 (lt_irrefl _)
    · obtain ⟨h1_in, h1_cr⟩ := T.mem_crossingEdges_iff.mp he₁_cr
      obtain ⟨hs, _⟩ := (segmentsCross_iff_orient hgp ha hb hvS hwS hab hwv.symm).mp
        ((edgeCrosses_mk ..).mp h1_cr)
      exact Or.inl ⟨Sym2.eq_swap, pos_of_mul_neg_right hs hv_neg.le⟩
    · obtain ⟨h1_in, h1_cr⟩ := T.mem_crossingEdges_iff.mp he₁_cr
      obtain ⟨hs, _⟩ := (segmentsCross_iff_orient hgp ha hb hwS huS hab hwu).mp
        ((edgeCrosses_mk ..).mp h1_cr)
      exact Or.inr ⟨Sym2.eq_swap, neg_of_mul_neg_left hs hu_pos.le⟩
  have hcov' : ∀ θ : ℝ, 0 < θ → θ < edgeCrossParam a b e₁ →
      (1 - θ) • a + θ • b ∈ convexHull ℝ (({a, w, u} : Finset _) : Set _) ∪
        convexHull ℝ (({a, w, v} : Finset _) : Set _) := by
    intro θ hθ0 hθ1
    have hm : (1 - θ) • a + θ • b ∈
        convexHull ℝ ({u, v, a} : Set _) ∪ convexHull ℝ ({u, v, w} : Set _) := by
      by_cases hle : θ ≤ edgeCrossParam a b s(u, v)
      · left
        have := hcov0 θ hθ0.le hle
        have : (1 - θ) • a + θ • b ∈ convexHull ℝ ({a, u, v} : Set _) := by simpa using this
        convert this using 2; ext p; simp [or_comm, or_left_comm]
      · right
        have hcov1 := sleeve_tri_covers_interval hgp ha hb hab huv_cr he₁_cr h0t₁ h1t₁ hlt01
          θ (le_of_not_ge hle) hθ1.le
        rw [ht₁_eq] at hcov1; simpa using hcov1
    obtain ⟨q1, q2⟩ := (segmentsCross_iff_orient hgp huS hvS ha hwS huv ha_ne_w).mp hsc_aw
    rw [convexQuad_union_eq q1 q2] at hm
    simpa using hm
  have hnil : crossingSeqBetween T' a b 0 (edgeCrossParam a b e₁) = [] := by
    apply crossingSeqBetween_eq_nil
    intro e he ⟨hgt, hlt⟩
    rcases mem_triEdges_of_crossParam_in_covered_interval hgp ha hb hab ht_awu ht_awv hcov' he
      hgt hlt with h1' | h2'
    · rcases triEdges_triple_mem h1' with rfl | rfl | rfl
      · exact not_crossing_of_same_side hgp ha hb hab (by simp) he
      · rcases he₁_cases with ⟨_, hw_pos⟩ | ⟨he1_eq, _⟩
        · exact not_crossing_of_same_side hgp ha hb hab (by nlinarith) he
        · rw [he1_eq, Sym2.eq_swap] at hlt; exact lt_irrefl _ hlt
      · exact not_crossing_of_same_side hgp ha hb hab (by simp) he
    · rcases triEdges_triple_mem h2' with rfl | rfl | rfl
      · exact not_crossing_of_same_side hgp ha hb hab (by simp) he
      · rcases he₁_cases with ⟨he1_eq, _⟩ | ⟨_, hw_neg⟩
        · rw [he1_eq] at hlt; exact lt_irrefl _ hlt
        · exact not_crossing_of_same_side hgp ha hb hab (by nlinarith) he
      · exact not_crossing_of_same_side hgp ha hb hab (by simp) he
  rcases he₁_cases with ⟨he1_eq, _⟩ | ⟨he1_eq, hw_neg⟩
  · refine ⟨.rule .extLeftUp, ?_,
      by rw [hnil, List.nil_append, crossingInteriorSyms_singleton]; rfl⟩
    change [CrossingSym.left, CrossingSym.up] = _
    rw [he1_eq, crossingPairSym_eq_up hv_neg]
  · refine ⟨.rule .extLeftDown, ?_,
      by rw [hnil, List.nil_append, crossingInteriorSyms_singleton]; rfl⟩
    change [CrossingSym.left, CrossingSym.down] = _
    rw [he1_eq, crossingPairSym_eq_down hu_pos hv_neg hw_neg hwv.symm]

/-! ### Middle Gap Lemmas -/

/-- Middle Gap Type 0: consecutive crossing edges `e₁, e₂` are both kept in `T'`. Emits `.stay`,
`.rule .revMergeUp`, or `.rule .revMergeDown`. -/
private lemma middle_gap_zero {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h1 : e₁ ∈ T.crossingEdges s(a, b)) (h2 : e₂ ∈ T.crossingEdges s(a, b))
    (h1_kept : e₁ ∈ T'.edges) (h2_kept : e₂ ∈ T'.edges)
    (hlt : edgeCrossParam a b e₁ < edgeCrossParam a b e₂)
    {t : Finset (EuclideanSpace ℝ (Fin 2))} (ht : t ∈ T.tris)
    (h1t : e₁ ∈ triEdges t) (h2t : e₂ ∈ triEdges t) :
    ∃ ch : StepChunk,
      ch.lhs = [crossingPairSym a b e₁ e₂] ∧
      ch.rhs = crossingInteriorSyms a b
        (e₁ :: crossingSeqBetween T' a b (edgeCrossParam a b e₁) (edgeCrossParam a b e₂) ++
          [e₂]) := by
  obtain ⟨u₁, v₁, he1, hu1S, hv1S, huv1, hu1_pos, hv1_neg, h1a, h1b⟩ :=
    crossing_signed_endpoints hgp ha hb hab h1
  obtain ⟨u₂, v₂, he2, hu2S, hv2S, huv2, hu2_pos, hv2_neg, h2a, h2b⟩ :=
    crossing_signed_endpoints hgp ha hb hab h2
  have hne12 : e₁ ≠ e₂ := fun h ↦ lt_irrefl _ (h ▸ hlt)
  have hcov := sleeve_tri_covers_interval hgp ha hb hab h1 h2 h1t h2t hlt
  obtain ⟨hu1_t, hv1_t, _⟩ := mk_mem_triEdges_iff.mp (he1 ▸ h1t)
  obtain ⟨hu2_t, hv2_t, _⟩ := mk_mem_triEdges_iff.mp (he2 ▸ h2t)
  obtain ⟨w, hwu1, hwv1, ht_eq⟩ := T.exists_third_vertex ht hu1_t hv1_t huv1
  have hu2_in : u₂ ∈ ({u₁, v₁, w} : Finset _) := ht_eq ▸ hu2_t
  have hv2_in : v₂ ∈ ({u₁, v₁, w} : Finset _) := ht_eq ▸ hv2_t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_in hv2_in
  have hcases : (v₁ = v₂ ∧ u₁ ≠ u₂ ∧ t = {u₁, u₂, v₁}) ∨
      (u₁ = u₂ ∧ v₁ ≠ v₂ ∧ t = {u₁, v₁, v₂}) := by
    rcases hu2_in with rfl | h | rfl
    · rcases hv2_in with h' | rfl | rfl
      · rw [h'] at hv2_neg; linarith
      · exact absurd (he1.trans he2.symm) hne12
      · exact Or.inr ⟨rfl, hwv1.symm, ht_eq⟩
    · rw [h] at hu2_pos; linarith
    · rcases hv2_in with h' | rfl | h'
      · rw [h'] at hv2_neg; linarith
      · exact Or.inl ⟨rfl, hwu1.symm, by
          rw [ht_eq]; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
      · exact absurd h'.symm huv2
  rcases hcases with ⟨rfl, hu12, ht_eq'⟩ | ⟨rfl, hv12, ht_eq'⟩
  · have ht_tri : ({u₁, u₂, v₁} : Finset _) ∈ T.tris := ht_eq' ▸ ht
    have hsym : crossingPairSym a b e₁ e₂ = .up := by
      rw [he1, he2]; exact crossingPairSym_eq_up hv1_neg
    by_cases hu12_in : s(u₁, u₂) ∈ T'.edges
    · have ht' : ({u₁, u₂, v₁} : Finset _) ∈ T'.tris :=
        PlanarTriangulation.mem_tris_of_edges_subset hgp ht_tri hu12_in (he2 ▸ h2_kept)
          (Sym2.eq_swap ▸ (he1 ▸ h1_kept))
      have hnil : crossingSeqBetween T' a b (edgeCrossParam a b e₁) (edgeCrossParam a b e₂) =
          [] := by
        apply crossingSeqBetween_eq_nil
        intro e he ⟨hgt, hlt'⟩
        have he_tri : e ∈ triEdges ({u₁, u₂, v₁} : Finset _) := by
          rcases mem_triEdges_of_crossParam_in_covered_interval hgp ha hb hab ht' ht'
            (fun θ h1' h2' ↦ Or.inl (by rw [← ht_eq']; exact hcov θ h1'.le h2'.le)) he
            hgt hlt' with h | h <;> exact h
        rcases triEdges_triple_mem he_tri with rfl | rfl | rfl
        · exact not_crossing_of_same_side hgp ha hb hab (by nlinarith) he
        · rw [he2] at hlt'; exact lt_irrefl _ hlt'
        · rw [he1, Sym2.eq_swap] at hgt; exact lt_irrefl _ hgt
      refine ⟨.stay .up, by simp [hsym], ?_⟩
      rw [hnil]; simp [hsym]
    · obtain ⟨z, hz_tri, hsc_vz, hvz_in, ht1', ht2'⟩ :=
        hpf.other_tri_of_removed hgp ht_tri hu12_in
      have hzS : z ∈ S := T.subset_pts _ hz_tri (by simp)
      obtain ⟨_, hcr_vz, hgt_vz, hlt_vz⟩ :=
        rev_merge_up_crossing hgp ha hb hu1S hu2S hv1S hzS hab hu12 hu1_pos hu2_pos hv1_neg
          h1a h1b h2a h2b (by simpa [he1, he2] using hlt) hsc_vz
      have hcr_vz_mem : s(v₁, z) ∈ T'.crossingEdges s(a, b) :=
        T'.mem_crossingEdges_iff.mpr ⟨hvz_in, (edgeCrosses_mk ..).mpr hcr_vz⟩
      have hvz_ne : v₁ ≠ z := by rintro rfl; linarith [hcr_vz]
      have hcov' : ∀ θ : ℝ, edgeCrossParam a b e₁ < θ → θ < edgeCrossParam a b e₂ →
          (1 - θ) • a + θ • b ∈ convexHull ℝ (({v₁, z, u₁} : Finset _) : Set _) ∪
            convexHull ℝ (({v₁, z, u₂} : Finset _) : Set _) := by
        intro θ h1' h2'
        have hm : (1 - θ) • a + θ • b ∈ convexHull ℝ ({u₁, u₂, v₁} : Set _) := by
          have := hcov θ h1'.le h2'.le; rw [ht_eq'] at this; simpa using this
        obtain ⟨q1, q2⟩ := (segmentsCross_iff_orient hgp hu1S hu2S hv1S hzS hu12 hvz_ne).mp hsc_vz
        have hun : (1 - θ) • a + θ • b ∈
            convexHull ℝ ({v₁, z, u₁} : Set _) ∪ convexHull ℝ ({v₁, z, u₂} : Set _) := by
          rw [← convexQuad_union_eq q1 q2]; exact Or.inl hm
        simpa using hun
      have hsing : crossingSeqBetween T' a b (edgeCrossParam a b e₁) (edgeCrossParam a b e₂) =
          [s(v₁, z)] := by
        apply crossingSeqBetween_eq_singleton hcr_vz_mem (he1 ▸ hgt_vz) (he2 ▸ hlt_vz)
        intro e he hgt hlt'
        rcases mem_triEdges_of_crossParam_in_covered_interval hgp ha hb hab ht1' ht2' hcov' he
          hgt hlt' with h1' | h2'
        · rcases triEdges_triple_mem h1' with rfl | rfl | rfl
          · rfl
          · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by nlinarith))
          · rw [he1] at hgt; exact absurd hgt (lt_irrefl _)
        · rcases triEdges_triple_mem h2' with rfl | rfl | rfl
          · rfl
          · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by nlinarith))
          · rw [he2] at hlt'; exact absurd hlt' (lt_irrefl _)
      refine ⟨.rule .revMergeUp, by change [CrossingSym.up] = _; rw [hsym], ?_⟩
      rw [hsing, he1, he2]
      change [CrossingSym.up, CrossingSym.up] = _
      simp only [List.cons_append, List.nil_append,
        crossingInteriorSyms_cons_cons, crossingInteriorSyms_singleton]
      rw [Sym2.eq_swap (a := v₁) (b := z), crossingPairSym_eq_up hv1_neg,
        crossingPairSym_eq_up hv1_neg]
  · have ht_tri : ({u₁, v₁, v₂} : Finset _) ∈ T.tris := ht_eq' ▸ ht
    have hsym : crossingPairSym a b e₁ e₂ = .down := by
      rw [he1, he2]; exact crossingPairSym_eq_down hu1_pos hv1_neg hv2_neg hv12
    by_cases hv12_in : s(v₁, v₂) ∈ T'.edges
    · have ht' : ({u₁, v₁, v₂} : Finset _) ∈ T'.tris :=
        PlanarTriangulation.mem_tris_of_edges_subset hgp ht_tri (he1 ▸ h1_kept) hv12_in
          (Sym2.eq_swap ▸ (he2 ▸ h2_kept))
      have hnil : crossingSeqBetween T' a b (edgeCrossParam a b e₁) (edgeCrossParam a b e₂) =
          [] := by
        apply crossingSeqBetween_eq_nil
        intro e he ⟨hgt, hlt'⟩
        have he_tri : e ∈ triEdges ({u₁, v₁, v₂} : Finset _) := by
          rcases mem_triEdges_of_crossParam_in_covered_interval hgp ha hb hab ht' ht'
            (fun θ h1' h2' ↦ Or.inl (by rw [← ht_eq']; exact hcov θ h1'.le h2'.le)) he
            hgt hlt' with h | h <;> exact h
        rcases triEdges_triple_mem he_tri with rfl | rfl | rfl
        · rw [he1] at hgt; exact lt_irrefl _ hgt
        · exact not_crossing_of_same_side hgp ha hb hab (by nlinarith) he
        · rw [he2, Sym2.eq_swap] at hlt'; exact lt_irrefl _ hlt'
      refine ⟨.stay .down, by simp [hsym], ?_⟩
      rw [hnil]; simp [hsym]
    · have ht_vvu : ({v₁, v₂, u₁} : Finset _) ∈ T.tris := by
        have hfeq : ({v₁, v₂, u₁} : Finset _) = {u₁, v₁, v₂} := by
          rw [Finset.pair_comm v₂ u₁, Finset.insert_comm v₁ u₁]
        rwa [hfeq]
      obtain ⟨z, hz_tri, hsc_uz, huz_in, ht1', ht2'⟩ :=
        hpf.other_tri_of_removed hgp ht_vvu hv12_in
      have hzS : z ∈ S := T.subset_pts _ hz_tri (by simp)
      obtain ⟨hz_neg, hcr_uz, hgt_uz, hlt_uz⟩ :=
        rev_merge_down_crossing hgp ha hb hu1S hv1S hv2S hzS hab hv12 hu1_pos hv1_neg hv2_neg
          h1a h1b h2a h2b (by simpa [he1, he2] using hlt) hsc_uz
      have hcr_uz_mem : s(u₁, z) ∈ T'.crossingEdges s(a, b) :=
        T'.mem_crossingEdges_iff.mpr ⟨huz_in, (edgeCrosses_mk ..).mpr hcr_uz⟩
      have huz_ne : u₁ ≠ z := by rintro rfl; linarith
      have hcov' : ∀ θ : ℝ, edgeCrossParam a b e₁ < θ → θ < edgeCrossParam a b e₂ →
          (1 - θ) • a + θ • b ∈ convexHull ℝ (({u₁, z, v₁} : Finset _) : Set _) ∪
            convexHull ℝ (({u₁, z, v₂} : Finset _) : Set _) := by
        intro θ h1' h2'
        have hm : (1 - θ) • a + θ • b ∈ convexHull ℝ ({v₁, v₂, u₁} : Set _) := by
          have hset : ({v₁, v₂, u₁} : Set (EuclideanSpace ℝ (Fin 2))) = {u₁, v₁, v₂} := by
            rw [Set.pair_comm v₂ u₁, Set.insert_comm v₁ u₁]
          rw [hset]
          have := hcov θ h1'.le h2'.le; rw [ht_eq'] at this
          simpa using this
        obtain ⟨q1, q2⟩ := (segmentsCross_iff_orient hgp hv1S hv2S hu1S hzS hv12 huz_ne).mp hsc_uz
        have hun : (1 - θ) • a + θ • b ∈
            convexHull ℝ ({u₁, z, v₁} : Set _) ∪ convexHull ℝ ({u₁, z, v₂} : Set _) := by
          rw [← convexQuad_union_eq q1 q2]; exact Or.inl hm
        simpa using hun
      have hsing : crossingSeqBetween T' a b (edgeCrossParam a b e₁) (edgeCrossParam a b e₂) =
          [s(u₁, z)] := by
        apply crossingSeqBetween_eq_singleton hcr_uz_mem (he1 ▸ hgt_uz) (he2 ▸ hlt_uz)
        intro e he hgt hlt'
        rcases mem_triEdges_of_crossParam_in_covered_interval hgp ha hb hab ht1' ht2' hcov' he
          hgt hlt' with h1' | h2'
        · rcases triEdges_triple_mem h1' with rfl | rfl | rfl
          · rfl
          · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by nlinarith))
          · rw [he1, Sym2.eq_swap] at hgt; exact absurd hgt (lt_irrefl _)
        · rcases triEdges_triple_mem h2' with rfl | rfl | rfl
          · rfl
          · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by nlinarith))
          · rw [he2, Sym2.eq_swap] at hlt'; exact absurd hlt' (lt_irrefl _)
      have hv1z : v₁ ≠ z := by rintro rfl; have := T.orient_ne_zero_of_mem_tris hz_tri; simp at this
      have hzv2 : z ≠ v₂ := by rintro rfl; have := T.orient_ne_zero_of_mem_tris hz_tri; simp at this
      refine ⟨.rule .revMergeDown, by change [CrossingSym.down] = _; rw [hsym], ?_⟩
      rw [hsing, he1, he2]
      change [CrossingSym.down, CrossingSym.down] = _
      simp only [List.cons_append, List.nil_append,
        crossingInteriorSyms_cons_cons, crossingInteriorSyms_singleton]
      rw [crossingPairSym_eq_down hu1_pos hv1_neg hz_neg hv1z,
        crossingPairSym_eq_down hu1_pos hz_neg hv2_neg hzv2]

/-- Middle Gap Type 1: `e₁` and `e₂` are kept in `T'`, with a single removed crossing edge `e_mid`
between them. Emits `mergeUp`, `mergeDown`, `swapUpDown`, or `swapDownUp`. -/
private lemma middle_gap_one {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {e₁ e_mid e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h1 : e₁ ∈ T.crossingEdges s(a, b))
    (hm : e_mid ∈ T.crossingEdges s(a, b))
    (h2 : e₂ ∈ T.crossingEdges s(a, b))
    (hm_rem : e_mid ∉ T'.edges)
    (hlt1 : edgeCrossParam a b e₁ < edgeCrossParam a b e_mid)
    (hlt2 : edgeCrossParam a b e_mid < edgeCrossParam a b e₂)
    {t₁ t₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (ht₁ : t₁ ∈ T.tris) (ht₂ : t₂ ∈ T.tris)
    (h1t₁ : e₁ ∈ triEdges t₁) (hmt₁ : e_mid ∈ triEdges t₁)
    (hmt₂ : e_mid ∈ triEdges t₂) (h2t₂ : e₂ ∈ triEdges t₂) :
    ∃ ch : StepChunk,
      ch.lhs = [crossingPairSym a b e₁ e_mid, crossingPairSym a b e_mid e₂] ∧
      ch.rhs = crossingInteriorSyms a b
        (e₁ :: crossingSeqBetween T' a b (edgeCrossParam a b e₁) (edgeCrossParam a b e₂) ++
          [e₂]) := by
  obtain ⟨u, v, hem, huS, hvS, huv, hu_pos, hv_neg, hma, hmb⟩ :=
    crossing_signed_endpoints hgp ha hb hab hm
  have huv_rem : s(u, v) ∉ T'.edges := hem ▸ hm_rem
  obtain ⟨hu_t1, hv_t1, _⟩ := mk_mem_triEdges_iff.mp (hem ▸ hmt₁)
  obtain ⟨hu_t2, hv_t2, _⟩ := mk_mem_triEdges_iff.mp (hem ▸ hmt₂)
  obtain ⟨w₁, hw1u, hw1v, ht1_eq⟩ := T.exists_third_vertex ht₁ hu_t1 hv_t1 huv
  obtain ⟨w₂, hw2u, hw2v, ht2_eq⟩ := T.exists_third_vertex ht₂ hu_t2 hv_t2 huv
  have ht1' : ({u, v, w₁} : Finset _) ∈ T.tris := ht1_eq ▸ ht₁
  have ht2' : ({u, v, w₂} : Finset _) ∈ T.tris := ht2_eq ▸ ht₂
  have hw1S : w₁ ∈ S := T.subset_pts _ ht1' (by simp)
  have hw2S : w₂ ∈ S := T.subset_pts _ ht2' (by simp)
  have hclassify : ∀ {w : EuclideanSpace ℝ (Fin 2)} {e : Sym2 (EuclideanSpace ℝ (Fin 2))},
      w ∈ S → w ≠ u → w ≠ v →
      e ∈ T.crossingEdges s(a, b) → e ∈ triEdges ({u, v, w} : Finset _) → e ≠ s(u, v) →
      (e = s(w, v) ∧ 0 < orient a b w) ∨ (e = s(u, w) ∧ orient a b w < 0) := by
    intro w e hwS hwu hwv he het hne
    rcases triEdges_triple_mem het with rfl | rfl | rfl
    · exact absurd rfl hne
    · obtain ⟨_, he_cr⟩ := T.mem_crossingEdges_iff.mp he
      obtain ⟨hs, _⟩ := (segmentsCross_iff_orient hgp ha hb hvS hwS hab hwv.symm).mp
        ((edgeCrosses_mk ..).mp he_cr)
      exact Or.inl ⟨Sym2.eq_swap, pos_of_mul_neg_right hs hv_neg.le⟩
    · obtain ⟨_, he_cr⟩ := T.mem_crossingEdges_iff.mp he
      obtain ⟨hs, _⟩ := (segmentsCross_iff_orient hgp ha hb hwS huS hab hwu).mp
        ((edgeCrosses_mk ..).mp he_cr)
      exact Or.inr ⟨Sym2.eq_swap, neg_of_mul_neg_left hs hu_pos.le⟩
  have hne1m : e₁ ≠ s(u, v) := fun h ↦ lt_irrefl _ (by rwa [h, ← hem] at hlt1)
  have hne2m : e₂ ≠ s(u, v) := fun h ↦ lt_irrefl _ (by rwa [h, ← hem] at hlt2)
  have hcls1 := hclassify hw1S hw1u hw1v h1 (ht1_eq ▸ h1t₁) hne1m
  have hcls2 := hclassify hw2S hw2u hw2v h2 (ht2_eq ▸ h2t₂) hne2m
  have hw12 : w₁ ≠ w₂ := by
    intro heqw; subst heqw
    have hne12 : e₁ ≠ e₂ := fun h ↦ lt_irrefl _ (h ▸ hlt1.trans hlt2)
    rcases hcls1 with ⟨h1e, hp1⟩ | ⟨h1e, hn1⟩ <;> rcases hcls2 with ⟨h2e, hp2⟩ | ⟨h2e, hn2⟩
    · exact hne12 (h1e.trans h2e.symm)
    · linarith
    · linarith
    · exact hne12 (h1e.trans h2e.symm)
  obtain ⟨hsc_w, hw12_in, ht_wu, ht_wv⟩ :=
    hpf.quad_of_two_tris_removed hgp ht1' ht2' hw12 huv_rem
  have hcov' : ∀ θ : ℝ, edgeCrossParam a b e₁ < θ → θ < edgeCrossParam a b e₂ →
      (1 - θ) • a + θ • b ∈ convexHull ℝ (({w₁, w₂, u} : Finset _) : Set _) ∪
        convexHull ℝ (({w₁, w₂, v} : Finset _) : Set _) := by
    intro θ hθ1 hθ2
    have hm_union : (1 - θ) • a + θ • b ∈
        convexHull ℝ ({u, v, w₁} : Set _) ∪ convexHull ℝ ({u, v, w₂} : Set _) := by
      by_cases hle : θ ≤ edgeCrossParam a b e_mid
      · left
        have := sleeve_tri_covers_interval hgp ha hb hab h1 hm h1t₁ hmt₁ hlt1 θ hθ1.le hle
        rw [ht1_eq] at this; simpa using this
      · right
        have := sleeve_tri_covers_interval hgp ha hb hab hm h2 hmt₂ h2t₂ hlt2
          θ (le_of_not_ge hle) hθ2.le
        rw [ht2_eq] at this; simpa using this
    obtain ⟨q1, q2⟩ := (segmentsCross_iff_orient hgp huS hvS hw1S hw2S huv hw12).mp hsc_w
    rw [convexQuad_union_eq q1 q2] at hm_union
    simpa using hm_union
  have honly_w12 : ∀ e ∈ T'.crossingEdges s(a, b),
      edgeCrossParam a b e₁ < edgeCrossParam a b e →
      edgeCrossParam a b e < edgeCrossParam a b e₂ → e = s(w₁, w₂) := by
    intro e he hgt hlt'
    rcases mem_triEdges_of_crossParam_in_covered_interval hgp ha hb hab ht_wu ht_wv hcov' he
      hgt hlt' with h_u | h_v
    · rcases triEdges_triple_mem h_u with rfl | rfl | rfl
      · rfl
      · rcases hcls2 with ⟨_, hw2_pos⟩ | ⟨he2_eq, _⟩
        · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by nlinarith))
        · rw [he2_eq, Sym2.eq_swap] at hlt'; exact absurd hlt' (lt_irrefl _)
      · rcases hcls1 with ⟨_, hw1_pos⟩ | ⟨he1_eq, _⟩
        · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by nlinarith))
        · rw [he1_eq] at hgt; exact absurd hgt (lt_irrefl _)
    · rcases triEdges_triple_mem h_v with rfl | rfl | rfl
      · rfl
      · rcases hcls2 with ⟨he2_eq, _⟩ | ⟨_, hw2_neg⟩
        · rw [he2_eq] at hlt'; exact absurd hlt' (lt_irrefl _)
        · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by nlinarith))
      · rcases hcls1 with ⟨he1_eq, _⟩ | ⟨_, hw1_neg⟩
        · rw [he1_eq, Sym2.eq_swap] at hgt; exact absurd hgt (lt_irrefl _)
        · exact absurd he (not_crossing_of_same_side hgp ha hb hab (by nlinarith))
  rcases hcls1 with ⟨he1_eq, hw1_pos⟩ | ⟨he1_eq, hw1_neg⟩ <;>
    rcases hcls2 with ⟨he2_eq, hw2_pos⟩ | ⟨he2_eq, hw2_neg⟩
  · have hnil : crossingSeqBetween T' a b (edgeCrossParam a b e₁) (edgeCrossParam a b e₂) =
        [] := by
      apply crossingSeqBetween_eq_nil
      intro e he ⟨hgt, hlt'⟩
      rw [honly_w12 e he hgt hlt'] at he
      exact not_crossing_of_same_side hgp ha hb hab (by nlinarith) he
    refine ⟨.rule .mergeUp, ?_, ?_⟩
    · change [CrossingSym.up, CrossingSym.up] = _
      rw [he1_eq, hem, he2_eq, crossingPairSym_eq_up hv_neg, crossingPairSym_eq_up hv_neg]
    · rw [hnil, he1_eq, he2_eq]
      change [CrossingSym.up] = _
      simp only [List.cons_append, List.nil_append,
        crossingInteriorSyms_cons_cons, crossingInteriorSyms_singleton,
        crossingPairSym_eq_up hv_neg]
  · have h1ab : orient w₁ v a < 0 ∧ 0 < orient w₁ v b := by
      obtain ⟨u', v', heq', _, _, _, hu'p, _, ha'n, hb'p⟩ :=
        crossing_signed_endpoints hgp ha hb hab h1
      rw [he1_eq] at heq'
      rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha'n, hb'p⟩
      · linarith
    have h2ab : orient u w₂ a < 0 ∧ 0 < orient u w₂ b := by
      obtain ⟨u', v', heq', _, _, _, hu'p, _, ha'n, hb'p⟩ :=
        crossing_signed_endpoints hgp ha hb hab h2
      rw [he2_eq] at heq'
      rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha'n, hb'p⟩
      · linarith
    obtain ⟨hcr_w, hgt_w, hlt_w⟩ := swap_up_down_crossing hgp ha hb hw1S hw2S hab hu_pos hv_neg
      hw1_pos hw2_neg h1ab.1 h1ab.2 hma hmb h2ab.1 h2ab.2
      (by simpa [he1_eq, hem] using hlt1) (by simpa [hem, he2_eq] using hlt2) hsc_w
    have hcr_w_mem : s(w₁, w₂) ∈ T'.crossingEdges s(a, b) :=
      T'.mem_crossingEdges_iff.mpr ⟨hw12_in, (edgeCrosses_mk ..).mpr hcr_w⟩
    have hsing : crossingSeqBetween T' a b (edgeCrossParam a b e₁) (edgeCrossParam a b e₂) =
        [s(w₁, w₂)] :=
      crossingSeqBetween_eq_singleton hcr_w_mem (he1_eq ▸ hgt_w) (he2_eq ▸ hlt_w) honly_w12
    refine ⟨.rule .swapUpDown, ?_, ?_⟩
    · change [CrossingSym.up, CrossingSym.down] = _
      rw [he1_eq, hem, he2_eq, crossingPairSym_eq_up hv_neg,
        crossingPairSym_eq_down hu_pos hv_neg hw2_neg hw2v.symm]
    · rw [hsing, he1_eq, he2_eq]
      change [CrossingSym.down, CrossingSym.up] = _
      simp only [List.cons_append, List.nil_append,
        crossingInteriorSyms_cons_cons, crossingInteriorSyms_singleton]
      rw [crossingPairSym_eq_down hw1_pos hv_neg hw2_neg hw2v.symm,
        crossingPairSym_eq_up hw2_neg]
  · have h1ab : orient u w₁ a < 0 ∧ 0 < orient u w₁ b := by
      obtain ⟨u', v', heq', _, _, _, hu'p, _, ha'n, hb'p⟩ :=
        crossing_signed_endpoints hgp ha hb hab h1
      rw [he1_eq] at heq'
      rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha'n, hb'p⟩
      · linarith
    have h2ab : orient w₂ v a < 0 ∧ 0 < orient w₂ v b := by
      obtain ⟨u', v', heq', _, _, _, hu'p, _, ha'n, hb'p⟩ :=
        crossing_signed_endpoints hgp ha hb hab h2
      rw [he2_eq] at heq'
      rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha'n, hb'p⟩
      · linarith
    obtain ⟨hcr_w, hgt_w, hlt_w⟩ := swap_down_up_crossing hgp ha hb hw1S hw2S hab hu_pos hv_neg
      hw1_neg hw2_pos h1ab.1 h1ab.2 hma hmb h2ab.1 h2ab.2
      (by simpa [he1_eq, hem] using hlt1) (by simpa [hem, he2_eq] using hlt2) hsc_w
    have hcr_w_mem : s(w₁, w₂) ∈ T'.crossingEdges s(a, b) :=
      T'.mem_crossingEdges_iff.mpr ⟨hw12_in, (edgeCrosses_mk ..).mpr hcr_w⟩
    have hsing : crossingSeqBetween T' a b (edgeCrossParam a b e₁) (edgeCrossParam a b e₂) =
        [s(w₁, w₂)] :=
      crossingSeqBetween_eq_singleton hcr_w_mem (he1_eq ▸ hgt_w) (he2_eq ▸ hlt_w) honly_w12
    refine ⟨.rule .swapDownUp, ?_, ?_⟩
    · change [CrossingSym.down, CrossingSym.up] = _
      rw [he1_eq, hem, he2_eq, crossingPairSym_eq_down hu_pos hw1_neg hv_neg hw1v,
        crossingPairSym_eq_up hv_neg]
    · rw [hsing, he1_eq, he2_eq]
      change [CrossingSym.up, CrossingSym.down] = _
      simp only [List.cons_append, List.nil_append,
        crossingInteriorSyms_cons_cons, crossingInteriorSyms_singleton]
      rw [Sym2.eq_swap (a := w₁) (b := w₂), crossingPairSym_eq_up hw1_neg,
        crossingPairSym_eq_down hw2_pos hw1_neg hv_neg hw1v]
  · have hnil : crossingSeqBetween T' a b (edgeCrossParam a b e₁) (edgeCrossParam a b e₂) =
        [] := by
      apply crossingSeqBetween_eq_nil
      intro e he ⟨hgt, hlt'⟩
      rw [honly_w12 e he hgt hlt'] at he
      exact not_crossing_of_same_side hgp ha hb hab (by nlinarith) he
    refine ⟨.rule .mergeDown, ?_, ?_⟩
    · change [CrossingSym.down, CrossingSym.down] = _
      rw [he1_eq, hem, he2_eq, crossingPairSym_eq_down hu_pos hw1_neg hv_neg hw1v,
        crossingPairSym_eq_down hu_pos hv_neg hw2_neg hw2v.symm]
    · rw [hnil, he1_eq, he2_eq]
      change [CrossingSym.down] = _
      simp only [List.cons_append, List.nil_append,
        crossingInteriorSyms_cons_cons, crossingInteriorSyms_singleton,
        crossingPairSym_eq_down hu_pos hw1_neg hw2_neg hw12]

/-! ### Orientation Reversal Symmetry and Suffix Gap Lemmas -/

/-- Simple adjacent-pair chain predicate on lists. -/
private def AdjChain {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => R x y ∧ AdjChain R (y :: rest)

private lemma adjChain_append_right {α : Type*} {R : α → α → Prop}
    {L₁ L₂ : List α} (h : AdjChain R (L₁ ++ L₂)) : AdjChain R L₂ := by
  induction L₁ with
  | nil => exact h
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases L₂ with
      | nil => trivial
      | cons y ys => exact h.2
    | cons y ys => exact ih h.2

private lemma adjChain_of_getElem {α : Type*} {R : α → α → Prop} {L : List α}
    (h : ∀ i (hi : i + 1 < L.length), R (L[i]'(by omega)) (L[i + 1]'hi)) : AdjChain R L := by
  induction L with
  | nil => trivial
  | cons x rest ih =>
    cases rest with
    | nil => trivial
    | cons y ys =>
      refine ⟨h 0 (by simp), ih ?_⟩
      intro i hi
      exact h (i + 1) (by simpa using Nat.succ_lt_succ hi)

private lemma crossingSeq_swap {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    T.crossingSeq b a = (T.crossingSeq a b).reverse := by
  have hparam_swap : ∀ e ∈ T.crossingEdges s(a, b),
      edgeCrossParam b a e = 1 - edgeCrossParam a b e := by
    intro e he; rcases e with ⟨x, y⟩
    obtain ⟨he_in, he_cr⟩ := T.mem_crossingEdges_iff.mp he
    obtain ⟨hxS, hyS, hxy⟩ := T.endpoints_of_mem_edges he_in
    obtain ⟨_, h2⟩ :=
      (segmentsCross_iff_orient hgp ha hb hxS hyS hab hxy).mp ((edgeCrosses_mk ..).mp he_cr)
    have hden : orient x y a - orient x y b ≠ 0 := by
      intro h0; have := sub_eq_zero.mp h0; rw [this] at h2; nlinarith [sq_nonneg (orient x y b)]
    simp only [edgeCrossParam_mk]; exact crossParam_swap_left hden
  have hpw_ba := T.crossingSeq_pairwise_lt hgp hb ha hab.symm
  have hpw_rev : (T.crossingSeq a b).reverse.Pairwise
      (fun e₁ e₂ ↦ edgeCrossParam b a e₁ < edgeCrossParam b a e₂) := by
    rw [List.pairwise_reverse]
    have hpw_ab := T.crossingSeq_pairwise_lt hgp ha hb hab
    have hmem : ∀ e ∈ T.crossingSeq a b, e ∈ T.crossingEdges s(a, b) :=
      fun e he ↦ (T.mem_crossingSeq_iff).mp he
    have h2 : (T.crossingSeq a b).Pairwise
        (fun e₁ e₂ ↦ e₁ ∈ T.crossingEdges s(a, b) ∧ e₂ ∈ T.crossingEdges s(a, b)) :=
      List.pairwise_iff_forall_sublist.mpr fun {x y} hsub ↦
        ⟨hmem x (hsub.subset (by simp)), hmem y (hsub.subset (by simp))⟩
    exact (List.Pairwise.and hpw_ab h2).imp fun {x y} ⟨hlt, hx, hy⟩ ↦ by
      rw [hparam_swap x hx, hparam_swap y hy]; linarith
  apply list_eq_of_pairwise_crossParam hpw_ba hpw_rev
  intro e
  simp only [List.mem_reverse, T.mem_crossingSeq_iff, Sym2.eq_swap (a := b) (b := a)]

private def flipSym : CrossingSym → CrossingSym
  | .left => .right
  | .right => .left
  | .up => .down
  | .down => .up

private def flipRule : RewriteRule → RewriteRule
  | .extLeftDown => .extUpRight
  | .extLeftUp => .extDownRight
  | .extDownRight => .extLeftUp
  | .extUpRight => .extLeftDown
  | .mergeDown => .mergeUp
  | .mergeUp => .mergeDown
  | .swapUpDown => .swapUpDown
  | .swapDownUp => .swapDownUp
  | .finalInsert => .finalInsert
  | .revLeftDown => .revUpRight
  | .revLeftUp => .revDownRight
  | .revDownRight => .revLeftUp
  | .revUpRight => .revLeftDown
  | .revMergeDown => .revMergeUp
  | .revMergeUp => .revMergeDown

private def flipChunk : StepChunk → StepChunk
  | .stay c => .stay (flipSym c)
  | .rule r => .rule (flipRule r)

private lemma flipChunk_lhs (ch : StepChunk) :
    (flipChunk ch).lhs = (ch.lhs.map flipSym).reverse := by
  cases ch with
  | stay c => cases c <;> rfl
  | rule r => cases r <;> rfl

private lemma flipChunk_rhs (ch : StepChunk) :
    (flipChunk ch).rhs = (ch.rhs.map flipSym).reverse := by
  cases ch with
  | stay c => cases c <;> rfl
  | rule r => cases r <;> rfl

private lemma crossingPairSym_swap {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T : PlanarTriangulation S}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {e₁ e₂ : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (h1 : e₁ ∈ T.crossingEdges s(a, b)) (h2 : e₂ ∈ T.crossingEdges s(a, b))
    (hne : e₁ ≠ e₂) {t : Finset (EuclideanSpace ℝ (Fin 2))} (ht : t ∈ T.tris)
    (h1t : e₁ ∈ triEdges t) (h2t : e₂ ∈ triEdges t) :
    crossingPairSym b a e₂ e₁ = flipSym (crossingPairSym a b e₁ e₂) := by
  obtain ⟨u₁, v₁, he1, _, _, huv1, hu1_pos, hv1_neg, _, _⟩ :=
    crossing_signed_endpoints hgp ha hb hab h1
  obtain ⟨u₂, v₂, he2, _, _, huv2, hu2_pos, hv2_neg, _, _⟩ :=
    crossing_signed_endpoints hgp ha hb hab h2
  obtain ⟨hu1_t, hv1_t, _⟩ := mk_mem_triEdges_iff.mp (he1 ▸ h1t)
  obtain ⟨hu2_t, hv2_t, _⟩ := mk_mem_triEdges_iff.mp (he2 ▸ h2t)
  obtain ⟨w, hwu1, hwv1, ht_eq⟩ := T.exists_third_vertex ht hu1_t hv1_t huv1
  have hu2_in : u₂ ∈ ({u₁, v₁, w} : Finset _) := ht_eq ▸ hu2_t
  have hv2_in : v₂ ∈ ({u₁, v₁, w} : Finset _) := ht_eq ▸ hv2_t
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_in hv2_in
  have hba : ∀ p, orient b a p = -orient a b p := fun p ↦ orient_swap_12 a b p
  rcases hu2_in with hu2_1 | hu2_v | hu2_w
  · rcases hv2_in with hv2_u | hv2_1 | hv2_w
    · rw [hv2_u] at hv2_neg; linarith
    · rw [hu2_1, hv2_1] at he2; exact absurd (he1.trans he2.symm) hne
    · rw [he1, he2, hu2_1, hv2_w,
        crossingPairSym_eq_down hu1_pos hv1_neg (hv2_w ▸ hv2_neg) hwv1.symm]
      have := crossingPairSym_eq_up (a := b) (b := a) (u₁ := w) (u₂ := v₁) (v := u₁)
        (by rw [hba]; linarith)
      simpa [Sym2.eq_swap, flipSym] using this
  · rw [hu2_v] at hu2_pos; linarith
  · rcases hv2_in with hv2_u | hv2_1 | hv2_w
    · rw [hv2_u] at hv2_neg; linarith
    · rw [he1, he2, hu2_w, hv2_1, crossingPairSym_eq_up hv1_neg]
      have := crossingPairSym_eq_down (a := b) (b := a) (u := v₁) (v₁ := w) (v₂ := u₁)
        (by rw [hba]; linarith) (by rw [hba]; linarith [hu2_w ▸ hu2_pos])
        (by rw [hba]; linarith) hwu1
      simpa [Sym2.eq_swap, flipSym] using this
    · exact absurd (hu2_w.trans hv2_w.symm) huv2

private lemma crossingInteriorSyms_reverse_map {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {T : PlanarTriangulation S}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (L : List (Sym2 (EuclideanSpace ℝ (Fin 2))))
    (hsub : ∀ e ∈ L, e ∈ T.crossingEdges s(a, b))
    (hconsec : AdjChain
      (fun e₁ e₂ ↦ e₁ ≠ e₂ ∧ ∃ t ∈ T.tris, e₁ ∈ triEdges t ∧ e₂ ∈ triEdges t) L) :
    crossingInteriorSyms b a L.reverse = (crossingInteriorSyms a b L).reverse.map flipSym := by
  induction L with
  | nil => simp
  | cons e₁ rest ih =>
    cases rest with
    | nil => simp
    | cons e₂ tail =>
      have h1 : e₁ ∈ T.crossingEdges s(a, b) := hsub e₁ (by simp)
      have h2 : e₂ ∈ T.crossingEdges s(a, b) := hsub e₂ (by simp)
      obtain ⟨⟨hne, t, ht, h1t, h2t⟩, htail⟩ := hconsec
      have hih := ih (fun e he ↦ hsub e (List.mem_cons_of_mem _ he)) htail
      simp only [crossingInteriorSyms_cons_cons, List.reverse_cons, List.map_append,
        List.map_singleton]
      rw [List.append_assoc, List.singleton_append, crossingInteriorSyms_append_cons,
        ← List.reverse_cons, hih]
      simp only [crossingInteriorSyms_cons_cons, crossingInteriorSyms_singleton]
      congr 1
      rw [crossingPairSym_swap hgp ha hb hab h1 h2 hne ht h1t h2t]

private lemma crossingSeq_chain_share_tri {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    AdjChain (fun e₁ e₂ ↦ e₁ ≠ e₂ ∧ ∃ t ∈ T.tris, e₁ ∈ triEdges t ∧ e₂ ∈ triEdges t)
      (T.crossingSeq a b) := by
  have hpw := T.crossingSeq_pairwise_lt hgp ha hb hab
  apply adjChain_of_getElem
  intro i hi
  have hi0 : i < (T.crossingSeq a b).length := Nat.lt_of_succ_lt hi
  have h1 : (T.crossingSeq a b)[i]'hi0 ∈ T.crossingEdges s(a, b) :=
    (T.mem_crossingSeq_iff).mp (List.getElem_mem hi0)
  have h2 : (T.crossingSeq a b)[i + 1]'hi ∈ T.crossingEdges s(a, b) :=
    (T.mem_crossingSeq_iff).mp (List.getElem_mem hi)
  have hlt : edgeCrossParam a b ((T.crossingSeq a b)[i]'hi0) <
      edgeCrossParam a b ((T.crossingSeq a b)[i + 1]'hi) :=
    List.pairwise_iff_getElem.mp hpw i (i + 1) hi0 hi (by omega)
  have hgap : ∀ e ∈ T.crossingEdges s(a, b),
      ¬ (edgeCrossParam a b ((T.crossingSeq a b)[i]'hi0) < edgeCrossParam a b e ∧
        edgeCrossParam a b e < edgeCrossParam a b ((T.crossingSeq a b)[i + 1]'hi)) := by
    intro e he ⟨hgt, hlt'⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((T.mem_crossingSeq_iff).mpr he)
    by_cases hle : j ≤ i
    · rcases eq_or_lt_of_le hle with rfl | hlt''
      · exact lt_irrefl _ hgt
      · exact lt_asymm hgt (List.pairwise_iff_getElem.mp hpw j i hj hi0 hlt'')
    · have hge : i + 1 ≤ j := by omega
      rcases eq_or_lt_of_le hge with rfl | hlt''
      · exact lt_irrefl _ hlt'
      · exact lt_asymm hlt' (List.pairwise_iff_getElem.mp hpw (i + 1) j hi hj hlt'')
  refine ⟨fun h ↦ lt_irrefl _ (by rwa [h] at hlt),
    T.consecutive_crossing_share_tri hgp ha hb hab h1 h2 hlt hgap⟩

private lemma crossingSeqBetween_suffix_eq_reverse {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T' : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he : e ∈ T'.crossingEdges s(a, b)) :
    crossingSeqBetween T' a b (edgeCrossParam a b e) 1 =
      (crossingSeqBetween T' b a 0 (edgeCrossParam b a e)).reverse := by
  have hparam_swap : ∀ f ∈ T'.crossingEdges s(a, b),
      edgeCrossParam b a f = 1 - edgeCrossParam a b f := by
    intro f hf; rcases f with ⟨x, y⟩
    obtain ⟨hf_in, hf_cr⟩ := T'.mem_crossingEdges_iff.mp hf
    obtain ⟨hxS, hyS, hxy⟩ := T'.endpoints_of_mem_edges hf_in
    obtain ⟨_, h2⟩ :=
      (segmentsCross_iff_orient hgp ha hb hxS hyS hab hxy).mp ((edgeCrosses_mk ..).mp hf_cr)
    have hden : orient x y a - orient x y b ≠ 0 := by
      intro h0; have := sub_eq_zero.mp h0; rw [this] at h2; nlinarith [sq_nonneg (orient x y b)]
    simp only [edgeCrossParam_mk]; exact crossParam_swap_left hden
  have hpw_lhs : (crossingSeqBetween T' a b (edgeCrossParam a b e) 1).Pairwise
      (fun e₁ e₂ ↦ edgeCrossParam a b e₁ < edgeCrossParam a b e₂) := by
    have hpw := T'.crossingSeq_pairwise_lt hgp ha hb hab
    have hsplit := crossingSeqBetween_split_at hgp ha hb hab he (by
      rcases e with ⟨x, y⟩
      obtain ⟨h_in, h_cr⟩ := T'.mem_crossingEdges_iff.mp he
      obtain ⟨hxS, hyS, hxy⟩ := T'.endpoints_of_mem_edges h_in
      obtain ⟨h1', h2'⟩ :=
        (segmentsCross_iff_orient hgp ha hb hxS hyS hab hxy).mp ((edgeCrosses_mk ..).mp h_cr)
      simpa using (crossParam_mem_openSegment h1' h2').1)
    rw [crossingSeqBetween_zero_one hgp ha hb hab] at hsplit
    rw [hsplit, List.pairwise_append] at hpw
    exact (List.pairwise_cons.mp hpw.2.1).2
  have hpw_rhs : (crossingSeqBetween T' b a 0 (edgeCrossParam b a e)).reverse.Pairwise
      (fun e₁ e₂ ↦ edgeCrossParam a b e₁ < edgeCrossParam a b e₂) := by
    rw [List.pairwise_reverse]
    have he_ba : e ∈ T'.crossingEdges s(b, a) := by simpa only [Sym2.eq_swap] using he
    have he_ba_pos : 0 < edgeCrossParam b a e := by
      rcases e with ⟨x, y⟩
      obtain ⟨h_in, h_cr⟩ := T'.mem_crossingEdges_iff.mp he_ba
      obtain ⟨hxS, hyS, hxy⟩ := T'.endpoints_of_mem_edges h_in
      obtain ⟨h1', h2'⟩ :=
        (segmentsCross_iff_orient hgp hb ha hxS hyS hab.symm hxy).mp ((edgeCrosses_mk ..).mp h_cr)
      simpa using (crossParam_mem_openSegment h1' h2').1
    have hpw_ba := T'.crossingSeq_pairwise_lt hgp hb ha hab.symm
    have hsplit := crossingSeqBetween_split_at hgp hb ha hab.symm he_ba he_ba_pos
    rw [crossingSeqBetween_zero_one hgp hb ha hab.symm] at hsplit
    rw [hsplit, List.pairwise_append] at hpw_ba
    have hpw_pref := hpw_ba.1
    have hmem : ∀ f ∈ crossingSeqBetween T' b a 0 (edgeCrossParam b a e),
        f ∈ T'.crossingEdges s(a, b) := fun f hf ↦ by
      simpa only [Sym2.eq_swap] using (mem_crossingSeqBetween_iff.mp hf).1
    have h2 : (crossingSeqBetween T' b a 0 (edgeCrossParam b a e)).Pairwise
        (fun e₁ e₂ ↦ e₁ ∈ T'.crossingEdges s(a, b) ∧ e₂ ∈ T'.crossingEdges s(a, b)) :=
      List.pairwise_iff_forall_sublist.mpr fun {x y} hsub ↦
        ⟨hmem x (hsub.subset (by simp)), hmem y (hsub.subset (by simp))⟩
    exact (List.Pairwise.and hpw_pref h2).imp fun {x y} ⟨hlt, hx, hy⟩ ↦ by
      rw [hparam_swap x hx, hparam_swap y hy] at hlt; linarith
  apply list_eq_of_pairwise_crossParam hpw_lhs hpw_rhs
  intro f
  simp only [List.mem_reverse, mem_crossingSeqBetween_iff, Sym2.eq_swap (a := b) (b := a)]
  constructor
  · rintro ⟨hf, h1, h2⟩
    have hpf' := hparam_swap f hf
    have hpe' := hparam_swap e he
    exact ⟨hf, by linarith, by linarith⟩
  · rintro ⟨hf, h1, h2⟩
    have hpf' := hparam_swap f hf
    have hpe' := hparam_swap e he
    exact ⟨hf, by linarith, by linarith⟩

/-- Shared suffix reversal helper: relates `crossingInteriorSyms b a` on the reversed suffix back
to `crossingInteriorSyms a b`. -/
private lemma suffix_syms_reverse_cancel {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (T' : PlanarTriangulation S)
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {e : Sym2 (EuclideanSpace ℝ (Fin 2))} (he_T' : e ∈ T'.crossingEdges s(a, b)) :
    ((crossingInteriorSyms b a
        (crossingSeqBetween T' b a 0 (edgeCrossParam b a e) ++ [e])).map flipSym).reverse =
      crossingInteriorSyms a b (e :: crossingSeqBetween T' a b (edgeCrossParam a b e) 1) := by
  have hrev_btwn := crossingSeqBetween_suffix_eq_reverse T' hgp ha hb hab he_T'
  let S_ab := e :: crossingSeqBetween T' a b (edgeCrossParam a b e) 1
  have hS_rev : S_ab.reverse = crossingSeqBetween T' b a 0 (edgeCrossParam b a e) ++ [e] := by
    simp [S_ab, hrev_btwn]
  have hS_sub : ∀ f ∈ S_ab, f ∈ T'.crossingEdges s(a, b) := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact he_T'
    · exact (mem_crossingSeqBetween_iff.mp hf').1
  have he_pos : 0 < edgeCrossParam a b e := by
    rcases e with ⟨x, y⟩
    obtain ⟨h_in, h_cr⟩ := T'.mem_crossingEdges_iff.mp he_T'
    obtain ⟨hxS, hyS, hxy⟩ := T'.endpoints_of_mem_edges h_in
    obtain ⟨h1', h2'⟩ :=
      (segmentsCross_iff_orient hgp ha hb hxS hyS hab hxy).mp ((edgeCrosses_mk ..).mp h_cr)
    simpa using (crossParam_mem_openSegment h1' h2').1
  have hS_chain : AdjChain
      (fun e₁ e₂ ↦ e₁ ≠ e₂ ∧ ∃ t ∈ T'.tris, e₁ ∈ triEdges t ∧ e₂ ∈ triEdges t) S_ab := by
    have hsplit := crossingSeqBetween_split_at hgp ha hb hab he_T' he_pos
    rw [crossingSeqBetween_zero_one hgp ha hb hab] at hsplit
    have hfull := crossingSeq_chain_share_tri T' hgp ha hb hab
    rw [hsplit] at hfull
    exact adjChain_append_right hfull
  have hsym_rev := crossingInteriorSyms_reverse_map hgp ha hb hab S_ab hS_sub hS_chain
  rw [hS_rev] at hsym_rev
  rw [hsym_rev, List.map_map]
  have hflip2 : flipSym ∘ flipSym = id := by funext c; cases c <;> rfl
  rw [hflip2, List.map_id, List.reverse_reverse]

private lemma suffix_gap_zero {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hnot : s(a, b) ∉ T.edges)
    {init : List (Sym2 (EuclideanSpace ℝ (Fin 2)))} {e_last : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (hL : T.crossingSeq a b = init ++ [e_last]) (hkept : e_last ∈ T'.edges) :
    ∃ ch : StepChunk,
      ch.lhs = [.right] ∧
      ch.rhs = crossingInteriorSyms a b
          (e_last :: crossingSeqBetween T' a b (edgeCrossParam a b e_last) 1) ++ [.right] := by
  have hnot_ba : s(b, a) ∉ T.edges := by rwa [Sym2.eq_swap]
  obtain ⟨e₀, rest, u, v, hL_ba, he₀_eq, hu_pos, hv_neg, ht0, hcov0⟩ :=
    T.exists_first_sleeve_tri hgp hb ha hab.symm hnot_ba
  have he₀_last : e₀ = e_last := by
    have hrev := crossingSeq_swap T hgp ha hb hab
    rw [hL, List.reverse_append, List.reverse_singleton, List.singleton_append, hL_ba] at hrev
    exact (List.cons.inj hrev).1
  subst he₀_last
  have huv_cr_ba : s(u, v) ∈ T.crossingEdges s(b, a) :=
    he₀_eq ▸ (T.mem_crossingSeq_iff).mp (by simp [hL_ba])
  obtain ⟨ch_ba, hlhs, hrhs⟩ := prefix_gap_zero hgp hpf hb ha hab.symm hu_pos hv_neg ht0
    (he₀_eq ▸ hcov0) huv_cr_ba (he₀_eq ▸ hkept)
  refine ⟨flipChunk ch_ba, by rw [flipChunk_lhs, hlhs]; rfl, ?_⟩
  rw [flipChunk_rhs, hrhs, ← he₀_eq]
  simp only [List.map_cons, List.reverse_cons, flipSym]
  congr 1
  have he₀_T' : e₀ ∈ T'.crossingEdges s(a, b) :=
    T'.mem_crossingEdges_iff.mpr ⟨hkept,
      (T.mem_crossingEdges_iff.mp ((T.mem_crossingSeq_iff).mp (by rw [hL]; simp))).2⟩
  exact suffix_syms_reverse_cancel T' hgp ha hb hab he₀_T'

private lemma suffix_gap_one {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hnot : s(a, b) ∉ T.edges)
    {init : List (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    {e_prev e_last : Sym2 (EuclideanSpace ℝ (Fin 2))}
    (hL : T.crossingSeq a b = init ++ [e_prev, e_last])
    (hprev_kept : e_prev ∈ T'.edges) (hlast_rem : e_last ∉ T'.edges) :
    ∃ ch : StepChunk,
      ch.lhs = [crossingPairSym a b e_prev e_last, .right] ∧
      ch.rhs = crossingInteriorSyms a b
          (e_prev :: crossingSeqBetween T' a b (edgeCrossParam a b e_prev) 1) ++ [.right] := by
  have hnot_ba : s(b, a) ∉ T.edges := by rwa [Sym2.eq_swap]
  obtain ⟨e₀, rest, u, v, hL_ba, he₀_eq, hu_pos, hv_neg, ht0, hcov0⟩ :=
    T.exists_first_sleeve_tri hgp hb ha hab.symm hnot_ba
  have hrev := crossingSeq_swap T hgp ha hb hab
  rw [hL, List.reverse_append, List.reverse_cons, List.reverse_singleton,
    List.singleton_append, List.cons_append, List.singleton_append, hL_ba] at hrev
  obtain ⟨he₀_last, hrest_eq⟩ := List.cons.inj hrev
  subst he₀_last
  have hprev_cr_ba : e_prev ∈ T.crossingEdges s(b, a) :=
    (T.mem_crossingSeq_iff).mp (by rw [hL_ba, hrest_eq]; simp)
  have hlast_cr_ba : s(u, v) ∈ T.crossingEdges s(b, a) :=
    he₀_eq ▸ (T.mem_crossingSeq_iff).mp (by simp [hL_ba])
  have hlt_ba : edgeCrossParam b a s(u, v) < edgeCrossParam b a e_prev := by
    have hpw := T.crossingSeq_pairwise_lt hgp hb ha hab.symm
    rw [hL_ba, hrest_eq, List.pairwise_cons] at hpw
    exact he₀_eq ▸ hpw.1 e_prev (by simp)
  have hch_ba := crossingSeq_chain_share_tri T hgp hb ha hab.symm
  rw [hL_ba, hrest_eq] at hch_ba
  obtain ⟨hne_ba, t₁, ht₁, h0t₁, h1t₁⟩ := hch_ba.1
  obtain ⟨ch_ba, hlhs, hrhs⟩ := prefix_gap_one hgp hpf hb ha hab.symm hu_pos hv_neg ht0
    (he₀_eq ▸ hcov0) hlast_cr_ba (he₀_eq ▸ hlast_rem) hprev_cr_ba hlt_ba ht₁ (he₀_eq ▸ h0t₁) h1t₁
  refine ⟨flipChunk ch_ba, ?_, ?_⟩
  · rw [flipChunk_lhs, hlhs, ← he₀_eq]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, flipSym]
    congr 1
    have hprev_ab : e_prev ∈ T.crossingEdges s(a, b) := by
      simpa only [Sym2.eq_swap] using hprev_cr_ba
    have hlast_ab : e₀ ∈ T.crossingEdges s(a, b) := by
      rw [he₀_eq]; simpa only [Sym2.eq_swap] using hlast_cr_ba
    rw [crossingPairSym_swap hgp ha hb hab hprev_ab hlast_ab (Ne.symm hne_ba) ht₁ h1t₁ h0t₁]
    cases crossingPairSym a b e_prev e₀ <;> rfl
  · rw [flipChunk_rhs, hrhs]
    simp only [List.map_cons, List.reverse_cons, flipSym]
    congr 1
    have hprev_T' : e_prev ∈ T'.crossingEdges s(a, b) :=
      T'.mem_crossingEdges_iff.mpr ⟨hprev_kept, (T.mem_crossingEdges_iff.mp
        (by simpa only [Sym2.eq_swap] using hprev_cr_ba)).2⟩
    exact suffix_syms_reverse_cancel T' hgp ha hb hab hprev_T'

/-! ### Parallel Flip Induces Crossing-String Rewriting -/

private lemma middle_chunks_induction {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∀ (n : ℕ) (M : List (Sym2 (EuclideanSpace ℝ (Fin 2)))) (k : Sym2 (EuclideanSpace ℝ (Fin 2))),
      M.length ≤ n →
      (∀ e ∈ k :: M, e ∈ T.crossingEdges s(a, b)) →
      (k :: M).Pairwise (fun e₁ e₂ ↦ edgeCrossParam a b e₁ < edgeCrossParam a b e₂) →
      AdjChain (fun e₁ e₂ ↦ e₁ ≠ e₂ ∧ ∃ t ∈ T.tris, e₁ ∈ triEdges t ∧ e₂ ∈ triEdges t) (k :: M) →
      k ∈ T'.edges →
      ∃ (k_last : Sym2 (EuclideanSpace ℝ (Fin 2))) (tail : List (Sym2 (EuclideanSpace ℝ (Fin 2))))
        (chunks : List StepChunk),
        k_last ∈ T'.edges ∧
        (∀ e ∈ tail, e ∉ T'.edges) ∧
        tail.length ≤ 1 ∧
        (∃ pref, k :: M = pref ++ k_last :: tail) ∧
        stepInput chunks ++ crossingInteriorSyms a b (k_last :: tail) =
          crossingInteriorSyms a b (k :: M) ∧
        stepOutput chunks ++
          crossingInteriorSyms a b
            (k_last :: crossingSeqBetween T' a b (edgeCrossParam a b k_last) 1) =
          crossingInteriorSyms a b
            (k :: crossingSeqBetween T' a b (edgeCrossParam a b k) 1) := by
  intro n
  induction n with
  | zero =>
    intro M k hlen _ _ _ hk_kept
    have hM : M = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hM
    exact ⟨k, [], [], hk_kept, by simp, by simp, ⟨[], rfl⟩, by simp, by simp⟩
  | succ n ih =>
    intro M k hlen hsub hpw hch hk_kept
    cases M with
    | nil =>
      exact ⟨k, [], [], hk_kept, by simp, by simp, ⟨[], rfl⟩, by simp, by simp⟩
    | cons e₁ rest =>
      have hk_mem : k ∈ T.crossingEdges s(a, b) := hsub k (by simp)
      have he1_mem : e₁ ∈ T.crossingEdges s(a, b) := hsub e₁ (by simp)
      have hpw_k := List.pairwise_cons.mp hpw
      obtain ⟨⟨hne_k1, t₁, ht₁, hkt₁, h1t₁⟩, hch_rest⟩ := hch
      by_cases he1_kept : e₁ ∈ T'.edges
      · obtain ⟨ch, hlhs, hrhs⟩ := middle_gap_zero hgp hpf ha hb hab hk_mem he1_mem hk_kept
          he1_kept (hpw_k.1 e₁ (by simp)) ht₁ hkt₁ h1t₁
        obtain ⟨k_last, tail, rest_chunks, hkl_kept, htail_rem, htail_len, ⟨pref, hpref⟩,
          hin_rest, hout_rest⟩ :=
          ih rest e₁ (by simp at hlen; omega)
            (fun e he ↦ hsub e (List.mem_cons_of_mem _ he)) hpw_k.2 hch_rest he1_kept
        refine ⟨k_last, tail, ch :: rest_chunks, hkl_kept, htail_rem, htail_len,
          ⟨k :: pref, by simp [hpref]⟩, ?_, ?_⟩
        · rw [stepInput_cons, List.append_assoc, hin_rest, hlhs]
          simp [crossingInteriorSyms_cons_cons]
        · have he1_T' : e₁ ∈ T'.crossingEdges s(a, b) :=
            T'.mem_crossingEdges_iff.mpr ⟨he1_kept, (T.mem_crossingEdges_iff.mp he1_mem).2⟩
          have hsplit := crossingSeqBetween_split_at hgp ha hb hab he1_T' (hpw_k.1 e₁ (by simp))
          rw [stepOutput_cons, List.append_assoc, hout_rest, hrhs, hsplit]
          exact (crossingInteriorSyms_append_cons a b
            (k :: crossingSeqBetween T' a b (edgeCrossParam a b k) (edgeCrossParam a b e₁))
            e₁ (crossingSeqBetween T' a b (edgeCrossParam a b e₁) 1)).symm
      · cases rest with
        | nil =>
          exact ⟨k, [e₁], [], hk_kept, by simpa using he1_kept, by simp, ⟨[], rfl⟩,
            by simp, by simp⟩
        | cons e₂ rest' =>
          have he2_mem : e₂ ∈ T.crossingEdges s(a, b) := hsub e₂ (by simp)
          have hpw_1 := List.pairwise_cons.mp hpw_k.2
          obtain ⟨⟨hne_12, t₂, ht₂, h1t₂, h2t₂⟩, hch_rest'⟩ := hch_rest
          have he2_kept : e₂ ∈ T'.edges := by
            by_contra h2_not
            exact hne_12 (hpf.eq_of_not_mem_edges ht₂ h1t₂ h2t₂ he1_kept h2_not)
          obtain ⟨ch, hlhs, hrhs⟩ := middle_gap_one hgp hpf ha hb hab hk_mem he1_mem he2_mem
            he1_kept (hpw_k.1 e₁ (by simp)) (hpw_1.1 e₂ (by simp)) ht₁ ht₂ hkt₁ h1t₁ h1t₂ h2t₂
          obtain ⟨k_last, tail, rest_chunks, hkl_kept, htail_rem, htail_len, ⟨pref, hpref⟩,
            hin_rest, hout_rest⟩ :=
            ih rest' e₂ (by simp at hlen; omega)
              (fun e he ↦ hsub e (by simp [he])) hpw_1.2 hch_rest' he2_kept
          refine ⟨k_last, tail, ch :: rest_chunks, hkl_kept, htail_rem, htail_len,
            ⟨k :: e₁ :: pref, by simp [hpref]⟩, ?_, ?_⟩
          · rw [stepInput_cons, List.append_assoc, hin_rest, hlhs]
            simp [crossingInteriorSyms_cons_cons]
          · have he2_T' : e₂ ∈ T'.crossingEdges s(a, b) :=
              T'.mem_crossingEdges_iff.mpr ⟨he2_kept, (T.mem_crossingEdges_iff.mp he2_mem).2⟩
            have hsplit := crossingSeqBetween_split_at hgp ha hb hab he2_T' (hpw_k.1 e₂ (by simp))
            rw [stepOutput_cons, List.append_assoc, hout_rest, hrhs, hsplit]
            exact (crossingInteriorSyms_append_cons a b
              (k :: crossingSeqBetween T' a b (edgeCrossParam a b k) (edgeCrossParam a b e₂))
              e₂ (crossingSeqBetween T' a b (edgeCrossParam a b e₂) 1)).symm

/-- **Geometric parallel flip induces crossing-string rewriting (`main.tex:303-307`)**:
if `IsParallelFlip T T'` and `s(a, b) ∉ T.edges` (`a, b ∈ S`, `a ≠ b`), then
`ParallelRewrite (T.crossingString a b) (T'.crossingString a b)`. -/
theorem parallelFlip_crossingString_rewrite {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T T' : PlanarTriangulation S} (hpf : IsParallelFlip T T')
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hnot : s(a, b) ∉ T.edges) :
    ParallelRewrite (T.crossingString a b) (T'.crossingString a b) := by
  obtain ⟨e₀, rest, u, v, hL, he₀_eq, hu_pos, hv_neg, ht0, hcov0⟩ :=
    T.exists_first_sleeve_tri hgp ha hb hab hnot
  have hpw := T.crossingSeq_pairwise_lt hgp ha hb hab
  have hch := crossingSeq_chain_share_tri T hgp ha hb hab
  have hsub : ∀ e ∈ T.crossingSeq a b, e ∈ T.crossingEdges s(a, b) :=
    fun e he ↦ (T.mem_crossingSeq_iff).mp he
  have hassemble : ∀ (k₀ : Sym2 (EuclideanSpace ℝ (Fin 2)))
      (M : List (Sym2 (EuclideanSpace ℝ (Fin 2)))) (ch_pre : StepChunk),
      k₀ ∈ T'.edges →
      k₀ ∈ T.crossingEdges s(a, b) →
      (∃ pre, T.crossingSeq a b = pre ++ k₀ :: M) →
      ch_pre.lhs ++ crossingInteriorSyms a b (k₀ :: M) ++ [.right] = T.crossingString a b →
      ch_pre.rhs = .left :: crossingInteriorSyms a b
        (crossingSeqBetween T' a b 0 (edgeCrossParam a b k₀) ++ [k₀]) →
      ParallelRewrite (T.crossingString a b) (T'.crossingString a b) := by
    intro k₀ M ch_pre hk₀_kept hk₀_mem ⟨pre, hL_pre⟩ hpre_in hpre_out
    have hsub_M : ∀ e ∈ k₀ :: M, e ∈ T.crossingEdges s(a, b) := fun e he ↦
      hsub e (by rw [hL_pre]; exact List.mem_append_right _ he)
    have hpw_M :
        (k₀ :: M).Pairwise (fun e₁ e₂ ↦ edgeCrossParam a b e₁ < edgeCrossParam a b e₂) := by
      rw [hL_pre, List.pairwise_append] at hpw; exact hpw.2.1
    have hch_M : AdjChain
        (fun e₁ e₂ ↦ e₁ ≠ e₂ ∧ ∃ t ∈ T.tris, e₁ ∈ triEdges t ∧ e₂ ∈ triEdges t) (k₀ :: M) := by
      rw [hL_pre] at hch; exact adjChain_append_right hch
    obtain ⟨k_last, tail, mid_chunks, hkl_kept, htail_rem, htail_len, ⟨pref_m, hpref_m⟩,
      hmid_in, hmid_out⟩ :=
      middle_chunks_induction hgp hpf ha hb hab M.length M k₀ le_rfl hsub_M hpw_M hch_M hk₀_kept
    have hL_tail : T.crossingSeq a b = (pre ++ pref_m) ++ k_last :: tail := by
      rw [hL_pre, hpref_m, List.append_assoc]
    obtain ⟨ch_suf, hsuf_in, hsuf_out⟩ :
        ∃ ch_suf : StepChunk,
          ch_suf.lhs = crossingInteriorSyms a b (k_last :: tail) ++ [.right] ∧
          ch_suf.rhs = crossingInteriorSyms a b
            (k_last :: crossingSeqBetween T' a b (edgeCrossParam a b k_last) 1) ++ [.right] := by
      cases tail with
      | nil =>
        obtain ⟨ch_s, hl, hr⟩ := suffix_gap_zero hgp hpf ha hb hab hnot hL_tail hkl_kept
        exact ⟨ch_s, by simp [hl], hr⟩
      | cons e_last tail' =>
        cases tail' with
        | nil =>
          obtain ⟨ch_s, hl, hr⟩ :=
            suffix_gap_one hgp hpf ha hb hab hnot hL_tail hkl_kept (htail_rem e_last (by simp))
          exact ⟨ch_s, by simp [hl], hr⟩
        | cons _ _ => simp at htail_len
    refine parallelRewrite_intro ([ch_pre] ++ mid_chunks ++ [ch_suf]) ?_ ?_
    · rw [stepInput_append, stepInput_append, stepInput_singleton, stepInput_singleton, hsuf_in,
        List.append_assoc ch_pre.lhs _ _, ← List.append_assoc (stepInput mid_chunks) _ _, hmid_in,
        ← List.append_assoc, hpre_in]
    · have hk₀_T' : k₀ ∈ T'.crossingEdges s(a, b) :=
        T'.mem_crossingEdges_iff.mpr ⟨hk₀_kept, (T.mem_crossingEdges_iff.mp hk₀_mem).2⟩
      have hk₀_pos : 0 < edgeCrossParam a b k₀ := by
        rcases k₀ with ⟨x, y⟩
        obtain ⟨h_in, h_cr⟩ := T'.mem_crossingEdges_iff.mp hk₀_T'
        obtain ⟨hxS, hyS, hxy⟩ := T'.endpoints_of_mem_edges h_in
        obtain ⟨h1', h2'⟩ :=
          (segmentsCross_iff_orient hgp ha hb hxS hyS hab hxy).mp ((edgeCrosses_mk ..).mp h_cr)
        simpa using (crossParam_mem_openSegment h1' h2').1
      have hsplit := crossingSeqBetween_split_at hgp ha hb hab hk₀_T' hk₀_pos
      rw [crossingSeqBetween_zero_one hgp ha hb hab] at hsplit
      have hL'_ne : T'.crossingSeq a b ≠ [] := by
        intro h0; have := (T'.mem_crossingSeq_iff).mpr hk₀_T'; rw [h0] at this; simp at this
      have hstr' : T'.crossingString a b =
          .left :: crossingInteriorSyms a b (T'.crossingSeq a b) ++ [.right] := by
        cases hL' : T'.crossingSeq a b with
        | nil => exact absurd hL' hL'_ne
        | cons x xs => exact T'.crossingString_of_crossingSeq_cons hL'
      rw [hstr', hsplit, crossingInteriorSyms_append_cons]
      rw [stepOutput_append, stepOutput_append, stepOutput_singleton, stepOutput_singleton,
        hpre_out, hsuf_out, List.cons_append, List.cons_append, List.cons_append]
      congr 1
      rw [List.append_assoc, ← List.append_assoc (stepOutput mid_chunks) _ _,
        hmid_out, List.append_assoc]
  by_cases he₀_kept : e₀ ∈ T'.edges
  · have he₀_cr : s(u, v) ∈ T.crossingEdges s(a, b) := he₀_eq ▸ hsub e₀ (by simp [hL])
    obtain ⟨ch_pre, hlhs, hrhs⟩ := prefix_gap_zero hgp hpf ha hb hab hu_pos hv_neg ht0
      (he₀_eq ▸ hcov0) he₀_cr (he₀_eq ▸ he₀_kept)
    apply hassemble e₀ rest ch_pre he₀_kept (hsub e₀ (by simp [hL])) ⟨[], by simp [hL]⟩
    · rw [T.crossingString_of_crossingSeq_cons hL, hlhs]; simp
    · rwa [← he₀_eq] at hrhs
  · cases rest with
    | nil =>
      obtain ⟨init_b, e_last_b, u_b, v_b, hL_b, hel_eq, _, _, ht_b⟩ :=
        T.exists_last_sleeve_tri hgp ha hb hab hnot
      have he_eq_last : e₀ = e_last_b := by
        rw [hL] at hL_b
        have hinit : init_b = [] := by
          cases init_b with
          | nil => rfl
          | cons _ _ => have hlen := congrArg List.length hL_b; simp at hlen
        rw [hinit] at hL_b; simpa using hL_b
      have ht_b' : ({u, v, b} : Finset _) ∈ T.tris := by
        have huv_eq : s(u, v) = s(u_b, v_b) := he₀_eq.symm.trans (he_eq_last.trans hel_eq)
        rcases Sym2.eq_iff.mp huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · convert ht_b using 1; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have ht0' : ({u, v, a} : Finset _) ∈ T.tris := by
        convert ht0 using 1; ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨_, hab_in, _, _⟩ :=
        hpf.quad_of_two_tris_removed hgp ht0' ht_b' hab (he₀_eq ▸ he₀_kept)
      refine parallelRewrite_intro [.rule .finalInsert] ?_ ?_
      · rw [T.crossingString_of_crossingSeq_cons hL, stepInput_singleton,
          crossingInteriorSyms_singleton]
        rfl
      · rw [T'.crossingString_eq_nil_of_mem_edges hab_in, stepOutput_singleton]
        rfl
    | cons e₁ rest' =>
      rw [hL, List.pairwise_cons] at hpw
      rw [hL] at hch
      obtain ⟨hne01, t₁, ht₁, h0t₁, h1t₁⟩ := hch.1
      have he₁_kept : e₁ ∈ T'.edges := by
        by_contra h1_not
        exact hne01 (hpf.eq_of_not_mem_edges ht₁ h0t₁ h1t₁ he₀_kept h1_not)
      have he₀_cr : s(u, v) ∈ T.crossingEdges s(a, b) := he₀_eq ▸ hsub e₀ (by simp [hL])
      have he₁_cr : e₁ ∈ T.crossingEdges s(a, b) := hsub e₁ (by simp [hL])
      obtain ⟨ch_pre, hlhs, hrhs⟩ := prefix_gap_one hgp hpf ha hb hab hu_pos hv_neg ht0
        (he₀_eq ▸ hcov0) he₀_cr (he₀_eq ▸ he₀_kept) he₁_cr (he₀_eq ▸ hpw.1 e₁ (by simp)) ht₁
        (he₀_eq ▸ h0t₁) h1t₁
      apply hassemble e₁ rest' ch_pre he₁_kept he₁_cr ⟨[e₀], by simp [hL]⟩
      · rw [T.crossingString_of_crossingSeq_cons hL, hlhs, ← he₀_eq]; simp
      · exact hrhs

/-! ### Geometric Lower Bound `b(s(uv, T₀)) ≤ b(uv, T₀)` (`main.tex:307`) -/

/-- Any parallel flip path of length `ℓ` inserting `s(a, b)` into `T₀` induces a crossing-string
rewriting sequence of length `≤ ℓ`, hence `minRewriteLen (T₀.crossingString a b) ≤ ℓ`. -/
theorem minRewriteLen_crossingString_le_of_flipPath
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T₀ Tℓ : PlanarTriangulation S} {ℓ : ℕ} (P : FlipPath T₀ Tℓ ℓ)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (he : s(a, b) ∈ Tℓ.edges) :
    minRewriteLen (T₀.crossingString a b) ≤ ℓ := by
  induction ℓ generalizing T₀ with
  | zero =>
    have heq : T₀ = Tℓ := P.start_eq.symm.trans P.end_eq
    subst heq
    rw [T₀.crossingString_eq_nil_of_mem_edges he, minRewriteLen_nil]
  | succ ℓ ih =>
    by_cases h0 : s(a, b) ∈ T₀.edges
    · rw [T₀.crossingString_eq_nil_of_mem_edges h0, minRewriteLen_nil]
      exact Nat.zero_le _
    · let T₁ := P.tri ⟨1, by omega⟩
      have hstep : IsParallelFlip T₀ T₁ := by
        have h := P.step ⟨0, by omega⟩
        have h1 : (⟨0, by omega⟩ : Fin (ℓ + 1)).castSucc = 0 := rfl
        have h2 : (⟨0, by omega⟩ : Fin (ℓ + 1)).succ = ⟨1, by omega⟩ := rfl
        rwa [h1, h2, P.start_eq] at h
      have hrew := parallelFlip_crossingString_rewrite hgp hstep ha hb hab h0
      have htail : FlipPath T₁ Tℓ ℓ := P.drop 1 (by omega)
      have hle_tail : minRewriteLen (T₁.crossingString a b) ≤ ℓ := ih htail
      have hseq_tail : RewriteSeq (T₁.crossingString a b) (minRewriteLen (T₁.crossingString a b)) :=
        exists_shortest_rewriteSeq
          (exists_rewriteSeq_of_isWellFormed (T₁.crossingString_wellFormed a b))
      exact (minRewriteLen_le (.step hrew hseq_tail)).trans (Nat.succ_le_succ hle_tail)

/-- **Geometric crossing-string lower bound (`main.tex:307`)**: whenever `s(a, b)` is reachable
from `T₀` (`a, b ∈ S`, `a ≠ b`), the abstract crossing-string rewriting distance lower-bounds the
geometric parallel edge-insertion distance: `b(s(ab, T₀)) ≤ b(ab, T₀)`. -/
theorem minRewriteLen_crossingString_le_edgeInsertionDist
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgp : EuclideanSpace.InAffineGeneralPosition (S : Set (EuclideanSpace ℝ (Fin 2))))
    {T₀ : PlanarTriangulation S} {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hreach : ∃ ℓ, ∃ T' : PlanarTriangulation S, s(a, b) ∈ T'.edges ∧ Nonempty (FlipPath T₀ T' ℓ)) :
    minRewriteLen (T₀.crossingString a b) ≤ edgeInsertionDist T₀ s(a, b) := by
  obtain ⟨T', he', ⟨P⟩⟩ := exists_shortest_edgeInsertion hreach
  exact minRewriteLen_crossingString_le_of_flipPath hgp P ha hb hab he'

end Papers.arxiv_2603_21293
