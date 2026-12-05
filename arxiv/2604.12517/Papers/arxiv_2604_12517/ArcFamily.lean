module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Vejnar, "The converse to Borsuk's
   result on fans fails", arXiv:2604.12517, https://arxiv.org/abs/2604.12517. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_12517.QuotientX

/-!
# The Arc Family `ℒ` on the Quotient Continuum `BroomSpace f hf_cnt`

This module formalizes the family of arcs `ℒ = ℒ_∅ ∪ ⋃_{s ∈ Λ(f)} ℒ_s` in Vejnar's quotient
continuum `X = BroomSpace f hf_cnt` and verifies its three structural properties:
1. Every member `L ∈ ℒ` is a topological arc having `xTop f hf_cnt` as an endpoint.
2. `⋃₀ ℒ = univ`.
3. Any two distinct arcs `K, L ∈ ℒ` intersect solely at `{xTop f hf_cnt}`.

## Main declarations

- `Papers.arxiv_2604_12517.arcFamilyEmpty`, `Papers.arxiv_2604_12517.arcFamilyZ`,
  `Papers.arxiv_2604_12517.arcFamily`: the subfamilies `ℒ_∅`, `ℒ_s`, and `ℒ`.
- `Papers.arxiv_2604_12517.isArcBetween_of_mem_arcFamily`: every `L ∈ ℒ` is an arc with
  endpoint `xTop f hf_cnt`.
- `Papers.arxiv_2604_12517.sUnion_arcFamily_eq_univ`: `⋃₀ (arcFamily f hf_cnt) = univ`.
- `Papers.arxiv_2604_12517.inter_eq_singleton_of_mem_arcFamily`: `K ∩ L = {xTop f hf_cnt}` for
  distinct `K, L ∈ arcFamily f hf_cnt`.

## Source correspondence

- `main.tex`, Section 3: "The family of arcs $\mathcal L$"
  (lines 246–266), "Verification that everything works" (lines 276–284), "The space $X$ is covered
  by $\mathcal L$" (lines 286–290), and "Distinct arcs from $\mathcal L$ intersect in $t$ only"
  (lines 292–301).
-/

@[expose] public section

namespace Papers.arxiv_2604_12517

open Set Filter Topology TopologicalSpace

section ArcFamilyDefinitions

/-- The subfamily `ℒ_∅` of arcs inside `u(Y_f) ⊆ BroomSpace f hf_cnt`: singleton-fiber rays
`u(q_f(I_c))` and two-fiber spliced arcs `u(q_f(I_{a_i} ∪ I_{b_i}[0, r_i]))`. -/
def arcFamilyEmpty {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) : Set (Set (BroomSpace f hf_cnt)) :=
  {L | (∃ c : cantorSet, (f ⁻¹' {f c}).encard = 1 ∧ L = xInY f hf_cnt '' yRayFull f c) ∨
    (∃ i : TwoFiberIdx f,
      L = xInY f hf_cnt '' (yRayFull f (fiberA f i) ∪ yRay f (fiberB f i) 0 (rF f hf_cnt i)))}

/-- The subfamily `ℒ_s` of arcs inside `u(Z_s) ⊆ BroomSpace f hf_cnt` for `s ∈ Λ(f)`:
singleton-fiber rays `u(p_s q_0(I_c))` (`c ∉ {0, 1}`), two-fiber spliced arcs
`u(p_s q_0(I_{a_0(j)} ∪ I_{b_0(j)}[0, r_0(j)]))`, and the half-ray `u(p_s q_0(I_1[0, 1/2]))`. -/
def arcFamilyZ {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (s : LambdaIdx f) : Set (Set (BroomSpace f hf_cnt)) :=
  {L | (∃ c : cantorSet, c ≠ cantorZero ∧ c ≠ cantorOne ∧
      (cantorToUnitInterval ⁻¹' {cantorToUnitInterval c}).encard = 1 ∧
      L = xInZ f hf_cnt s '' zRayFull c) ∨
    (∃ j : TwoFiberIdx0,
      L = xInZ f hf_cnt s '' (zRayFull (a0 j) ∪ zRay (b0 j) 0 (r0 j))) ∨
    L = xInZ f hf_cnt s '' zRay cantorOne 0 ⟨1 / 2, by norm_num, by norm_num⟩}

/-- The full family of arcs `ℒ = ℒ_∅ ∪ ⋃_{s ∈ Λ(f)} ℒ_s` in `BroomSpace f hf_cnt`. -/
def arcFamily {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) : Set (Set (BroomSpace f hf_cnt)) :=
  arcFamilyEmpty f hf_cnt ∪ ⋃ s : LambdaIdx f, arcFamilyZ f hf_cnt s

end ArcFamilyDefinitions

section ArcPropertyAndCovering

private lemma cantorToUnitInterval_zero_eq : cantorToUnitInterval cantorZero = 0 := by
  have hm : cantorZero ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} := by
    rw [cantorToUnitInterval_preimage_zero]; rfl
  exact hm

private lemma cantorToUnitInterval_one_eq : cantorToUnitInterval cantorOne = 1 := by
  have hm : cantorOne ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := by
    rw [cantorToUnitInterval_preimage_one]; rfl
  exact hm

private lemma isArcBetween_image_of_isEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {a b : X} (hA : IsArcBetween A a b)
    {g : X → Y} (hg : Topology.IsEmbedding g) :
    IsArcBetween (g '' A) (g a) (g b) := by
  obtain ⟨f, hf, rfl, rfl, rfl⟩ := hA
  exact ⟨g ∘ f, hg.comp hf, range_comp g f, rfl, rfl⟩

/-- Every member `L ∈ arcFamily f hf_cnt` is an arc with `xTop f hf_cnt` as an endpoint. -/
theorem isArcBetween_of_mem_arcFamily {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) (hf_cnt : (TwoFiberIdx f).Countable)
    {L : Set (BroomSpace f hf_cnt)} (hL : L ∈ arcFamily f hf_cnt) :
    ∃ y : BroomSpace f hf_cnt, IsArcBetween L (xTop f hf_cnt) y := by
  have hembY : Topology.IsEmbedding (xInY f hf_cnt) :=
    (isClosedEmbedding_xInY hf_cont hf_cnt).isEmbedding
  rcases hL with hEmpty | hUnion
  · rcases hEmpty with ⟨c, _, rfl⟩ | ⟨i, rfl⟩
    · have h01 : IsArcBetween (yRayFull f c) (yPt f c 0) (yPt f c 1) :=
        isArcBetween_yRay hf_cont c zero_lt_one
      rw [yPt_one_eq_yTop] at h01
      refine ⟨xInY f hf_cnt (yPt f c 0), ?_⟩
      have himg := isArcBetween_image_of_isEmbedding h01.symm hembY
      rwa [xInY_yTop] at himg
    · have h01 := isArcBetween_yRay_union_tail hf_cont (fiberA_ne_fiberB f i)
        ((f_fiberA f i).trans (f_fiberB f i).symm) (rF_pos f hf_cnt i) (rF_lt_one f hf_cnt i)
      refine ⟨xInY f hf_cnt (yPt f (fiberB f i) (rF f hf_cnt i)), ?_⟩
      have himg := isArcBetween_image_of_isEmbedding h01 hembY
      rwa [xInY_yTop] at himg
  · obtain ⟨s, hs⟩ := mem_iUnion.mp hUnion
    have hembZ : Topology.IsEmbedding (xInZ f hf_cnt s) :=
      (isClosedEmbedding_xInZ hf_cont hf_cnt s).isEmbedding
    rcases hs with ⟨c, hc0, hc1, _, rfl⟩ | ⟨j, rfl⟩ | rfl
    · have h01 : IsArcBetween (zRayFull c) (zPt c 0) (zPt c 1) :=
        isArcBetween_zRay_of_ne hc0 hc1 zero_lt_one
      rw [zPt_one_eq_zTop] at h01
      refine ⟨xInZ f hf_cnt s (zPt c 0), ?_⟩
      have himg := isArcBetween_image_of_isEmbedding h01.symm hembZ
      rwa [xInZ_zTop] at himg
    · have h01 := isArcBetween_zRay_union_tail (fiberA_ne_fiberB cantorToUnitInterval j)
        ((f_fiberA cantorToUnitInterval j).trans (f_fiberB cantorToUnitInterval j).symm)
        (rF_pos cantorToUnitInterval cantorToUnitInterval_twoFibers_countable j)
        (rF_lt_one cantorToUnitInterval cantorToUnitInterval_twoFibers_countable j)
      refine ⟨xInZ f hf_cnt s (zPt (b0 j) (r0 j)), ?_⟩
      have himg := isArcBetween_image_of_isEmbedding h01 hembZ
      rwa [xInZ_zTop] at himg
    · refine ⟨xInZ f hf_cnt s (zPt cantorOne ⟨1 / 2, by norm_num, by norm_num⟩), ?_⟩
      have himg := isArcBetween_image_of_isEmbedding isArcBetween_zRay_one_low hembZ
      rwa [xInZ_zTop] at himg

private lemma exists_segF_eq {r t : unitInterval} (hr1 : r < 1) (hrt : r ≤ t) (ht1 : t < 1) :
    ∃ u : unitInterval, u < 1 ∧ segF r u = t := by
  have h1r : (0 : ℝ) < 1 - (r : ℝ) := sub_pos.mpr hr1
  have hdiv0 : (0 : ℝ) ≤ ((t : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hrt) h1r.le
  have hdiv1 : ((t : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) ≤ (1 : ℝ) := by
    rw [div_le_one h1r]
    exact sub_le_sub_right (show (t : ℝ) ≤ 1 from ht1.le) (r : ℝ)
  let u : unitInterval := ⟨((t : ℝ) - (r : ℝ)) / (1 - (r : ℝ)), hdiv0, hdiv1⟩
  refine ⟨u, ?_, ?_⟩
  · change ((t : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) < (1 : ℝ)
    rw [div_lt_one h1r]
    exact sub_lt_sub_right (show (t : ℝ) < 1 from ht1) (r : ℝ)
  · ext
    change (r : ℝ) + (((t : ℝ) - (r : ℝ)) / (1 - (r : ℝ))) * (1 - (r : ℝ)) = (t : ℝ)
    rw [div_mul_cancel₀ _ h1r.ne', add_sub_cancel]

private lemma exists_mem_arcFamilyZ_of_zArcAPt_pos {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (s : LambdaIdx f) {u : unitInterval}
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ L ∈ arcFamilyZ f hf_cnt s, xInZ f hf_cnt s (zArcAPt u) ∈ L := by
  obtain ⟨c, rfl⟩ := surjective_cantorToUnitInterval u
  have hc0 : c ≠ cantorZero := by
    rintro rfl
    rw [cantorToUnitInterval_zero_eq] at hu0
    exact lt_irrefl _ hu0
  have hc1 : c ≠ cantorOne := by
    rintro rfl
    rw [cantorToUnitInterval_one_eq] at hu1
    exact lt_irrefl _ hu1
  have hle2 : (cantorToUnitInterval ⁻¹' {cantorToUnitInterval c}).encard ≤ 2 :=
    cantorToUnitInterval_fiber_encard_le_two _
  have hpos : 1 ≤ (cantorToUnitInterval ⁻¹' {cantorToUnitInterval c}).encard :=
    Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero.mpr ⟨c, rfl⟩)
  rcases le_or_gt (cantorToUnitInterval ⁻¹' {cantorToUnitInterval c}).encard 1 with hle1 | hgt1
  · have heq1 : (cantorToUnitInterval ⁻¹' {cantorToUnitInterval c}).encard = 1 :=
      le_antisymm hle1 hpos
    refine ⟨xInZ f hf_cnt s '' zRayFull c,
      Or.inl ⟨c, hc0, hc1, heq1, rfl⟩, ?_⟩
    refine ⟨zPt c 0, ⟨0, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩, ?_⟩
    rw [zPt_zero_eq_ray c]
    rfl
  · have heq2 : (cantorToUnitInterval ⁻¹' {cantorToUnitInterval c}).encard = 2 :=
      le_antisymm hle2 (Order.add_one_le_of_lt hgt1)
    obtain ⟨j, hcab⟩ := (encard_fiber_eq_two_iff cantorToUnitInterval c).mp heq2
    refine ⟨xInZ f hf_cnt s '' (zRayFull (a0 j) ∪ zRay (b0 j) 0 (r0 j)),
      Or.inr (Or.inl ⟨j, rfl⟩), ?_⟩
    rcases hcab with rfl | rfl
    · refine ⟨zPt (a0 j) 0,
        Or.inl ⟨0, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩, ?_⟩
      rw [zPt_zero_eq_ray (a0 j)]
      rfl
    · refine ⟨zPt (b0 j) 0,
        Or.inr ⟨0, ⟨unitInterval.nonneg', unitInterval.nonneg'⟩, rfl⟩, ?_⟩
      rw [zPt_zero_eq_ray (b0 j)]
      rfl

private lemma exists_mem_arcFamily_of_zArcAPt_zero {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (s : LambdaIdx f) :
    ∃ L ∈ arcFamily f hf_cnt, xInZ f hf_cnt s (zArcAPt 0) ∈ L := by
  rcases List.eq_nil_or_concat s.2 with hnil | ⟨pref, tag, hcons⟩
  · have hs : s = (s.1, []) := Prod.ext rfl hnil
    rw [hs]
    refine ⟨xInY f hf_cnt ''
      (yRayFull f (fiberA f s.1) ∪ yRay f (fiberB f s.1) 0 (rF f hf_cnt s.1)),
      Or.inl (Or.inr ⟨s.1, rfl⟩), ?_⟩
    refine ⟨yPt f (fiberB f s.1) (rF f hf_cnt s.1),
      Or.inr ⟨rF f hf_cnt s.1, ⟨unitInterval.nonneg', le_rfl⟩, rfl⟩, ?_⟩
    have h0lt : (0 : unitInterval) < 1 := zero_lt_one
    have hglue : xInY f hf_cnt (yPt f (fiberB f s.1) (segF (rF f hf_cnt s.1) 0)) =
        xInZ f hf_cnt (s.1, []) (zArcAPt 0) :=
      Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inl ⟨s.1, 0, h0lt, rfl⟩))))
    rwa [segF_zero] at hglue
  · rw [List.concat_eq_append] at hcons
    have hs : s = (s.1, pref ++ [tag]) := Prod.ext rfl hcons
    rw [hs]
    cases tag with
    | none =>
      let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      refine ⟨xInZ f hf_cnt (s.1, pref) '' zRay cantorOne 0 half,
        Or.inr (mem_iUnion.mpr ⟨(s.1, pref), Or.inr (Or.inr rfl)⟩), ?_⟩
      refine ⟨zPt cantorOne half, ⟨half, ⟨unitInterval.nonneg', le_rfl⟩, rfl⟩, ?_⟩
      have h0lt : (0 : unitInterval) < 1 := zero_lt_one
      have hglue : xInZ f hf_cnt (s.1, pref) (zPt cantorOne (segF half 0)) =
          xInZ f hf_cnt (s.1, pref ++ [none]) (zArcAPt 0) :=
        Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨(s.1, pref), 0, h0lt, rfl⟩)))))
      rwa [segF_zero] at hglue
    | some j =>
      refine ⟨xInZ f hf_cnt (s.1, pref) '' (zRayFull (a0 j) ∪ zRay (b0 j) 0 (r0 j)),
        Or.inr (mem_iUnion.mpr ⟨(s.1, pref), Or.inr (Or.inl ⟨j, rfl⟩)⟩), ?_⟩
      refine ⟨zPt (b0 j) (r0 j),
        Or.inr ⟨r0 j, ⟨unitInterval.nonneg', le_rfl⟩, rfl⟩, ?_⟩
      have h0lt : (0 : unitInterval) < 1 := zero_lt_one
      have hglue : xInZ f hf_cnt (s.1, pref) (zPt (b0 j) (segF (r0 j) 0)) =
          xInZ f hf_cnt (s.1, pref ++ [some j]) (zArcAPt 0) :=
        Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨(s.1, pref), j, 0, h0lt, rfl⟩)))))
      rwa [segF_zero] at hglue

/-- The family `arcFamily f hf_cnt` covers `BroomSpace f hf_cnt`. -/
theorem sUnion_arcFamily_eq_univ {T : Type*}
    {f : cantorSet → T} (hf_le2 : ∀ y : T, (f ⁻¹' {y}).encard ≤ 2)
    (hf_cnt : (TwoFiberIdx f).Countable) :
    ⋃₀ (arcFamily f hf_cnt) = univ := by
  ext x
  simp only [mem_sUnion, mem_univ, iff_true]
  by_cases htop : x = xTop f hf_cnt
  · subst htop
    have hpos : 1 ≤ (f ⁻¹' {f cantorZero}).encard :=
      Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero.mpr ⟨cantorZero, rfl⟩)
    rcases le_or_gt (f ⁻¹' {f cantorZero}).encard 1 with hle1 | hgt1
    · refine ⟨xInY f hf_cnt '' yRayFull f cantorZero,
        Or.inl (Or.inl ⟨cantorZero, le_antisymm hle1 hpos, rfl⟩), ?_⟩
      exact ⟨yTop f, ⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, yPt_one_eq_yTop f _⟩,
        xInY_yTop f hf_cnt⟩
    · have heq2 : (f ⁻¹' {f cantorZero}).encard = 2 :=
        le_antisymm (hf_le2 _) (Order.add_one_le_of_lt hgt1)
      obtain ⟨i, _⟩ := (encard_fiber_eq_two_iff f cantorZero).mp heq2
      refine ⟨xInY f hf_cnt ''
        (yRayFull f (fiberA f i) ∪ yRay f (fiberB f i) 0 (rF f hf_cnt i)),
        Or.inl (Or.inr ⟨i, rfl⟩), ?_⟩
      exact ⟨yTop f,
        Or.inl ⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, yPt_one_eq_yTop f _⟩,
        xInY_yTop f hf_cnt⟩
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep x
    obtain ⟨p, rfl⟩ := Quotient.exists_rep w
    cases p with
    | inl y =>
      obtain ⟨⟨c, r⟩, rfl⟩ := Quotient.exists_rep y
      by_cases hr1 : r = 1
      · subst hr1
        exfalso
        apply htop
        change xInY f hf_cnt (yPt f c 1) = xTop f hf_cnt
        rw [yPt_one_eq_yTop, xInY_yTop]
      · have hr1' : r < 1 := lt_of_le_of_ne r.2.2 hr1
        have hpos : 1 ≤ (f ⁻¹' {f c}).encard :=
          Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero.mpr ⟨c, rfl⟩)
        rcases le_or_gt (f ⁻¹' {f c}).encard 1 with hle1 | hgt1
        · refine ⟨xInY f hf_cnt '' yRayFull f c,
            Or.inl (Or.inl ⟨c, le_antisymm hle1 hpos, rfl⟩), ?_⟩
          exact ⟨yPt f c r, ⟨r, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩, rfl⟩
        · have heq2 : (f ⁻¹' {f c}).encard = 2 :=
            le_antisymm (hf_le2 _) (Order.add_one_le_of_lt hgt1)
          obtain ⟨i, rfl | rfl⟩ := (encard_fiber_eq_two_iff f c).mp heq2
          · refine ⟨xInY f hf_cnt ''
              (yRayFull f (fiberA f i) ∪ yRay f (fiberB f i) 0 (rF f hf_cnt i)),
              Or.inl (Or.inr ⟨i, rfl⟩), ?_⟩
            exact ⟨yPt f (fiberA f i) r,
              Or.inl ⟨r, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩, rfl⟩
          · by_cases hle_r : r ≤ rF f hf_cnt i
            · refine ⟨xInY f hf_cnt ''
                (yRayFull f (fiberA f i) ∪ yRay f (fiberB f i) 0 (rF f hf_cnt i)),
                Or.inl (Or.inr ⟨i, rfl⟩), ?_⟩
              exact ⟨yPt f (fiberB f i) r,
                Or.inr ⟨r, ⟨unitInterval.nonneg', hle_r⟩, rfl⟩, rfl⟩
            · obtain ⟨u, hu1, rfl⟩ :=
                exists_segF_eq (rF_lt_one f hf_cnt i) (le_of_not_ge hle_r) hr1'
              have hglue : xInY f hf_cnt (yPt f (fiberB f i) (segF (rF f hf_cnt i) u)) =
                  xInZ f hf_cnt (i, []) (zArcAPt u) :=
                Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inl ⟨i, u, hu1, rfl⟩))))
              change ∃ L ∈ arcFamily f hf_cnt,
                xInY f hf_cnt (yPt f (fiberB f i) (segF (rF f hf_cnt i) u)) ∈ L
              rw [hglue]
              by_cases hu0 : u = 0
              · subst hu0
                exact exists_mem_arcFamily_of_zArcAPt_zero f hf_cnt (i, [])
              · obtain ⟨L, hL, hmem⟩ := exists_mem_arcFamilyZ_of_zArcAPt_pos f hf_cnt (i, [])
                  (lt_of_le_of_ne u.2.1 (Ne.symm hu0)) hu1
                exact ⟨L, Or.inr (mem_iUnion.mpr ⟨(i, []), hL⟩), hmem⟩
    | inr oz =>
      induction oz using OnePoint.rec with
      | infty =>
        exfalso
        apply htop
        rw [← xInY_yTop f hf_cnt]
        exact Quotient.sound (Or.inl (Quotient.sound (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      | coe sz =>
        rcases sz with ⟨s, z⟩
        obtain ⟨y, rfl⟩ := surjective_pMap z
        obtain ⟨⟨c, r⟩, rfl⟩ := Quotient.exists_rep y
        by_cases hr1 : r = 1
        · subst hr1
          exfalso
          apply htop
          change xInZ f hf_cnt s (zPt c 1) = xTop f hf_cnt
          rw [zPt_one_eq_zTop, xInZ_zTop]
        · have hr1' : r < 1 := lt_of_le_of_ne r.2.2 hr1
          by_cases hc0 : c = cantorZero
          · subst hc0
            by_cases hr0 : r = 0
            · subst hr0
              exact exists_mem_arcFamily_of_zArcAPt_zero f hf_cnt s
            · obtain ⟨L, hL, hmem⟩ := exists_mem_arcFamilyZ_of_zArcAPt_pos f hf_cnt s
                (lt_of_le_of_ne r.2.1 (Ne.symm hr0)) hr1'
              exact ⟨L, Or.inr (mem_iUnion.mpr ⟨s, hL⟩), hmem⟩
          · by_cases hc1 : c = cantorOne
            · subst hc1
              let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
              by_cases hle_half : r ≤ half
              · refine ⟨xInZ f hf_cnt s '' zRay cantorOne 0 half,
                  Or.inr (mem_iUnion.mpr ⟨s, Or.inr (Or.inr rfl)⟩), ?_⟩
                exact ⟨zPt cantorOne r, ⟨r, ⟨unitInterval.nonneg', hle_half⟩, rfl⟩, rfl⟩
              · have hhalf1 : half < 1 := by change (1 / 2 : ℝ) < 1; norm_num
                obtain ⟨u, hu1, rfl⟩ :=
                  exists_segF_eq hhalf1 (le_of_not_ge hle_half) hr1'
                have hglue : xInZ f hf_cnt s (zPt cantorOne (segF half u)) =
                    xInZ f hf_cnt (s.1, s.2 ++ [none]) (zArcAPt u) :=
                  Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨s, u, hu1, rfl⟩)))))
                change ∃ L ∈ arcFamily f hf_cnt,
                  xInZ f hf_cnt s (zPt cantorOne (segF half u)) ∈ L
                rw [hglue]
                by_cases hu0 : u = 0
                · subst hu0
                  exact exists_mem_arcFamily_of_zArcAPt_zero f hf_cnt (s.1, s.2 ++ [none])
                · obtain ⟨L, hL, hmem⟩ := exists_mem_arcFamilyZ_of_zArcAPt_pos f hf_cnt
                    (s.1, s.2 ++ [none]) (lt_of_le_of_ne u.2.1 (Ne.symm hu0)) hu1
                  exact ⟨L, Or.inr (mem_iUnion.mpr ⟨(s.1, s.2 ++ [none]), hL⟩), hmem⟩
            · have hpos : 1 ≤ (cantorToUnitInterval ⁻¹' {cantorToUnitInterval c}).encard :=
                Order.one_le_iff_ne_zero.mpr (Set.encard_ne_zero.mpr ⟨c, rfl⟩)
              rcases le_or_gt (cantorToUnitInterval ⁻¹' {cantorToUnitInterval c}).encard 1 with
                hle1 | hgt1
              · refine ⟨xInZ f hf_cnt s '' zRayFull c,
                  Or.inr (mem_iUnion.mpr ⟨s, Or.inl ⟨c, hc0, hc1, le_antisymm hle1 hpos, rfl⟩⟩), ?_⟩
                exact ⟨zPt c r, ⟨r, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩, rfl⟩
              · have heq2 : (cantorToUnitInterval ⁻¹' {cantorToUnitInterval c}).encard = 2 :=
                  le_antisymm (cantorToUnitInterval_fiber_encard_le_two _)
                    (Order.add_one_le_of_lt hgt1)
                obtain ⟨j, rfl | rfl⟩ := (encard_fiber_eq_two_iff cantorToUnitInterval c).mp heq2
                · refine ⟨xInZ f hf_cnt s '' (zRayFull (a0 j) ∪ zRay (b0 j) 0 (r0 j)),
                    Or.inr (mem_iUnion.mpr ⟨s, Or.inr (Or.inl ⟨j, rfl⟩)⟩), ?_⟩
                  exact ⟨zPt (a0 j) r,
                    Or.inl ⟨r, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩, rfl⟩
                · by_cases hle_r : r ≤ r0 j
                  · refine ⟨xInZ f hf_cnt s '' (zRayFull (a0 j) ∪ zRay (b0 j) 0 (r0 j)),
                      Or.inr (mem_iUnion.mpr ⟨s, Or.inr (Or.inl ⟨j, rfl⟩)⟩), ?_⟩
                    exact ⟨zPt (b0 j) r, Or.inr ⟨r, ⟨unitInterval.nonneg', hle_r⟩, rfl⟩, rfl⟩
                  · obtain ⟨u, hu1, rfl⟩ :=
                      exists_segF_eq (rF_lt_one _ _ j) (le_of_not_ge hle_r) hr1'
                    have hglue : xInZ f hf_cnt s (zPt (b0 j) (segF (r0 j) u)) =
                        xInZ f hf_cnt (s.1, s.2 ++ [some j]) (zArcAPt u) :=
                      Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl
                        ⟨s, j, u, hu1, rfl⟩)))))
                    change ∃ L ∈ arcFamily f hf_cnt,
                      xInZ f hf_cnt s (zPt (b0 j) (segF (r0 j) u)) ∈ L
                    rw [hglue]
                    by_cases hu0 : u = 0
                    · subst hu0
                      exact exists_mem_arcFamily_of_zArcAPt_zero f hf_cnt (s.1, s.2 ++ [some j])
                    · obtain ⟨L, hL, hmem⟩ := exists_mem_arcFamilyZ_of_zArcAPt_pos f hf_cnt
                        (s.1, s.2 ++ [some j]) (lt_of_le_of_ne u.2.1 (Ne.symm hu0)) hu1
                      exact ⟨L, Or.inr (mem_iUnion.mpr ⟨(s.1, s.2 ++ [some j]), hL⟩), hmem⟩

end ArcPropertyAndCovering

section PairwiseDisjointness

private lemma yRayFull_inter_yRayFull_of_ne_f {T : Type*} {f : cantorSet → T}
    {c₁ c₂ : cantorSet} (hfne : f c₁ ≠ f c₂) :
    yRayFull f c₁ ∩ yRayFull f c₂ = {yTop f} := by
  ext y
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨r₁, _, rfl⟩, ⟨r₂, _, heq⟩⟩
    rw [yPt_eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨_, hr₁1⟩ | ⟨_, _, hf⟩
    · exact (hfne rfl).elim
    · dsimp only
      rw [hr₁1, yPt_one_eq_yTop]
    · exact (hfne hf.symm).elim
  · rintro rfl
    exact ⟨⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, yPt_one_eq_yTop f c₁⟩,
      ⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, yPt_one_eq_yTop f c₂⟩⟩

private lemma arcFamilyEmpty_inter_eq_singleton {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) {K L : Set (BroomSpace f hf_cnt)}
    (hK : K ∈ arcFamilyEmpty f hf_cnt) (hL : L ∈ arcFamilyEmpty f hf_cnt) (hne : K ≠ L) :
    K ∩ L = {xTop f hf_cnt} := by
  have hY_sub : ∀ A B : Set (QuotientY f), A ∩ B = {yTop f} →
      (xInY f hf_cnt '' A) ∩ (xInY f hf_cnt '' B) = {xTop f hf_cnt} := by
    intro A B hAB
    rw [← image_inter (xInY_injective f hf_cnt), hAB, image_singleton, xInY_yTop]
  rcases hK with ⟨c₁, hc₁, rfl⟩ | ⟨i₁, rfl⟩ <;> rcases hL with ⟨c₂, hc₂, rfl⟩ | ⟨i₂, rfl⟩
  · apply hY_sub
    apply yRayFull_inter_yRayFull_of_ne_f
    intro hf
    apply hne
    have hmem : c₂ ∈ f ⁻¹' {f c₁} := hf.symm
    obtain ⟨c₀, h1⟩ := Set.encard_eq_one.mp hc₁
    have hc1_mem : c₁ ∈ f ⁻¹' {f c₁} := rfl
    rw [h1, mem_singleton_iff] at hc1_mem
    subst hc1_mem
    rw [h1, mem_singleton_iff] at hmem
    subst hmem
    rfl
  · apply hY_sub
    have hfa : f c₁ ≠ f (fiberA f i₂) := by
      rw [f_fiberA f]; intro h; rw [h, i₂.2] at hc₁; cases hc₁
    have hfb : f c₁ ≠ f (fiberB f i₂) := by
      rw [f_fiberB f]; intro h; rw [h, i₂.2] at hc₁; cases hc₁
    have h1 := yRayFull_inter_yRayFull_of_ne_f hfa
    have h2 : yRayFull f c₁ ∩ yRay f (fiberB f i₂) 0 (rF f hf_cnt i₂) ⊆ {yTop f} :=
      (inter_subset_inter_right _ (image_mono (Icc_subset_Icc_right unitInterval.le_one'))).trans
        (yRayFull_inter_yRayFull_of_ne_f hfb).subset
    rw [inter_union_distrib_left]
    exact subset_antisymm (union_subset h1.subset h2)
      (subset_union_of_subset_left h1.superset _)
  · apply hY_sub
    have hfa : f (fiberA f i₁) ≠ f c₂ := by
      rw [f_fiberA f]; intro h; rw [← h, i₁.2] at hc₂; cases hc₂
    have hfb : f (fiberB f i₁) ≠ f c₂ := by
      rw [f_fiberB f]; intro h; rw [← h, i₁.2] at hc₂; cases hc₂
    have h1 := yRayFull_inter_yRayFull_of_ne_f hfa
    have h2 : yRay f (fiberB f i₁) 0 (rF f hf_cnt i₁) ∩ yRayFull f c₂ ⊆ {yTop f} :=
      (inter_subset_inter_left _ (image_mono (Icc_subset_Icc_right unitInterval.le_one'))).trans
        (yRayFull_inter_yRayFull_of_ne_f hfb).subset
    rw [union_inter_distrib_right]
    exact subset_antisymm (union_subset h1.subset h2)
      (subset_union_of_subset_left h1.superset _)
  · apply hY_sub
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
    have h12 : i₁.1 ≠ i₂.1 := fun h ↦ hi_ne (Subtype.ext h)
    have haa : f (fiberA f i₁) ≠ f (fiberA f i₂) := by rw [f_fiberA f, f_fiberA f]; exact h12
    have hab : f (fiberA f i₁) ≠ f (fiberB f i₂) := by rw [f_fiberA f, f_fiberB f]; exact h12
    have hba : f (fiberB f i₁) ≠ f (fiberA f i₂) := by rw [f_fiberB f, f_fiberA f]; exact h12
    have hbb : f (fiberB f i₁) ≠ f (fiberB f i₂) := by rw [f_fiberB f, f_fiberB f]; exact h12
    have h_full : (yRayFull f (fiberA f i₁) ∪ yRayFull f (fiberB f i₁)) ∩
        (yRayFull f (fiberA f i₂) ∪ yRayFull f (fiberB f i₂)) = {yTop f} := by
      rw [inter_union_distrib_left, union_inter_distrib_right, union_inter_distrib_right,
        yRayFull_inter_yRayFull_of_ne_f haa, yRayFull_inter_yRayFull_of_ne_f hba,
        yRayFull_inter_yRayFull_of_ne_f hab, yRayFull_inter_yRayFull_of_ne_f hbb]
      simp
    refine subset_antisymm ?_ ?_
    · exact (inter_subset_inter
        (union_subset_union_right _ (image_mono (Icc_subset_Icc_right unitInterval.le_one')))
        (union_subset_union_right _ (image_mono (Icc_subset_Icc_right unitInterval.le_one')))).trans
        h_full.subset
    · intro y hy
      rw [mem_singleton_iff.mp hy]
      exact ⟨Or.inl ⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, yPt_one_eq_yTop f _⟩,
        Or.inl ⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, yPt_one_eq_yTop f _⟩⟩

private lemma zRayFull_inter_zRayFull_of_ne {c₁ c₂ : cantorSet}
    (hc1_0 : c₁ ≠ cantorZero) (hc1_1 : c₁ ≠ cantorOne)
    (hc2_0 : c₂ ≠ cantorZero) (hc2_1 : c₂ ≠ cantorOne)
    (hfne : cantorToUnitInterval c₁ ≠ cantorToUnitInterval c₂) :
    zRayFull c₁ ∩ zRayFull c₂ = {zTop} := by
  ext z
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨r₁, _, rfl⟩, ⟨r₂, _, heq⟩⟩
    rw [zPt_eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨_, hr₁1⟩ | ⟨_, _, hf⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ |
      ⟨_, hf1, _⟩ | ⟨_, hf2, _⟩
    · exact (hfne rfl).elim
    · dsimp only
      rw [hr₁1, zPt_one_eq_zTop]
    · exact (hfne hf.symm).elim
    · exact (hc1_0 h0).elim
    · exact (hc2_0 h0).elim
    · have hm : c₂ ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := hf1
      rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hm
      exact (hc2_1 hm).elim
    · have hm : c₁ ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := hf2
      rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hm
      exact (hc1_1 hm).elim
  · rintro rfl
    exact ⟨⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, zPt_one_eq_zTop c₁⟩,
      ⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, zPt_one_eq_zTop c₂⟩⟩

private lemma zRayFull_inter_zRay_one_low_of_ne {c : cantorSet}
    (hc0 : c ≠ cantorZero) (hc1 : c ≠ cantorOne) :
    zRayFull c ∩ zRay cantorOne 0 ⟨1 / 2, by norm_num, by norm_num⟩ = {zTop} := by
  ext z
  simp only [mem_inter_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨r₁, _, rfl⟩, ⟨r₂, _, heq⟩⟩
    rw [zPt_eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, hr₁1⟩ | ⟨_, hr₂0, hf⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ |
      ⟨_, _, hr₁1⟩ | ⟨hr₂0, hf1, _⟩
    · exact (hc1 h1.symm).elim
    · dsimp only
      rw [hr₁1, zPt_one_eq_zTop]
    · dsimp only
      rw [hr₂0, zPt_zero_eq_ray c, ← hf, cantorToUnitInterval_one_eq, zPt_one_eq_zTop]
    · exact (hc0 h0).elim
    · exact (cantorZero_ne_cantorOne h0.symm).elim
    · dsimp only
      rw [hr₁1, zPt_one_eq_zTop]
    · dsimp only
      rw [hr₂0, zPt_zero_eq_ray c, hf1, zPt_one_eq_zTop]
  · rintro rfl
    refine ⟨⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, zPt_one_eq_zTop c⟩,
      ⟨0, ⟨unitInterval.nonneg', by norm_num⟩, ?_⟩⟩
    dsimp only
    rw [zPt_zero_eq_ray cantorOne, cantorToUnitInterval_one_eq, zPt_one_eq_zTop]

private lemma arcFamilyZ_inter_eq_singleton {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (s : LambdaIdx f) {K L : Set (BroomSpace f hf_cnt)}
    (hK : K ∈ arcFamilyZ f hf_cnt s) (hL : L ∈ arcFamilyZ f hf_cnt s) (hne : K ≠ L) :
    K ∩ L = {xTop f hf_cnt} := by
  have hZ_sub : ∀ A B : Set QuotientZ, A ∩ B = {zTop} →
      (xInZ f hf_cnt s '' A) ∩ (xInZ f hf_cnt s '' B) = {xTop f hf_cnt} := by
    intro A B hAB
    rw [← image_inter (xInZ_injective f hf_cnt s), hAB, image_singleton, xInZ_zTop]
  rcases hK with ⟨c₁, hc1_0, hc1_1, hc₁, rfl⟩ | ⟨j₁, rfl⟩ | rfl <;>
    rcases hL with ⟨c₂, hc2_0, hc2_1, hc₂, rfl⟩ | ⟨j₂, rfl⟩ | rfl
  · apply hZ_sub
    apply zRayFull_inter_zRayFull_of_ne hc1_0 hc1_1 hc2_0 hc2_1
    intro hf
    apply hne
    have hmem : c₂ ∈ cantorToUnitInterval ⁻¹' {cantorToUnitInterval c₁} := hf.symm
    obtain ⟨c₀, h1⟩ := Set.encard_eq_one.mp hc₁
    have hc1_mem : c₁ ∈ cantorToUnitInterval ⁻¹' {cantorToUnitInterval c₁} := rfl
    rw [h1, mem_singleton_iff] at hc1_mem
    subst hc1_mem
    rw [h1, mem_singleton_iff] at hmem
    subst hmem
    rfl
  · apply hZ_sub
    have hfa : cantorToUnitInterval c₁ ≠ cantorToUnitInterval (a0 j₂) := by
      rw [f_fiberA cantorToUnitInterval]; intro h; rw [h, j₂.2] at hc₁; cases hc₁
    have hfb : cantorToUnitInterval c₁ ≠ cantorToUnitInterval (b0 j₂) := by
      rw [f_fiberB cantorToUnitInterval]; intro h; rw [h, j₂.2] at hc₁; cases hc₁
    have h1 := zRayFull_inter_zRayFull_of_ne hc1_0 hc1_1
      (a0_ne_cantorZero j₂) (a0_ne_cantorOne j₂) hfa
    have h2 : zRayFull c₁ ∩ zRay (b0 j₂) 0 (r0 j₂) ⊆ {zTop} :=
      (inter_subset_inter_right _ (image_mono (Icc_subset_Icc_right unitInterval.le_one'))).trans
        (zRayFull_inter_zRayFull_of_ne hc1_0 hc1_1
          (b0_ne_cantorZero j₂) (b0_ne_cantorOne j₂) hfb).subset
    rw [inter_union_distrib_left]
    exact subset_antisymm (union_subset h1.subset h2)
      (subset_union_of_subset_left h1.superset _)
  · apply hZ_sub
    exact zRayFull_inter_zRay_one_low_of_ne hc1_0 hc1_1
  · apply hZ_sub
    have hfa : cantorToUnitInterval (a0 j₁) ≠ cantorToUnitInterval c₂ := by
      rw [f_fiberA cantorToUnitInterval]; intro h; rw [← h, j₁.2] at hc₂; cases hc₂
    have hfb : cantorToUnitInterval (b0 j₁) ≠ cantorToUnitInterval c₂ := by
      rw [f_fiberB cantorToUnitInterval]; intro h; rw [← h, j₁.2] at hc₂; cases hc₂
    have h1 := zRayFull_inter_zRayFull_of_ne
      (a0_ne_cantorZero j₁) (a0_ne_cantorOne j₁) hc2_0 hc2_1 hfa
    have h2 : zRay (b0 j₁) 0 (r0 j₁) ∩ zRayFull c₂ ⊆ {zTop} :=
      (inter_subset_inter_left _ (image_mono (Icc_subset_Icc_right unitInterval.le_one'))).trans
        (zRayFull_inter_zRayFull_of_ne
          (b0_ne_cantorZero j₁) (b0_ne_cantorOne j₁) hc2_0 hc2_1 hfb).subset
    rw [union_inter_distrib_right]
    exact subset_antisymm (union_subset h1.subset h2)
      (subset_union_of_subset_left h1.superset _)
  · apply hZ_sub
    have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
    have h12 : j₁.1 ≠ j₂.1 := fun h ↦ hj_ne (Subtype.ext h)
    have haa : cantorToUnitInterval (a0 j₁) ≠ cantorToUnitInterval (a0 j₂) := by
      rw [f_fiberA cantorToUnitInterval, f_fiberA cantorToUnitInterval]; exact h12
    have hab : cantorToUnitInterval (a0 j₁) ≠ cantorToUnitInterval (b0 j₂) := by
      rw [f_fiberA cantorToUnitInterval, f_fiberB cantorToUnitInterval]; exact h12
    have hba : cantorToUnitInterval (b0 j₁) ≠ cantorToUnitInterval (a0 j₂) := by
      rw [f_fiberB cantorToUnitInterval, f_fiberA cantorToUnitInterval]; exact h12
    have hbb : cantorToUnitInterval (b0 j₁) ≠ cantorToUnitInterval (b0 j₂) := by
      rw [f_fiberB cantorToUnitInterval, f_fiberB cantorToUnitInterval]; exact h12
    have h_full : (zRayFull (a0 j₁) ∪ zRayFull (b0 j₁)) ∩
        (zRayFull (a0 j₂) ∪ zRayFull (b0 j₂)) = {zTop} := by
      rw [inter_union_distrib_left, union_inter_distrib_right, union_inter_distrib_right,
        zRayFull_inter_zRayFull_of_ne (a0_ne_cantorZero j₁) (a0_ne_cantorOne j₁)
          (a0_ne_cantorZero j₂) (a0_ne_cantorOne j₂) haa,
        zRayFull_inter_zRayFull_of_ne (b0_ne_cantorZero j₁) (b0_ne_cantorOne j₁)
          (a0_ne_cantorZero j₂) (a0_ne_cantorOne j₂) hba,
        zRayFull_inter_zRayFull_of_ne (a0_ne_cantorZero j₁) (a0_ne_cantorOne j₁)
          (b0_ne_cantorZero j₂) (b0_ne_cantorOne j₂) hab,
        zRayFull_inter_zRayFull_of_ne (b0_ne_cantorZero j₁) (b0_ne_cantorOne j₁)
          (b0_ne_cantorZero j₂) (b0_ne_cantorOne j₂) hbb]
      simp
    refine subset_antisymm ?_ ?_
    · exact (inter_subset_inter
        (union_subset_union_right _ (image_mono (Icc_subset_Icc_right unitInterval.le_one')))
        (union_subset_union_right _ (image_mono (Icc_subset_Icc_right unitInterval.le_one')))).trans
        h_full.subset
    · intro z hz
      rw [mem_singleton_iff.mp hz]
      exact ⟨Or.inl ⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, zPt_one_eq_zTop _⟩,
        Or.inl ⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, zPt_one_eq_zTop _⟩⟩
  · apply hZ_sub
    have h1 := zRayFull_inter_zRay_one_low_of_ne (a0_ne_cantorZero j₁) (a0_ne_cantorOne j₁)
    have h2 : zRay (b0 j₁) 0 (r0 j₁) ∩ zRay cantorOne 0 ⟨1 / 2, by norm_num, by norm_num⟩ ⊆
        {zTop} :=
      (inter_subset_inter_left _ (image_mono (Icc_subset_Icc_right unitInterval.le_one'))).trans
        (zRayFull_inter_zRay_one_low_of_ne (b0_ne_cantorZero j₁) (b0_ne_cantorOne j₁)).subset
    rw [union_inter_distrib_right]
    exact subset_antisymm (union_subset h1.subset h2)
      (subset_union_of_subset_left h1.superset _)
  · apply hZ_sub
    rw [inter_comm]
    exact zRayFull_inter_zRay_one_low_of_ne hc2_0 hc2_1
  · apply hZ_sub
    rw [inter_comm]
    have h1 := zRayFull_inter_zRay_one_low_of_ne (a0_ne_cantorZero j₂) (a0_ne_cantorOne j₂)
    have h2 : zRay (b0 j₂) 0 (r0 j₂) ∩ zRay cantorOne 0 ⟨1 / 2, by norm_num, by norm_num⟩ ⊆
        {zTop} :=
      (inter_subset_inter_left _ (image_mono (Icc_subset_Icc_right unitInterval.le_one'))).trans
        (zRayFull_inter_zRay_one_low_of_ne (b0_ne_cantorZero j₂) (b0_ne_cantorOne j₂)).subset
    rw [union_inter_distrib_right]
    exact subset_antisymm (union_subset h1.subset h2)
      (subset_union_of_subset_left h1.superset _)
  · exact (hne rfl).elim

private lemma notMem_arcFamilyZ_of_zArcAPt_zero {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (s : LambdaIdx f) {L : Set (BroomSpace f hf_cnt)}
    (hL : L ∈ arcFamilyZ f hf_cnt s) :
    xInZ f hf_cnt s (zArcAPt 0) ∉ L := by
  have h0_ne_top : zPt cantorZero 0 ≠ zTop := by
    intro h
    change zPt cantorZero 0 = zPt cantorZero 1 at h
    rw [zPt_eq_iff] at h
    rcases h with ⟨_, h01⟩ | ⟨h01, _⟩ | ⟨_, h10, _⟩ | ⟨_, _, h10⟩ | ⟨h10, _, _⟩ |
      ⟨_, h01, _⟩ | ⟨_, _, h01⟩
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h10) (by norm_num)
    · rw [cantorToUnitInterval_zero_eq] at h10
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h10) (by norm_num)
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h10) (by norm_num)
    · rw [cantorToUnitInterval_zero_eq] at h01
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
  have hnotZ : ∀ c : cantorSet, c ≠ cantorZero → c ≠ cantorOne →
      zPt cantorZero 0 ∉ zRayFull c := by
    intro c hc0 hc1 ⟨r, _, heq⟩
    rw [zPt_eq_iff] at heq
    rcases heq with ⟨hcz, _⟩ | ⟨_, h01⟩ | ⟨_, _, hf⟩ | ⟨_, _, h01⟩ | ⟨_, hcz, _⟩ |
      ⟨_, h01, _⟩ | ⟨_, hf1, _⟩
    · exact hc0 hcz
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · have hm : c ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} :=
        hf.trans cantorToUnitInterval_zero_eq
      rw [cantorToUnitInterval_preimage_zero, mem_singleton_iff] at hm
      exact hc0 hm
    · have hm : c ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} := h01.symm
      rw [cantorToUnitInterval_preimage_zero, mem_singleton_iff] at hm
      exact hc0 hm
    · exact hc0 hcz
    · have hm : c ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := h01
      rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hm
      exact hc1 hm
    · rw [cantorToUnitInterval_zero_eq] at hf1
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) hf1) (by norm_num)
  rcases hL with ⟨c, hc0, hc1, _, rfl⟩ | ⟨j, rfl⟩ | rfl
  · rintro ⟨z, hzL, heq⟩
    rw [xInZ_injective f hf_cnt s heq] at hzL
    exact hnotZ c hc0 hc1 hzL
  · rintro ⟨z, hzL, heq⟩
    rw [xInZ_injective f hf_cnt s heq] at hzL
    rcases hzL with hzA | hzB
    · exact hnotZ (a0 j) (a0_ne_cantorZero j) (a0_ne_cantorOne j) hzA
    · exact hnotZ (b0 j) (b0_ne_cantorZero j) (b0_ne_cantorOne j)
        (image_mono (Icc_subset_Icc_right unitInterval.le_one') hzB)
  · rintro ⟨z, hzL, heq⟩
    rw [xInZ_injective f hf_cnt s heq] at hzL
    rcases hzL with ⟨r, _, hreq⟩
    have hreq' : zPt cantorOne r = zPt cantorZero 0 := hreq
    rw [zPt_eq_iff] at hreq'
    rcases hreq' with ⟨h10, _⟩ | ⟨_, h01⟩ | ⟨_, _, h10⟩ | ⟨_, _, h01⟩ | ⟨_, h10, _⟩ |
      ⟨_, _, h01⟩ | ⟨_, h01, _⟩
    · exact cantorZero_ne_cantorOne h10.symm
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · rw [cantorToUnitInterval_one_eq, cantorToUnitInterval_zero_eq] at h10
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h10) (by norm_num)
    · rw [cantorToUnitInterval_one_eq] at h01
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · exact cantorZero_ne_cantorOne h10.symm
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)
    · rw [cantorToUnitInterval_zero_eq] at h01
      exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h01) (by norm_num)

private lemma inter_arcA_sub_of_mem_arcFamilyEmpty {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (i : TwoFiberIdx f)
    {K : Set (BroomSpace f hf_cnt)} (hK : K ∈ arcFamilyEmpty f hf_cnt) :
    K ∩ (xInZ f hf_cnt (i, []) '' zArcA) ⊆
      {xTop f hf_cnt, xInZ f hf_cnt (i, []) (zArcAPt 0)} := by
  intro x hx
  rcases hx with ⟨hxK, hxA⟩
  rcases hxA with ⟨z, hzA, rfl⟩
  rw [← range_zArcAPt] at hzA
  obtain ⟨u, rfl⟩ := hzA
  by_cases hu1 : u = 1
  · subst hu1
    left
    rw [zArcAPt_one, xInZ_zTop]
  · right
    have hu1' : u < 1 := lt_of_le_of_ne u.2.2 hu1
    have hglue : xInY f hf_cnt (yPt f (fiberB f i) (segF (rF f hf_cnt i) u)) =
        xInZ f hf_cnt (i, []) (zArcAPt u) :=
      Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inl ⟨i, u, hu1', rfl⟩))))
    rw [← hglue] at hxK
    have hpos_r : (0 : unitInterval) < segF (rF f hf_cnt i) u :=
      lt_of_lt_of_le (rF_pos f hf_cnt i) (r_le_segF _ _)
    have hlt_r : segF (rF f hf_cnt i) u < 1 := segF_lt_one (rF_lt_one f hf_cnt i) hu1'
    rcases hK with ⟨c, hc1, rfl⟩ | ⟨i', rfl⟩
    · exfalso
      rcases hxK with ⟨y, ⟨r, _, rfl⟩, hy⟩
      have hyeq := xInY_injective f hf_cnt hy
      rw [yPt_eq_iff] at hyeq
      rcases hyeq with ⟨rfl, _⟩ | ⟨_, h1⟩ | ⟨_, h0, _⟩
      · rw [f_fiberB f, i.2] at hc1; cases hc1
      · exact ne_of_lt hlt_r h1
      · exact ne_of_gt hpos_r h0
    · rcases hxK with ⟨y, hyU, hy⟩
      have hyeq := xInY_injective f hf_cnt hy
      rcases hyU with ⟨r, _, rfl⟩ | ⟨r, hr_le, rfl⟩
      · exfalso
        rw [yPt_eq_iff] at hyeq
        rcases hyeq with ⟨hab, _⟩ | ⟨_, h1⟩ | ⟨_, h0, _⟩
        · exact fiberA_ne_fiberB_of_all f i' i hab
        · exact ne_of_lt hlt_r h1
        · exact ne_of_gt hpos_r h0
      · rw [yPt_eq_iff] at hyeq
        rcases hyeq with ⟨hbb, hreq⟩ | ⟨_, h1⟩ | ⟨_, h0, _⟩
        · have hi_eq : i' = i := fiberB_injective f hbb
          subst hi_eq
          have hle1 : segF (rF f hf_cnt i') u ≤ rF f hf_cnt i' := hreq ▸ hr_le.2
          have hge1 : rF f hf_cnt i' ≤ segF (rF f hf_cnt i') u := r_le_segF _ _
          have hu0 : u = 0 := segF_injective (rF_lt_one f hf_cnt i')
            ((le_antisymm hle1 hge1).trans (segF_zero _).symm)
          subst hu0
          rfl
        · exact absurd h1 (ne_of_lt hlt_r)
        · exact absurd h0 (ne_of_gt hpos_r)

private lemma inter_arcA_sub_of_mem_arcFamilyZ {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (s : LambdaIdx f) (tag : StepTag)
    {K : Set (BroomSpace f hf_cnt)} (hK : K ∈ arcFamilyZ f hf_cnt s) :
    K ∩ (xInZ f hf_cnt (s.1, s.2 ++ [tag]) '' zArcA) ⊆
      {xTop f hf_cnt, xInZ f hf_cnt (s.1, s.2 ++ [tag]) (zArcAPt 0)} := by
  intro x hx
  rcases hx with ⟨hxK, hxA⟩
  rcases hxA with ⟨z, hzA, rfl⟩
  rw [← range_zArcAPt] at hzA
  obtain ⟨u, rfl⟩ := hzA
  by_cases hu1 : u = 1
  · subst hu1
    left
    rw [zArcAPt_one, xInZ_zTop]
  · right
    have hu1' : u < 1 := lt_of_le_of_ne u.2.2 hu1
    cases tag with
    | none =>
      let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      have hhalf0 : (0 : unitInterval) < half := by change (0 : ℝ) < 1 / 2; norm_num
      have hhalf1 : half < 1 := by change (1 / 2 : ℝ) < 1; norm_num
      have hglue : xInZ f hf_cnt s (zPt cantorOne (segF half u)) =
          xInZ f hf_cnt (s.1, s.2 ++ [none]) (zArcAPt u) :=
        Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨s, u, hu1', rfl⟩)))))
      rw [← hglue] at hxK
      have hpos_r : (0 : unitInterval) < segF half u := lt_of_lt_of_le hhalf0 (r_le_segF _ _)
      have hlt_r : segF half u < 1 := segF_lt_one hhalf1 hu1'
      have hne_c : ∀ c : cantorSet, c ≠ cantorZero → c ≠ cantorOne →
          ∀ r : unitInterval, zPt c r ≠ zPt cantorOne (segF half u) := by
        intro c hc0 hc1 r heq
        rw [zPt_eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h1⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _, _⟩ |
          ⟨_, _, h1⟩ | ⟨h0, _, _⟩
        · exact hc1 h1
        · exact ne_of_lt hlt_r h1
        · exact ne_of_gt hpos_r h0
        · exact cantorZero_ne_cantorOne.symm h0
        · exact ne_of_gt hpos_r h0
        · exact ne_of_lt hlt_r h1
        · exact ne_of_gt hpos_r h0
      rcases hK with ⟨c, hc0, hc1, _, rfl⟩ | ⟨j, rfl⟩ | rfl
      · rcases hxK with ⟨_, ⟨r, _, rfl⟩, hz⟩
        exact (hne_c c hc0 hc1 r (xInZ_injective f hf_cnt s hz)).elim
      · rcases hxK with ⟨_, hzU, hz⟩
        have hzeq := xInZ_injective f hf_cnt s hz
        rcases hzU with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
        · exact (hne_c (a0 j) (a0_ne_cantorZero j) (a0_ne_cantorOne j) r hzeq).elim
        · exact (hne_c (b0 j) (b0_ne_cantorZero j) (b0_ne_cantorOne j) r hzeq).elim
      · rcases hxK with ⟨_, ⟨r, hr_le, rfl⟩, hz⟩
        have hzeq := xInZ_injective f hf_cnt s hz
        rw [zPt_eq_iff] at hzeq
        rcases hzeq with ⟨_, hreq⟩ | ⟨_, h1⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _, _⟩ |
          ⟨_, _, h1⟩ | ⟨h0, _, _⟩
        · have hle1 : segF half u ≤ half := hreq ▸ hr_le.2
          have hge1 : half ≤ segF half u := r_le_segF _ _
          have hu0 : u = 0 := segF_injective hhalf1
            ((le_antisymm hle1 hge1).trans (segF_zero _).symm)
          subst hu0
          rfl
        · exact absurd h1 (ne_of_lt hlt_r)
        · exact absurd h0 (ne_of_gt hpos_r)
        · exact absurd h0 cantorZero_ne_cantorOne.symm
        · exact absurd h0 (ne_of_gt hpos_r)
        · exact absurd h1 (ne_of_lt hlt_r)
        · exact absurd h0 (ne_of_gt hpos_r)
    | some j =>
      have hglue : xInZ f hf_cnt s (zPt (b0 j) (segF (r0 j) u)) =
          xInZ f hf_cnt (s.1, s.2 ++ [some j]) (zArcAPt u) :=
        Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨s, j, u, hu1', rfl⟩)))))
      rw [← hglue] at hxK
      have hpos_r : (0 : unitInterval) < segF (r0 j) u :=
        lt_of_lt_of_le (rF_pos _ _ j) (r_le_segF _ _)
      have hlt_r : segF (r0 j) u < 1 := segF_lt_one (rF_lt_one _ _ j) hu1'
      have hne_c : ∀ c : cantorSet, c ≠ cantorZero → c ≠ cantorOne →
          cantorToUnitInterval c ≠ cantorToUnitInterval (b0 j) →
          ∀ r : unitInterval, zPt c r ≠ zPt (b0 j) (segF (r0 j) u) := by
        intro c hc0 hc1 hfne r heq
        rw [zPt_eq_iff] at heq
        rcases heq with ⟨hc_eq, _⟩ | ⟨_, h1⟩ | ⟨_, _, hf⟩ | ⟨_, h0, _⟩ | ⟨h0, _, _⟩ |
          ⟨_, hf1, _⟩ | ⟨h0, _, _⟩
        · exact hfne (congrArg cantorToUnitInterval hc_eq)
        · exact ne_of_lt hlt_r h1
        · exact hfne hf
        · exact b0_ne_cantorZero j h0
        · exact ne_of_gt hpos_r h0
        · have hm : c ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := hf1
          rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hm
          exact hc1 hm
        · exact ne_of_gt hpos_r h0
      rcases hK with ⟨c, hc0, hc1, hc_one, rfl⟩ | ⟨j', rfl⟩ | rfl
      · rcases hxK with ⟨_, ⟨r, _, rfl⟩, hz⟩
        have hfne : cantorToUnitInterval c ≠ cantorToUnitInterval (b0 j) := by
          rw [f_fiberB cantorToUnitInterval]; intro h; rw [h, j.2] at hc_one; cases hc_one
        exact (hne_c c hc0 hc1 hfne r (xInZ_injective f hf_cnt s hz)).elim
      · rcases hxK with ⟨_, hzU, hz⟩
        have hzeq := xInZ_injective f hf_cnt s hz
        rcases hzU with ⟨r, _, rfl⟩ | ⟨r, hr_le, rfl⟩
        · exfalso
          by_cases hjj : j' = j
          · subst hjj
            rw [zPt_eq_iff] at hzeq
            rcases hzeq with ⟨hab, _⟩ | ⟨_, h1⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _, _⟩ |
              ⟨_, hf1, _⟩ | ⟨h0, _, _⟩
            · exact fiberA_ne_fiberB cantorToUnitInterval j' hab
            · exact ne_of_lt hlt_r h1
            · exact ne_of_gt hpos_r h0
            · exact b0_ne_cantorZero j' h0
            · exact ne_of_gt hpos_r h0
            · have hm : a0 j' ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := hf1
              rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hm
              exact a0_ne_cantorOne j' hm
            · exact ne_of_gt hpos_r h0
          · have hfne : cantorToUnitInterval (a0 j') ≠ cantorToUnitInterval (b0 j) := by
              rw [f_fiberA cantorToUnitInterval, f_fiberB cantorToUnitInterval]
              exact fun h ↦ hjj (Subtype.ext h)
            exact hne_c (a0 j') (a0_ne_cantorZero j') (a0_ne_cantorOne j') hfne r hzeq
        · by_cases hjj : j' = j
          · subst hjj
            rw [zPt_eq_iff] at hzeq
            rcases hzeq with ⟨_, hreq⟩ | ⟨_, h1⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _, _⟩ |
              ⟨_, hf1, _⟩ | ⟨h0, _, _⟩
            · have hle1 : segF (r0 j') u ≤ r0 j' := hreq ▸ hr_le.2
              have hge1 : r0 j' ≤ segF (r0 j') u := r_le_segF _ _
              have hu0 : u = 0 := segF_injective (rF_lt_one _ _ j')
                ((le_antisymm hle1 hge1).trans (segF_zero _).symm)
              subst hu0
              rfl
            · exact absurd h1 (ne_of_lt hlt_r)
            · exact absurd h0 (ne_of_gt hpos_r)
            · exact absurd h0 (b0_ne_cantorZero j')
            · exact absurd h0 (ne_of_gt hpos_r)
            · have hm : b0 j' ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := hf1
              rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hm
              exact absurd hm (b0_ne_cantorOne j')
            · exact absurd h0 (ne_of_gt hpos_r)
          · exfalso
            have hfne : cantorToUnitInterval (b0 j') ≠ cantorToUnitInterval (b0 j) := by
              rw [f_fiberB cantorToUnitInterval, f_fiberB cantorToUnitInterval]
              exact fun h ↦ hjj (Subtype.ext h)
            exact hne_c (b0 j') (b0_ne_cantorZero j') (b0_ne_cantorOne j') hfne r hzeq
      · exfalso
        rcases hxK with ⟨_, ⟨r, _, rfl⟩, hz⟩
        have hzeq := xInZ_injective f hf_cnt s hz
        rw [zPt_eq_iff] at hzeq
        rcases hzeq with ⟨h1b, _⟩ | ⟨_, h1⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨h0, _, _⟩ |
          ⟨_, _, h1⟩ | ⟨h0, _, _⟩
        · exact b0_ne_cantorOne j h1b.symm
        · exact ne_of_lt hlt_r h1
        · exact ne_of_gt hpos_r h0
        · exact b0_ne_cantorZero j h0
        · exact ne_of_gt hpos_r h0
        · exact ne_of_lt hlt_r h1
        · exact ne_of_gt hpos_r h0

private lemma mem_arcFamilyEmpty_sub_range_xInY {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) {K : Set (BroomSpace f hf_cnt)}
    (hK : K ∈ arcFamilyEmpty f hf_cnt) : K ⊆ range (xInY f hf_cnt) := by
  rcases hK with ⟨c, _, rfl⟩ | ⟨i, rfl⟩ <;> exact image_subset_range _ _

private lemma mem_arcFamilyZ_sub_range_xInZ {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (s : LambdaIdx f) {L : Set (BroomSpace f hf_cnt)}
    (hL : L ∈ arcFamilyZ f hf_cnt s) : L ⊆ range (xInZ f hf_cnt s) := by
  rcases hL with ⟨c, _, _, _, rfl⟩ | ⟨j, rfl⟩ | rfl <;> exact image_subset_range _ _

/-- Any two distinct arcs `K, L ∈ arcFamily f hf_cnt` intersect solely at `{xTop f hf_cnt}`. -/
theorem inter_eq_singleton_of_mem_arcFamily {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) (hf_cnt : (TwoFiberIdx f).Countable)
    {K L : Set (BroomSpace f hf_cnt)} (hK : K ∈ arcFamily f hf_cnt)
    (hL : L ∈ arcFamily f hf_cnt) (hne : K ≠ L) :
    K ∩ L = {xTop f hf_cnt} := by
  have hxTop : xTop f hf_cnt ∈ K ∩ L :=
    ⟨(isArcBetween_of_mem_arcFamily hf_cont hf_cnt hK).choose_spec.fst_mem,
     (isArcBetween_of_mem_arcFamily hf_cont hf_cnt hL).choose_spec.fst_mem⟩
  suffices hsub : K ∩ L ⊆ {xTop f hf_cnt} from
    subset_antisymm hsub (singleton_subset_iff.mpr hxTop)
  have hEmptyZ : ∀ {A B : Set (BroomSpace f hf_cnt)},
      A ∈ arcFamilyEmpty f hf_cnt → ∀ s : LambdaIdx f, B ∈ arcFamilyZ f hf_cnt s →
      A ∩ B ⊆ {xTop f hf_cnt} := by
    intro A B hA s hB
    by_cases hsnil : s.2 = []
    · rcases s with ⟨s₀, sl⟩
      dsimp at hsnil
      subst hsnil
      intro x hx
      have hx_rng : x ∈ range (xInY f hf_cnt) ∩ range (xInZ f hf_cnt (s₀, [])) :=
        ⟨mem_arcFamilyEmpty_sub_range_xInY f hf_cnt hA hx.1,
         mem_arcFamilyZ_sub_range_xInZ f hf_cnt (s₀, []) hB hx.2⟩
      rw [range_xInY_inter_range_xInZ_nil] at hx_rng
      have h2 := inter_arcA_sub_of_mem_arcFamilyEmpty f hf_cnt s₀ hA ⟨hx.1, hx_rng⟩
      rcases mem_insert_iff.mp h2 with rfl | h0
      · exact mem_singleton _
      · rw [mem_singleton_iff] at h0
        exact absurd (h0 ▸ hx.2) (notMem_arcFamilyZ_of_zArcAPt_zero f hf_cnt (s₀, []) hB)
    · have h_rng := inter_subset_inter
        (mem_arcFamilyEmpty_sub_range_xInY f hf_cnt hA)
        (mem_arcFamilyZ_sub_range_xInZ f hf_cnt s hB)
      rwa [range_xInY_inter_range_xInZ_ne_nil f hf_cnt hsnil] at h_rng
  rcases hK with hKE | hKU <;> rcases hL with hLE | hLU
  · exact (arcFamilyEmpty_inter_eq_singleton f hf_cnt hKE hLE hne).subset
  · obtain ⟨s, hLs⟩ := mem_iUnion.mp hLU
    exact hEmptyZ hKE s hLs
  · obtain ⟨s, hKs⟩ := mem_iUnion.mp hKU
    rw [inter_comm]
    exact hEmptyZ hLE s hKs
  · obtain ⟨s₁, hKs⟩ := mem_iUnion.mp hKU
    obtain ⟨s₂, hLs⟩ := mem_iUnion.mp hLU
    by_cases hs_eq : s₁ = s₂
    · subst hs_eq
      exact (arcFamilyZ_inter_eq_singleton f hf_cnt s₁ hKs hLs hne).subset
    · by_cases h12 : ∃ tag : StepTag, s₂ = (s₁.1, s₁.2 ++ [tag])
      · obtain ⟨tag, rfl⟩ := h12
        intro x hx
        have hx_rng : x ∈ range (xInZ f hf_cnt s₁) ∩
            range (xInZ f hf_cnt (s₁.1, s₁.2 ++ [tag])) :=
          ⟨mem_arcFamilyZ_sub_range_xInZ f hf_cnt s₁ hKs hx.1,
           mem_arcFamilyZ_sub_range_xInZ f hf_cnt (s₁.1, s₁.2 ++ [tag]) hLs hx.2⟩
        rw [range_xInZ_inter_range_xInZ_append] at hx_rng
        have h2 := inter_arcA_sub_of_mem_arcFamilyZ f hf_cnt s₁ tag hKs ⟨hx.1, hx_rng⟩
        rcases mem_insert_iff.mp h2 with rfl | h0
        · exact mem_singleton _
        · rw [mem_singleton_iff] at h0
          exact absurd (h0 ▸ hx.2)
            (notMem_arcFamilyZ_of_zArcAPt_zero f hf_cnt (s₁.1, s₁.2 ++ [tag]) hLs)
      · by_cases h21 : ∃ tag : StepTag, s₁ = (s₂.1, s₂.2 ++ [tag])
        · obtain ⟨tag, rfl⟩ := h21
          intro x hx
          have hx_rng : x ∈ range (xInZ f hf_cnt s₂) ∩
              range (xInZ f hf_cnt (s₂.1, s₂.2 ++ [tag])) :=
            ⟨mem_arcFamilyZ_sub_range_xInZ f hf_cnt s₂ hLs hx.2,
             mem_arcFamilyZ_sub_range_xInZ f hf_cnt (s₂.1, s₂.2 ++ [tag]) hKs hx.1⟩
          rw [range_xInZ_inter_range_xInZ_append] at hx_rng
          have h2 := inter_arcA_sub_of_mem_arcFamilyZ f hf_cnt s₂ tag hLs ⟨hx.2, hx_rng⟩
          rcases mem_insert_iff.mp h2 with rfl | h0
          · exact mem_singleton _
          · rw [mem_singleton_iff] at h0
            exact absurd (h0 ▸ hx.1)
              (notMem_arcFamilyZ_of_zArcAPt_zero f hf_cnt (s₂.1, s₂.2 ++ [tag]) hKs)
        · push Not at h12 h21
          have h_rng := inter_subset_inter
            (mem_arcFamilyZ_sub_range_xInZ f hf_cnt s₁ hKs)
            (mem_arcFamilyZ_sub_range_xInZ f hf_cnt s₂ hLs)
          rwa [range_xInZ_inter_range_xInZ_eq_singleton f hf_cnt hs_eq h12 h21] at h_rng

end PairwiseDisjointness

end Papers.arxiv_2604_12517
