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

public import Papers.arxiv_2604_12517.SpaceWAndX

import PaperLib.Topology.Dimension.ZeroDimensional

/-!
# The Quotient Continuum `X = W / ~`

This module formalizes the gluing equivalence relation on the compact metrizable space `W`,
the resulting quotient space `X = BroomSpace f hf_cnt`, the closed embeddings `Y_f ↪ X` and
`Z_s ↪ X`, their exact pairwise intersections, and the proofs that `X` is a `1`-dimensional
metric continuum (`IsMetricContinuum` and `smallInductiveDimension = 1`).

## Main declarations

- `Papers.arxiv_2604_12517.segF`, `Papers.arxiv_2604_12517.zArcAPt`
- `Papers.arxiv_2604_12517.setoidX`, `Papers.arxiv_2604_12517.BroomSpace`
- `Papers.arxiv_2604_12517.uMap`, `Papers.arxiv_2604_12517.xTop`,
  `Papers.arxiv_2604_12517.xInY`, `Papers.arxiv_2604_12517.xInZ`
- `Papers.arxiv_2604_12517.isClosedEmbedding_xInY`,
  `Papers.arxiv_2604_12517.isClosedEmbedding_xInZ`
- `Papers.arxiv_2604_12517.isMetricContinuum_broomSpace`,
  `Papers.arxiv_2604_12517.smallInductiveDimension_broomSpace`

## Source correspondence

- `main.tex`, Section 3: "The space $X$ as a quotient of $W$"
  (lines 232–243), "Verification that everything works" (lines 276–284), "The continuum $X$ has
  dimension 1" (lines 317–323), and "Generalizing the whole proof for arbitrary $T$ and $f$"
  (lines 331–338).
-/

@[expose] public section

namespace Papers.arxiv_2604_12517

open Set Filter Topology TopologicalSpace

section SegmentAndArcA

/-- Linear affine interpolation `u ↦ (1 - u) * r + u * 1` mapping `[0, 1]` onto `[r, 1]`. -/
def segF (r u : unitInterval) : unitInterval :=
  ⟨(r : ℝ) + (u : ℝ) * (1 - (r : ℝ)), by
    have hr0 : (0 : ℝ) ≤ r := r.2.1
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    nlinarith, by
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    nlinarith⟩

@[simp]
lemma segF_zero (r : unitInterval) : segF r 0 = r := by
  ext; simp [segF]

@[simp]
lemma segF_one (r : unitInterval) : segF r 1 = 1 := by
  ext; simp [segF]

lemma r_le_segF (r u : unitInterval) : r ≤ segF r u := by
  change (r : ℝ) ≤ (r : ℝ) + (u : ℝ) * (1 - (r : ℝ))
  have hr1 : (r : ℝ) ≤ 1 := r.2.2
  have hu0 : (0 : ℝ) ≤ u := u.2.1
  nlinarith

lemma segF_lt_one {r u : unitInterval} (hr1 : r < 1) (hu1 : u < 1) : segF r u < 1 := by
  change (r : ℝ) + (u : ℝ) * (1 - (r : ℝ)) < (1 : ℝ)
  have hr1' : (r : ℝ) < 1 := hr1
  have hu1' : (u : ℝ) < 1 := hu1
  nlinarith

lemma segF_injective {r : unitInterval} (hr1 : r < 1) : Function.Injective (segF r) := by
  intro u₁ u₂ h
  have hval : (r : ℝ) + (u₁ : ℝ) * (1 - (r : ℝ)) = (r : ℝ) + (u₂ : ℝ) * (1 - (r : ℝ)) :=
    congrArg (Subtype.val : unitInterval → ℝ) h
  have hne : (1 : ℝ) - (r : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hr1)
  have hu : (u₁ : ℝ) = (u₂ : ℝ) := mul_right_cancel₀ hne (add_left_cancel hval)
  exact Subtype.ext hu

lemma continuous_segF (r : unitInterval) : Continuous (segF r) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.add (continuous_subtype_val.mul continuous_const)

lemma tendsto_segF_one {r u : ℕ → unitInterval} (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n ↦ segF (r n) (u n)) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le hr tendsto_const_nhds
    (fun n ↦ r_le_segF (r n) (u n)) (fun n ↦ (segF (r n) (u n)).2.2)

/-- Canonical parameterization `u ↦ p(q₀(0, u))` of the distinguished arc `A = p(B) ⊆ Z`. -/
noncomputable def zArcAPt (u : unitInterval) : QuotientZ :=
  zPt cantorZero u

@[simp]
lemma zArcAPt_zero : zArcAPt 0 = zPt cantorZero 0 := rfl

@[simp]
lemma zArcAPt_one : zArcAPt 1 = zTop := zPt_one_eq_zTop cantorZero

lemma zArcAPt_injective : Function.Injective zArcAPt := by
  have h0 : cantorToUnitInterval cantorZero = 0 := by
    have hm : cantorZero ∈ cantorToUnitInterval ⁻¹' {(0 : unitInterval)} := by
      rw [cantorToUnitInterval_preimage_zero]; rfl
    exact hm
  intro u₁ u₂ h
  dsimp [zArcAPt] at h
  rw [zPt_eq_iff] at h
  rcases h with ⟨_, hu⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨h10, _, h20⟩ | ⟨h20, _, h10⟩ |
    ⟨_, h01, _⟩ | ⟨_, h01, _⟩
  · exact hu
  · rfl
  · rfl
  · exact h10.trans (h20.trans h0).symm
  · exact (h10.trans h0).trans h20.symm
  · have hm : cantorZero ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := h01
    rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hm
    exact absurd hm cantorZero_ne_cantorOne
  · have hm : cantorZero ∈ cantorToUnitInterval ⁻¹' {(1 : unitInterval)} := h01
    rw [cantorToUnitInterval_preimage_one, mem_singleton_iff] at hm
    exact absurd hm cantorZero_ne_cantorOne

lemma continuous_zArcAPt : Continuous zArcAPt :=
  continuous_pMap.comp (continuous_quotient_mk'.comp (Continuous.prodMk_right cantorZero))

lemma range_zArcAPt : range zArcAPt = zArcA := by
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨c, rfl⟩ := surjective_cantorToUnitInterval u
    refine ⟨yPt cantorToUnitInterval c 0, ⟨c, rfl⟩, ?_⟩
    rw [← tEmbed_apply surjective_cantorToUnitInterval c]
    exact Quotient.sound (Or.inr ⟨cantorToUnitInterval c, Or.inl ⟨rfl, rfl⟩⟩)
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨cantorToUnitInterval c, ?_⟩
    have hz : pMap (yPt cantorToUnitInterval c 0) = zPt cantorZero (cantorToUnitInterval c) := by
      rw [← tEmbed_apply surjective_cantorToUnitInterval c]
      exact Quotient.sound (Or.inr ⟨cantorToUnitInterval c, Or.inl ⟨rfl, rfl⟩⟩)
    exact hz.symm

end SegmentAndArcA

section QuotientSpaceX

/-- The closed equivalence class `{wTop f} ∪ {wInZ f s zTop : s ∈ Λ(f)}` in `CompactW f`. -/
noncomputable def topClass {T : Type*} (f : cantorSet → T) : Set (CompactW f) :=
  insert (wTop f) (range fun s : LambdaIdx f ↦ wInZ f s zTop)

/-- Base gluing pair `(wInY f (yPt f (b_i) (segF r_i u)), wInZ f (i, []) (zArcAPt u))`. -/
noncomputable def gluePair0 {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (i : TwoFiberIdx f) (u : unitInterval) :
    CompactW f × CompactW f :=
  (wInY f (yPt f (fiberB f i) (segF (rF f hf_cnt i) u)), wInZ f (i, []) (zArcAPt u))

/-- Inductive dyadic gluing pair
`(wInZ f s (zPt (b₀ j) (segF (r₀ j) u)), wInZ f (s ⌢ some j) (zArcAPt u))`. -/
noncomputable def gluePair1 {T : Type*} (f : cantorSet → T) (s : LambdaIdx f)
    (j : TwoFiberIdx0) (u : unitInterval) : CompactW f × CompactW f :=
  (wInZ f s (zPt (b0 j) (segF (r0 j) u)), wInZ f (s.1, s.2 ++ [some j]) (zArcAPt u))

/-- Inductive `c = 1` gluing pair
`(wInZ f s (zPt 1 (segF (1/2) u)), wInZ f (s ⌢ none) (zArcAPt u))`. -/
noncomputable def gluePair2 {T : Type*} (f : cantorSet → T) (s : LambdaIdx f)
    (u : unitInterval) : CompactW f × CompactW f :=
  (wInZ f s (zPt cantorOne (segF ⟨1 / 2, by norm_num, by norm_num⟩ u)),
    wInZ f (s.1, s.2 ++ [none]) (zArcAPt u))

/-- Interior (`u < 1`) gluing pairs in `CompactW f`. -/
def IsOpenGluePair {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (p q : CompactW f) : Prop :=
  (∃ (i : TwoFiberIdx f) (u : unitInterval), u < 1 ∧ (p, q) = gluePair0 f hf_cnt i u) ∨
  (∃ (s : LambdaIdx f) (j : TwoFiberIdx0) (u : unitInterval),
    u < 1 ∧ (p, q) = gluePair1 f s j u) ∨
  (∃ (s : LambdaIdx f) (u : unitInterval), u < 1 ∧ (p, q) = gluePair2 f s u)

private lemma wInY_mem_topClass_iff {T : Type*} (f : cantorSet → T) (y : QuotientY f) :
    wInY f y ∈ topClass f ↔ y = yTop f := by
  simp only [topClass, mem_insert_iff, mem_range]
  constructor
  · rintro (h | ⟨s, hs⟩)
    · exact wInY_injective f h
    · exact (wInY_ne_wInZ f y s zTop hs.symm).elim
  · rintro rfl
    exact Or.inl (wInY_yTop f)

private lemma wInZ_mem_topClass_iff {T : Type*} (f : cantorSet → T) (s : LambdaIdx f)
    (z : QuotientZ) : wInZ f s z ∈ topClass f ↔ z = zTop := by
  simp only [topClass, mem_insert_iff, mem_range]
  constructor
  · rintro (h | ⟨s', hs⟩)
    · exact (wInY_ne_wInZ f (yTop f) s z h.symm).elim
    · exact ((wInZ_eq_iff f).mp hs).2.symm
  · rintro rfl
    exact Or.inr ⟨s, rfl⟩

private lemma zPt_ne_zTop_of_lt_one {c : cantorSet}
    {r : unitInterval} (hr0 : 0 < r) (hr1 : r < 1) : zPt c r ≠ zTop := by
  intro h
  change zPt c r = zPt cantorZero 1 at h
  rw [zPt_eq_iff] at h
  rcases h with ⟨_, hr⟩ | ⟨hr, _⟩ | ⟨_, h10, _⟩ | ⟨hr, _, _⟩ | ⟨h10, _, _⟩ |
    ⟨hr, _, _⟩ | ⟨h10, _, _⟩
  · exact ne_of_lt hr1 hr
  · exact ne_of_lt hr1 hr
  · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h10) (by norm_num)
  · exact ne_of_gt hr0 hr
  · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h10) (by norm_num)
  · exact ne_of_gt hr0 hr
  · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h10) (by norm_num)

private lemma isOpenGluePair_left_notMem_topClass {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) {p q : CompactW f}
    (h : IsOpenGluePair f hf_cnt p q) : p ∉ topClass f := by
  rcases h with ⟨i, u, hu1, hpq⟩ | ⟨s, j, u, hu1, hpq⟩ | ⟨s, u, hu1, hpq⟩
  · obtain ⟨rfl, _⟩ := Prod.mk.inj hpq
    rw [wInY_mem_topClass_iff]
    intro hy
    rw [← yPt_one_eq_yTop f (fiberB f i)] at hy
    rw [yPt_eq_iff] at hy
    have hlt := segF_lt_one (rF_lt_one f hf_cnt i) hu1
    rcases hy with ⟨_, hr⟩ | ⟨hr, _⟩ | ⟨_, h10, _⟩
    · exact ne_of_lt hlt hr
    · exact ne_of_lt hlt hr
    · exact absurd (congrArg (Subtype.val : unitInterval → ℝ) h10) (by norm_num)
  · obtain ⟨rfl, _⟩ := Prod.mk.inj hpq
    rw [wInZ_mem_topClass_iff]
    have hpos : (0 : unitInterval) < segF (r0 j) u :=
      lt_of_lt_of_le (rF_pos _ _ j) (r_le_segF _ _)
    exact zPt_ne_zTop_of_lt_one hpos (segF_lt_one (rF_lt_one _ _ j) hu1)
  · obtain ⟨rfl, _⟩ := Prod.mk.inj hpq
    rw [wInZ_mem_topClass_iff]
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hhalf0 : (0 : unitInterval) < half := by change (0 : ℝ) < 1 / 2; norm_num
    have hhalf1 : half < 1 := by change (1 / 2 : ℝ) < 1; norm_num
    have hpos : (0 : unitInterval) < segF half u := lt_of_lt_of_le hhalf0 (r_le_segF _ _)
    exact zPt_ne_zTop_of_lt_one hpos (segF_lt_one hhalf1 hu1)

private lemma isOpenGluePair_right_notMem_topClass {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) {p q : CompactW f}
    (h : IsOpenGluePair f hf_cnt p q) : q ∉ topClass f := by
  have hzA : ∀ u : unitInterval, u < 1 → zArcAPt u ≠ zTop := by
    intro u hu1 htop
    have : zArcAPt u = zArcAPt 1 := htop.trans zArcAPt_one.symm
    exact ne_of_lt hu1 (zArcAPt_injective this)
  rcases h with ⟨i, u, hu1, hpq⟩ | ⟨s, j, u, hu1, hpq⟩ | ⟨s, u, hu1, hpq⟩
  · obtain ⟨_, rfl⟩ := Prod.mk.inj hpq
    rw [wInZ_mem_topClass_iff]
    exact hzA u hu1
  · obtain ⟨_, rfl⟩ := Prod.mk.inj hpq
    rw [wInZ_mem_topClass_iff]
    exact hzA u hu1
  · obtain ⟨_, rfl⟩ := Prod.mk.inj hpq
    rw [wInZ_mem_topClass_iff]
    exact hzA u hu1

private lemma zPt_ne_zArcAPt_of_pos {c : cantorSet} (hc0 : c ≠ cantorZero)
    {r u : unitInterval} (hr0 : 0 < r) (hr1 : r < 1) :
    zPt c r ≠ zArcAPt u := by
  intro h
  change zPt c r = zPt cantorZero u at h
  rw [zPt_eq_iff] at h
  rcases h with ⟨hcz, _⟩ | ⟨hr, _⟩ | ⟨hr, _, _⟩ | ⟨hr, _, _⟩ | ⟨_, hcz, _⟩ |
    ⟨hr, _, _⟩ | ⟨_, _, hr⟩
  · exact hc0 hcz
  · exact ne_of_lt hr1 hr
  · exact ne_of_gt hr0 hr
  · exact ne_of_gt hr0 hr
  · exact hc0 hcz
  · exact ne_of_gt hr0 hr
  · exact ne_of_lt hr1 hr

private lemma isOpenGluePair_left_ne_right {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) {p q p' q' : CompactW f}
    (h : IsOpenGluePair f hf_cnt p q) (h' : IsOpenGluePair f hf_cnt p' q') : p ≠ q' := by
  have hq' : ∃ (s' : LambdaIdx f) (u' : unitInterval), q' = wInZ f s' (zArcAPt u') := by
    rcases h' with ⟨i', u', _, hpq'⟩ | ⟨s', j', u', _, hpq'⟩ | ⟨s', u', _, hpq'⟩
    · exact ⟨(i', []), u', (Prod.mk.inj hpq').2⟩
    · exact ⟨(s'.1, s'.2 ++ [some j']), u', (Prod.mk.inj hpq').2⟩
    · exact ⟨(s'.1, s'.2 ++ [none]), u', (Prod.mk.inj hpq').2⟩
  obtain ⟨s', u', rfl⟩ := hq'
  rcases h with ⟨i, u, _, hpq⟩ | ⟨s, j, u, hu1, hpq⟩ | ⟨s, u, hu1, hpq⟩
  · obtain ⟨rfl, _⟩ := Prod.mk.inj hpq
    exact wInY_ne_wInZ f _ s' _
  · obtain ⟨rfl, _⟩ := Prod.mk.inj hpq
    intro heq
    obtain ⟨_, hz⟩ := (wInZ_eq_iff f).mp heq
    have hpos : (0 : unitInterval) < segF (r0 j) u :=
      lt_of_lt_of_le (rF_pos _ _ j) (r_le_segF _ _)
    exact zPt_ne_zArcAPt_of_pos (b0_ne_cantorZero j) hpos
      (segF_lt_one (rF_lt_one _ _ j) hu1) hz
  · obtain ⟨rfl, _⟩ := Prod.mk.inj hpq
    intro heq
    obtain ⟨_, hz⟩ := (wInZ_eq_iff f).mp heq
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have hhalf0 : (0 : unitInterval) < half := by change (0 : ℝ) < 1 / 2; norm_num
    have hhalf1 : half < 1 := by change (1 / 2 : ℝ) < 1; norm_num
    have hpos : (0 : unitInterval) < segF half u := lt_of_lt_of_le hhalf0 (r_le_segF _ _)
    exact zPt_ne_zArcAPt_of_pos cantorZero_ne_cantorOne.symm hpos (segF_lt_one hhalf1 hu1) hz

private lemma zPt_eq_zPt_of_lt_one {c₁ c₂ : cantorSet} {r₁ r₂ : unitInterval}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂)
    (h : zPt c₁ r₁ = zPt c₂ r₂) : c₁ = c₂ ∧ r₁ = r₂ := by
  rw [zPt_eq_iff] at h
  rcases h with h | ⟨h1, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, _⟩ |
    ⟨h0, _, _⟩ | ⟨_, _, h1⟩
  · exact h
  · exact (ne_of_lt hr₁1 h1).elim
  · exact (ne_of_gt hr₁0 h0).elim
  · exact (ne_of_gt hr₁0 h0).elim
  · exact (ne_of_gt hr₂0 ‹r₂ = 0›).elim
  · exact (ne_of_gt hr₁0 h0).elim
  · exact (ne_of_lt hr₁1 h1).elim

private lemma isOpenGluePair_left_unique {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) {p q q' : CompactW f}
    (h : IsOpenGluePair f hf_cnt p q) (h' : IsOpenGluePair f hf_cnt p q') : q = q' := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf0 : (0 : unitInterval) < half := by change (0 : ℝ) < 1 / 2; norm_num
  have hhalf1 : half < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  rcases h with ⟨i, u, hu1, hpq⟩ | ⟨s, j, u, hu1, hpq⟩ | ⟨s, u, hu1, hpq⟩ <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq <;>
    (rcases h' with ⟨i', u', hu1', hpq'⟩ | ⟨s', j', u', hu1', hpq'⟩ | ⟨s', u', hu1', hpq'⟩ <;>
      obtain ⟨hp', rfl⟩ := Prod.mk.inj hpq')
  · have hy := wInY_injective f hp'
    rw [yPt_eq_iff] at hy
    have hlt := segF_lt_one (rF_lt_one f hf_cnt i) hu1
    rcases hy with ⟨hb, hseg⟩ | ⟨hr, _⟩ | ⟨hr, _, _⟩
    · obtain rfl := fiberB_injective f hb
      obtain rfl := segF_injective (rF_lt_one f hf_cnt i) hseg
      rfl
    · exact (ne_of_lt hlt hr).elim
    · exact (ne_of_gt (lt_of_lt_of_le (rF_pos f hf_cnt i) (r_le_segF _ _)) hr).elim
  · exact (wInY_ne_wInZ f _ s' _ hp').elim
  · exact (wInY_ne_wInZ f _ s' _ hp').elim
  · exact (wInY_ne_wInZ f _ s _ hp'.symm).elim
  · obtain ⟨rfl, hz⟩ := (wInZ_eq_iff f).mp hp'
    obtain ⟨hb, hseg⟩ := zPt_eq_zPt_of_lt_one
      (lt_of_lt_of_le (rF_pos _ _ j) (r_le_segF _ _)) (segF_lt_one (rF_lt_one _ _ j) hu1)
      (lt_of_lt_of_le (rF_pos _ _ j') (r_le_segF _ _)) hz
    obtain rfl := fiberB_injective cantorToUnitInterval hb
    obtain rfl := segF_injective (rF_lt_one _ _ j) hseg
    rfl
  · obtain ⟨rfl, hz⟩ := (wInZ_eq_iff f).mp hp'
    obtain ⟨hc, _⟩ := zPt_eq_zPt_of_lt_one
      (lt_of_lt_of_le (rF_pos _ _ j) (r_le_segF _ _)) (segF_lt_one (rF_lt_one _ _ j) hu1)
      (lt_of_lt_of_le hhalf0 (r_le_segF _ _)) hz
    exact (b0_ne_cantorOne j hc).elim
  · exact (wInY_ne_wInZ f _ s _ hp'.symm).elim
  · obtain ⟨rfl, hz⟩ := (wInZ_eq_iff f).mp hp'
    obtain ⟨hc, _⟩ := zPt_eq_zPt_of_lt_one
      (lt_of_lt_of_le hhalf0 (r_le_segF _ _)) (segF_lt_one hhalf1 hu1)
      (lt_of_lt_of_le (rF_pos _ _ j') (r_le_segF _ _)) hz
    exact (b0_ne_cantorOne j' hc.symm).elim
  · obtain ⟨rfl, hz⟩ := (wInZ_eq_iff f).mp hp'
    obtain ⟨_, hseg⟩ := zPt_eq_zPt_of_lt_one
      (lt_of_lt_of_le hhalf0 (r_le_segF _ _)) (segF_lt_one hhalf1 hu1)
      (lt_of_lt_of_le hhalf0 (r_le_segF _ _)) hz
    obtain rfl := segF_injective hhalf1 hseg
    rfl

private lemma isOpenGluePair_right_unique {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) {p p' q : CompactW f}
    (h : IsOpenGluePair f hf_cnt p q) (h' : IsOpenGluePair f hf_cnt p' q) : p = p' := by
  rcases h with ⟨i, u, _, hpq⟩ | ⟨s, j, u, _, hpq⟩ | ⟨s, u, _, hpq⟩ <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq <;>
    (rcases h' with ⟨i', u', _, hpq'⟩ | ⟨s', j', u', _, hpq'⟩ | ⟨s', u', _, hpq'⟩ <;>
      obtain ⟨rfl, hq'⟩ := Prod.mk.inj hpq')
  · obtain ⟨hs, hz⟩ := (wInZ_eq_iff f).mp hq'
    obtain ⟨rfl, _⟩ := Prod.mk.inj hs
    obtain rfl := zArcAPt_injective hz
    rfl
  · obtain ⟨hs, _⟩ := (wInZ_eq_iff f).mp hq'
    have hlen := congrArg List.length (Prod.mk.inj hs).2
    simp at hlen
  · obtain ⟨hs, _⟩ := (wInZ_eq_iff f).mp hq'
    have hlen := congrArg List.length (Prod.mk.inj hs).2
    simp at hlen
  · obtain ⟨hs, _⟩ := (wInZ_eq_iff f).mp hq'
    have hlen := congrArg List.length (Prod.mk.inj hs).2
    simp at hlen
  · obtain ⟨hs, hz⟩ := (wInZ_eq_iff f).mp hq'
    obtain ⟨hs1, hs2⟩ := Prod.mk.inj hs
    have hrev := congrArg List.reverse hs2
    rw [List.reverse_append, List.reverse_append] at hrev
    obtain ⟨htag, hpref⟩ := List.cons.inj hrev
    obtain rfl := Option.some.inj htag
    have hpref' : s.2 = s'.2 := by simpa using congrArg List.reverse hpref
    have hs_eq : s = s' := Prod.ext hs1 hpref'
    obtain rfl := hs_eq
    obtain rfl := zArcAPt_injective hz
    rfl
  · obtain ⟨hs, _⟩ := (wInZ_eq_iff f).mp hq'
    have hrev := congrArg List.reverse (Prod.mk.inj hs).2
    rw [List.reverse_append, List.reverse_append] at hrev
    cases (List.cons.inj hrev).1
  · obtain ⟨hs, _⟩ := (wInZ_eq_iff f).mp hq'
    have hlen := congrArg List.length (Prod.mk.inj hs).2
    simp at hlen
  · obtain ⟨hs, _⟩ := (wInZ_eq_iff f).mp hq'
    have hrev := congrArg List.reverse (Prod.mk.inj hs).2
    rw [List.reverse_append, List.reverse_append] at hrev
    cases (List.cons.inj hrev).1
  · obtain ⟨hs, hz⟩ := (wInZ_eq_iff f).mp hq'
    obtain ⟨hs1, hs2⟩ := Prod.mk.inj hs
    have hrev := congrArg List.reverse hs2
    rw [List.reverse_append, List.reverse_append] at hrev
    have hpref' : s.2 = s'.2 := by simpa using congrArg List.reverse (List.cons.inj hrev).2
    have hs_eq : s = s' := Prod.ext hs1 hpref'
    obtain rfl := hs_eq
    obtain rfl := zArcAPt_injective hz
    rfl

/-- Equivalence relation on `CompactW f` defining the quotient space `X`. -/
def relX {T : Type*} (f : cantorSet → T) (hf_cnt : (TwoFiberIdx f).Countable)
    (x y : CompactW f) : Prop :=
  x = y ∨
  (x ∈ topClass f ∧ y ∈ topClass f) ∨
  IsOpenGluePair f hf_cnt x y ∨
  IsOpenGluePair f hf_cnt y x

/-- Setoid on `CompactW f` defining `X = W / ~`. -/
def setoidX {T : Type*} (f : cantorSet → T) (hf_cnt : (TwoFiberIdx f).Countable) :
    Setoid (CompactW f) where
  r := relX f hf_cnt
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨hx, hy⟩ | hxy | hyx)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hy, hx⟩)
        · exact Or.inr (Or.inr (Or.inr hxy))
        · exact Or.inr (Or.inr (Or.inl hyx))
      trans := by
        rintro x y z (rfl | ⟨hx, hy⟩ | hxy | hyx) hyz
        · exact hyz
        · rcases hyz with rfl | ⟨_, hz⟩ | hyz | hzy
          · exact Or.inr (Or.inl ⟨hx, hy⟩)
          · exact Or.inr (Or.inl ⟨hx, hz⟩)
          · exact (isOpenGluePair_left_notMem_topClass f hf_cnt hyz hy).elim
          · exact (isOpenGluePair_right_notMem_topClass f hf_cnt hzy hy).elim
        · rcases hyz with rfl | ⟨hy, _⟩ | hyz | hzy
          · exact Or.inr (Or.inr (Or.inl hxy))
          · exact (isOpenGluePair_right_notMem_topClass f hf_cnt hxy hy).elim
          · exact (isOpenGluePair_left_ne_right f hf_cnt hyz hxy rfl).elim
          · obtain rfl := isOpenGluePair_right_unique f hf_cnt hxy hzy
            exact Or.inl rfl
        · rcases hyz with rfl | ⟨hy, _⟩ | hyz | hzy
          · exact Or.inr (Or.inr (Or.inr hyx))
          · exact (isOpenGluePair_left_notMem_topClass f hf_cnt hyx hy).elim
          · obtain rfl := isOpenGluePair_left_unique f hf_cnt hyx hyz
            exact Or.inl rfl
          · exact (isOpenGluePair_left_ne_right f hf_cnt hyx hzy rfl).elim }

private lemma exists_strictMono_of_not_finite {P : ℕ → Prop} (h : ¬ {n | P n}.Finite) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, P (σ k) := by
  have hunbdd : ∀ m, ∃ n ≥ m, P n := by
    intro m
    by_contra hno
    push Not at hno
    refine h ((Set.finite_lt_nat m).subset fun n hn ↦ ?_)
    by_contra hge
    exact hno n (Nat.le_of_not_lt hge) hn
  let σ : ℕ → ℕ := Nat.rec (hunbdd 0).choose fun _ prev ↦ (hunbdd (prev + 1)).choose
  refine ⟨σ, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_⟩
  · have hge : σ k + 1 ≤ (hunbdd (σ k + 1)).choose := (hunbdd (σ k + 1)).choose_spec.1
    exact Nat.lt_of_succ_le hge
  · cases k with
    | zero => exact (hunbdd 0).choose_spec.2
    | succ k => exact (hunbdd (σ k + 1)).choose_spec.2

private theorem isClosed_topClass {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) (hf_cnt : (TwoFiberIdx f).Countable) :
    IsClosed (topClass f) := by
  have : T2Space (CompactW f) := t2Space_compactW hf_cont
  have : MetrizableSpace (CompactW f) := metrizableSpace_compactW hf_cont hf_cnt
  refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
  by_cases htop : ∃ N, ∀ n ≥ N, u n = wTop f
  · obtain ⟨N, hN⟩ := htop
    have hx' : x = wTop f := tendsto_nhds_unique hx
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hN n hn).symm⟩))
    rw [hx']
    exact mem_insert _ _
  · push Not at htop
    choose φ hφ_ge hφ_ne using htop
    have hφ_tend : Tendsto φ atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ le_trans hn (hφ_ge n)⟩
    let v : ℕ → CompactW f := u ∘ φ
    have hv_lim : Tendsto v atTop (𝓝 x) := hx.comp hφ_tend
    have hv_mem : ∀ n, ∃ s : LambdaIdx f, v n = wInZ f s zTop := by
      intro n
      rcases hu (φ n) with h1 | ⟨s, hs⟩
      · exact (hφ_ne n h1).elim
      · exact ⟨s, hs.symm⟩
    choose ψ hψ using hv_mem
    by_cases hconst : ∃ s : LambdaIdx f, {n | ψ n = s}.Infinite
    · obtain ⟨s, hinf⟩ := hconst
      obtain ⟨σ, hσ_mono, hσ_eq⟩ := exists_strictMono_of_not_finite hinf
      have hsub : Tendsto (v ∘ σ) atTop (𝓝 (wInZ f s zTop)) := by
        have hconst_seq : (v ∘ σ) = fun _ ↦ wInZ f s zTop := by
          ext n; dsimp [Function.comp]; rw [hψ (σ n), hσ_eq n]
        rw [hconst_seq]; exact tendsto_const_nhds
      have hx' : x = wInZ f s zTop :=
        tendsto_nhds_unique (hv_lim.comp hσ_mono.tendsto_atTop) hsub
      rw [hx']
      exact Or.inr ⟨s, rfl⟩
    · push Not at hconst
      have hv_top : Tendsto v atTop (𝓝 (wTop f)) := by
        have hv_eq : v = fun n ↦ wInZ f (ψ n) zTop := funext hψ
        rw [hv_eq]
        exact tendsto_wInZ_wTop f hconst (fun _ ↦ zTop)
      have hx' : x = wTop f := tendsto_nhds_unique hv_lim hv_top
      rw [hx']
      exact mem_insert _ _

theorem isClosed_relX {T : Type*} [TopologicalSpace T] [T2Space T] {f : cantorSet → T}
    (hf_cont : Continuous f) (hf_cnt : (TwoFiberIdx f).Countable) :
    IsClosed {pq : CompactW f × CompactW f | (setoidX f hf_cnt).r pq.1 pq.2} := by
  have : T2Space (CompactW f) := t2Space_compactW hf_cont
  have : MetrizableSpace (CompactW f) := metrizableSpace_compactW hf_cont hf_cnt
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY f) :=
    t2Space_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  let G₀ : Set (CompactW f × CompactW f) :=
    range fun iu : TwoFiberIdx f × unitInterval ↦ gluePair0 f hf_cnt iu.1 iu.2
  let G₁ : Set (CompactW f × CompactW f) :=
    range fun sju : LambdaIdx f × TwoFiberIdx0 × unitInterval ↦
      gluePair1 f sju.1 sju.2.1 sju.2.2
  let G₂ : Set (CompactW f × CompactW f) :=
    range fun su : LambdaIdx f × unitInterval ↦ gluePair2 f su.1 su.2
  let T₂ : Set (CompactW f × CompactW f) := topClass f ×ˢ topClass f
  have hT₂ : IsClosed T₂ :=
    (isClosed_topClass hf_cont hf_cnt).prod (isClosed_topClass hf_cont hf_cnt)
  have heq : {pq : CompactW f × CompactW f | (setoidX f hf_cnt).r pq.1 pq.2} =
      diagonal (CompactW f) ∪ T₂ ∪ G₀ ∪ (Prod.swap '' G₀) ∪ G₁ ∪ (Prod.swap '' G₁) ∪
      G₂ ∪ (Prod.swap '' G₂) := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_union, diagonal, T₂, G₀, G₁, G₂, mem_prod, mem_range,
      mem_image]
    change relX f hf_cnt x y ↔ _
    constructor
    · rintro (rfl | ⟨hx, hy⟩ |
        (⟨i, u, _, hpq⟩ | ⟨s, j, u, _, hpq⟩ | ⟨s, u, _, hpq⟩) |
        (⟨i, u, _, hpq⟩ | ⟨s, j, u, _, hpq⟩ | ⟨s, u, _, hpq⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hx, hy⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(i, u), hpq.symm⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(s, j, u), hpq.symm⟩)))
      · exact Or.inl (Or.inr ⟨(s, u), hpq.symm⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(y, x), ⟨(i, u), hpq.symm⟩, rfl⟩))))
      · exact Or.inl (Or.inl (Or.inr ⟨(y, x), ⟨(s, j, u), hpq.symm⟩, rfl⟩))
      · exact Or.inr ⟨(y, x), ⟨(s, u), hpq.symm⟩, rfl⟩
    · rintro (((((((rfl | htop) | ⟨⟨i, u⟩, hpq⟩) | ⟨⟨y', x'⟩, ⟨⟨i, u⟩, hpq⟩, hsw⟩) |
        ⟨⟨s, j, u⟩, hpq⟩) | ⟨⟨y', x'⟩, ⟨⟨s, j, u⟩, hpq⟩, hsw⟩) | ⟨⟨s, u⟩, hpq⟩) |
        ⟨⟨y', x'⟩, ⟨⟨s, u⟩, hpq⟩, hsw⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl htop)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq.symm
        by_cases hu1 : u = 1
        · subst hu1
          exact Or.inr (Or.inl ⟨Or.inl (by simp [yPt_one_eq_yTop, wInY_yTop]),
            Or.inr ⟨(i, []), rfl⟩⟩)
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨i, u, lt_of_le_of_ne u.2.2 hu1, rfl⟩)))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq.symm
        by_cases hu1 : u = 1
        · subst hu1
          exact Or.inr (Or.inl ⟨Or.inr ⟨(i, []), rfl⟩,
            Or.inl (by simp [yPt_one_eq_yTop, wInY_yTop])⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, u, lt_of_le_of_ne u.2.2 hu1, rfl⟩)))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq.symm
        by_cases hu1 : u = 1
        · subst hu1
          exact Or.inr (Or.inl ⟨Or.inr ⟨s, by simp [zPt_one_eq_zTop]⟩,
            Or.inr ⟨(s.1, s.2 ++ [some j]), rfl⟩⟩)
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨s, j, u, lt_of_le_of_ne u.2.2 hu1, rfl⟩))))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq.symm
        by_cases hu1 : u = 1
        · subst hu1
          exact Or.inr (Or.inl ⟨Or.inr ⟨(s.1, s.2 ++ [some j]), rfl⟩,
            Or.inr ⟨s, by simp [zPt_one_eq_zTop]⟩⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, j, u, lt_of_le_of_ne u.2.2 hu1, rfl⟩))))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq.symm
        by_cases hu1 : u = 1
        · subst hu1
          exact Or.inr (Or.inl ⟨Or.inr ⟨s, by simp [zPt_one_eq_zTop]⟩,
            Or.inr ⟨(s.1, s.2 ++ [none]), rfl⟩⟩)
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨s, u, lt_of_le_of_ne u.2.2 hu1, rfl⟩))))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq.symm
        by_cases hu1 : u = 1
        · subst hu1
          exact Or.inr (Or.inl ⟨Or.inr ⟨(s.1, s.2 ++ [none]), rfl⟩,
            Or.inr ⟨s, by simp [zPt_one_eq_zTop]⟩⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, u, lt_of_le_of_ne u.2.2 hu1, rfl⟩))))
  have hT₂G₀ : IsClosed (T₂ ∪ G₀) := by
    refine IsSeqClosed.isClosed fun seq lim hmem hlim ↦ ?_
    by_cases hT : ∃ N, ∀ n ≥ N, seq n ∈ T₂
    · obtain ⟨N, hN⟩ := hT
      left
      exact hT₂.mem_of_tendsto hlim (eventually_atTop.mpr ⟨N, hN⟩)
    · push Not at hT
      choose φ hφ_ge hφ_not using hT
      have hφ_tend : Tendsto φ atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ le_trans hn (hφ_ge n)⟩
      let seq' : ℕ → CompactW f × CompactW f := seq ∘ φ
      have hlim' : Tendsto seq' atTop (𝓝 lim) := hlim.comp hφ_tend
      have hmem' : ∀ n, ∃ iu : TwoFiberIdx f × unitInterval,
          gluePair0 f hf_cnt iu.1 iu.2 = seq' n := fun n ↦
        (hmem (φ n)).resolve_left (hφ_not n)
      choose iu hu using hmem'
      let idx : ℕ → TwoFiberIdx f := fun n ↦ (iu n).1
      let u : ℕ → unitInterval := fun n ↦ (iu n).2
      by_cases hconst : ∃ i : TwoFiberIdx f, {n | idx n = i}.Infinite
      · obtain ⟨i, hinf⟩ := hconst
        obtain ⟨σ, hσ_mono, hσ_eq⟩ := exists_strictMono_of_not_finite hinf
        obtain ⟨u₀, _, τ, hτ_mono, hu_lim⟩ := isCompact_univ.tendsto_subseq
          (x := fun n ↦ u (σ n)) (fun _ ↦ trivial)
        let ψ : unitInterval → CompactW f × CompactW f := fun t ↦ gluePair0 f hf_cnt i t
        have hψ_cont : Continuous ψ :=
          ((continuous_wInY f).comp ((continuous_quotient_mk'.comp
            (Continuous.prodMk_right (fiberB f i))).comp (continuous_segF _))).prodMk
            ((continuous_wInZ f (i, [])).comp continuous_zArcAPt)
        have hsub1 : Tendsto (seq' ∘ σ ∘ τ) atTop (𝓝 lim) :=
          hlim'.comp (hσ_mono.comp hτ_mono).tendsto_atTop
        have hsub2 : Tendsto (seq' ∘ σ ∘ τ) atTop (𝓝 (ψ u₀)) := by
          have heq_fn : seq' ∘ σ ∘ τ = ψ ∘ (fun k ↦ u (σ (τ k))) := by
            funext k
            dsimp [Function.comp, ψ, u]
            rw [← hu (σ (τ k))]
            exact congrArg (fun idx₀ ↦ gluePair0 f hf_cnt idx₀ (iu (σ (τ k))).2) (hσ_eq (τ k))
          rw [heq_fn]
          exact hψ_cont.continuousAt.tendsto.comp hu_lim
        rw [tendsto_nhds_unique hsub1 hsub2]
        exact Or.inr ⟨(i, u₀), rfl⟩
      · push Not at hconst
        obtain ⟨c₀, hc₀, σ, hσ_mono, hc_lim⟩ := isCompact_cantorSet.tendsto_subseq
          (x := fun n ↦ (fiberB f (idx n) : ℝ)) (fun n ↦ (fiberB f (idx n)).2)
        let c₀' : cantorSet := ⟨c₀, hc₀⟩
        have hc'_lim : Tendsto (fun k ↦ fiberB f (idx (σ k))) atTop (𝓝 c₀') :=
          tendsto_subtype_rng.mpr hc_lim
        have hr_lim : Tendsto (fun k ↦ rF f hf_cnt (idx (σ k))) atTop (𝓝 1) :=
          tendsto_rF_one f hf_cnt fun i ↦ (hconst i).preimage hσ_mono.injective.injOn
        have hseg_lim : Tendsto (fun k ↦ segF (rF f hf_cnt (idx (σ k))) (u (σ k))) atTop (𝓝 1) :=
          tendsto_segF_one hr_lim
        have hx_lim : Tendsto (fun k ↦ (seq' (σ k)).1) atTop (𝓝 (wTop f)) := by
          have heq1 : (fun k ↦ (seq' (σ k)).1) =
              fun k ↦ wInY f (yPt f (fiberB f (idx (σ k)))
                (segF (rF f hf_cnt (idx (σ k))) (u (σ k)))) := by
            ext k; rw [← hu (σ k)]; rfl
          rw [heq1]
          have htop_c : wInY f (yPt f c₀' 1) = wTop f := by
            rw [yPt_one_eq_yTop, wInY_yTop]
          rw [← htop_c]
          exact ((continuous_wInY f).comp continuous_quotient_mk').continuousAt.tendsto.comp
            (hc'_lim.prodMk_nhds hseg_lim)
        have hy_lim : Tendsto (fun k ↦ (seq' (σ k)).2) atTop (𝓝 (wTop f)) := by
          have heq2 : (fun k ↦ (seq' (σ k)).2) =
              fun k ↦ wInZ f (idx (σ k), []) (zArcAPt (u (σ k))) := by
            ext k; rw [← hu (σ k)]; rfl
          rw [heq2]
          refine tendsto_wInZ_wTop f (fun s ↦ ?_) _
          refine ((hconst s.1).preimage hσ_mono.injective.injOn).subset ?_
          intro k hk
          exact congrArg Prod.fst hk
        rw [tendsto_nhds_unique (hlim'.comp hσ_mono.tendsto_atTop) (hx_lim.prodMk_nhds hy_lim)]
        exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
  have hT₂G₁ : IsClosed (T₂ ∪ G₁) := by
    refine IsSeqClosed.isClosed fun seq lim hmem hlim ↦ ?_
    by_cases hT : ∃ N, ∀ n ≥ N, seq n ∈ T₂
    · obtain ⟨N, hN⟩ := hT
      left
      exact hT₂.mem_of_tendsto hlim (eventually_atTop.mpr ⟨N, hN⟩)
    · push Not at hT
      choose φ hφ_ge hφ_not using hT
      have hφ_tend : Tendsto φ atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ le_trans hn (hφ_ge n)⟩
      let seq' : ℕ → CompactW f × CompactW f := seq ∘ φ
      have hlim' : Tendsto seq' atTop (𝓝 lim) := hlim.comp hφ_tend
      have hmem' : ∀ n, ∃ sju : LambdaIdx f × TwoFiberIdx0 × unitInterval,
          gluePair1 f sju.1 sju.2.1 sju.2.2 = seq' n := fun n ↦
        (hmem (φ n)).resolve_left (hφ_not n)
      choose sju hu using hmem'
      let s : ℕ → LambdaIdx f := fun n ↦ (sju n).1
      let j : ℕ → TwoFiberIdx0 := fun n ↦ (sju n).2.1
      let u : ℕ → unitInterval := fun n ↦ (sju n).2.2
      by_cases hs_const : ∃ s₀ : LambdaIdx f, {n | s n = s₀}.Infinite
      · obtain ⟨s₀, hs_inf⟩ := hs_const
        obtain ⟨σ, hσ_mono, hσ_eq⟩ := exists_strictMono_of_not_finite hs_inf
        by_cases hj_const : ∃ j₀ : TwoFiberIdx0, {k | j (σ k) = j₀}.Infinite
        · obtain ⟨j₀, hj_inf⟩ := hj_const
          obtain ⟨τ, hτ_mono, hj_eq⟩ := exists_strictMono_of_not_finite hj_inf
          obtain ⟨u₀, _, ρ, hρ_mono, hu_lim⟩ := isCompact_univ.tendsto_subseq
            (x := fun m ↦ u (σ (τ m))) (fun _ ↦ trivial)
          let ψ : unitInterval → CompactW f × CompactW f := fun t ↦ gluePair1 f s₀ j₀ t
          have hψ_cont : Continuous ψ :=
            ((continuous_wInZ f s₀).comp (continuous_pMap.comp (continuous_quotient_mk'.comp
              (Continuous.prodMk_right (b0 j₀) |>.comp (continuous_segF _))))).prodMk
              ((continuous_wInZ f (s₀.1, s₀.2 ++ [some j₀])).comp continuous_zArcAPt)
          have hsub1 : Tendsto (seq' ∘ σ ∘ τ ∘ ρ) atTop (𝓝 lim) :=
            hlim'.comp (hσ_mono.comp (hτ_mono.comp hρ_mono)).tendsto_atTop
          have hsub2 : Tendsto (seq' ∘ σ ∘ τ ∘ ρ) atTop (𝓝 (ψ u₀)) := by
            have heq_fn : seq' ∘ σ ∘ τ ∘ ρ = ψ ∘ (fun m ↦ u (σ (τ (ρ m)))) := by
              funext m
              dsimp [Function.comp, ψ, u]
              rw [← hu (σ (τ (ρ m)))]
              exact congrArg₂ (fun s' j' ↦ gluePair1 f s' j' (sju (σ (τ (ρ m)))).2.2)
                (hσ_eq (τ (ρ m))) (hj_eq (ρ m))
            rw [heq_fn]
            exact hψ_cont.continuousAt.tendsto.comp hu_lim
          rw [tendsto_nhds_unique hsub1 hsub2]
          exact Or.inr ⟨(s₀, j₀, u₀), rfl⟩
        · push Not at hj_const
          obtain ⟨c₀, hc₀, τ, hτ_mono, hc_lim⟩ := isCompact_cantorSet.tendsto_subseq
            (x := fun k ↦ (b0 (j (σ k)) : ℝ)) (fun k ↦ (b0 (j (σ k))).2)
          let c₀' : cantorSet := ⟨c₀, hc₀⟩
          have hc'_lim : Tendsto (fun m ↦ b0 (j (σ (τ m)))) atTop (𝓝 c₀') :=
            tendsto_subtype_rng.mpr hc_lim
          have hr_lim : Tendsto (fun m ↦ r0 (j (σ (τ m)))) atTop (𝓝 1) :=
            tendsto_rF_one cantorToUnitInterval cantorToUnitInterval_twoFibers_countable
              fun j₀ ↦ (hj_const j₀).preimage hτ_mono.injective.injOn
          have hseg_lim : Tendsto (fun m ↦ segF (r0 (j (σ (τ m)))) (u (σ (τ m)))) atTop (𝓝 1) :=
            tendsto_segF_one hr_lim
          have hx_lim : Tendsto (fun m ↦ (seq' (σ (τ m))).1) atTop (𝓝 (wInZ f s₀ zTop)) := by
            have heq1 : (fun m ↦ (seq' (σ (τ m))).1) =
                fun m ↦ wInZ f s₀ (zPt (b0 (j (σ (τ m))))
                  (segF (r0 (j (σ (τ m)))) (u (σ (τ m))))) := by
              ext m
              change (seq' (σ (τ m))).1 =
                (gluePair1 f s₀ (j (σ (τ m))) (u (σ (τ m)))).1
              rw [← hσ_eq (τ m)]
              exact congrArg Prod.fst (hu (σ (τ m))).symm
            rw [heq1]
            have htop_c : wInZ f s₀ (zPt c₀' 1) = wInZ f s₀ zTop := by
              rw [zPt_one_eq_zTop]
            rw [← htop_c]
            exact ((continuous_wInZ f s₀).comp
              (continuous_pMap.comp continuous_quotient_mk')).continuousAt.tendsto.comp
              (hc'_lim.prodMk_nhds hseg_lim)
          have hy_lim : Tendsto (fun m ↦ (seq' (σ (τ m))).2) atTop (𝓝 (wTop f)) := by
            have heq2 : (fun m ↦ (seq' (σ (τ m))).2) =
                fun m ↦ wInZ f (s₀.1, s₀.2 ++ [some (j (σ (τ m)))])
                  (zArcAPt (u (σ (τ m)))) := by
              ext m
              change (seq' (σ (τ m))).2 =
                (gluePair1 f s₀ (j (σ (τ m))) (u (σ (τ m)))).2
              rw [← hσ_eq (τ m)]
              exact congrArg Prod.snd (hu (σ (τ m))).symm
            rw [heq2]
            refine tendsto_wInZ_wTop f (fun s' ↦ ?_) _
            by_cases hs' : ∃ j₀ : TwoFiberIdx0, s' = (s₀.1, s₀.2 ++ [some j₀])
            · obtain ⟨j₀, rfl⟩ := hs'
              refine ((hj_const j₀).preimage hτ_mono.injective.injOn).subset ?_
              intro m hm
              have hlist := (Prod.mk.inj hm).2
              have happ := List.append_inj hlist rfl
              exact Option.some.inj (List.singleton_inj.mp happ.2)
            · push Not at hs'
              suffices h_emp : {m | (s₀.1, s₀.2 ++ [some (j (σ (τ m)))]) = s'} = ∅ by
                rw [h_emp]; exact finite_empty
              ext m
              simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
              intro hm
              exact hs' (j (σ (τ m))) hm.symm
          rw [tendsto_nhds_unique (hlim'.comp (hσ_mono.comp hτ_mono).tendsto_atTop)
            (hx_lim.prodMk_nhds hy_lim)]
          exact Or.inl ⟨Or.inr ⟨s₀, rfl⟩, Or.inl rfl⟩
      · push Not at hs_const
        have hx_lim : Tendsto (fun n ↦ (seq' n).1) atTop (𝓝 (wTop f)) := by
          have heq1 : (fun n ↦ (seq' n).1) =
              fun n ↦ wInZ f (s n) (zPt (b0 (j n)) (segF (r0 (j n)) (u n))) := by
            ext n; rw [← hu n]; rfl
          rw [heq1]
          exact tendsto_wInZ_wTop f hs_const _
        have hy_lim : Tendsto (fun n ↦ (seq' n).2) atTop (𝓝 (wTop f)) := by
          have heq2 : (fun n ↦ (seq' n).2) =
              fun n ↦ wInZ f ((s n).1, (s n).2 ++ [some (j n)]) (zArcAPt (u n)) := by
            ext n; rw [← hu n]; rfl
          rw [heq2]
          refine tendsto_wInZ_wTop f (fun s' ↦ ?_) _
          rcases hlen : s'.2.reverse with _ | ⟨tag, rev_pref⟩
          · suffices h_emp : {n | ((s n).1, (s n).2 ++ [some (j n)]) = s'} = ∅ by
              rw [h_emp]; exact finite_empty
            ext n
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hm
            have hrev := congrArg List.reverse (Prod.mk.inj hm).2
            rw [List.reverse_append, hlen] at hrev
            cases hrev
          · refine (hs_const (s'.1, rev_pref.reverse)).subset ?_
            intro n hn
            obtain ⟨h1, h2⟩ := Prod.mk.inj hn
            have hrev := congrArg List.reverse h2
            rw [List.reverse_append, hlen] at hrev
            have hpref : (s n).2 = rev_pref.reverse := by
              have htail := List.cons.inj hrev
              simpa using congrArg List.reverse htail.2
            exact Prod.ext h1 hpref
        rw [tendsto_nhds_unique hlim' (hx_lim.prodMk_nhds hy_lim)]
        exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
  have hT₂G₂ : IsClosed (T₂ ∪ G₂) := by
    refine IsSeqClosed.isClosed fun seq lim hmem hlim ↦ ?_
    by_cases hT : ∃ N, ∀ n ≥ N, seq n ∈ T₂
    · obtain ⟨N, hN⟩ := hT
      left
      exact hT₂.mem_of_tendsto hlim (eventually_atTop.mpr ⟨N, hN⟩)
    · push Not at hT
      choose φ hφ_ge hφ_not using hT
      have hφ_tend : Tendsto φ atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ le_trans hn (hφ_ge n)⟩
      let seq' : ℕ → CompactW f × CompactW f := seq ∘ φ
      have hlim' : Tendsto seq' atTop (𝓝 lim) := hlim.comp hφ_tend
      have hmem' : ∀ n, ∃ su : LambdaIdx f × unitInterval,
          gluePair2 f su.1 su.2 = seq' n := fun n ↦
        (hmem (φ n)).resolve_left (hφ_not n)
      choose su hu using hmem'
      let s : ℕ → LambdaIdx f := fun n ↦ (su n).1
      let u : ℕ → unitInterval := fun n ↦ (su n).2
      by_cases hs_const : ∃ s₀ : LambdaIdx f, {n | s n = s₀}.Infinite
      · obtain ⟨s₀, hs_inf⟩ := hs_const
        obtain ⟨σ, hσ_mono, hσ_eq⟩ := exists_strictMono_of_not_finite hs_inf
        obtain ⟨u₀, _, τ, hτ_mono, hu_lim⟩ := isCompact_univ.tendsto_subseq
          (x := fun k ↦ u (σ k)) (fun _ ↦ trivial)
        let ψ : unitInterval → CompactW f × CompactW f := fun t ↦ gluePair2 f s₀ t
        have hψ_cont : Continuous ψ :=
          ((continuous_wInZ f s₀).comp (continuous_pMap.comp (continuous_quotient_mk'.comp
            (Continuous.prodMk_right cantorOne |>.comp (continuous_segF _))))).prodMk
            ((continuous_wInZ f (s₀.1, s₀.2 ++ [none])).comp continuous_zArcAPt)
        have hsub1 : Tendsto (seq' ∘ σ ∘ τ) atTop (𝓝 lim) :=
          hlim'.comp (hσ_mono.comp hτ_mono).tendsto_atTop
        have hsub2 : Tendsto (seq' ∘ σ ∘ τ) atTop (𝓝 (ψ u₀)) := by
          have heq_fn : seq' ∘ σ ∘ τ = ψ ∘ (fun k ↦ u (σ (τ k))) := by
            funext k
            dsimp [Function.comp, ψ, u]
            rw [← hu (σ (τ k))]
            exact congrArg (fun s' ↦ gluePair2 f s' (su (σ (τ k))).2) (hσ_eq (τ k))
          rw [heq_fn]
          exact hψ_cont.continuousAt.tendsto.comp hu_lim
        rw [tendsto_nhds_unique hsub1 hsub2]
        exact Or.inr ⟨(s₀, u₀), rfl⟩
      · push Not at hs_const
        have hx_lim : Tendsto (fun n ↦ (seq' n).1) atTop (𝓝 (wTop f)) := by
          have heq1 : (fun n ↦ (seq' n).1) =
              fun n ↦ wInZ f (s n) (zPt cantorOne
                (segF ⟨1 / 2, by norm_num, by norm_num⟩ (u n))) := by
            ext n; rw [← hu n]; rfl
          rw [heq1]
          exact tendsto_wInZ_wTop f hs_const _
        have hy_lim : Tendsto (fun n ↦ (seq' n).2) atTop (𝓝 (wTop f)) := by
          have heq2 : (fun n ↦ (seq' n).2) =
              fun n ↦ wInZ f ((s n).1, (s n).2 ++ [none]) (zArcAPt (u n)) := by
            ext n; rw [← hu n]; rfl
          rw [heq2]
          refine tendsto_wInZ_wTop f (fun s' ↦ ?_) _
          rcases hlen : s'.2.reverse with _ | ⟨tag, rev_pref⟩
          · suffices h_emp : {n | ((s n).1, (s n).2 ++ [none]) = s'} = ∅ by
              rw [h_emp]; exact finite_empty
            ext n
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro hm
            have hrev := congrArg List.reverse (Prod.mk.inj hm).2
            rw [List.reverse_append, hlen] at hrev
            cases hrev
          · refine (hs_const (s'.1, rev_pref.reverse)).subset ?_
            intro n hn
            obtain ⟨h1, h2⟩ := Prod.mk.inj hn
            have hrev := congrArg List.reverse h2
            rw [List.reverse_append, hlen] at hrev
            have hpref : (s n).2 = rev_pref.reverse := by
              have htail := List.cons.inj hrev
              simpa using congrArg List.reverse htail.2
            exact Prod.ext h1 hpref
        rw [tendsto_nhds_unique hlim' (hx_lim.prodMk_nhds hy_lim)]
        exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
  have hswap : ∀ S : Set (CompactW f × CompactW f), IsClosed S → IsClosed (Prod.swap '' S) := by
    intro S hS
    exact (Homeomorph.prodComm (CompactW f) (CompactW f)).isClosed_image.mpr hS
  have heq₂ :
      diagonal (CompactW f) ∪ T₂ ∪ G₀ ∪ (Prod.swap '' G₀) ∪ G₁ ∪ (Prod.swap '' G₁) ∪
      G₂ ∪ (Prod.swap '' G₂) =
      diagonal (CompactW f) ∪ (T₂ ∪ G₀) ∪ (Prod.swap '' (T₂ ∪ G₀)) ∪
      (T₂ ∪ G₁) ∪ (Prod.swap '' (T₂ ∪ G₁)) ∪ (T₂ ∪ G₂) ∪ (Prod.swap '' (T₂ ∪ G₂)) := by
    have hT₂_swap : Prod.swap '' T₂ = T₂ := by
      ext ⟨x, y⟩
      simp only [T₂, mem_image, mem_prod, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨by rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩; exact ⟨hb, ha⟩,
        fun ⟨hx, hy⟩ ↦ ⟨y, x, ⟨hy, hx⟩, rfl, rfl⟩⟩
    simp only [image_union, hT₂_swap]
    ext p
    simp only [mem_union]
    tauto
  rw [heq, heq₂]
  exact ((((((isClosed_diagonal.union hT₂G₀).union (hswap _ hT₂G₀)).union hT₂G₁).union
    (hswap _ hT₂G₁)).union hT₂G₂).union (hswap _ hT₂G₂))

/-- The quotient continuum `X = W / ~` of Vejnar Section 3. -/
abbrev BroomSpace {T : Type*} (f : cantorSet → T) (hf_cnt : (TwoFiberIdx f).Countable) :=
  Quotient (setoidX f hf_cnt)

instance instCompactSpaceBroomSpace {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) : CompactSpace (BroomSpace f hf_cnt) :=
  Quotient.compactSpace

theorem t2Space_broomSpace {T : Type*} [TopologicalSpace T] [T2Space T] {f : cantorSet → T}
    (hf_cont : Continuous f) (hf_cnt : (TwoFiberIdx f).Countable) :
    T2Space (BroomSpace f hf_cnt) := by
  have : T2Space (CompactW f) := t2Space_compactW hf_cont
  exact t2Space_quotient_of_isClosed_rel (setoidX f hf_cnt) (isClosed_relX hf_cont hf_cnt)

theorem secondCountableTopology_broomSpace {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) (hf_cnt : (TwoFiberIdx f).Countable) :
    SecondCountableTopology (BroomSpace f hf_cnt) := by
  have : T2Space (CompactW f) := t2Space_compactW hf_cont
  have : SecondCountableTopology (CompactW f) := secondCountableTopology_compactW hf_cont hf_cnt
  exact secondCountableTopology_quotient_of_isClosed_rel
    (setoidX f hf_cnt) (isClosed_relX hf_cont hf_cnt)

theorem metrizableSpace_broomSpace {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) (hf_cnt : (TwoFiberIdx f).Countable) :
    MetrizableSpace (BroomSpace f hf_cnt) := by
  have : T2Space (CompactW f) := t2Space_compactW hf_cont
  have : SecondCountableTopology (CompactW f) := secondCountableTopology_compactW hf_cont hf_cnt
  exact metrizableSpace_quotient_of_isClosed_rel
    (setoidX f hf_cnt) (isClosed_relX hf_cont hf_cnt)

/-- The quotient map `u : W → X`. -/
def uMap {T : Type*} (f : cantorSet → T) (hf_cnt : (TwoFiberIdx f).Countable) :
    CompactW f → BroomSpace f hf_cnt :=
  Quotient.mk (setoidX f hf_cnt)

theorem continuous_uMap {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) : Continuous (uMap f hf_cnt) :=
  continuous_quotient_mk'

/-- The distinguished vertex `t ∈ X`. -/
noncomputable def xTop {T : Type*} (f : cantorSet → T) (hf_cnt : (TwoFiberIdx f).Countable) :
    BroomSpace f hf_cnt :=
  uMap f hf_cnt (wTop f)

/-- Canonical inclusion `Y_f → X`. -/
def xInY {T : Type*} (f : cantorSet → T) (hf_cnt : (TwoFiberIdx f).Countable)
    (y : QuotientY f) : BroomSpace f hf_cnt :=
  uMap f hf_cnt (wInY f y)

/-- Canonical inclusion `Z_s → X` for `s ∈ Λ(f)`. -/
def xInZ {T : Type*} (f : cantorSet → T) (hf_cnt : (TwoFiberIdx f).Countable)
    (s : LambdaIdx f) (z : QuotientZ) : BroomSpace f hf_cnt :=
  uMap f hf_cnt (wInZ f s z)

theorem xInY_yTop {T : Type*} (f : cantorSet → T) (hf_cnt : (TwoFiberIdx f).Countable) :
    xInY f hf_cnt (yTop f) = xTop f hf_cnt := rfl

theorem xInZ_zTop {T : Type*} (f : cantorSet → T) (hf_cnt : (TwoFiberIdx f).Countable)
    (s : LambdaIdx f) : xInZ f hf_cnt s zTop = xTop f hf_cnt :=
  Quotient.sound (Or.inr (Or.inl ⟨Or.inr ⟨s, rfl⟩, Or.inl rfl⟩))

theorem xInY_injective {T : Type*} (f : cantorSet → T) (hf_cnt : (TwoFiberIdx f).Countable) :
    Function.Injective (xInY f hf_cnt) := by
  intro y₁ y₂ h
  have hr : relX f hf_cnt (wInY f y₁) (wInY f y₂) := Quotient.exact h
  rcases hr with heq | ⟨h1, h2⟩ | h12 | h21
  · exact wInY_injective f heq
  · rw [wInY_mem_topClass_iff] at h1 h2
    exact h1.trans h2.symm
  · rcases h12 with ⟨_, _, _, hpq⟩ | ⟨_, _, _, _, hpq⟩ | ⟨_, _, _, hpq⟩
    · exact (wInY_ne_wInZ f y₂ _ _ (Prod.mk.inj hpq).2).elim
    · exact (wInY_ne_wInZ f y₁ _ _ (Prod.mk.inj hpq).1).elim
    · exact (wInY_ne_wInZ f y₁ _ _ (Prod.mk.inj hpq).1).elim
  · rcases h21 with ⟨_, _, _, hpq⟩ | ⟨_, _, _, _, hpq⟩ | ⟨_, _, _, hpq⟩
    · exact (wInY_ne_wInZ f y₁ _ _ (Prod.mk.inj hpq).2).elim
    · exact (wInY_ne_wInZ f y₂ _ _ (Prod.mk.inj hpq).1).elim
    · exact (wInY_ne_wInZ f y₂ _ _ (Prod.mk.inj hpq).1).elim

theorem isClosedEmbedding_xInY {T : Type*} [TopologicalSpace T] [T2Space T] {f : cantorSet → T}
    (hf_cont : Continuous f) (hf_cnt : (TwoFiberIdx f).Countable) :
    Topology.IsClosedEmbedding (xInY f hf_cnt) := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : CompactSpace (QuotientY f) := Quotient.compactSpace
  have : T2Space (BroomSpace f hf_cnt) := t2Space_broomSpace hf_cont hf_cnt
  exact ((continuous_uMap f hf_cnt).comp (continuous_wInY f)).isClosedEmbedding
    (xInY_injective f hf_cnt)

theorem xInZ_injective {T : Type*} (f : cantorSet → T) (hf_cnt : (TwoFiberIdx f).Countable)
    (s : LambdaIdx f) : Function.Injective (xInZ f hf_cnt s) := by
  intro z₁ z₂ h
  have hr : relX f hf_cnt (wInZ f s z₁) (wInZ f s z₂) := Quotient.exact h
  rcases hr with heq | ⟨h1, h2⟩ | h12 | h21
  · exact wInZ_injective f s heq
  · rw [wInZ_mem_topClass_iff] at h1 h2
    exact h1.trans h2.symm
  · rcases h12 with ⟨_, _, _, hpq⟩ | ⟨s', _, _, _, hpq⟩ | ⟨s', _, _, hpq⟩
    · exact (wInY_ne_wInZ f _ s z₁ (Prod.mk.inj hpq).1.symm).elim
    · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpq
      obtain ⟨rfl, _⟩ := (wInZ_eq_iff f).mp hp1
      obtain ⟨hs2, _⟩ := (wInZ_eq_iff f).mp hp2
      have hlen := congrArg List.length (Prod.mk.inj hs2).2
      simp at hlen
    · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpq
      obtain ⟨rfl, _⟩ := (wInZ_eq_iff f).mp hp1
      obtain ⟨hs2, _⟩ := (wInZ_eq_iff f).mp hp2
      have hlen := congrArg List.length (Prod.mk.inj hs2).2
      simp at hlen
  · rcases h21 with ⟨_, _, _, hpq⟩ | ⟨s', _, _, _, hpq⟩ | ⟨s', _, _, hpq⟩
    · exact (wInY_ne_wInZ f _ s z₂ (Prod.mk.inj hpq).1.symm).elim
    · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpq
      obtain ⟨rfl, _⟩ := (wInZ_eq_iff f).mp hp1
      obtain ⟨hs2, _⟩ := (wInZ_eq_iff f).mp hp2
      have hlen := congrArg List.length (Prod.mk.inj hs2).2
      simp at hlen
    · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpq
      obtain ⟨rfl, _⟩ := (wInZ_eq_iff f).mp hp1
      obtain ⟨hs2, _⟩ := (wInZ_eq_iff f).mp hp2
      have hlen := congrArg List.length (Prod.mk.inj hs2).2
      simp at hlen

theorem isClosedEmbedding_xInZ {T : Type*} [TopologicalSpace T] [T2Space T] {f : cantorSet → T}
    (hf_cont : Continuous f) (hf_cnt : (TwoFiberIdx f).Countable) (s : LambdaIdx f) :
    Topology.IsClosedEmbedding (xInZ f hf_cnt s) := by
  have : T2Space (BroomSpace f hf_cnt) := t2Space_broomSpace hf_cont hf_cnt
  exact ((continuous_uMap f hf_cnt).comp (continuous_wInZ f s)).isClosedEmbedding
    (xInZ_injective f hf_cnt s)

/-- Intersection `u(Y_f) ∩ u(Z_{(i, [])}) = u(A_{(i, [])}) = u(q_f(I_{b_i}[r_i, 1]))`. -/
theorem range_xInY_inter_range_xInZ_nil {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (i : TwoFiberIdx f) :
    range (xInY f hf_cnt) ∩ range (xInZ f hf_cnt (i, [])) =
      xInZ f hf_cnt (i, []) '' zArcA := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_image]
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    have hzy : xInZ f hf_cnt (i, []) z = xInY f hf_cnt y := hz.trans hy.symm
    have hr : relX f hf_cnt (wInZ f (i, []) z) (wInY f y) := Quotient.exact hzy
    rcases hr with heq | ⟨hz_top, _⟩ | h12 | h21
    · exact (wInY_ne_wInZ f y (i, []) z heq.symm).elim
    · rw [wInZ_mem_topClass_iff] at hz_top
      subst hz_top
      refine ⟨zTop, ?_, hz⟩
      rw [← range_zArcAPt]
      exact ⟨1, zArcAPt_one⟩
    · rcases h12 with ⟨_, _, _, hpq⟩ | ⟨_, _, _, _, hpq⟩ | ⟨_, _, _, hpq⟩
      · exact (wInY_ne_wInZ f y _ _ (Prod.mk.inj hpq).2).elim
      · exact (wInY_ne_wInZ f y _ _ (Prod.mk.inj hpq).2).elim
      · exact (wInY_ne_wInZ f y _ _ (Prod.mk.inj hpq).2).elim
    · rcases h21 with ⟨i', u, _, hpq⟩ | ⟨_, _, _, _, hpq⟩ | ⟨_, _, _, hpq⟩
      · obtain ⟨_, hp2⟩ := Prod.mk.inj hpq
        obtain ⟨hs, rfl⟩ := (wInZ_eq_iff f).mp hp2
        obtain ⟨rfl, _⟩ := Prod.mk.inj hs
        refine ⟨zArcAPt u, ?_, hz⟩
        rw [← range_zArcAPt]
        exact ⟨u, rfl⟩
      · exact (wInY_ne_wInZ f y _ _ (Prod.mk.inj hpq).1).elim
      · exact (wInY_ne_wInZ f y _ _ (Prod.mk.inj hpq).1).elim
  · rintro ⟨z, hzA, rfl⟩
    rw [← range_zArcAPt] at hzA
    obtain ⟨u, rfl⟩ := hzA
    refine ⟨⟨yPt f (fiberB f i) (segF (rF f hf_cnt i) u), ?_⟩, ⟨zArcAPt u, rfl⟩⟩
    by_cases hu1 : u = 1
    · subst hu1
      rw [segF_one, yPt_one_eq_yTop, xInY_yTop, zArcAPt_one, xInZ_zTop]
    · exact Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inl
        ⟨i, u, lt_of_le_of_ne u.2.2 hu1, rfl⟩))))

/-- For `s.2 ≠ []`, `u(Y_f) ∩ u(Z_s) = {t}`. -/
theorem range_xInY_inter_range_xInZ_ne_nil {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) {s : LambdaIdx f} (hs : s.2 ≠ []) :
    range (xInY f hf_cnt) ∩ range (xInZ f hf_cnt s) = {xTop f hf_cnt} := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    have hzy : xInZ f hf_cnt s z = xInY f hf_cnt y := hz.trans hy.symm
    have hr : relX f hf_cnt (wInZ f s z) (wInY f y) := Quotient.exact hzy
    rcases hr with heq | ⟨hz_top, _⟩ | h12 | h21
    · exact (wInY_ne_wInZ f y s z heq.symm).elim
    · rw [wInZ_mem_topClass_iff] at hz_top
      subst hz_top
      rw [← hz, xInZ_zTop]
    · rcases h12 with ⟨_, _, _, hpq⟩ | ⟨_, _, _, _, hpq⟩ | ⟨_, _, _, hpq⟩
      · exact (wInY_ne_wInZ f y _ _ (Prod.mk.inj hpq).2).elim
      · exact (wInY_ne_wInZ f y _ _ (Prod.mk.inj hpq).2).elim
      · exact (wInY_ne_wInZ f y _ _ (Prod.mk.inj hpq).2).elim
    · rcases h21 with ⟨i', _, _, hpq⟩ | ⟨_, _, _, _, hpq⟩ | ⟨_, _, _, hpq⟩
      · obtain ⟨_, hp2⟩ := Prod.mk.inj hpq
        obtain ⟨hs', _⟩ := (wInZ_eq_iff f).mp hp2
        exact (hs (Prod.mk.inj hs').2).elim
      · exact (wInY_ne_wInZ f y _ _ (Prod.mk.inj hpq).1).elim
      · exact (wInY_ne_wInZ f y _ _ (Prod.mk.inj hpq).1).elim
  · rintro rfl
    exact ⟨⟨yTop f, xInY_yTop f hf_cnt⟩, ⟨zTop, xInZ_zTop f hf_cnt s⟩⟩

/-- Intersection `u(Z_s) ∩ u(Z_{s ⌢ tag}) = u(A_{s ⌢ tag})`. -/
theorem range_xInZ_inter_range_xInZ_append {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) (s : LambdaIdx f) (tag : StepTag) :
    range (xInZ f hf_cnt s) ∩ range (xInZ f hf_cnt (s.1, s.2 ++ [tag])) =
      xInZ f hf_cnt (s.1, s.2 ++ [tag]) '' zArcA := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_image]
  constructor
  · rintro ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
    have h21_eq : xInZ f hf_cnt (s.1, s.2 ++ [tag]) z₂ = xInZ f hf_cnt s z₁ :=
      hz₂.trans hz₁.symm
    have hr : relX f hf_cnt (wInZ f (s.1, s.2 ++ [tag]) z₂) (wInZ f s z₁) :=
      Quotient.exact h21_eq
    rcases hr with heq | ⟨hz₂_top, _⟩ | h12 | h21
    · obtain ⟨hs_eq, _⟩ := (wInZ_eq_iff f).mp heq
      have hlen := congrArg List.length (Prod.mk.inj hs_eq).2
      simp at hlen
    · rw [wInZ_mem_topClass_iff] at hz₂_top
      subst hz₂_top
      refine ⟨zTop, ?_, hz₂⟩
      rw [← range_zArcAPt]
      exact ⟨1, zArcAPt_one⟩
    · rcases h12 with ⟨_, _, _, hpq⟩ | ⟨s', _, _, _, hpq⟩ | ⟨s', _, _, hpq⟩
      · exact (wInY_ne_wInZ f _ _ _ (Prod.mk.inj hpq).1.symm).elim
      · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpq
        obtain ⟨rfl, _⟩ := (wInZ_eq_iff f).mp hp1
        obtain ⟨hs2, _⟩ := (wInZ_eq_iff f).mp hp2
        have hlen := congrArg List.length (Prod.mk.inj hs2).2
        simp at hlen
      · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpq
        obtain ⟨rfl, _⟩ := (wInZ_eq_iff f).mp hp1
        obtain ⟨hs2, _⟩ := (wInZ_eq_iff f).mp hp2
        have hlen := congrArg List.length (Prod.mk.inj hs2).2
        simp at hlen
    · rcases h21 with ⟨_, _, _, hpq⟩ | ⟨s', j, u, _, hpq⟩ | ⟨s', u, _, hpq⟩
      · exact (wInY_ne_wInZ f _ _ _ (Prod.mk.inj hpq).1.symm).elim
      · obtain ⟨_, hp2⟩ := Prod.mk.inj hpq
        obtain ⟨_, rfl⟩ := (wInZ_eq_iff f).mp hp2
        refine ⟨zArcAPt u, ?_, hz₂⟩
        rw [← range_zArcAPt]
        exact ⟨u, rfl⟩
      · obtain ⟨_, hp2⟩ := Prod.mk.inj hpq
        obtain ⟨_, rfl⟩ := (wInZ_eq_iff f).mp hp2
        refine ⟨zArcAPt u, ?_, hz₂⟩
        rw [← range_zArcAPt]
        exact ⟨u, rfl⟩
  · rintro ⟨z, hzA, rfl⟩
    rw [← range_zArcAPt] at hzA
    obtain ⟨u, rfl⟩ := hzA
    refine ⟨?_, ⟨zArcAPt u, rfl⟩⟩
    by_cases hu1 : u = 1
    · subst hu1
      refine ⟨zTop, ?_⟩
      rw [zArcAPt_one, xInZ_zTop, xInZ_zTop]
    · have hu1' : u < 1 := lt_of_le_of_ne u.2.2 hu1
      cases tag with
      | none =>
        refine ⟨zPt cantorOne (segF ⟨1 / 2, by norm_num, by norm_num⟩ u), ?_⟩
        exact Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨s, u, hu1', rfl⟩)))))
      | some j =>
        refine ⟨zPt (b0 j) (segF (r0 j) u), ?_⟩
        exact Quotient.sound (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨s, j, u, hu1', rfl⟩)))))

/-- If `s₁ ≠ s₂` and neither is a one-step extension of the other, `u(Z_{s₁}) ∩ u(Z_{s₂}) = {t}`. -/
theorem range_xInZ_inter_range_xInZ_eq_singleton {T : Type*} (f : cantorSet → T)
    (hf_cnt : (TwoFiberIdx f).Countable) {s₁ s₂ : LambdaIdx f} (hne : s₁ ≠ s₂)
    (h12 : ∀ tag : StepTag, s₂ ≠ (s₁.1, s₁.2 ++ [tag]))
    (h21 : ∀ tag : StepTag, s₁ ≠ (s₂.1, s₂.2 ++ [tag])) :
    range (xInZ f hf_cnt s₁) ∩ range (xInZ f hf_cnt s₂) = {xTop f hf_cnt} := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
    have h12_eq : xInZ f hf_cnt s₁ z₁ = xInZ f hf_cnt s₂ z₂ := hz₁.trans hz₂.symm
    have hr : relX f hf_cnt (wInZ f s₁ z₁) (wInZ f s₂ z₂) := Quotient.exact h12_eq
    rcases hr with heq | ⟨hz₁_top, _⟩ | g12 | g21
    · exact (hne ((wInZ_eq_iff f).mp heq).1).elim
    · rw [wInZ_mem_topClass_iff] at hz₁_top
      subst hz₁_top
      rw [← hz₁, xInZ_zTop]
    · rcases g12 with ⟨_, _, _, hpq⟩ | ⟨s', j, _, _, hpq⟩ | ⟨s', _, _, hpq⟩
      · exact (wInY_ne_wInZ f _ _ _ (Prod.mk.inj hpq).1.symm).elim
      · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpq
        obtain ⟨rfl, _⟩ := (wInZ_eq_iff f).mp hp1
        obtain ⟨hs2, _⟩ := (wInZ_eq_iff f).mp hp2
        exact (h12 (some j) hs2).elim
      · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpq
        obtain ⟨rfl, _⟩ := (wInZ_eq_iff f).mp hp1
        obtain ⟨hs2, _⟩ := (wInZ_eq_iff f).mp hp2
        exact (h12 none hs2).elim
    · rcases g21 with ⟨_, _, _, hpq⟩ | ⟨s', j, _, _, hpq⟩ | ⟨s', _, _, hpq⟩
      · exact (wInY_ne_wInZ f _ _ _ (Prod.mk.inj hpq).1.symm).elim
      · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpq
        obtain ⟨rfl, _⟩ := (wInZ_eq_iff f).mp hp1
        obtain ⟨hs1, _⟩ := (wInZ_eq_iff f).mp hp2
        exact (h21 (some j) hs1).elim
      · obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpq
        obtain ⟨rfl, _⟩ := (wInZ_eq_iff f).mp hp1
        obtain ⟨hs1, _⟩ := (wInZ_eq_iff f).mp hp2
        exact (h21 none hs1).elim
  · rintro rfl
    exact ⟨⟨zTop, xInZ_zTop f hf_cnt s₁⟩, ⟨zTop, xInZ_zTop f hf_cnt s₂⟩⟩

private lemma isPreconnected_of_isArcSubset {X : Type*} [TopologicalSpace X] {A : Set X}
    (h : IsArcSubset A) : IsPreconnected A := by
  obtain ⟨e⟩ := h
  have hconn : IsConnected (range (Subtype.val ∘ e.symm)) :=
    isConnected_range (continuous_subtype_val.comp e.symm.continuous)
  have hrng : range (Subtype.val ∘ e.symm) = A := by
    ext x
    simp only [mem_range, Function.comp_apply]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (e.symm t).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  rw [← hrng]
  exact hconn.isPreconnected

private theorem connectedSpace_quotientY {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) : ConnectedSpace (QuotientY f) := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY f) :=
    t2Space_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  refine { isPreconnected_univ := ?_, toNonempty := ⟨yTop f⟩ }
  have huniv : (univ : Set (QuotientY f)) = ⋃ c : cantorSet, yRayFull f c := by
    ext y
    simp only [mem_univ, mem_iUnion, true_iff]
    obtain ⟨⟨c, r⟩, rfl⟩ := Quotient.exists_rep y
    exact ⟨c, r, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩
  rw [huniv]
  refine isPreconnected_iUnion ⟨yTop f, mem_iInter.mpr fun c ↦
    ⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, yPt_one_eq_yTop f c⟩⟩ ?_
  intro c
  exact isPreconnected_of_isArcSubset (isArcBetween_yRay hf_cont c zero_lt_one).isArcSubset

private theorem connectedSpace_quotientZ : ConnectedSpace QuotientZ := by
  refine { isPreconnected_univ := ?_, toNonempty := ⟨zTop⟩ }
  have huniv : (univ : Set QuotientZ) = ⋃ c : cantorSet, zRayFull c := by
    ext z
    simp only [mem_univ, mem_iUnion, true_iff]
    obtain ⟨y, rfl⟩ := surjective_pMap z
    obtain ⟨⟨c, r⟩, rfl⟩ := Quotient.exists_rep y
    exact ⟨c, r, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩
  rw [huniv]
  refine isPreconnected_iUnion ⟨zTop, mem_iInter.mpr fun c ↦
    ⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, zPt_one_eq_zTop c⟩⟩ ?_
  intro c
  by_cases hc0 : c = cantorZero
  · subst hc0
    have heq : zRayFull cantorZero = zArcA := by
      rw [← range_zArcAPt]
      ext z
      exact ⟨by rintro ⟨r, _, rfl⟩; exact ⟨r, rfl⟩,
        by rintro ⟨r, rfl⟩; exact ⟨r, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩⟩
    rw [heq]
    exact isPreconnected_of_isArcSubset isArcBetween_zArcA.isArcSubset
  · by_cases hc1 : c = cantorOne
    · subst hc1
      have hsplit : zRayFull cantorOne =
          zRay cantorOne 0 ⟨1 / 2, by norm_num, by norm_num⟩ ∪
          zRay cantorOne ⟨1 / 2, by norm_num, by norm_num⟩ 1 := by
        ext z
        constructor
        · rintro ⟨r, _, rfl⟩
          rcases le_total (r : ℝ) (1 / 2) with hle | hge
          · exact Or.inl ⟨r, ⟨unitInterval.nonneg', hle⟩, rfl⟩
          · exact Or.inr ⟨r, ⟨Subtype.coe_le_coe.mp hge, unitInterval.le_one'⟩, rfl⟩
        · rintro (⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) <;>
            exact ⟨r, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, rfl⟩
      rw [hsplit]
      refine (isPreconnected_of_isArcSubset isArcBetween_zRay_one_low.isArcSubset).union
        (zPt cantorOne ⟨1 / 2, by norm_num, by norm_num⟩)
        ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨unitInterval.nonneg', le_rfl⟩, rfl⟩
        ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨le_rfl, unitInterval.le_one'⟩, rfl⟩
        (isPreconnected_of_isArcSubset isArcBetween_zRay_one_high.isArcSubset)
    · exact isPreconnected_of_isArcSubset (isArcBetween_zRay_of_ne hc0 hc1 zero_lt_one).isArcSubset

/-- `BroomSpace f hf_cnt` is a metric continuum
(`CompactSpace ∧ ConnectedSpace ∧ MetrizableSpace`). -/
theorem isMetricContinuum_broomSpace {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) (hf_cnt : (TwoFiberIdx f).Countable) :
    IsMetricContinuum (BroomSpace f hf_cnt) := by
  have : ConnectedSpace (QuotientY f) := connectedSpace_quotientY hf_cont
  have : ConnectedSpace QuotientZ := connectedSpace_quotientZ
  have : MetrizableSpace (BroomSpace f hf_cnt) := metrizableSpace_broomSpace hf_cont hf_cnt
  refine ⟨inferInstance,
    { isPreconnected_univ := ?_, toNonempty := ⟨xTop f hf_cnt⟩ }, inferInstance⟩
  let piece : Option (LambdaIdx f) → Set (BroomSpace f hf_cnt)
    | none => range (xInY f hf_cnt)
    | some s => range (xInZ f hf_cnt s)
  have huniv : (univ : Set (BroomSpace f hf_cnt)) = ⋃ k : Option (LambdaIdx f), piece k := by
    ext x
    simp only [mem_univ, mem_iUnion, true_iff]
    obtain ⟨w, rfl⟩ := Quotient.exists_rep x
    obtain ⟨p, rfl⟩ := Quotient.exists_rep w
    cases p with
    | inl y => exact ⟨none, y, rfl⟩
    | inr oz =>
      induction oz using OnePoint.rec with
      | infty =>
        refine ⟨none, yTop f, ?_⟩
        rw [xInY_yTop]
        exact Quotient.sound (Or.inl (Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      | coe sz => exact ⟨some sz.1, sz.2, rfl⟩
  rw [huniv]
  refine isPreconnected_iUnion ⟨xTop f hf_cnt, mem_iInter.mpr ?_⟩ ?_
  · rintro (_ | s)
    · exact ⟨yTop f, xInY_yTop f hf_cnt⟩
    · exact ⟨zTop, xInZ_zTop f hf_cnt s⟩
  · rintro (_ | s)
    · exact (isConnected_range
        ((continuous_uMap f hf_cnt).comp (continuous_wInY f))).isPreconnected
    · exact (isConnected_range
        ((continuous_uMap f hf_cnt).comp (continuous_wInZ f s))).isPreconnected

/-- `smallInductiveDimension (BroomSpace f hf_cnt) = 1` whenever `T` is connected (and thus
uncountable and nontrivial). -/
theorem smallInductiveDimension_broomSpace {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [ConnectedSpace T] [T2Space T] {f : cantorSet → T} (hf_cont : Continuous f)
    (hf_surj : Function.Surjective f) (hf_le2 : ∀ y : T, (f ⁻¹' {y}).encard ≤ 2)
    (hf_cnt : (TwoFiberIdx f).Countable) :
    smallInductiveDimension (BroomSpace f hf_cnt) = 1 := by
  have : T2Space (BroomSpace f hf_cnt) := t2Space_broomSpace hf_cont hf_cnt
  have : SecondCountableTopology (BroomSpace f hf_cnt) :=
    secondCountableTopology_broomSpace hf_cont hf_cnt
  have : MetrizableSpace (BroomSpace f hf_cnt) := metrizableSpace_broomSpace hf_cont hf_cnt
  have : Countable (LambdaIdx f) := countable_lambdaIdx f hf_cnt
  have hdim1 : HasCoveringDimLE (BroomSpace f hf_cnt) 1 := by
    let piece : Option (LambdaIdx f) → Set (BroomSpace f hf_cnt)
      | none => range (xInY f hf_cnt)
      | some s => range (xInZ f hf_cnt s)
    refine hasCoveringDimLE_of_countable_closed_union (F := piece) ?_ ?_ ?_
    · rintro (_ | s)
      · exact (isClosedEmbedding_xInY hf_cont hf_cnt).isClosed_range
      · exact (isClosedEmbedding_xInZ hf_cont hf_cnt s).isClosed_range
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨w, rfl⟩ := Quotient.exists_rep x
      obtain ⟨p, rfl⟩ := Quotient.exists_rep w
      cases p with
      | inl y => exact ⟨none, y, rfl⟩
      | inr oz =>
        induction oz using OnePoint.rec with
        | infty =>
          refine ⟨none, yTop f, ?_⟩
          rw [xInY_yTop]
          exact Quotient.sound (Or.inl (Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        | coe sz => exact ⟨some sz.1, sz.2, rfl⟩
    · rintro (_ | s)
      · let eY : QuotientY f ≃ₜ range (xInY f hf_cnt) :=
          (isClosedEmbedding_xInY hf_cont hf_cnt).isEmbedding.toHomeomorph
        exact (eY.hasCoveringDimLE 1).mp
          (hasCoveringDimLE_quotientY hf_cont hf_surj hf_le2 hf_cnt)
      · let eZ : QuotientZ ≃ₜ range (xInZ f hf_cnt s) :=
          (isClosedEmbedding_xInZ hf_cont hf_cnt s).isEmbedding.toHomeomorph
        exact (eZ.hasCoveringDimLE 1).mp hasCoveringDimLE_quotientZ
  have hnot0 : ¬ HasCoveringDimLE (BroomSpace f hf_cnt) 0 := by
    intro h0
    have hzero : ZeroDimensionalSpace (BroomSpace f hf_cnt) :=
      zeroDimensionalSpace_of_hasCoveringDimLE_zero h0
    have huncnt : ¬ Countable T :=
      (uncountable_and_twoFibers_nonempty f hf_cont hf_surj hf_le2 hf_cnt).1
    have hnontriv : Nontrivial T := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact huncnt inferInstance
    obtain ⟨t₁, t₂, ht12⟩ := exists_pair_ne T
    let embT : T → BroomSpace f hf_cnt := (xInY f hf_cnt) ∘ (tEmbed f hf_surj)
    have hembT_inj : Function.Injective embT :=
      (xInY_injective f hf_cnt).comp (isClosedEmbedding_tEmbed hf_cont hf_surj).injective
    have hx12 : embT t₁ ≠ embT t₂ := fun h ↦ ht12 (hembT_inj h)
    rw [zeroDimensionalSpace_iff_forall_isOpen] at hzero
    obtain ⟨U, hU_clopen, hx₁U, hx₂U⟩ :=
      hzero (embT t₁) {embT t₂}ᶜ isOpen_compl_singleton hx12
    have hconn : ConnectedSpace (BroomSpace f hf_cnt) :=
      (isMetricContinuum_broomSpace hf_cont hf_cnt).2.1
    have hsub_univ := hU_clopen.eq_univ ⟨embT t₁, hx₁U⟩
    have hx₂_in : embT t₂ ∈ U := hsub_univ ▸ mem_univ _
    exact hx₂U hx₂_in rfl
  exact smallInductiveDimension_eq_one_of_le hdim1 hnot0

end QuotientSpaceX

end Papers.arxiv_2604_12517
