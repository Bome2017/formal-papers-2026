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

public import Papers.arxiv_2604_12517.DimensionAndCantor

import PaperLib.Topology.Connected.Continuum
import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.SeparableCoincidence
import Mathlib.Topology.Constructions
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The Cantor Fan $F$ and the Quotient Continuum $Y_f$

This module constructs and establishes the topological, arc-structure, and covering-dimension
properties of the Cantor fan $F$ and the quotient continuum $Y_f$ in Section 3 of Vejnar
(`arXiv:2604.12517`):

- General closed-equivalence-relation quotient machinery on compact Hausdorff second-countable
  spaces (`isClosedMap_quotient_mk_of_isClosed_rel`, `t2Space_quotient_of_isClosed_rel`,
  `secondCountableTopology_quotient_of_isClosed_rel`, `metrizableSpace_quotient_of_isClosed_rel`),
  plus injective-interval arc characterization (`isArcBetween_range_of_injective`) and
  two-arc simple-closed-curve embedding (`exists_circle_embedding_of_two_arcs`).
- The Cantor fan `CantorFan` ($F = (C \times I) / (C \times \{1\})$) with top point `fTop` and
  covering dimension at most `1` (`hasCoveringDimLE_cantorFan`).
- The quotient continuum `QuotientY f` ($Y_f$) obtained from `CantorFan` by identifying `(a, 0)`
  and `(b, 0)` whenever `f a = f b`, containing a closed embedded copy `tEmbed f hf_surj` of `T`,
  covering dimension at most `1` (`hasCoveringDimLE_quotientY`), and simple closed curves
  `yRayFull f a ∪ yRayFull f b` whenever `a ≠ b` and `f a = f b`.

## Main declarations

- `Papers.arxiv_2604_12517.isClosedMap_quotient_mk_of_isClosed_rel`
- `Papers.arxiv_2604_12517.t2Space_quotient_of_isClosed_rel`
- `Papers.arxiv_2604_12517.secondCountableTopology_quotient_of_isClosed_rel`
- `Papers.arxiv_2604_12517.metrizableSpace_quotient_of_isClosed_rel`
- `Papers.arxiv_2604_12517.exists_circle_embedding_of_two_arcs`
- `Papers.arxiv_2604_12517.CantorFan`, `Papers.arxiv_2604_12517.fPt`,
  `Papers.arxiv_2604_12517.fTop`, `Papers.arxiv_2604_12517.hasCoveringDimLE_cantorFan`
- `Papers.arxiv_2604_12517.QuotientY`, `Papers.arxiv_2604_12517.yPt`,
  `Papers.arxiv_2604_12517.yTop`, `Papers.arxiv_2604_12517.qMap`,
  `Papers.arxiv_2604_12517.tEmbed`, `Papers.arxiv_2604_12517.isClosedEmbedding_tEmbed`,
  `Papers.arxiv_2604_12517.hasCoveringDimLE_quotientY`, `Papers.arxiv_2604_12517.yRay`,
  `Papers.arxiv_2604_12517.yRayFull`, `Papers.arxiv_2604_12517.isArcBetween_yRay`,
  `Papers.arxiv_2604_12517.isArcBetween_yRay_union_tail`,
  `Papers.arxiv_2604_12517.exists_circle_in_quotientY`

## Source correspondence

- `main.tex`, Section 3 (`mainsection`, lines 181–192 and
  319–338).
-/

@[expose] public section

namespace Papers.arxiv_2604_12517

open Set Filter Topology TopologicalSpace

section ClosedQuotientAndArcHelpers

/-- If `s : Setoid α` on a compact space `α` has closed graph in `α × α`, then the quotient map
`Quotient.mk s` is a closed map. -/
theorem isClosedMap_quotient_mk_of_isClosed_rel {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] (s : Setoid α) (hs : IsClosed {p : α × α | s.r p.1 p.2}) :
    IsClosedMap (Quotient.mk s) := by
  intro K hK
  have hpre : IsClosed (Quotient.mk s ⁻¹' (Quotient.mk s '' K)) := by
    have heq : Quotient.mk s ⁻¹' (Quotient.mk s '' K) =
        Prod.snd '' ({p : α × α | s.r p.1 p.2} ∩ (K ×ˢ univ)) := by
      ext y
      simp only [mem_preimage, mem_image, Quotient.eq, mem_inter_iff, mem_ofPred_eq, mem_prod,
        mem_univ, and_true, Prod.exists, exists_eq_right]
      exact ⟨fun ⟨x, hxK, hxy⟩ ↦ ⟨x, hxy, hxK⟩, fun ⟨x, hxy, hxK⟩ ↦ ⟨x, hxK, hxy⟩⟩
    rw [heq]
    have hcomp : IsCompact ({p : α × α | s.r p.1 p.2} ∩ (K ×ˢ univ)) :=
      (hs.inter (hK.prod isClosed_univ)).isCompact
    exact (hcomp.image continuous_snd).isClosed
  exact isClosed_coinduced.mpr hpre

/-- If `s : Setoid α` on a compact Hausdorff space `α` has closed graph in `α × α`, then
`Quotient s` is Hausdorff (`T2Space`). -/
theorem t2Space_quotient_of_isClosed_rel {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [T2Space α] (s : Setoid α) (hs : IsClosed {p : α × α | s.r p.1 p.2}) :
    T2Space (Quotient s) := by
  have hclosed : IsClosedMap (Quotient.mk s) := isClosedMap_quotient_mk_of_isClosed_rel s hs
  rw [t2Space_iff]
  intro q₁ q₂ hne
  obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
  let C₁ : Set α := {y | s.r x₁ y}
  let C₂ : Set α := {y | s.r x₂ y}
  have hC₁_closed : IsClosed C₁ := hs.preimage (Continuous.prodMk_right x₁)
  have hC₂_closed : IsClosed C₂ := hs.preimage (Continuous.prodMk_right x₂)
  have hdisj : Disjoint C₁ C₂ := by
    rw [disjoint_left]
    intro y hy₁ hy₂
    exact hne (Quotient.sound (s.trans hy₁ (s.symm hy₂)))
  obtain ⟨U, V, hUo, hVo, hC₁U, hC₂V, hUV⟩ :=
    normal_separation hC₁_closed hC₂_closed hdisj
  let U' : Set (Quotient s) := (Quotient.mk s '' Uᶜ)ᶜ
  let V' : Set (Quotient s) := (Quotient.mk s '' Vᶜ)ᶜ
  refine ⟨U', V', (hclosed Uᶜ hUo.isClosed_compl).isOpen_compl,
    (hclosed Vᶜ hVo.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨y, hyUc, hyq⟩
    exact hyUc (hC₁U (Quotient.exact hyq.symm))
  · rintro ⟨y, hyVc, hyq⟩
    exact hyVc (hC₂V (Quotient.exact hyq.symm))
  · rw [disjoint_left]
    rintro q hqU hqV
    obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    have hzU : z ∈ U := not_not.mp fun hzUc ↦ hqU ⟨z, hzUc, rfl⟩
    have hzV : z ∈ V := not_not.mp fun hzVc ↦ hqV ⟨z, hzVc, rfl⟩
    exact disjoint_left.mp hUV hzU hzV

/-- If `s : Setoid α` on a compact Hausdorff second-countable space `α` has closed graph in
`α × α`, then `Quotient s` is second-countable. -/
theorem secondCountableTopology_quotient_of_isClosed_rel {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [T2Space α] [SecondCountableTopology α] (s : Setoid α)
    (hs : IsClosed {p : α × α | s.r p.1 p.2}) :
    SecondCountableTopology (Quotient s) := by
  have : T2Space (Quotient s) := t2Space_quotient_of_isClosed_rel s hs
  exact secondCountableTopology_of_isClosedMap_surjective continuous_quotient_mk'
    (isClosedMap_quotient_mk_of_isClosed_rel s hs) Quotient.mk_surjective
    fun _ ↦ (isClosed_singleton.preimage continuous_quotient_mk').isCompact

/-- If `s : Setoid α` on a compact Hausdorff second-countable space `α` has closed graph in
`α × α`, then `Quotient s` is metrizable. -/
theorem metrizableSpace_quotient_of_isClosed_rel {α : Type*} [TopologicalSpace α]
    [CompactSpace α] [T2Space α] [SecondCountableTopology α] (s : Setoid α)
    (hs : IsClosed {p : α × α | s.r p.1 p.2}) :
    MetrizableSpace (Quotient s) := by
  have : T2Space (Quotient s) := t2Space_quotient_of_isClosed_rel s hs
  have : SecondCountableTopology (Quotient s) :=
    secondCountableTopology_quotient_of_isClosed_rel s hs
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable (Quotient s)

/-- Any continuous injection `φ : unitInterval → X` into a Hausdorff space `X` parameterizes an
arc between `φ 0` and `φ 1`. -/
theorem isArcBetween_range_of_injective {X : Type*} [TopologicalSpace X] [T2Space X]
    {φ : unitInterval → X} (hcont : Continuous φ) (hinj : Function.Injective φ) :
    IsArcBetween (range φ) (φ 0) (φ 1) :=
  ⟨φ, (hcont.isClosedEmbedding hinj).isEmbedding, rfl, rfl, rfl⟩

/-- Two arcs `K₁, K₂` between distinct points `x, y` in a Hausdorff space `X` whose intersection is
`{x, y}` form a simple closed curve `Circle ↪ X` onto `K₁ ∪ K₂`. -/
theorem exists_circle_embedding_of_two_arcs {X : Type*} [TopologicalSpace X] [T2Space X]
    {K₁ K₂ : Set X} {x y : X} (h₁ : IsArcBetween K₁ x y) (h₂ : IsArcBetween K₂ x y)
    (hinter : K₁ ∩ K₂ = {x, y}) :
    ∃ e : Circle → X, Topology.IsEmbedding e ∧ range e = K₁ ∪ K₂ := by
  classical
  obtain ⟨f₁, hf₁_emb, hf₁_rng, hf₁_0, hf₁_1⟩ := h₁
  obtain ⟨f₂, hf₂_emb, hf₂_rng, hf₂_0, hf₂_1⟩ := h₂
  have hcircle_re : ∀ z : Circle, -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
    intro z
    have hre := Complex.abs_re_le_norm (z : ℂ)
    rw [mem_sphere_zero_iff_norm.mp z.2] at hre
    exact abs_le.mp hre
  have hcircle_sq : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    intro z
    have hnorm : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.2]; norm_num
    rw [Complex.normSq_apply] at hnorm
    linarith
  let param : Circle → unitInterval := fun z ↦
    ⟨(1 - (z : ℂ).re) / 2,
      by obtain ⟨h1, h2⟩ := hcircle_re z; linarith,
      by obtain ⟨h1, h2⟩ := hcircle_re z; linarith⟩
  have hparam_cont : Continuous param := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)).div_const 2
  have hparam_zero : ∀ z : Circle, param z = 0 ↔ z = 1 := by
    intro z
    constructor
    · intro hz
      have hre : (z : ℂ).re = 1 := by
        have hv := congrArg Subtype.val hz
        dsimp [param] at hv
        linarith
      have hsq := hcircle_sq z
      have him : (z : ℂ).im = 0 := by nlinarith
      exact Subtype.ext (Complex.ext hre him)
    · rintro rfl
      ext; dsimp [param]; norm_num
  have hparam_one : ∀ z : Circle, param z = 1 ↔ z = -1 := by
    intro z
    constructor
    · intro hz
      have hre : (z : ℂ).re = -1 := by
        have hv := congrArg Subtype.val hz
        dsimp [param] at hv
        linarith
      have hsq := hcircle_sq z
      have him : (z : ℂ).im = 0 := by nlinarith
      exact Subtype.ext (Complex.ext hre (him.trans (by simp)))
    · rintro rfl
      ext; dsimp [param]; norm_num
  let e : Circle → X := fun z ↦
    if 0 ≤ (z : ℂ).im then f₁ (param z) else f₂ (param z)
  have he_cont : Continuous e := by
    refine Continuous.if_le (hf₁_emb.continuous.comp hparam_cont)
      (hf₂_emb.continuous.comp hparam_cont) continuous_const
      (Complex.continuous_im.comp continuous_subtype_val) ?_
    intro z him0
    have hsq := hcircle_sq z
    have hre_sq : (z : ℂ).re ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hre_sq with hre1 | hrem1
    · have hz1 : z = 1 := Subtype.ext (Complex.ext hre1 (him0.symm.trans (by simp)))
      rw [hz1, (hparam_zero 1).mpr rfl, hf₁_0, hf₂_0]
    · have hzm1 : z = -1 := Subtype.ext (Complex.ext hrem1 (him0.symm.trans (by simp)))
      rw [hzm1, (hparam_one (-1)).mpr rfl, hf₁_1, hf₂_1]
  have hsemi_inj : ∀ z₁ z₂ : Circle, param z₁ = param z₂ →
      (0 ≤ (z₁ : ℂ).im ∧ 0 ≤ (z₂ : ℂ).im ∨ (z₁ : ℂ).im ≤ 0 ∧ (z₂ : ℂ).im ≤ 0) → z₁ = z₂ := by
    intro z₁ z₂ hp hsign
    have hre : (z₁ : ℂ).re = (z₂ : ℂ).re := by
      have hv := congrArg Subtype.val hp
      dsimp [param] at hv
      linarith
    have hsq1 := hcircle_sq z₁
    have hsq2 := hcircle_sq z₂
    have him_sq : (z₁ : ℂ).im ^ 2 = (z₂ : ℂ).im ^ 2 := by
      calc (z₁ : ℂ).im ^ 2 = 1 - (z₁ : ℂ).re ^ 2 := by linarith
        _ = 1 - (z₂ : ℂ).re ^ 2 := by rw [hre]
        _ = (z₂ : ℂ).im ^ 2 := by linarith
    have him : (z₁ : ℂ).im = (z₂ : ℂ).im := by
      rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
    exact Subtype.ext (Complex.ext hre him)
  have he_inj : Function.Injective e := by
    intro z₁ z₂ heq
    dsimp [e] at heq
    split_ifs at heq with h1 h2 h2
    · exact hsemi_inj z₁ z₂ (hf₁_emb.injective heq) (Or.inl ⟨h1, h2⟩)
    · have hmem : f₁ (param z₁) ∈ K₁ ∩ K₂ :=
        ⟨hf₁_rng ▸ mem_range_self _, heq ▸ hf₂_rng ▸ mem_range_self _⟩
      rw [hinter] at hmem
      rcases hmem with hx | hy
      · have hp1 : param z₁ = 0 := hf₁_emb.injective (hx.trans hf₁_0.symm)
        have hp2 : param z₂ = 0 := hf₂_emb.injective (heq.symm.trans (hx.trans hf₂_0.symm))
        exact ((hparam_zero z₁).mp hp1).trans ((hparam_zero z₂).mp hp2).symm
      · have hp1 : param z₁ = 1 := hf₁_emb.injective (hy.trans hf₁_1.symm)
        have hp2 : param z₂ = 1 := hf₂_emb.injective (heq.symm.trans (hy.trans hf₂_1.symm))
        exact ((hparam_one z₁).mp hp1).trans ((hparam_one z₂).mp hp2).symm
    · have hmem : f₂ (param z₁) ∈ K₁ ∩ K₂ :=
        ⟨heq ▸ hf₁_rng ▸ mem_range_self _, hf₂_rng ▸ mem_range_self _⟩
      rw [hinter] at hmem
      rcases hmem with hx | hy
      · have hp1 : param z₁ = 0 := hf₂_emb.injective (hx.trans hf₂_0.symm)
        have hp2 : param z₂ = 0 := hf₁_emb.injective (heq.symm.trans (hx.trans hf₁_0.symm))
        exact ((hparam_zero z₁).mp hp1).trans ((hparam_zero z₂).mp hp2).symm
      · have hp1 : param z₁ = 1 := hf₂_emb.injective (hy.trans hf₂_1.symm)
        have hp2 : param z₂ = 1 := hf₁_emb.injective (heq.symm.trans (hy.trans hf₁_1.symm))
        exact ((hparam_one z₁).mp hp1).trans ((hparam_one z₂).mp hp2).symm
    · exact hsemi_inj z₁ z₂ (hf₂_emb.injective heq)
        (Or.inr ⟨le_of_not_ge h1, le_of_not_ge h2⟩)
  refine ⟨e, (he_cont.isClosedEmbedding he_inj).isEmbedding, ?_⟩
  ext w
  simp only [mem_range, mem_union]
  constructor
  · rintro ⟨z, rfl⟩
    dsimp [e]
    split_ifs
    · exact Or.inl (hf₁_rng ▸ mem_range_self _)
    · exact Or.inr (hf₂_rng ▸ mem_range_self _)
  · rintro (hw1 | hw2)
    · obtain ⟨t, rfl⟩ := hf₁_rng ▸ hw1
      let re_val : ℝ := 1 - 2 * (t : ℝ)
      let im_val : ℝ := Real.sqrt (1 - re_val ^ 2)
      have hsq : re_val ^ 2 + im_val ^ 2 = 1 := by
        have hnonneg : 0 ≤ 1 - re_val ^ 2 := by
          have ht0 : (0 : ℝ) ≤ t := t.2.1
          have ht1 : (t : ℝ) ≤ 1 := t.2.2
          dsimp [re_val]
          nlinarith
        dsimp [im_val]
        rw [Real.sq_sqrt hnonneg]
        ring
      let z : Circle := ⟨⟨re_val, im_val⟩, by
        refine mem_sphere_zero_iff_norm.mpr ?_
        rw [Complex.norm_def, Complex.normSq_apply]
        have : re_val * re_val + im_val * im_val = 1 := by linarith
        rw [this, Real.sqrt_one]⟩
      have hpt : param z = t := by
        ext; dsimp [param, z, re_val]; ring
      have him_nonneg : 0 ≤ (z : ℂ).im := Real.sqrt_nonneg _
      refine ⟨z, ?_⟩
      simp [e, him_nonneg, hpt]
    · obtain ⟨t, rfl⟩ := hf₂_rng ▸ hw2
      let re_val : ℝ := 1 - 2 * (t : ℝ)
      let im_val : ℝ := -Real.sqrt (1 - re_val ^ 2)
      have hsq : re_val ^ 2 + im_val ^ 2 = 1 := by
        have hnonneg : 0 ≤ 1 - re_val ^ 2 := by
          have ht0 : (0 : ℝ) ≤ t := t.2.1
          have ht1 : (t : ℝ) ≤ 1 := t.2.2
          dsimp [re_val]
          nlinarith
        dsimp [im_val]
        have : (-Real.sqrt (1 - re_val ^ 2)) ^ 2 = Real.sqrt (1 - re_val ^ 2) ^ 2 := neg_sq _
        rw [this, Real.sq_sqrt hnonneg]
        ring
      let z : Circle := ⟨⟨re_val, im_val⟩, by
        refine mem_sphere_zero_iff_norm.mpr ?_
        rw [Complex.norm_def, Complex.normSq_apply]
        have : re_val * re_val + im_val * im_val = 1 := by linarith
        rw [this, Real.sqrt_one]⟩
      have hpt : param z = t := by
        ext; dsimp [param, z, re_val]; ring
      by_cases him0 : 0 ≤ (z : ℂ).im
      · have hsqrt0 : Real.sqrt (1 - re_val ^ 2) = 0 := by
          have : (z : ℂ).im = -Real.sqrt (1 - re_val ^ 2) := rfl
          have hnonneg := Real.sqrt_nonneg (1 - re_val ^ 2)
          linarith
        have hre_sq : re_val ^ 2 = 1 := by nlinarith
        rcases sq_eq_one_iff.mp hre_sq with hre1 | hrem1
        · have ht0 : t = 0 := by
            ext; dsimp [re_val] at hre1; change (t : ℝ) = 0; linarith
          refine ⟨1, ?_⟩
          simp [e, (hparam_zero 1).mpr rfl, ht0, hf₁_0, hf₂_0]
        · have ht1 : t = 1 := by
            ext; dsimp [re_val] at hrem1; change (t : ℝ) = 1; linarith
          refine ⟨-1, ?_⟩
          simp [e, (hparam_one (-1)).mpr rfl, ht1, hf₁_1, hf₂_1]
      · refine ⟨z, ?_⟩
        simp [e, him0, hpt]

/-- `cantorSet × unitInterval` has covering dimension at most `1`. -/
theorem hasCoveringDimLE_cantorProdUnitInterval :
    HasCoveringDimLE (cantorSet × unitInterval) 1 := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have hC0 : HasCoveringDimLE cantorSet 0 :=
    hasCoveringDimLE_iff_hasSmallInductiveDimensionLE.mpr zeroDimensionalSpace_cantorSet
  exact hC0.prod_Icc 0 1

end ClosedQuotientAndArcHelpers

section CantorFanSpace

/-- Equivalence relation on `cantorSet × unitInterval` collapsing `cantorSet × {1}` to a single
point, defining the Cantor fan `F`. -/
def setoidF : Setoid (cantorSet × unitInterval) where
  r p q := p = q ∨ (p.2 = 1 ∧ q.2 = 1)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro p q (rfl | ⟨h1, h2⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, h1⟩
      trans := by
        rintro p q r (rfl | ⟨hp, hq⟩) (rfl | ⟨_, hr⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨‹_›, hr⟩
        · exact Or.inr ⟨hp, hq⟩
        · exact Or.inr ⟨hp, hr⟩ }

theorem isClosed_relF : IsClosed {pq : (cantorSet × unitInterval) × (cantorSet × unitInterval) |
    setoidF.r pq.1 pq.2} := by
  have heq : {pq : (cantorSet × unitInterval) × (cantorSet × unitInterval) | setoidF.r pq.1 pq.2} =
      diagonal (cantorSet × unitInterval) ∪
      ({p : cantorSet × unitInterval | p.2 = 1} ×ˢ {q : cantorSet × unitInterval | q.2 = 1}) := by
    ext ⟨p, q⟩
    change (p = q ∨ p.2 = 1 ∧ q.2 = 1) ↔
      (p, q) ∈ diagonal (cantorSet × unitInterval) ∪
        ({p : cantorSet × unitInterval | p.2 = 1} ×ˢ {q : cantorSet × unitInterval | q.2 = 1})
    simp only [mem_union, diagonal, mem_prod, mem_ofPred_eq]
  rw [heq]
  have h1 : IsClosed {p : cantorSet × unitInterval | p.2 = 1} :=
    isClosed_singleton.preimage continuous_snd
  exact isClosed_diagonal.union (h1.prod h1)

/-- The Cantor fan `F = (C × [0, 1]) / (C × {1})`. -/
abbrev CantorFan : Type := Quotient setoidF

instance : CompactSpace CantorFan := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  exact Quotient.compactSpace

instance : T2Space CantorFan := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  exact t2Space_quotient_of_isClosed_rel setoidF isClosed_relF

instance : SecondCountableTopology CantorFan := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  exact secondCountableTopology_quotient_of_isClosed_rel setoidF isClosed_relF

instance : MetrizableSpace CantorFan := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  exact metrizableSpace_quotient_of_isClosed_rel setoidF isClosed_relF

/-- Canonical point `[ (c, r) ]` in `CantorFan`. -/
def fPt (c : cantorSet) (r : unitInterval) : CantorFan :=
  Quotient.mk setoidF (c, r)

/-- The top vertex `t` of `CantorFan`. -/
noncomputable def fTop : CantorFan := fPt cantorZero 1

theorem fPt_eq_iff {c₁ c₂ : cantorSet} {r₁ r₂ : unitInterval} :
    fPt c₁ r₁ = fPt c₂ r₂ ↔ (c₁ = c₂ ∧ r₁ = r₂) ∨ (r₁ = 1 ∧ r₂ = 1) := by
  change Quotient.mk setoidF (c₁, r₁) = Quotient.mk setoidF (c₂, r₂) ↔ _
  rw [Quotient.eq]
  change ((c₁, r₁) = (c₂, r₂) ∨ (c₁, r₁).2 = 1 ∧ (c₂, r₂).2 = 1) ↔ _
  rw [Prod.mk.injEq]

theorem fPt_one_eq_fTop (c : cantorSet) : fPt c 1 = fTop :=
  fPt_eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- `CantorFan` has covering dimension at most `1`. -/
theorem hasCoveringDimLE_cantorFan : HasCoveringDimLE CantorFan 1 := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let b : ℕ → unitInterval := fun n ↦
    ⟨1 - 1 / ((n : ℝ) + 2), by
      constructor
      · have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
        linarith⟩
  have hb_lt_one : ∀ n : ℕ, b n < 1 := by
    intro n
    change (b n : ℝ) < 1
    dsimp [b]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  let K : ℕ → Set (cantorSet × unitInterval) := fun n ↦ univ ×ˢ Icc 0 (b n)
  let Fset : ℕ → Set CantorFan := fun n ↦ Quotient.mk setoidF '' K n
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦ isClosed_univ.prod isClosed_Icc
  have hF_closed : ∀ n, IsClosed (Fset n) := fun n ↦
    isClosedMap_quotient_mk_of_isClosed_rel setoidF isClosed_relF (K n) (hK_closed n)
  have hcov : ({fTop} : Set CantorFan) ∪ (⋃ n : ℕ, Fset n) = univ := by
    ext x
    simp only [mem_union, mem_singleton_iff, mem_iUnion, mem_univ, iff_true]
    obtain ⟨⟨c, r⟩, rfl⟩ := Quotient.exists_rep x
    by_cases hr1 : r = 1
    · left; exact fPt_eq_iff.mpr (Or.inr ⟨hr1, rfl⟩)
    · right
      have hr_lt : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 (Subtype.coe_ne_coe.mpr hr1)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - (r : ℝ)))
      refine ⟨n, (c, r), ⟨trivial, unitInterval.nonneg', ?_⟩, rfl⟩
      change (r : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2)
      have hpos1 : 0 < 1 - (r : ℝ) := sub_pos.mpr hr_lt
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt : 1 / ((n : ℝ) + 2) < 1 - (r : ℝ) := by
        rw [div_lt_iff₀ hpos2]
        have h1 : 1 < (n : ℝ) * (1 - (r : ℝ)) := (div_lt_iff₀ hpos1).mp hn
        nlinarith
      linarith
  have hF_dim : ∀ n : ℕ, HasCoveringDimLE (Fset n) 1 := by
    intro n
    have hinj : Set.InjOn (Quotient.mk setoidF) (K n) := by
      rintro ⟨c₁, r₁⟩ h₁ ⟨c₂, r₂⟩ h₂ heq
      rcases Quotient.exact heq with h | ⟨hr₁, _⟩
      · exact h
      · exact absurd (hr₁ ▸ h₁.2.2) (not_le_of_gt (hb_lt_one n))
    have hcompK : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK_closed n).isCompact
    let g : K n → Fset n := fun p ↦ ⟨Quotient.mk setoidF p.1, p.1, p.2, rfl⟩
    have hg_cont : Continuous g :=
      ((continuous_quotient_mk' (s := setoidF)).comp continuous_subtype_val).subtype_mk _
    have hg_bij : Function.Bijective g :=
      ⟨fun p q h ↦ Subtype.ext (hinj p.2 q.2 (congrArg Subtype.val h)),
       fun ⟨_, p, hp, hpeq⟩ ↦ ⟨⟨p, hp⟩, Subtype.ext hpeq⟩⟩
    let e : K n ≃ₜ Fset n :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij) hg_cont
    exact (e.hasCoveringDimLE 1).mp
      ((hK_closed n).hasCoveringDimLE hasCoveringDimLE_cantorProdUnitInterval)
  let seq : Option ℕ → Set CantorFan
    | none => {fTop}
    | some n => Fset n
  refine hasCoveringDimLE_of_countable_closed_union (ι := Option ℕ) (F := seq) ?_ ?_ ?_
  · rintro (_ | n)
    · exact isClosed_singleton
    · exact hF_closed n
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx := hcov ▸ mem_univ x
    rcases hx with hx0 | hxn
    · exact ⟨none, hx0⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hxn
      exact ⟨some n, hn⟩
  · rintro (_ | n)
    · exact (hasCoveringDimLE_zero_of_subsingleton ({fTop} : Set CantorFan)).mono (by decide)
    · exact hF_dim n

end CantorFanSpace

section QuotientYSpace

/-- Equivalence relation on `cantorSet × unitInterval` defining `Y_f`: collapses `cantorSet × {1}`
to a point and identifies `(c₁, 0)` with `(c₂, 0)` whenever `f c₁ = f c₂`. -/
def setoidY {T : Type*} (f : cantorSet → T) : Setoid (cantorSet × unitInterval) where
  r p q := p = q ∨ (p.2 = 1 ∧ q.2 = 1) ∨ (p.2 = 0 ∧ q.2 = 0 ∧ f p.1 = f q.1)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro p q (rfl | ⟨h1, h2⟩ | ⟨h1, h2, hf⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inr (Or.inr ⟨h2, h1, hf.symm⟩)
      trans := by
        rintro p q r (rfl | ⟨hp, hq⟩ | ⟨hp, hq, hfpq⟩)
          (rfl | ⟨_, hr⟩ | ⟨hq', hr, hfqr⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨‹_›, hr⟩)
        · exact Or.inr (Or.inr ⟨‹_›, hr, hfqr⟩)
        · exact Or.inr (Or.inl ⟨hp, hq⟩)
        · exact Or.inr (Or.inl ⟨hp, hr⟩)
        · exact absurd (congrArg Subtype.val (hq.symm.trans hq')) (by norm_num)
        · exact Or.inr (Or.inr ⟨hp, hq, hfpq⟩)
        · exact absurd (congrArg Subtype.val (hq.symm.trans ‹_›)) (by norm_num)
        · exact Or.inr (Or.inr ⟨hp, hr, hfpq.trans hfqr⟩) }

theorem isClosed_relY {T : Type*} [TopologicalSpace T] [T2Space T] {f : cantorSet → T}
    (hf : Continuous f) :
    IsClosed {pq : (cantorSet × unitInterval) × (cantorSet × unitInterval) |
      (setoidY f).r pq.1 pq.2} := by
  have heq : {pq : (cantorSet × unitInterval) × (cantorSet × unitInterval) |
      (setoidY f).r pq.1 pq.2} =
      diagonal (cantorSet × unitInterval) ∪
      ({p : cantorSet × unitInterval | p.2 = 1} ×ˢ {q : cantorSet × unitInterval | q.2 = 1}) ∪
      {pq : (cantorSet × unitInterval) × (cantorSet × unitInterval) |
        pq.1.2 = 0 ∧ pq.2.2 = 0 ∧ f pq.1.1 = f pq.2.1} := by
    ext ⟨p, q⟩
    change (p = q ∨ p.2 = 1 ∧ q.2 = 1 ∨ p.2 = 0 ∧ q.2 = 0 ∧ f p.1 = f q.1) ↔
      (p, q) ∈ diagonal (cantorSet × unitInterval) ∪
        ({p : cantorSet × unitInterval | p.2 = 1} ×ˢ {q : cantorSet × unitInterval | q.2 = 1}) ∪
        {pq : (cantorSet × unitInterval) × (cantorSet × unitInterval) |
          pq.1.2 = 0 ∧ pq.2.2 = 0 ∧ f pq.1.1 = f pq.2.1}
    simp only [mem_union, diagonal, mem_prod, mem_ofPred_eq]
    tauto
  rw [heq]
  have h1 : IsClosed {p : cantorSet × unitInterval | p.2 = 1} :=
    isClosed_singleton.preimage continuous_snd
  have h01 : IsClosed {pq : (cantorSet × unitInterval) × (cantorSet × unitInterval) |
      pq.1.2 = 0} :=
    isClosed_singleton.preimage (continuous_snd.comp continuous_fst)
  have h02 : IsClosed {pq : (cantorSet × unitInterval) × (cantorSet × unitInterval) |
      pq.2.2 = 0} :=
    isClosed_singleton.preimage (continuous_snd.comp continuous_snd)
  have hf_eq : IsClosed {pq : (cantorSet × unitInterval) × (cantorSet × unitInterval) |
      f pq.1.1 = f pq.2.1} :=
    isClosed_eq (hf.comp (continuous_fst.comp continuous_fst))
      (hf.comp (continuous_fst.comp continuous_snd))
  exact (isClosed_diagonal.union (h1.prod h1)).union (h01.inter (h02.inter hf_eq))

/-- The quotient space `Y_f` of Vejnar Section 3. -/
abbrev QuotientY {T : Type*} (f : cantorSet → T) : Type := Quotient (setoidY f)

/-- Canonical point `[ (c, r) ]` in `QuotientY f`. -/
def yPt {T : Type*} (f : cantorSet → T) (c : cantorSet) (r : unitInterval) : QuotientY f :=
  Quotient.mk (setoidY f) (c, r)

/-- The top vertex `t` of `QuotientY f`. -/
noncomputable def yTop {T : Type*} (f : cantorSet → T) : QuotientY f := yPt f cantorZero 1

theorem yPt_eq_iff {T : Type*} {f : cantorSet → T} {c₁ c₂ : cantorSet} {r₁ r₂ : unitInterval} :
    yPt f c₁ r₁ = yPt f c₂ r₂ ↔
      (c₁ = c₂ ∧ r₁ = r₂) ∨ (r₁ = 1 ∧ r₂ = 1) ∨ (r₁ = 0 ∧ r₂ = 0 ∧ f c₁ = f c₂) := by
  change Quotient.mk (setoidY f) (c₁, r₁) = Quotient.mk (setoidY f) (c₂, r₂) ↔ _
  rw [Quotient.eq]
  change ((c₁, r₁) = (c₂, r₂) ∨ (c₁, r₁).2 = 1 ∧ (c₂, r₂).2 = 1 ∨
    (c₁, r₁).2 = 0 ∧ (c₂, r₂).2 = 0 ∧ f (c₁, r₁).1 = f (c₂, r₂).1) ↔ _
  rw [Prod.mk.injEq]

theorem yPt_one_eq_yTop {T : Type*} (f : cantorSet → T) (c : cantorSet) : yPt f c 1 = yTop f :=
  yPt_eq_iff.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- The quotient map `q : CantorFan → QuotientY f`. -/
def qMap {T : Type*} (f : cantorSet → T) : CantorFan → QuotientY f :=
  Quotient.lift (fun p ↦ Quotient.mk (setoidY f) p) fun _ _ h ↦ by
    apply Quotient.sound
    rcases h with rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h1, h2⟩)

theorem continuous_qMap {T : Type*} (f : cantorSet → T) : Continuous (qMap f) :=
  continuous_quotient_mk'.quotient_lift _

theorem surjective_qMap {T : Type*} (f : cantorSet → T) : Function.Surjective (qMap f) := by
  intro y
  obtain ⟨p, rfl⟩ := Quotient.exists_rep y
  exact ⟨Quotient.mk setoidF p, rfl⟩

theorem qMap_fPt {T : Type*} (f : cantorSet → T) (c : cantorSet) (r : unitInterval) :
    qMap f (fPt c r) = yPt f c r := rfl

theorem qMap_fTop {T : Type*} (f : cantorSet → T) : qMap f fTop = yTop f := rfl

/-- Closed embedding of `T` into `QuotientY f` as the base `q_f(C × {0})`. -/
noncomputable def tEmbed {T : Type*} (f : cantorSet → T) (hf_surj : Function.Surjective f)
    (t : T) : QuotientY f :=
  yPt f (Classical.choose (hf_surj t)) 0

theorem tEmbed_apply {T : Type*} {f : cantorSet → T} (hf_surj : Function.Surjective f)
    (c : cantorSet) :
    tEmbed f hf_surj (f c) = yPt f c 0 :=
  yPt_eq_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl, Classical.choose_spec (hf_surj (f c))⟩))

theorem isClosedEmbedding_tEmbed {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    Topology.IsClosedEmbedding (tEmbed f hf_surj) := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : CompactSpace T := isCompact_univ_iff.mp (hf_surj.range_eq ▸ isCompact_range hf_cont)
  have : T2Space (QuotientY f) :=
    t2Space_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  have hcont : Continuous (tEmbed f hf_surj) := by
    have hq : IsQuotientMap f := (hf_cont.isClosedMap).isQuotientMap hf_cont hf_surj
    rw [hq.continuous_iff]
    have hcomp_eq : tEmbed f hf_surj ∘ f = fun c ↦ yPt f c 0 := by
      ext c; exact tEmbed_apply hf_surj c
    rw [hcomp_eq]
    exact continuous_quotient_mk'.comp (Continuous.prodMk_left 0)
  have hinj : Function.Injective (tEmbed f hf_surj) := by
    intro t₁ t₂ heq
    obtain ⟨c₁, rfl⟩ := hf_surj t₁
    obtain ⟨c₂, rfl⟩ := hf_surj t₂
    rw [tEmbed_apply, tEmbed_apply, yPt_eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨h1, _⟩ | ⟨_, _, hfeq⟩
    · rfl
    · exact absurd (congrArg Subtype.val h1) (by norm_num)
    · exact hfeq
  exact hcont.isClosedEmbedding hinj

/-- `QuotientY f` has covering dimension at most `1` whenever `f : cantorSet → T` is a continuous
surjection onto a compact Hausdorff space with fibers of cardinality at most `2` and only countably
many `2`-element fibers. -/
theorem hasCoveringDimLE_quotientY {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hf_le2 : ∀ y : T, (f ⁻¹' {y}).encard ≤ 2)
    (hf_cnt : {y : T | (f ⁻¹' {y}).encard = 2}.Countable) :
    HasCoveringDimLE (QuotientY f) 1 := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY f) :=
    t2Space_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  have : MetrizableSpace (QuotientY f) :=
    metrizableSpace_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  let a : ℕ → unitInterval := fun n ↦
    ⟨1 / ((n : ℝ) + 2), by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith⟩
  have ha_pos : ∀ n : ℕ, (0 : unitInterval) < a n := by
    intro n
    change (0 : ℝ) < a n
    dsimp [a]; positivity
  let K : ℕ → Set (cantorSet × unitInterval) := fun n ↦ univ ×ˢ Icc (a n) 1
  let Yset : ℕ → Set (QuotientY f) := fun n ↦ Quotient.mk (setoidY f) '' K n
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦ isClosed_univ.prod isClosed_Icc
  have hY_closed : ∀ n, IsClosed (Yset n) := fun n ↦
    isClosedMap_quotient_mk_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont) (K n) (hK_closed n)
  have hB_closed : IsClosed (range (tEmbed f hf_surj)) :=
    (isClosedEmbedding_tEmbed hf_cont hf_surj).isClosed_range
  have hcov : range (tEmbed f hf_surj) ∪ (⋃ n : ℕ, Yset n) = univ := by
    ext x
    simp only [mem_union, mem_range, mem_iUnion, mem_univ, iff_true]
    obtain ⟨⟨c, r⟩, rfl⟩ := Quotient.exists_rep x
    by_cases hr0 : r = 0
    · left; refine ⟨f c, ?_⟩; rw [tEmbed_apply, hr0]; rfl
    · right
      have hr_pos : (0 : ℝ) < r := lt_of_le_of_ne r.2.1 (Subtype.coe_ne_coe.mpr hr0).symm
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (r : ℝ))
      refine ⟨n, (c, r), ⟨trivial, ?_, r.2.2⟩, rfl⟩
      change 1 / ((n : ℝ) + 2) ≤ (r : ℝ)
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [div_le_iff₀ hpos2]
      have h1 : 1 < (n : ℝ) * (r : ℝ) := (div_lt_iff₀ hr_pos).mp hn
      nlinarith
  have hY_dim : ∀ n : ℕ, HasCoveringDimLE (Yset n) 1 := by
    intro n
    have hinj_r : ∀ p ∈ K n, ∀ q ∈ K n,
        Quotient.mk (setoidY f) p = Quotient.mk (setoidY f) q ↔ setoidF.r p q := by
      rintro ⟨c₁, r₁⟩ h₁ ⟨c₂, r₂⟩ h₂
      simp only [Quotient.eq, setoidY]
      refine ⟨?_, ?_⟩
      · rintro (h | h | ⟨hr₁, _⟩)
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hr₁ ▸ h₁.2.1) (not_le_of_gt (ha_pos n))
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    let Fsub : Set CantorFan := Quotient.mk setoidF '' K n
    have hcompK : CompactSpace (K n) := isCompact_iff_compactSpace.mp (hK_closed n).isCompact
    have hcompY : CompactSpace (Yset n) := isCompact_iff_compactSpace.mp (hY_closed n).isCompact
    let gY : K n → Yset n := fun p ↦ ⟨Quotient.mk (setoidY f) p.1, p.1, p.2, rfl⟩
    let gF : K n → Fsub := fun p ↦ ⟨Quotient.mk setoidF p.1, p.1, p.2, rfl⟩
    have hgY_cont : Continuous gY :=
      ((continuous_quotient_mk' (s := setoidY f)).comp continuous_subtype_val).subtype_mk _
    have hgF_cont : Continuous gF :=
      ((continuous_quotient_mk' (s := setoidF)).comp continuous_subtype_val).subtype_mk _
    have hgY_surj : Function.Surjective gY := fun ⟨_, p, hp, hpeq⟩ ↦ ⟨⟨p, hp⟩, Subtype.ext hpeq⟩
    have hgF_surj : Function.Surjective gF := fun ⟨_, p, hp, hpeq⟩ ↦ ⟨⟨p, hp⟩, Subtype.ext hpeq⟩
    have hqY : IsQuotientMap gY := (hgY_cont.isClosedMap).isQuotientMap hgY_cont hgY_surj
    let φ : Yset n → Fsub := fun y ↦ gF (Classical.choose (hgY_surj y))
    have hφ_apply : ∀ p : K n, φ (gY p) = gF p := by
      intro p
      apply Subtype.ext
      dsimp [φ, gF]
      apply Quotient.sound
      exact (hinj_r _ (Classical.choose_spec (hgY_surj (gY p)) ▸
        (Classical.choose (hgY_surj (gY p))).2) _ p.2).mp
        (congrArg Subtype.val (Classical.choose_spec (hgY_surj (gY p))))
    have hφ_cont : Continuous φ := by
      rw [hqY.continuous_iff]
      have : φ ∘ gY = gF := funext hφ_apply
      rw [this]; exact hgF_cont
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun y₁ y₂ heq ↦ ?_, fun z ↦ ?_⟩
      · obtain ⟨p₁, rfl⟩ := hgY_surj y₁
        obtain ⟨p₂, rfl⟩ := hgY_surj y₂
        rw [hφ_apply, hφ_apply] at heq
        apply Subtype.ext
        exact (hinj_r p₁.1 p₁.2 p₂.1 p₂.2).mpr
          (Quotient.exact (congrArg Subtype.val heq))
      · obtain ⟨p, rfl⟩ := hgF_surj z
        exact ⟨gY p, hφ_apply p⟩
    let e : Yset n ≃ₜ Fsub :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ_bij) hφ_cont
    have hFsub_closed : IsClosed Fsub :=
      isClosedMap_quotient_mk_of_isClosed_rel setoidF isClosed_relF (K n) (hK_closed n)
    exact (e.hasCoveringDimLE 1).mpr (hFsub_closed.hasCoveringDimLE hasCoveringDimLE_cantorFan)
  let seq : Option ℕ → Set (QuotientY f)
    | none => range (tEmbed f hf_surj)
    | some n => Yset n
  refine hasCoveringDimLE_of_countable_closed_union (ι := Option ℕ) (F := seq) ?_ ?_ ?_
  · rintro (_ | n)
    · exact hB_closed
    · exact hY_closed n
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx := hcov ▸ mem_univ x
    rcases hx with hx0 | hxn
    · exact ⟨none, hx0⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hxn
      exact ⟨some n, hn⟩
  · rintro (_ | n)
    · let eB : T ≃ₜ range (tEmbed f hf_surj) :=
        (isClosedEmbedding_tEmbed hf_cont hf_surj).isEmbedding.toHomeomorph
      exact (eB.hasCoveringDimLE 1).mp
        (hasCoveringDimLE_one_of_countable_two_fibers f hf_cont hf_surj hf_le2 hf_cnt).2.2
    · exact hY_dim n

/-- The closed subinterval `I_c[a, b] = {yPt f c r : r ∈ [a, b]}` inside `QuotientY f`. -/
def yRay {T : Type*} (f : cantorSet → T) (c : cantorSet) (a b : unitInterval) :
    Set (QuotientY f) :=
  (fun r ↦ yPt f c r) '' Icc a b

/-- The full ray `I_c = I_c[0, 1]` inside `QuotientY f`. -/
def yRayFull {T : Type*} (f : cantorSet → T) (c : cantorSet) : Set (QuotientY f) :=
  yRay f c 0 1

theorem isArcBetween_yRay {T : Type*} [TopologicalSpace T] [T2Space T] {f : cantorSet → T}
    (hf_cont : Continuous f) (c : cantorSet) {a b : unitInterval} (hab : a < b) :
    IsArcBetween (yRay f c a b) (yPt f c a) (yPt f c b) := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY f) :=
    t2Space_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  let h : unitInterval ≃ₜ Icc (a : ℝ) (b : ℝ) := (iccHomeomorphUnitInterval hab).symm
  let φ : unitInterval → QuotientY f := fun t ↦
    yPt f c ⟨(h t : ℝ), (h t).2.1.trans' a.2.1, (h t).2.2.trans b.2.2⟩
  have hφ_cont : Continuous φ :=
    continuous_quotient_mk'.comp (Continuous.prodMk_right c |>.comp
      ((continuous_subtype_val.comp h.continuous).subtype_mk _))
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ heq
    rw [yPt_eq_iff] at heq
    rcases heq with ⟨_, hr⟩ | ⟨h1, h2⟩ | ⟨h0, h0', _⟩
    · exact h.injective (Subtype.ext (congrArg (Subtype.val : unitInterval → ℝ) hr))
    · exact h.injective (Subtype.ext
        ((congrArg (Subtype.val : unitInterval → ℝ) h1).trans
          (congrArg (Subtype.val : unitInterval → ℝ) h2).symm))
    · exact h.injective (Subtype.ext
        ((congrArg (Subtype.val : unitInterval → ℝ) h0).trans
          (congrArg (Subtype.val : unitInterval → ℝ) h0').symm))
  have hrng : range φ = yRay f c a b := by
    ext x
    simp only [mem_range, yRay, mem_image, mem_Icc, φ]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨⟨(h t : ℝ), (h t).2.1.trans' a.2.1, (h t).2.2.trans b.2.2⟩,
        ⟨(h t).2.1, (h t).2.2⟩, rfl⟩
    · rintro ⟨r, ⟨hra, hrb⟩, rfl⟩
      refine ⟨h.symm ⟨(r : ℝ), hra, hrb⟩, ?_⟩
      congr 1; ext; simp
  have hφ0 : φ 0 = yPt f c a := by
    dsimp [φ]; congr 1; ext
    exact congrArg (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ) (iccHomeomorphUnitInterval_symm_zero hab)
  have hφ1 : φ 1 = yPt f c b := by
    dsimp [φ]; congr 1; ext
    exact congrArg (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ) (iccHomeomorphUnitInterval_symm_one hab)
  simpa [hrng, hφ0, hφ1] using isArcBetween_range_of_injective hφ_cont hφ_inj

theorem yRayFull_inter_yRay_eq_singleton {T : Type*} {f : cantorSet → T} {a b : cantorSet}
    (hab : a ≠ b) (hfab : f a = f b) {r : unitInterval} (hr1 : r < 1) :
    yRayFull f a ∩ yRay f b 0 r = {yPt f a 0} := by
  ext x
  simp only [mem_inter_iff, yRayFull, yRay, mem_image, mem_Icc, unitInterval.nonneg',
    unitInterval.le_one', true_and, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s₁, rfl⟩, ⟨s₂, hs₂r, heq⟩⟩
    rw [yPt_eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨hs₂1, _⟩ | ⟨_, hs₁0, _⟩
    · exact (hab rfl).elim
    · exact absurd (hs₂1 ▸ hs₂r) (not_le_of_gt hr1)
    · rw [hs₁0]
  · rintro rfl
    refine ⟨⟨0, rfl⟩, ⟨0, unitInterval.nonneg', ?_⟩⟩
    exact yPt_eq_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl, hfab.symm⟩))

theorem yRayFull_inter_yRayFull_eq_pair {T : Type*} {f : cantorSet → T} {a b : cantorSet}
    (hab : a ≠ b) (hfab : f a = f b) :
    yRayFull f a ∩ yRayFull f b = {yTop f, yPt f a 0} := by
  ext x
  simp only [mem_inter_iff, yRayFull, yRay, mem_image, mem_Icc, unitInterval.nonneg',
    unitInterval.le_one', true_and, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s₁, rfl⟩, ⟨s₂, heq⟩⟩
    rw [yPt_eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨_, hs₁1⟩ | ⟨_, hs₁0, _⟩
    · exact (hab rfl).elim
    · left; rw [hs₁1, yPt_one_eq_yTop]
    · right; rw [hs₁0]
  · rintro (rfl | rfl)
    · exact ⟨⟨1, yPt_one_eq_yTop f a⟩, ⟨1, yPt_one_eq_yTop f b⟩⟩
    · exact ⟨⟨0, rfl⟩, ⟨0, yPt_eq_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl, hfab.symm⟩))⟩⟩

/-- For `a ≠ b` with `f a = f b` and `0 < r < 1`, `q_f(I_a ∪ I_b[0, r])` is an arc between
`yTop f` and `yPt f b r`. -/
theorem isArcBetween_yRay_union_tail {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) {a b : cantorSet} (hab : a ≠ b)
    (hfab : f a = f b) {r : unitInterval} (hr0 : 0 < r) (hr1 : r < 1) :
    IsArcBetween (yRayFull f a ∪ yRay f b 0 r) (yTop f) (yPt f b r) := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY f) :=
    t2Space_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  have h1 : IsArcBetween (yRayFull f a) (yTop f) (yPt f a 0) := by
    simpa [yRayFull, yPt_one_eq_yTop] using
      (isArcBetween_yRay hf_cont a zero_lt_one).symm
  have h2 : IsArcBetween (yRay f b 0 r) (yPt f a 0) (yPt f b r) := by
    have h2' := isArcBetween_yRay hf_cont b hr0
    have h0eq : yPt f b 0 = yPt f a 0 :=
      yPt_eq_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl, hfab.symm⟩))
    rwa [h0eq] at h2'
  exact h1.union h2 (yRayFull_inter_yRay_eq_singleton hab hfab hr1)

/-- For `a ≠ b` with `f a = f b`, `q_f(I_a) ∪ q_f(I_b)` is an embedded circle in `QuotientY f`. -/
theorem exists_circle_in_quotientY {T : Type*} [TopologicalSpace T] [T2Space T]
    {f : cantorSet → T} (hf_cont : Continuous f) {a b : cantorSet} (hab : a ≠ b)
    (hfab : f a = f b) :
    ∃ e : Circle → QuotientY f, Topology.IsEmbedding e ∧
      range e = yRayFull f a ∪ yRayFull f b := by
  have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have : T2Space (QuotientY f) :=
    t2Space_quotient_of_isClosed_rel (setoidY f) (isClosed_relY hf_cont)
  have h1 : IsArcBetween (yRayFull f a) (yTop f) (yPt f a 0) := by
    simpa [yRayFull, yPt_one_eq_yTop] using
      (isArcBetween_yRay hf_cont a zero_lt_one).symm
  have h2 : IsArcBetween (yRayFull f b) (yTop f) (yPt f a 0) := by
    have h2' : IsArcBetween (yRayFull f b) (yTop f) (yPt f b 0) := by
      simpa [yRayFull, yPt_one_eq_yTop] using
        (isArcBetween_yRay hf_cont b zero_lt_one).symm
    have h0eq : yPt f b 0 = yPt f a 0 :=
      yPt_eq_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl, hfab.symm⟩))
    rwa [h0eq] at h2'
  exact exists_circle_embedding_of_two_arcs h1 h2 (yRayFull_inter_yRayFull_eq_pair hab hfab)

end QuotientYSpace

end Papers.arxiv_2604_12517
