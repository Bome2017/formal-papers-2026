module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Maxton, "Normal Spaces via Urysohn's
   Lemma as a Lifting Property", arXiv:2602.11178, https://arxiv.org/abs/2602.11178. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2602_11178.SpecializationSpaces

import Mathlib.Topology.UrysohnsLemma

/-!
# Doubled-Endpoint Interval and Urysohn's Lemma as a Lifting Property

This module constructs the interval with doubled endpoints `I₀¹` (`DoubledEndpointInterval`) by
adjoining extra closed endpoints `0'` and `1'` to the closed unit interval `[0, 1]` with
specializations `0 ⤳ 0'` and `1 ⤳ 1'`, and establishes Urysohn's lemma as a categorical lifting
property against the projection `π : I₀¹ → S₃` (`doubledIntervalProjMap`).

## Main declarations

- `Papers.arxiv_2602_11178.DoubledEndpointInterval`: the interval with doubled endpoints `I₀¹`,
  topologized via its embedding into `unitInterval × ThreePointBase`.
- `Papers.arxiv_2602_11178.isOpen_doubledEndpointInterval_iff`,
  `Papers.arxiv_2602_11178.isClosed_doubledEndpointInterval_iff`,
  `Papers.arxiv_2602_11178.doubledEndpointInterval_specializes_iff`: openness, closedness, and
  specialization preorder characterizations on `I₀¹`.
- `Papers.arxiv_2602_11178.isOpenEmbedding_ofIcc_doubledEndpointInterval`: `[0, 1]` embeds as an
  open subspace of `I₀¹`.
- `Papers.arxiv_2602_11178.doubledIntervalProjMap`,
  `Papers.arxiv_2602_11178.doubledIntervalCollapseMap`: the continuous projection `π : I₀¹ → S₃`
  and collapsing map `ι : I₀¹ → [0, 1]`, with strict fiber inclusions `π⁻¹(0') ⊂ ι⁻¹(0)` and
  `π⁻¹(1') ⊂ ι⁻¹(1)`.
- `Papers.arxiv_2602_11178.normalSpace_iff_forall_lift_doubledIntervalProj`,
  `Papers.arxiv_2602_11178.normalSpace_iff_hasLiftingProperty_doubledIntervalProj`,
  `Papers.arxiv_2602_11178.normalSpace_iff_hasLiftingProperty_doubledIntervalProj_typeZero`:
  characterization of normal spaces via lifting `∅ → X` against `π : I₀¹ → S₃` in Lean with
  standard axioms.
- `Papers.arxiv_2602_11178.hasLiftingProperty_unitInterval_doubledIntervalProj`,
  `Papers.arxiv_2602_11178.not_hasLiftingProperty_threePointBase_doubledIntervalProj`: witnesses
  showing `[0, 1]` satisfies the lifting property while `ThreePointBase` does not.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_11178

open CategoryTheory CategoryTheory.Limits Set Topology

universe u

/-- The interval with doubled endpoints `I₀¹`, obtained from the closed unit interval `[0, 1]` by
adjoining extra closed endpoints `0'` and `1'` with specializations `0 ⤳ 0'` and `1 ⤳ 1'`. -/
inductive DoubledEndpointInterval : Type
  /-- The adjoined closed endpoint `0'`. -/
  | zeroPrime
  /-- Inclusion of a point `t` from the closed unit interval `[0, 1]`. -/
  | ofIcc (t : unitInterval)
  /-- The adjoined closed endpoint `1'`. -/
  | onePrime
  deriving DecidableEq

/-- The inclusion `ofIcc : [0, 1] → I₀¹` is injective. -/
theorem DoubledEndpointInterval.ofIcc_injective :
    Function.Injective DoubledEndpointInterval.ofIcc :=
  fun _ _ h ↦ DoubledEndpointInterval.ofIcc.inj h

/-- The projection `π : I₀¹ → S₃` collapsing `[0, 1]` to `center` while fixing `0'` and `1'`. -/
def doubledIntervalProj : DoubledEndpointInterval → ThreePointBase
  | .zeroPrime => .zeroPrime
  | .ofIcc _ => .center
  | .onePrime => .onePrime

/-- Value of `doubledIntervalProj` on `zeroPrime`. -/
@[simp]
theorem doubledIntervalProj_zeroPrime :
    doubledIntervalProj .zeroPrime = .zeroPrime := by rfl

/-- Value of `doubledIntervalProj` on `ofIcc t`. -/
@[simp]
theorem doubledIntervalProj_ofIcc (t : unitInterval) :
    doubledIntervalProj (.ofIcc t) = .center := by rfl

/-- Value of `doubledIntervalProj` on `onePrime`. -/
@[simp]
theorem doubledIntervalProj_onePrime :
    doubledIntervalProj .onePrime = .onePrime := by rfl

/-- The collapsing map `ι : I₀¹ → [0, 1]` identifying `0'` with `0` and `1'` with `1`. -/
def doubledIntervalCollapse : DoubledEndpointInterval → unitInterval
  | .zeroPrime => 0
  | .ofIcc t => t
  | .onePrime => 1

/-- Value of `doubledIntervalCollapse` on `zeroPrime`. -/
@[simp]
theorem doubledIntervalCollapse_zeroPrime :
    doubledIntervalCollapse .zeroPrime = 0 := by rfl

/-- Value of `doubledIntervalCollapse` on `ofIcc t`. -/
@[simp]
theorem doubledIntervalCollapse_ofIcc (t : unitInterval) :
    doubledIntervalCollapse (.ofIcc t) = t := by rfl

/-- Value of `doubledIntervalCollapse` on `onePrime`. -/
@[simp]
theorem doubledIntervalCollapse_onePrime :
    doubledIntervalCollapse .onePrime = 1 := by rfl

/-- The embedding `I₀¹ → [0, 1] × S₃` pairing the collapse map `ι` and projection `π`. -/
def doubledIntervalEmbed (x : DoubledEndpointInterval) : unitInterval × ThreePointBase :=
  (doubledIntervalCollapse x, doubledIntervalProj x)

/-- Evaluation formula for `doubledIntervalEmbed`. -/
@[simp]
theorem doubledIntervalEmbed_apply (x : DoubledEndpointInterval) :
    doubledIntervalEmbed x = (doubledIntervalCollapse x, doubledIntervalProj x) := by rfl

/-- The product map `doubledIntervalEmbed : I₀¹ → [0, 1] × S₃` is injective. -/
theorem doubledIntervalEmbed_injective : Function.Injective doubledIntervalEmbed := by
  intro x y h
  have h1 : doubledIntervalCollapse x = doubledIntervalCollapse y := congrArg Prod.fst h
  have h2 : doubledIntervalProj x = doubledIntervalProj y := congrArg Prod.snd h
  cases x <;> cases y <;> simp_all

/-- Topology on `DoubledEndpointInterval` induced by `doubledIntervalEmbed` into
`unitInterval × ThreePointBase`. -/
instance : TopologicalSpace DoubledEndpointInterval :=
  TopologicalSpace.induced doubledIntervalEmbed inferInstance

/-- The map `doubledIntervalEmbed : I₀¹ → [0, 1] × S₃` is topology-inducing. -/
theorem isInducing_doubledIntervalEmbed : IsInducing doubledIntervalEmbed :=
  ⟨rfl⟩

/-- The map `doubledIntervalEmbed : I₀¹ → [0, 1] × S₃` is a topological embedding. -/
theorem isEmbedding_doubledIntervalEmbed : IsEmbedding doubledIntervalEmbed :=
  ⟨isInducing_doubledIntervalEmbed, doubledIntervalEmbed_injective⟩

/-- Openness characterization on `DoubledEndpointInterval`: a subset `U ⊆ I₀¹` is open if and
only if its trace on `[0, 1]` is open, `0' ∈ U` implies `0 ∈ U`, and `1' ∈ U` implies `1 ∈ U`. -/
@[simp]
theorem isOpen_doubledEndpointInterval_iff (U : Set DoubledEndpointInterval) :
    IsOpen U ↔
      IsOpen (DoubledEndpointInterval.ofIcc ⁻¹' U) ∧
        (DoubledEndpointInterval.zeroPrime ∈ U →
          (0 : unitInterval) ∈ DoubledEndpointInterval.ofIcc ⁻¹' U) ∧
        (DoubledEndpointInterval.onePrime ∈ U →
          (1 : unitInterval) ∈ DoubledEndpointInterval.ofIcc ⁻¹' U) := by
  constructor
  · intro hU
    rw [isInducing_doubledIntervalEmbed.isOpen_iff] at hU
    obtain ⟨O, hO, hOU⟩ := hU
    refine ⟨?_, fun hz ↦ ?_, fun ho ↦ ?_⟩
    · have hcont : Continuous (fun t : unitInterval ↦ (t, ThreePointBase.center)) :=
        continuous_id.prodMk continuous_const
      convert hO.preimage hcont using 1
      ext t
      simp [← hOU]
    · have hmem : ((0 : unitInterval), ThreePointBase.zeroPrime) ∈ O := by
        simpa [← hOU] using hz
      obtain ⟨u, v, _, hv, h0u, hz_v, huv⟩ := isOpen_prod_iff.mp hO _ _ hmem
      have hcv : ThreePointBase.center ∈ v := ((isOpen_threePointBase_iff v).mp hv).1 hz_v
      have h0c : ((0 : unitInterval), ThreePointBase.center) ∈ O := huv ⟨h0u, hcv⟩
      simpa [← hOU] using h0c
    · have hmem : ((1 : unitInterval), ThreePointBase.onePrime) ∈ O := by
        simpa [← hOU] using ho
      obtain ⟨u, v, _, hv, h1u, ho_v, huv⟩ := isOpen_prod_iff.mp hO _ _ hmem
      have hcv : ThreePointBase.center ∈ v := ((isOpen_threePointBase_iff v).mp hv).2 ho_v
      have h1c : ((1 : unitInterval), ThreePointBase.center) ∈ O := huv ⟨h1u, hcv⟩
      simpa [← hOU] using h1c
  · rintro ⟨hopen, hz, ho⟩
    let W : Set ThreePointBase :=
      {ThreePointBase.center} ∪
        {w | (w = .zeroPrime ∧ DoubledEndpointInterval.zeroPrime ∈ U) ∨
          (w = .onePrime ∧ DoubledEndpointInterval.onePrime ∈ U)}
    have hW : IsOpen W := by
      rw [isOpen_threePointBase_iff]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl⟩
    refine isInducing_doubledIntervalEmbed.isOpen_iff.mpr
      ⟨(DoubledEndpointInterval.ofIcc ⁻¹' U) ×ˢ W, hopen.prod hW, ?_⟩
    ext x
    cases x with
    | zeroPrime =>
      simp only [mem_preimage, doubledIntervalEmbed_apply, doubledIntervalCollapse_zeroPrime,
        doubledIntervalProj_zeroPrime, mem_prod, mem_union, mem_singleton_iff, mem_ofPred_eq,
        reduceCtorEq, false_or, true_and, false_and, or_false, W]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hz h, h⟩⟩
    | ofIcc t =>
      simp [W]
    | onePrime =>
      simp only [mem_preimage, doubledIntervalEmbed_apply, doubledIntervalCollapse_onePrime,
        doubledIntervalProj_onePrime, mem_prod, mem_union, mem_singleton_iff, mem_ofPred_eq,
        reduceCtorEq, false_or, false_and, true_and, W]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ho h, h⟩⟩

/-- Closedness characterization on `DoubledEndpointInterval`: a subset `F ⊆ I₀¹` is closed if and
only if its trace on `[0, 1]` is closed, `0 ∈ F` implies `0' ∈ F`, and `1 ∈ F` implies
`1' ∈ F`. -/
@[simp]
theorem isClosed_doubledEndpointInterval_iff (F : Set DoubledEndpointInterval) :
    IsClosed F ↔
      IsClosed (DoubledEndpointInterval.ofIcc ⁻¹' F) ∧
        ((0 : unitInterval) ∈ DoubledEndpointInterval.ofIcc ⁻¹' F →
          DoubledEndpointInterval.zeroPrime ∈ F) ∧
        ((1 : unitInterval) ∈ DoubledEndpointInterval.ofIcc ⁻¹' F →
          DoubledEndpointInterval.onePrime ∈ F) := by
  rw [← isOpen_compl_iff, isOpen_doubledEndpointInterval_iff]
  simp only [preimage_compl, isOpen_compl_iff, mem_compl_iff]
  tauto

/-- Specialization preorder characterization on `DoubledEndpointInterval`: `x ⤳ y` holds if and
only if `x = y`, `(x, y) = (0, 0')`, or `(x, y) = (1, 1')`. -/
@[simp]
theorem doubledEndpointInterval_specializes_iff (x y : DoubledEndpointInterval) :
    x ⤳ y ↔
      x = y ∨
        (x = .ofIcc 0 ∧ y = .zeroPrime) ∨
        (x = .ofIcc 1 ∧ y = .onePrime) := by
  rw [← isInducing_doubledIntervalEmbed.specializes_iff, doubledIntervalEmbed_apply,
    doubledIntervalEmbed_apply, specializes_prod, specializes_iff_eq,
    threePointBase_specializes_iff]
  cases x <;> cases y <;> simp

/-- In `DoubledEndpointInterval`, `0` specializes to `0'`. -/
theorem ofIcc_zero_specializes_zeroPrime :
    DoubledEndpointInterval.ofIcc 0 ⤳ DoubledEndpointInterval.zeroPrime := by
  simp

/-- In `DoubledEndpointInterval`, `0'` does not specialize to `0`. -/
theorem not_zeroPrime_specializes_ofIcc_zero :
    ¬(DoubledEndpointInterval.zeroPrime ⤳ DoubledEndpointInterval.ofIcc 0) := by
  simp

/-- In `DoubledEndpointInterval`, `1` specializes to `1'`. -/
theorem ofIcc_one_specializes_onePrime :
    DoubledEndpointInterval.ofIcc 1 ⤳ DoubledEndpointInterval.onePrime := by
  simp

/-- In `DoubledEndpointInterval`, `1'` does not specialize to `1`. -/
theorem not_onePrime_specializes_ofIcc_one :
    ¬(DoubledEndpointInterval.onePrime ⤳ DoubledEndpointInterval.ofIcc 1) := by
  simp

/-- The image of `[0, 1]` under `DoubledEndpointInterval.ofIcc` is open in
`DoubledEndpointInterval`. -/
theorem isOpen_range_ofIcc_doubledEndpointInterval :
    IsOpen (Set.range DoubledEndpointInterval.ofIcc) := by
  rw [isOpen_doubledEndpointInterval_iff]
  simp [isOpen_univ]

/-- The inclusion `DoubledEndpointInterval.ofIcc : [0, 1] → I₀¹` is an open topological
embedding. -/
theorem isOpenEmbedding_ofIcc_doubledEndpointInterval :
    IsOpenEmbedding DoubledEndpointInterval.ofIcc := by
  have hcont : Continuous DoubledEndpointInterval.ofIcc := by
    rw [continuous_def]
    intro U hU
    exact ((isOpen_doubledEndpointInterval_iff U).mp hU).1
  have hopen : IsOpenMap DoubledEndpointInterval.ofIcc := by
    intro V hV
    rw [isOpen_doubledEndpointInterval_iff]
    refine ⟨?_, ?_, ?_⟩
    · simpa [DoubledEndpointInterval.ofIcc_injective.preimage_image] using hV
    · rintro ⟨t, _, ht⟩
      exact DoubledEndpointInterval.noConfusion ht
    · rintro ⟨t, _, ht⟩
      exact DoubledEndpointInterval.noConfusion ht
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    hcont DoubledEndpointInterval.ofIcc_injective hopen

/-- The continuous projection `π : I₀¹ → S₃`. -/
def doubledIntervalProjMap : C(DoubledEndpointInterval, ThreePointBase) where
  toFun := doubledIntervalProj
  continuous_toFun := continuous_snd.comp isInducing_doubledIntervalEmbed.continuous

/-- Evaluation of `doubledIntervalProjMap`. -/
@[simp]
theorem doubledIntervalProjMap_apply (x : DoubledEndpointInterval) :
    doubledIntervalProjMap x = doubledIntervalProj x := by rfl

/-- The continuous collapsing map `ι : I₀¹ → [0, 1]`. -/
def doubledIntervalCollapseMap : C(DoubledEndpointInterval, unitInterval) where
  toFun := doubledIntervalCollapse
  continuous_toFun := continuous_fst.comp isInducing_doubledIntervalEmbed.continuous

/-- Evaluation of `doubledIntervalCollapseMap`. -/
@[simp]
theorem doubledIntervalCollapseMap_apply (x : DoubledEndpointInterval) :
    doubledIntervalCollapseMap x = doubledIntervalCollapse x := by rfl

/-- A map `f : X → I₀¹` is continuous if and only if both `ι ∘ f : X → [0, 1]` and
`π ∘ f : X → S₃` are continuous. -/
theorem continuous_iff_doubledInterval_proj_collapse {X : Type*} [TopologicalSpace X]
    {f : X → DoubledEndpointInterval} :
    Continuous f ↔
      Continuous (doubledIntervalCollapse ∘ f) ∧ Continuous (doubledIntervalProj ∘ f) :=
  isInducing_doubledIntervalEmbed.continuous_iff.trans continuous_prodMk

/-- `DoubledEndpointInterval` is a `T₀` space. -/
instance t0Space_doubledEndpointInterval : T0Space DoubledEndpointInterval := by
  have : T0Space ThreePointBase := by
    refine ⟨fun x y h ↦ ?_⟩
    have h1 := h.specializes
    have h2 := h.symm.specializes
    rw [threePointBase_specializes_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp_all
  exact isEmbedding_doubledIntervalEmbed.t0Space

/-- `DoubledEndpointInterval` is compact. -/
instance compactSpace_doubledEndpointInterval : CompactSpace DoubledEndpointInterval := by
  refine ⟨?_⟩
  have huniv :
      (univ : Set DoubledEndpointInterval) =
        insert .zeroPrime (insert .onePrime (Set.range DoubledEndpointInterval.ofIcc)) := by
    ext x
    cases x <;> simp
  rw [huniv, ← image_univ]
  exact ((isCompact_univ.image isOpenEmbedding_ofIcc_doubledEndpointInterval.continuous).insert
    _).insert _

/-- The fiber `π⁻¹({0'})` is a strict subset of `ι⁻¹({0})`. -/
theorem doubledIntervalProjMap_preimage_zeroPrime_ssubset :
    doubledIntervalProjMap ⁻¹' {ThreePointBase.zeroPrime} ⊂
      doubledIntervalCollapseMap ⁻¹' {(0 : unitInterval)} := by
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · cases x <;> simp_all
  · have hmem : DoubledEndpointInterval.ofIcc 0 ∈
        doubledIntervalProjMap ⁻¹' {ThreePointBase.zeroPrime} :=
      hsub (a := .ofIcc 0) (by simp)
    simp at hmem

/-- The fiber `π⁻¹({1'})` is a strict subset of `ι⁻¹({1})`. -/
theorem doubledIntervalProjMap_preimage_onePrime_ssubset :
    doubledIntervalProjMap ⁻¹' {ThreePointBase.onePrime} ⊂
      doubledIntervalCollapseMap ⁻¹' {(1 : unitInterval)} := by
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · cases x <;> simp_all
  · have hmem : DoubledEndpointInterval.ofIcc 1 ∈
        doubledIntervalProjMap ⁻¹' {ThreePointBase.onePrime} :=
      hsub (a := .ofIcc 1) (by simp)
    simp at hmem

/-- A topological space `X` is normal if and only if every continuous map `χ : X → S₃` lifts
along `π : I₀¹ → S₃`. -/
theorem normalSpace_iff_forall_lift_doubledIntervalProj {X : Type*} [TopologicalSpace X] :
    NormalSpace X ↔
      ∀ χ : C(X, ThreePointBase),
        ∃ l : C(X, DoubledEndpointInterval), doubledIntervalProjMap.comp l = χ := by
  constructor
  · intro _ χ
    let s : Set X := χ ⁻¹' {ThreePointBase.zeroPrime}
    let t : Set X := χ ⁻¹' {ThreePointBase.onePrime}
    have hs : IsClosed s := isClosed_singleton_zeroPrime_threePointBase.preimage χ.continuous
    have ht : IsClosed t := isClosed_singleton_onePrime_threePointBase.preimage χ.continuous
    have hd : Disjoint s t :=
      disjoint_left.mpr fun _ hx0 hx1 ↦ ThreePointBase.noConfusion (hx0.symm.trans hx1)
    obtain ⟨lam, hlam0, hlam1, hlamIcc⟩ := exists_continuous_zero_one_of_isClosed hs ht hd
    let lamI : C(X, unitInterval) := ⟨fun x ↦ ⟨lam x, hlamIcc x⟩, lam.continuous.subtype_mk _⟩
    classical
    let lFun : X → DoubledEndpointInterval := fun x ↦
      if x ∈ s then .zeroPrime
      else if x ∈ t then .onePrime
      else .ofIcc (lamI x)
    have hcollapse : doubledIntervalCollapse ∘ lFun = lamI := by
      ext x
      dsimp [lFun]
      split_ifs with hx0 hx1
      · simpa [lamI] using (hlam0 hx0).symm
      · simpa [lamI] using (hlam1 hx1).symm
      · rfl
    have hproj : doubledIntervalProj ∘ lFun = χ := by
      ext x
      dsimp [lFun]
      split_ifs with hx0 hx1
      · exact hx0.symm
      · exact hx1.symm
      · cases hχ : χ x with
        | zeroPrime => exact absurd hχ hx0
        | center => rfl
        | onePrime => exact absurd hχ hx1
    have hlcont : Continuous lFun := by
      rw [continuous_iff_doubledInterval_proj_collapse]
      refine ⟨?_, ?_⟩
      · rw [hcollapse]
        exact lamI.continuous
      · rw [hproj]
        exact χ.continuous
    refine ⟨⟨lFun, hlcont⟩, ContinuousMap.ext fun x ↦ ?_⟩
    exact congrFun hproj x
  · intro h
    refine ⟨fun s t hs ht hd ↦ ?_⟩
    let χ : C(X, ThreePointBase) :=
      (continuousToThreePointBaseEquiv X).symm ⟨(s, t), hs, ht, hd⟩
    obtain ⟨l, hl⟩ := h χ
    let g : C(X, unitInterval) := doubledIntervalCollapseMap.comp l
    let f : C(X, ℝ) := ⟨fun x ↦ (g x : ℝ), continuous_subtype_val.comp g.continuous⟩
    refine ⟨f ⁻¹' Iio (1 / 2 : ℝ), f ⁻¹' Ioi (1 / 2 : ℝ),
      isOpen_Iio.preimage f.continuous, isOpen_Ioi.preimage f.continuous, ?_, ?_, ?_⟩
    · intro x hx
      have hχx : χ x = ThreePointBase.zeroPrime :=
        continuousToThreePointBaseEquiv_symm_apply_of_mem_fst _ hx
      have hpx : doubledIntervalProjMap (l x) = ThreePointBase.zeroPrime := by
        rw [← hχx]
        exact DFunLike.congr_fun hl x
      have hlx : l x = DoubledEndpointInterval.zeroPrime := by
        cases hl0 : l x <;> simp_all
      simp [f, g, hlx]
    · intro x hx
      have hχx : χ x = ThreePointBase.onePrime :=
        continuousToThreePointBaseEquiv_symm_apply_of_mem_snd _ hx
      have hpx : doubledIntervalProjMap (l x) = ThreePointBase.onePrime := by
        rw [← hχx]
        exact DFunLike.congr_fun hl x
      have hlx : l x = DoubledEndpointInterval.onePrime := by
        cases hl0 : l x <;> simp_all
      have hfx : f x = 1 := by simp [f, g, hlx]
      rw [mem_preimage, hfx, mem_Ioi]
      norm_num
    · exact disjoint_left.mpr fun _ hxU hxV ↦ lt_asymm hxU hxV

/-- A space `X` in universe `u` is normal if and only if `initial.to (TopCat.of X)` has the left
lifting property against the universe-lifted morphism `TopCat.uliftFunctor.map (ofHom π)`. -/
theorem normalSpace_iff_hasLiftingProperty_doubledIntervalProj {X : Type u} [TopologicalSpace X] :
    NormalSpace X ↔
      HasLiftingProperty (CategoryTheory.Limits.initial.to (TopCat.of X))
        (TopCat.uliftFunctor.{u, 0}.map (TopCat.ofHom doubledIntervalProjMap)) := by
  rw [hasLiftingProperty_initial_to_uliftFunctor_iff,
    normalSpace_iff_forall_lift_doubledIntervalProj]

/-- A space `X : Type 0` is normal if and only if `initial.to (TopCat.of X)` has the left lifting
property against `TopCat.ofHom doubledIntervalProjMap`. -/
theorem normalSpace_iff_hasLiftingProperty_doubledIntervalProj_typeZero
    {X : Type 0} [TopologicalSpace X] :
    NormalSpace X ↔
      HasLiftingProperty (CategoryTheory.Limits.initial.to (TopCat.of X))
        (TopCat.ofHom doubledIntervalProjMap) := by
  rw [hasLiftingProperty_initial_to_of_iff, normalSpace_iff_forall_lift_doubledIntervalProj]

/-- The closed unit interval `[0, 1]` satisfies the lifting property characterizing normal
spaces. -/
theorem hasLiftingProperty_unitInterval_doubledIntervalProj :
    HasLiftingProperty (CategoryTheory.Limits.initial.to (TopCat.of unitInterval))
      (TopCat.ofHom doubledIntervalProjMap) :=
  (normalSpace_iff_hasLiftingProperty_doubledIntervalProj_typeZero (X := unitInterval)).mp
    inferInstance

/-- The three-point base space `ThreePointBase` fails the lifting property characterizing normal
spaces. -/
theorem not_hasLiftingProperty_threePointBase_doubledIntervalProj :
    ¬HasLiftingProperty (CategoryTheory.Limits.initial.to (TopCat.of ThreePointBase))
      (TopCat.ofHom doubledIntervalProjMap) :=
  mt (normalSpace_iff_hasLiftingProperty_doubledIntervalProj_typeZero (X := ThreePointBase)).mpr
    not_normalSpace_threePointBase

end Papers.arxiv_2602_11178
