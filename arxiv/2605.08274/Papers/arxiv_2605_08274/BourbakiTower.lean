module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Chang Liu, "Bourbaki--Zorn Normal Forms
   for Maximality Arguments", arXiv:2605.08274, https://arxiv.org/abs/2605.08274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08274.Preliminaries

/-!
# Bourbaki Towers and the Well-Ordered Bourbaki--Witt Theorem

This module formalizes Sections 3, 4, and 5 of You-Chang Liu's preprint
*Bourbaki--Zorn Normal Forms for Maximality Arguments* (`arXiv:2605.08274`).

## Main declarations

* `IsProgressive` and `IsStrictlyProgressive`: progressive (`x ≤ f x`) and strictly progressive
  (`x < f x`) self-maps on a poset.
* `IsBourbakiTower`: predicate defining a Bourbaki `f`-tower based at `x₀`.
* `tower_comparison`: any two Bourbaki `f`-towers based at `x₀` are comparable by the
  initial-segment relation (`IsInitialSegOf`).
* `largestBourbakiTower`: the union of all Bourbaki `f`-towers based at `x₀`, proven to be the
  greatest Bourbaki `f`-tower (`isGreatest_largestBourbakiTower`).
* `wellOrdered_bourbakiWitt` and `exists_isFixedPt_of_isProgressive`: every progressive self-map
  on a nonempty poset in which every nonempty well-ordered subset has a least upper bound admits a
  fixed point inside its largest Bourbaki tower.
* `no_strictlyProgressive`: no strictly progressive self-map exists under the same completeness
  hypothesis.

## Source correspondence

* Section 3 (*Progressive Maps and Bourbaki Towers*): `IsProgressive`, `IsStrictlyProgressive`,
  `IsBourbakiTower`.
* Section 4 (*The Tower Comparison Lemma*): `tower_comparison` (generalizing the source statement
  by omitting the unused `IsProgressive f` hypothesis, as the successor clause of
  `IsBourbakiTower` already supplies `v < f v`).
* Section 5 (*The Well-Ordered Bourbaki--Witt Normal Form*): `largestBourbakiTower`,
  `isGreatest_largestBourbakiTower`, `wellOrdered_bourbakiWitt`,
  `exists_isFixedPt_of_isProgressive`, and `no_strictlyProgressive`.
-/

@[expose] public section

namespace Papers.arxiv_2605_08274

section PartialOrder

variable {X : Type*} [PartialOrder X]

/-- A self-map `f : X → X` on a poset is progressive if `x ≤ f x` for every `x : X`. -/
def IsProgressive (f : X → X) : Prop :=
  ∀ x : X, x ≤ f x

lemma isProgressive_def (f : X → X) : IsProgressive f ↔ ∀ x : X, x ≤ f x :=
  Iff.rfl

lemma IsProgressive.mk {f : X → X} (h : ∀ x : X, x ≤ f x) : IsProgressive f :=
  h

lemma IsProgressive.le {f : X → X} (hf : IsProgressive f) (x : X) : x ≤ f x :=
  hf x

/-- A self-map `f : X → X` on a poset is strictly progressive if `x < f x` for every `x : X`. -/
def IsStrictlyProgressive (f : X → X) : Prop :=
  ∀ x : X, x < f x

lemma isStrictlyProgressive_def (f : X → X) :
    IsStrictlyProgressive f ↔ ∀ x : X, x < f x :=
  Iff.rfl

lemma IsStrictlyProgressive.mk {f : X → X} (h : ∀ x : X, x < f x) :
    IsStrictlyProgressive f :=
  h

lemma IsStrictlyProgressive.lt {f : X → X} (hf : IsStrictlyProgressive f) (x : X) : x < f x :=
  hf x

lemma IsStrictlyProgressive.isProgressive {f : X → X} (hf : IsStrictlyProgressive f) :
    IsProgressive f :=
  fun x ↦ le_of_lt (hf x)

lemma IsStrictlyProgressive.ne {f : X → X} (hf : IsStrictlyProgressive f) (x : X) : f x ≠ x :=
  _root_.ne_of_gt (hf x)

/-- A subset `Y ⊆ X` is a Bourbaki `f`-tower based at `x₀` if `Y` is well-ordered with least
element `x₀`, every non-greatest element `y ∈ Y` has `f y` as its immediate successor in `Y`, and
every limit element `y` of `Y` is the least upper bound of `initSeg Y y` in `X`. -/
def IsBourbakiTower (f : X → X) (x₀ : X) (Y : Set X) : Prop :=
  IsWellOrdered Y ∧
    IsLeast Y x₀ ∧
    (∀ y ∈ Y, ¬ IsGreatest Y y → IsSuccIn Y y (f y)) ∧
    ∀ y, IsLimitElem Y y → IsLUB (initSeg Y y) y

lemma isBourbakiTower_def (f : X → X) (x₀ : X) (Y : Set X) :
    IsBourbakiTower f x₀ Y ↔
      IsWellOrdered Y ∧
        IsLeast Y x₀ ∧
        (∀ y ∈ Y, ¬ IsGreatest Y y → IsSuccIn Y y (f y)) ∧
        ∀ y, IsLimitElem Y y → IsLUB (initSeg Y y) y :=
  Iff.rfl

lemma IsBourbakiTower.isWellOrdered {f : X → X} {x₀ : X} {Y : Set X}
    (hY : IsBourbakiTower f x₀ Y) : IsWellOrdered Y :=
  hY.1

lemma IsBourbakiTower.isLeast {f : X → X} {x₀ : X} {Y : Set X}
    (hY : IsBourbakiTower f x₀ Y) : IsLeast Y x₀ :=
  hY.2.1

lemma IsBourbakiTower.base_mem {f : X → X} {x₀ : X} {Y : Set X}
    (hY : IsBourbakiTower f x₀ Y) : x₀ ∈ Y :=
  hY.2.1.1

lemma IsBourbakiTower.nonempty {f : X → X} {x₀ : X} {Y : Set X}
    (hY : IsBourbakiTower f x₀ Y) : Y.Nonempty :=
  ⟨x₀, hY.base_mem⟩

lemma IsBourbakiTower.succ {f : X → X} {x₀ : X} {Y : Set X}
    (hY : IsBourbakiTower f x₀ Y) {y : X} (hy : y ∈ Y) (hnot : ¬ IsGreatest Y y) :
    IsSuccIn Y y (f y) :=
  hY.2.2.1 y hy hnot

lemma IsBourbakiTower.limit {f : X → X} {x₀ : X} {Y : Set X}
    (hY : IsBourbakiTower f x₀ Y) {y : X} (hy : IsLimitElem Y y) :
    IsLUB (initSeg Y y) y :=
  hY.2.2.2 y hy

/-- The singleton `{x₀}` is a Bourbaki `f`-tower based at `x₀`. -/
theorem isBourbakiTower_singleton (f : X → X) (x₀ : X) :
    IsBourbakiTower f x₀ {x₀} := by
  refine ⟨isWellOrdered_singleton x₀, ⟨rfl, fun _ hy ↦ le_of_eq hy.symm⟩, ?_, ?_⟩
  · intro y hy hnot
    obtain rfl : y = x₀ := hy
    exact (hnot ⟨rfl, fun _ hz ↦ le_of_eq hz⟩).elim
  · intro y hy
    obtain rfl : y = x₀ := hy.mem
    exact (hy.not_isLeast ⟨rfl, fun _ hz ↦ le_of_eq hz.symm⟩).elim

private lemma weakInitSeg_agree_set_isInitialSegOf {Y Y' : Set X}
    (hY : IsWellOrdered Y) (hY' : IsWellOrdered Y') :
    let V := {y : X | y ∈ Y ∩ Y' ∧ weakInitSeg Y y = weakInitSeg Y' y}
    IsInitialSegOf V Y ∧ IsInitialSegOf V Y' := by
  intro V
  have hVYsub : V ⊆ Y := fun _ hy ↦ hy.1.1
  have hVY'sub : V ⊆ Y' := fun _ hy ↦ hy.1.2
  have hVwo : IsWellOrdered V := hY.subset hVYsub
  refine ⟨IsInitialSegOf.mk hVwo hY hVYsub ?_, IsInitialSegOf.mk hVwo hY' hVY'sub ?_⟩
  · intro y hy u hu huy
    have huY' : u ∈ Y' := by
      have huWY : u ∈ weakInitSeg Y y := ⟨hu, le_of_lt huy⟩
      rw [hy.2] at huWY
      exact huWY.1
    refine ⟨⟨hu, huY'⟩, ?_⟩
    ext t
    simp only [mem_weakInitSeg_iff]
    constructor
    · rintro ⟨htY, htu⟩
      have htWY : t ∈ weakInitSeg Y y := ⟨htY, le_trans htu (le_of_lt huy)⟩
      rw [hy.2] at htWY
      exact ⟨htWY.1, htu⟩
    · rintro ⟨htY', htu⟩
      have htWY' : t ∈ weakInitSeg Y' y := ⟨htY', le_trans htu (le_of_lt huy)⟩
      rw [← hy.2] at htWY'
      exact ⟨htWY'.1, htu⟩
  · intro y hy u hu huy
    have huY : u ∈ Y := by
      have huWY' : u ∈ weakInitSeg Y' y := ⟨hu, le_of_lt huy⟩
      rw [← hy.2] at huWY'
      exact huWY'.1
    refine ⟨⟨huY, hu⟩, ?_⟩
    ext t
    simp only [mem_weakInitSeg_iff]
    constructor
    · rintro ⟨htY, htu⟩
      have htWY : t ∈ weakInitSeg Y y := ⟨htY, le_trans htu (le_of_lt huy)⟩
      rw [hy.2] at htWY
      exact ⟨htWY.1, htu⟩
    · rintro ⟨htY', htu⟩
      have htWY' : t ∈ weakInitSeg Y' y := ⟨htY', le_trans htu (le_of_lt huy)⟩
      rw [← hy.2] at htWY'
      exact ⟨htWY'.1, htu⟩

private lemma isInitialSegOf_of_weakInitSeg_eq {V Y Y' : Set X}
    (hVY' : IsInitialSegOf V Y') (hY : Y = V) : IsInitialSegOf Y Y' := by
  rwa [hY]

/-- Tower comparison lemma: any two Bourbaki `f`-towers based at the same initial element `x₀`
are comparable by the initial-segment relation. (Note that `IsProgressive f` is not needed here,
as the successor condition of `IsBourbakiTower` directly forces `v < f v`.) -/
theorem tower_comparison {f : X → X} {x₀ : X} {Y Y' : Set X}
    (hY : IsBourbakiTower f x₀ Y) (hY' : IsBourbakiTower f x₀ Y') :
    IsInitialSegOf Y Y' ∨ IsInitialSegOf Y' Y := by
  let V : Set X := {y : X | y ∈ Y ∩ Y' ∧ weakInitSeg Y y = weakInitSeg Y' y}
  have hagree := weakInitSeg_agree_set_isInitialSegOf hY.isWellOrdered hY'.isWellOrdered
  have hVY : IsInitialSegOf V Y := hagree.1
  have hVY' : IsInitialSegOf V Y' := hagree.2
  have hx₀V : x₀ ∈ V := by
    refine ⟨⟨hY.base_mem, hY'.base_mem⟩, ?_⟩
    ext z
    simp only [mem_weakInitSeg_iff]
    constructor
    · rintro ⟨hzY, hzx₀⟩
      have hzx : z = x₀ := le_antisymm hzx₀ (hY.isLeast.2 hzY)
      subst hzx
      exact ⟨hY'.base_mem, le_rfl⟩
    · rintro ⟨hzY', hzx₀⟩
      have hzx : z = x₀ := le_antisymm hzx₀ (hY'.isLeast.2 hzY')
      subst hzx
      exact ⟨hY.base_mem, le_rfl⟩
  by_cases hVmax : ∃ v, IsGreatest V v
  · obtain ⟨v, hv⟩ := hVmax
    have hvY : v ∈ Y := hVY.subset hv.1
    have hvY' : v ∈ Y' := hVY'.subset hv.1
    by_cases hvmaxY : IsGreatest Y v
    · have hYV : Y = V := by
        apply Set.Subset.antisymm _ hVY.subset
        intro z hzY
        rcases eq_or_lt_of_le (hvmaxY.2 hzY) with rfl | hlt
        · exact hv.1
        · exact hVY.mem_of_lt hv.1 hzY hlt
      exact Or.inl (isInitialSegOf_of_weakInitSeg_eq hVY' hYV)
    · by_cases hvmaxY' : IsGreatest Y' v
      · have hY'V : Y' = V := by
          apply Set.Subset.antisymm _ hVY'.subset
          intro z hzY'
          rcases eq_or_lt_of_le (hvmaxY'.2 hzY') with rfl | hlt
          · exact hv.1
          · exact hVY'.mem_of_lt hv.1 hzY' hlt
        exact Or.inr (isInitialSegOf_of_weakInitSeg_eq hVY hY'V)
      · have hsY : IsSuccIn Y v (f v) := hY.succ hvY hvmaxY
        have hsY' : IsSuccIn Y' v (f v) := hY'.succ hvY' hvmaxY'
        have hfvV : f v ∈ V := by
          refine ⟨⟨hsY.mem, hsY'.mem⟩, ?_⟩
          rw [hsY.weakInitSeg_eq hY.isWellOrdered hvY,
            hsY'.weakInitSeg_eq hY'.isWellOrdered hvY', hv.1.2]
        exact (not_lt_of_ge (hv.2 hfvV) hsY.lt).elim
  · by_cases hYV : Y = V
    · exact Or.inl (isInitialSegOf_of_weakInitSeg_eq hVY' hYV)
    · by_cases hY'V : Y' = V
      · exact Or.inr (isInitialSegOf_of_weakInitSeg_eq hVY hY'V)
      · exfalso
        have hYne : (Y \ V).Nonempty := by
          rw [Set.sdiff_nonempty]
          intro hsub
          exact hYV (Set.Subset.antisymm hsub hVY.subset)
        have hY'ne : (Y' \ V).Nonempty := by
          rw [Set.sdiff_nonempty]
          intro hsub
          exact hY'V (Set.Subset.antisymm hsub hVY'.subset)
        obtain ⟨y, hy⟩ := hY.isWellOrdered.exists_isLeast Set.sdiff_subset hYne
        obtain ⟨y', hy'⟩ := hY'.isWellOrdered.exists_isLeast Set.sdiff_subset hY'ne
        have hisY : initSeg Y y = V := hVY.initSeg_min_sdiff_eq hy
        have hisY' : initSeg Y' y' = V := hVY'.initSeg_min_sdiff_eq hy'
        have hy_lim : IsLimitElem Y y := by
          refine IsLimitElem.mk hy.1.1 ?_ ?_
          · intro hleast
            have hyx₀ : y = x₀ := hleast.unique hY.isLeast
            exact hy.1.2 (hyx₀ ▸ hx₀V)
          · intro hsucc
            obtain ⟨u, huY, hsu⟩ := hsucc.exists_pred
            have huy : u < y := hsu.lt
            have huV : u ∈ V := hisY ▸ ⟨huY, huy⟩
            have hnotgt : ¬ IsGreatest V u := fun hgu ↦ hVmax ⟨u, hgu⟩
            have hnex : ∃ w ∈ V, u < w := by
              by_contra hnone
              push Not at hnone
              apply hnotgt
              refine ⟨huV, fun w hwV ↦ ?_⟩
              exact hVY.isWellOrdered_left.isChain.le_of_not_gt huV hwV (hnone w hwV)
            obtain ⟨w, hwV, huw⟩ := hnex
            have hwIS : w ∈ initSeg Y y := hisY.symm ▸ hwV
            exact not_lt_of_ge (hsu.le_of_lt hwIS.1 huw) hwIS.2
        have hy'_lim : IsLimitElem Y' y' := by
          refine IsLimitElem.mk hy'.1.1 ?_ ?_
          · intro hleast
            have hy'x₀ : y' = x₀ := hleast.unique hY'.isLeast
            exact hy'.1.2 (hy'x₀ ▸ hx₀V)
          · intro hsucc
            obtain ⟨u, huY', hsu⟩ := hsucc.exists_pred
            have huy' : u < y' := hsu.lt
            have huV : u ∈ V := hisY' ▸ ⟨huY', huy'⟩
            have hnotgt : ¬ IsGreatest V u := fun hgu ↦ hVmax ⟨u, hgu⟩
            have hnex : ∃ w ∈ V, u < w := by
              by_contra hnone
              push Not at hnone
              apply hnotgt
              refine ⟨huV, fun w hwV ↦ ?_⟩
              exact hVY'.isWellOrdered_left.isChain.le_of_not_gt huV hwV (hnone w hwV)
            obtain ⟨w, hwV, huw⟩ := hnex
            have hwIS : w ∈ initSeg Y' y' := hisY'.symm ▸ hwV
            exact not_lt_of_ge (hsu.le_of_lt hwIS.1 huw) hwIS.2
        have hlubY : IsLUB V y := hisY ▸ hY.limit hy_lim
        have hlubY' : IsLUB V y' := hisY' ▸ hY'.limit hy'_lim
        have hy_eq : y = y' := hlubY.unique hlubY'
        have hyV : y ∈ V := by
          refine ⟨⟨hy.1.1, hy_eq ▸ hy'.1.1⟩, ?_⟩
          rw [weakInitSeg_eq_insert_initSeg hy.1.1, hisY,
            weakInitSeg_eq_insert_initSeg (hy_eq ▸ hy'.1.1), hy_eq, hisY', ← hy_eq]
        exact hy.1.2 hyV

/-- The union of all Bourbaki `f`-towers based at `x₀`. -/
def largestBourbakiTower (f : X → X) (x₀ : X) : Set X :=
  ⋃₀ {Y : Set X | IsBourbakiTower f x₀ Y}

lemma largestBourbakiTower_def (f : X → X) (x₀ : X) :
    largestBourbakiTower f x₀ = ⋃₀ {Y : Set X | IsBourbakiTower f x₀ Y} :=
  rfl

lemma mem_largestBourbakiTower_iff {f : X → X} {x₀ y : X} :
    y ∈ largestBourbakiTower f x₀ ↔ ∃ Y, IsBourbakiTower f x₀ Y ∧ y ∈ Y :=
  Set.mem_sUnion

lemma subset_largestBourbakiTower {f : X → X} {x₀ : X} {Y : Set X}
    (hY : IsBourbakiTower f x₀ Y) : Y ⊆ largestBourbakiTower f x₀ :=
  Set.subset_sUnion_of_mem hY

/-- The union `largestBourbakiTower f x₀` is itself the greatest Bourbaki `f`-tower based at
`x₀` under set inclusion. -/
theorem isGreatest_largestBourbakiTower (f : X → X) (x₀ : X) :
    IsGreatest {Y : Set X | IsBourbakiTower f x₀ Y} (largestBourbakiTower f x₀) := by
  let Ω := largestBourbakiTower f x₀
  have hΩ_wo : IsWellOrdered Ω := by
    refine IsWellOrdered.mk ?_ ?_
    · intro a ha b hb _
      rcases mem_largestBourbakiTower_iff.1 ha with ⟨Ya, hYa, haYa⟩
      rcases mem_largestBourbakiTower_iff.1 hb with ⟨Yb, hYb, hbYb⟩
      rcases tower_comparison hYa hYb with hseg | hseg
      · exact hYb.isWellOrdered.total (hseg.subset haYa) hbYb
      · exact hYa.isWellOrdered.total haYa (hseg.subset hbYb)
    · intro A hAΩ ⟨a, haA⟩
      rcases mem_largestBourbakiTower_iff.1 (hAΩ haA) with ⟨Ya, hYa, haYa⟩
      have hAYa_ne : (A ∩ Ya).Nonempty := ⟨a, haA, haYa⟩
      obtain ⟨a₀, ha₀⟩ := hYa.isWellOrdered.exists_isLeast Set.inter_subset_right hAYa_ne
      refine ⟨a₀, ha₀.1.1, fun b hbA ↦ ?_⟩
      by_cases hbYa : b ∈ Ya
      · exact ha₀.2 ⟨hbA, hbYa⟩
      · rcases mem_largestBourbakiTower_iff.1 (hAΩ hbA) with ⟨Yb, hYb, hbYb⟩
        rcases tower_comparison hYa hYb with hseg | hseg
        · exact le_of_lt (hseg.lt_of_mem_of_not_mem ha₀.1.2 hbYb hbYa)
        · exact (hbYa (hseg.subset hbYb)).elim
  have hΩ_least : IsLeast Ω x₀ := by
    refine ⟨mem_largestBourbakiTower_iff.2 ⟨{x₀}, isBourbakiTower_singleton f x₀, rfl⟩, ?_⟩
    intro y hy
    rcases mem_largestBourbakiTower_iff.1 hy with ⟨Y, hY, hyY⟩
    exact hY.isLeast.2 hyY
  have hΩ_succ : ∀ y ∈ Ω, ¬ IsGreatest Ω y → IsSuccIn Ω y (f y) := by
    intro y hyΩ hnot
    have hlt_ex : ∃ z ∈ Ω, y < z := by
      by_contra hnone
      push Not at hnone
      apply hnot
      refine ⟨hyΩ, fun z hzΩ ↦ hΩ_wo.isChain.le_of_not_gt hyΩ hzΩ (hnone z hzΩ)⟩
    obtain ⟨z, hzΩ, hyz⟩ := hlt_ex
    rcases mem_largestBourbakiTower_iff.1 hyΩ with ⟨Y, hY, hyY⟩
    rcases mem_largestBourbakiTower_iff.1 hzΩ with ⟨Z, hZ, hzZ⟩
    have hfyΩ : f y ∈ Ω := by
      rcases tower_comparison hY hZ with hseg | hseg
      · have hyZ : y ∈ Z := hseg.subset hyY
        have hnotZ : ¬ IsGreatest Z y := fun hgz ↦ not_le_of_gt hyz (hgz.2 hzZ)
        exact subset_largestBourbakiTower hZ (hZ.succ hyZ hnotZ).mem
      · have hzY : z ∈ Y := hseg.subset hzZ
        have hnotY : ¬ IsGreatest Y y := fun hgy ↦ not_le_of_gt hyz (hgy.2 hzY)
        exact subset_largestBourbakiTower hY (hY.succ hyY hnotY).mem
    have hyfy : y < f y := by
      rcases tower_comparison hY hZ with hseg | hseg
      · have hyZ : y ∈ Z := hseg.subset hyY
        have hnotZ : ¬ IsGreatest Z y := fun hgz ↦ not_le_of_gt hyz (hgz.2 hzZ)
        exact (hZ.succ hyZ hnotZ).lt
      · have hzY : z ∈ Y := hseg.subset hzZ
        have hnotY : ¬ IsGreatest Y y := fun hgy ↦ not_le_of_gt hyz (hgy.2 hzY)
        exact (hY.succ hyY hnotY).lt
    refine IsSuccIn.mk hfyΩ hyfy ?_
    intro u huΩ hyu
    rcases mem_largestBourbakiTower_iff.1 huΩ with ⟨U, hU, huU⟩
    rcases tower_comparison hY hU with hseg | hseg
    · have hyU : y ∈ U := hseg.subset hyY
      have hnotU : ¬ IsGreatest U y := fun hgu ↦ not_le_of_gt hyu (hgu.2 huU)
      exact (hU.succ hyU hnotU).le_of_lt huU hyu
    · have huY : u ∈ Y := hseg.subset huU
      have hnotY : ¬ IsGreatest Y y := fun hgy ↦ not_le_of_gt hyu (hgy.2 huY)
      exact (hY.succ hyY hnotY).le_of_lt huY hyu
  have hΩ_lim : ∀ y, IsLimitElem Ω y → IsLUB (initSeg Ω y) y := by
    intro y hy_limΩ
    have hyΩ : y ∈ Ω := hy_limΩ.mem
    have hnotleast : ¬ IsLeast Ω y := hy_limΩ.not_isLeast
    have hnotsucc : ¬ IsSuccElem Ω y := hy_limΩ.not_isSuccElem
    rcases mem_largestBourbakiTower_iff.1 hyΩ with ⟨Y, hY, hyY⟩
    have hy_limY : IsLimitElem Y y := by
      refine IsLimitElem.mk hyY ?_ ?_
      · intro hleastY
        have hyx₀ : y = x₀ := hleastY.unique hY.isLeast
        exact hnotleast (hyx₀ ▸ hΩ_least)
      · intro hsuccY
        obtain ⟨u, huY, hsu⟩ := hsuccY.exists_pred
        apply hnotsucc
        refine IsSuccElem.mk hyΩ (subset_largestBourbakiTower hY huY) ?_
        refine IsSuccIn.mk hyΩ hsu.lt ?_
        intro v hvΩ huv
        by_contra hnv
        have hvy : v < y := hΩ_wo.isChain.lt_of_not_ge hyΩ hvΩ hnv
        rcases mem_largestBourbakiTower_iff.1 hvΩ with ⟨Z, hZ, hvZ⟩
        rcases tower_comparison hY hZ with hseg | hseg
        · have hvY : v ∈ Y := hseg.mem_of_lt hyY hvZ hvy
          exact not_le_of_gt hvy (hsu.le_of_lt hvY huv)
        · have hvY : v ∈ Y := hseg.subset hvZ
          exact not_le_of_gt hvy (hsu.le_of_lt hvY huv)
    have his_eq : initSeg Ω y = initSeg Y y := by
      ext v
      simp only [mem_initSeg_iff]
      constructor
      · rintro ⟨hvΩ, hvy⟩
        rcases mem_largestBourbakiTower_iff.1 hvΩ with ⟨Z, hZ, hvZ⟩
        rcases tower_comparison hY hZ with hseg | hseg
        · exact ⟨hseg.mem_of_lt hyY hvZ hvy, hvy⟩
        · exact ⟨hseg.subset hvZ, hvy⟩
      · rintro ⟨hvY, hvy⟩
        exact ⟨subset_largestBourbakiTower hY hvY, hvy⟩
    rw [his_eq]
    exact hY.limit hy_limY
  refine ⟨⟨hΩ_wo, hΩ_least, hΩ_succ, hΩ_lim⟩, ?_⟩
  intro Y hY
  exact subset_largestBourbakiTower hY

private lemma isBourbakiTower_insert_limit {f : X → X} {x₀ ω : X} {Y : Set X}
    (hY : IsBourbakiTower f x₀ Y) (hωY : ω ∉ Y) (hω : IsLUB Y ω) :
    IsBourbakiTower f x₀ (insert ω Y) := by
  have hlt : ∀ y ∈ Y, y < ω := fun y hy ↦
    lt_of_le_of_ne (hω.1 hy) (fun heq ↦ hωY (heq ▸ hy))
  have hnotmaxY : ∀ y ∈ Y, ¬ IsGreatest Y y := fun y hy hgy ↦
    hωY (hω.unique hgy.isLUB ▸ hy)
  refine ⟨isWellOrdered_insert_top hY.isWellOrdered hlt, ?_, ?_, ?_⟩
  · refine ⟨Or.inr hY.base_mem, fun z hz ↦ ?_⟩
    rcases hz with rfl | hzY
    · exact le_of_lt (hlt x₀ hY.base_mem)
    · exact hY.isLeast.2 hzY
  · intro y hy hnot
    rcases hy with rfl | hyY
    · refine (hnot ⟨Or.inl rfl, fun z hz ↦ ?_⟩).elim
      rcases hz with rfl | hzY
      · exact le_rfl
      · exact hω.1 hzY
    · have hsY : IsSuccIn Y y (f y) := hY.succ hyY (hnotmaxY y hyY)
      refine IsSuccIn.mk (Or.inr hsY.mem) hsY.lt ?_
      intro z hz hyz
      rcases hz with rfl | hzY
      · exact hω.1 hsY.mem
      · exact hsY.le_of_lt hzY hyz
  · intro u hu_lim
    have hu : u ∈ insert ω Y := hu_lim.mem
    have hnotleast : ¬ IsLeast (insert ω Y) u := hu_lim.not_isLeast
    have hnotsucc : ¬ IsSuccElem (insert ω Y) u := hu_lim.not_isSuccElem
    rcases hu with rfl | huY
    · have his : initSeg (insert u Y) u = Y := by
        ext z
        simp only [mem_initSeg_iff, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hzY, hzu⟩
          · exact (lt_irrefl _ hzu).elim
          · exact hzY
        · intro hzY
          exact ⟨Or.inr hzY, hlt z hzY⟩
      rw [his]
      exact hω
    · have hu_limY : IsLimitElem Y u := by
        refine IsLimitElem.mk huY ?_ ?_
        · intro hleastY
          have hux₀ : u = x₀ := hleastY.unique hY.isLeast
          apply hnotleast
          subst hux₀
          refine ⟨Or.inr hY.base_mem, fun z hz ↦ ?_⟩
          rcases hz with rfl | hzY
          · exact le_of_lt (hlt u hY.base_mem)
          · exact hY.isLeast.2 hzY
        · intro hsuccY
          obtain ⟨z, hzY, hsz⟩ := hsuccY.exists_pred
          apply hnotsucc
          refine IsSuccElem.mk (Or.inr huY) (Or.inr hzY) ?_
          refine IsSuccIn.mk (Or.inr huY) hsz.lt ?_
          intro w hw hzw
          rcases hw with rfl | hwY
          · exact hω.1 huY
          · exact hsz.le_of_lt hwY hzw
      have his : initSeg (insert ω Y) u = initSeg Y u := by
        ext z
        simp only [mem_initSeg_iff, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hzY, hzu⟩
          · exact (not_lt_of_ge (hω.1 huY) hzu).elim
          · exact ⟨hzY, hzu⟩
        · rintro ⟨hzY, hzu⟩
          exact ⟨Or.inr hzY, hzu⟩
      rw [his]
      exact hY.limit hu_limY

private lemma isBourbakiTower_insert_succ {f : X → X} {x₀ ω : X} {Y : Set X}
    (hY : IsBourbakiTower f x₀ Y) (hω : IsGreatest Y ω) (hstrict : ω < f ω) :
    IsBourbakiTower f x₀ (insert (f ω) Y) := by
  have hlt : ∀ y ∈ Y, y < f ω := fun y hy ↦ lt_of_le_of_lt (hω.2 hy) hstrict
  refine ⟨isWellOrdered_insert_top hY.isWellOrdered hlt, ?_, ?_, ?_⟩
  · refine ⟨Or.inr hY.base_mem, fun z hz ↦ ?_⟩
    rcases hz with rfl | hzY
    · exact le_of_lt (hlt x₀ hY.base_mem)
    · exact hY.isLeast.2 hzY
  · intro y hy hnot
    rcases hy with hyeq | hyY
    · subst hyeq
      refine (hnot ⟨Or.inl rfl, fun z hz ↦ ?_⟩).elim
      rcases hz with rfl | hzY
      · exact le_rfl
      · exact le_of_lt (hlt z hzY)
    · by_cases hyω : y = ω
      · subst hyω
        refine IsSuccIn.mk (Or.inl rfl) hstrict ?_
        intro z hz hωz
        rcases hz with rfl | hzY
        · exact le_rfl
        · exact (not_lt_of_ge (hω.2 hzY) hωz).elim
      · have hnotY : ¬ IsGreatest Y y := fun hgy ↦ hyω (hgy.unique hω)
        have hsY : IsSuccIn Y y (f y) := hY.succ hyY hnotY
        refine IsSuccIn.mk (Or.inr hsY.mem) hsY.lt ?_
        intro z hz hyz
        rcases hz with rfl | hzY
        · exact le_of_lt (hlt (f y) hsY.mem)
        · exact hsY.le_of_lt hzY hyz
  · intro u hu_lim
    have hu : u ∈ insert (f ω) Y := hu_lim.mem
    have hnotleast : ¬ IsLeast (insert (f ω) Y) u := hu_lim.not_isLeast
    have hnotsucc : ¬ IsSuccElem (insert (f ω) Y) u := hu_lim.not_isSuccElem
    rcases hu with hueq | huY
    · exfalso
      apply hnotsucc
      refine IsSuccElem.mk (Or.inl hueq) (Or.inr hω.1) ?_
      refine IsSuccIn.mk (Or.inl hueq) (hueq ▸ hstrict) ?_
      intro z hz hωz
      rcases hz with rfl | hzY
      · exact le_of_eq hueq
      · exact (not_lt_of_ge (hω.2 hzY) hωz).elim
    · have hu_limY : IsLimitElem Y u := by
        refine IsLimitElem.mk huY ?_ ?_
        · intro hleastY
          have hux₀ : u = x₀ := hleastY.unique hY.isLeast
          apply hnotleast
          subst hux₀
          refine ⟨Or.inr hY.base_mem, fun z hz ↦ ?_⟩
          rcases hz with rfl | hzY
          · exact le_of_lt (hlt u hY.base_mem)
          · exact hY.isLeast.2 hzY
        · intro hsuccY
          obtain ⟨z, hzY, hsz⟩ := hsuccY.exists_pred
          apply hnotsucc
          refine IsSuccElem.mk (Or.inr huY) (Or.inr hzY) ?_
          refine IsSuccIn.mk (Or.inr huY) hsz.lt ?_
          intro w hw hzw
          rcases hw with rfl | hwY
          · exact le_of_lt (hlt u huY)
          · exact hsz.le_of_lt hwY hzw
      have his : initSeg (insert (f ω) Y) u = initSeg Y u := by
        ext z
        simp only [mem_initSeg_iff, Set.mem_insert_iff]
        constructor
        · rintro ⟨rfl | hzY, hzu⟩
          · exact (not_lt_of_ge (le_of_lt (hlt u huY)) hzu).elim
          · exact ⟨hzY, hzu⟩
        · rintro ⟨hzY, hzu⟩
          exact ⟨Or.inr hzY, hzu⟩
      rw [his]
      exact hY.limit hu_limY

/-- Any least upper bound of `largestBourbakiTower f x₀` belongs to `largestBourbakiTower f x₀`
and is a fixed point of a progressive map `f`. -/
theorem mem_and_fixedPt_of_isLUB_largestBourbakiTower
    {f : X → X} (hf : IsProgressive f) {x₀ ω : X}
    (hω : IsLUB (largestBourbakiTower f x₀) ω) :
    ω ∈ largestBourbakiTower f x₀ ∧ f ω = ω := by
  have hΩ := isGreatest_largestBourbakiTower f x₀
  have hωΩ : ω ∈ largestBourbakiTower f x₀ := by
    by_contra hnot
    have henlarged : IsBourbakiTower f x₀ (insert ω (largestBourbakiTower f x₀)) :=
      isBourbakiTower_insert_limit hΩ.1 hnot hω
    exact hnot (hΩ.2 henlarged (Or.inl rfl))
  have hmax : IsGreatest (largestBourbakiTower f x₀) ω := ⟨hωΩ, hω.1⟩
  have hfix : f ω = ω := by
    rcases eq_or_lt_of_le (hf.le ω) with heq | hstrict
    · exact heq.symm
    · have henlarged : IsBourbakiTower f x₀ (insert (f ω) (largestBourbakiTower f x₀)) :=
        isBourbakiTower_insert_succ hΩ.1 hmax hstrict
      have hfωΩ : f ω ∈ largestBourbakiTower f x₀ := hΩ.2 henlarged (Or.inl rfl)
      exact (not_lt_of_ge (hω.1 hfωΩ) hstrict).elim
  exact ⟨hωΩ, hfix⟩

/-- Well-ordered Bourbaki--Witt normal form: if every nonempty well-ordered subset of `X` has a
least upper bound and `f : X → X` is progressive, then for any `x₀ : X`, `largestBourbakiTower f x₀`
is the largest Bourbaki `f`-tower based at `x₀`, and its least upper bound belongs to the tower and
is fixed by `f`. -/
theorem wellOrdered_bourbakiWitt
    (hlub : ∀ W : Set X, W.Nonempty → IsWellOrdered W → ∃ u, IsLUB W u)
    {f : X → X} (hf : IsProgressive f) (x₀ : X) :
    IsGreatest {Y : Set X | IsBourbakiTower f x₀ Y} (largestBourbakiTower f x₀) ∧
      (∃ ω, IsLUB (largestBourbakiTower f x₀) ω) ∧
      ∀ ω, IsLUB (largestBourbakiTower f x₀) ω →
        ω ∈ largestBourbakiTower f x₀ ∧ f ω = ω := by
  have hΩ := isGreatest_largestBourbakiTower f x₀
  refine ⟨hΩ, hlub _ hΩ.1.nonempty hΩ.1.isWellOrdered, ?_⟩
  intro ω hω
  exact mem_and_fixedPt_of_isLUB_largestBourbakiTower hf hω

/-- Fixed-point consequence of the well-ordered Bourbaki--Witt normal form: on a nonempty poset in
which every nonempty well-ordered subset has a least upper bound, every progressive self-map has a
fixed point. -/
theorem exists_isFixedPt_of_isProgressive [Nonempty X]
    (hlub : ∀ W : Set X, W.Nonempty → IsWellOrdered W → ∃ u, IsLUB W u)
    {f : X → X} (hf : IsProgressive f) :
    ∃ ω, f ω = ω := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨_, ⟨ω, hω⟩, hfix⟩ := wellOrdered_bourbakiWitt hlub hf x₀
  exact ⟨ω, (hfix ω hω).2⟩

/-- No strict progression principle: on a nonempty poset in which every nonempty well-ordered
subset admits a least upper bound, no strictly progressive self-map can exist. -/
theorem no_strictlyProgressive [Nonempty X]
    (hlub : ∀ W : Set X, W.Nonempty → IsWellOrdered W → ∃ u, IsLUB W u)
    (f : X → X) : ¬ IsStrictlyProgressive f := by
  intro hf
  obtain ⟨ω, hfix⟩ := exists_isFixedPt_of_isProgressive hlub hf.isProgressive
  exact hf.ne ω hfix

end PartialOrder

end Papers.arxiv_2605_08274
