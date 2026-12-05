module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daheng Ju, "A new kind of anti-foundation
   axioms", arXiv:2608.21682 (v1), https://arxiv.org/abs/2608.21682v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21682.MaximalConditions

/-!
# Parameterized Maximal Regular Graph Relation `simExRel`

This module develops the unified core for the maximal regular graph relations $\sim_{\mathrm{m}}$
and $\sim_{\mathrm{m}_Q}$ from Section 5 of Daheng Ju, *A new kind of anti-foundation axioms*
(`arXiv:2608.21682`):

1. **Exempted internal/global `(i^+)`**: `RelCondExPlusOn`, `CondExPlus`, and `simExRel`.
2. **Internal relation separation helpers**: `relSepSet`, `kuratowskiPair_mem_relSepSet_iff`,
   `isRelOn_relSepSet`, `isRegularRelOn_of_mem`, and `simExRel_of_condExPlus`.
3. **Transitivity, regularity, and the set property**: `reachableInGraph_symm_of_symm`,
   `trans_simExRel`, `isRegularGraphRel_simExRel`, `condExPlus_simExRel`,
   `setPropCond2_simExRel`, and `hasSetProperty_simExRel`.

## Main declarations

* `Papers.arxiv_2608_21682.RelCondExPlusOn`, `CondExPlus`, `simExRel`
* `Papers.arxiv_2608_21682.relSepSet`, `isRegularRelOn_of_mem`, `simExRel_of_condExPlus`
* `Papers.arxiv_2608_21682.trans_simExRel`, `isRegularGraphRel_simExRel`,
  `condExPlus_simExRel`, `setPropCond2_simExRel`, `hasSetProperty_simExRel`

## Source correspondence

* `main.tex` (`arXiv:2608.21682`): Section 5 (`458–512`).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2608_21682

open FirstOrder FirstOrder.Language

section ExemptCore

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Parameterized internal condition `(i^+)` allowing an exceptional class `Ex`. -/
def RelCondExPlusOn (Ex : V → Prop) (b s : V) : Prop :=
  ∀ g g' : V, g ∈ₛ s → g' ∈ₛ s → ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' →
    ¬ IsGraphIso hV g g' → kuratowskiPair hV g g' ∈ₛ b →
    (Ex g ∨ ¬ IsRelSimExtOn hV b g) ∧ (Ex g' ∨ ¬ IsRelSimExtOn hV b g')

@[simp] theorem relCondExPlusOn_iff {Ex : V → Prop} {b s : V} : RelCondExPlusOn hV Ex b s ↔
    ∀ g g' : V, g ∈ₛ s → g' ∈ₛ s → ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' →
      ¬ IsGraphIso hV g g' → kuratowskiPair hV g g' ∈ₛ b →
      (Ex g ∨ ¬ IsRelSimExtOn hV b g) ∧ (Ex g' ∨ ¬ IsRelSimExtOn hV b g') := Iff.rfl

/-- Parameterized global condition `(i^+)` allowing an exceptional class `Ex`. -/
def CondExPlus (Ex : V → Prop) (sim : V → V → Prop) : Prop :=
  ∀ g g' : V, ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' → ¬ IsGraphIso hV g g' → sim g g' →
    (Ex g ∨ ¬ IsGraphSimExt hV sim g) ∧ (Ex g' ∨ ¬ IsGraphSimExt hV sim g')

@[simp] theorem condExPlus_iff {Ex : V → Prop} {sim : V → V → Prop} : CondExPlus hV Ex sim ↔
    ∀ g g' : V, ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' → ¬ IsGraphIso hV g g' → sim g g' →
      (Ex g ∨ ¬ IsGraphSimExt hV sim g) ∧ (Ex g' ∨ ¬ IsGraphSimExt hV sim g') := Iff.rfl

/-- Parameterized maximal relation on APGs for an exceptional class `Ex`. -/
def simExRel (Ex : V → Prop) (g g' : V) : Prop :=
  IsAPG hV g ∧ IsAPG hV g' ∧
    ∃ b : V,
      IsRegularRelOn hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        RelCondExPlusOn hV Ex b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        RelSetPropCond2On hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
        kuratowskiPair hV g g' ∈ₛ b

@[simp] theorem simExRel_iff {Ex : V → Prop} {g g' : V} : simExRel hV Ex g g' ↔
    IsAPG hV g ∧ IsAPG hV g' ∧
      ∃ b : V,
        IsRegularRelOn hV b (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
          RelCondExPlusOn hV Ex b
            (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
          RelSetPropCond2On hV b
            (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) ∧
          kuratowskiPair hV g g' ∈ₛ b := Iff.rfl

theorem simExRel_symm {Ex : V → Prop} {g g' : V} (h : simExRel hV Ex g g') :
    simExRel hV Ex g' g := by
  obtain ⟨hg, hg', b, hreg, h1, h2, hm⟩ := h
  refine ⟨hg', hg, b, ?_, ?_, ?_, hreg.2.1.symm hm⟩ <;> rwa [unionSet_comm hV]

/-- Endpoints of any pair in a relation set `r` on `s` belong to `s`. -/
theorem mem_of_kuratowskiPair_mem_isRelOn {r s u w : V} (hr : IsRelOn hV r s)
    (h : kuratowskiPair hV u w ∈ₛ r) : u ∈ₛ s ∧ w ∈ₛ s :=
  let ⟨_, _, hx, hy, e⟩ := ((isRelOn_iff hV).mp hr) _ h
  let ⟨h1, h2⟩ := (kuratowskiPair_inj hV).mp e; ⟨h1 ▸ hx, h2 ▸ hy⟩

/-- Internal relation set on `s` carved out by a first-order definable binary predicate `P`. -/
noncomputable def relSepSet (P : V → V → Prop)
    (hP : FODefOn V (fun xs : Fin 2 → V ↦ P (xs 0) (xs 1))) (s : V) : V :=
  let hQ : FODefOn V (fun xs : Fin 1 → V ↦
      ∃ u w : V, xs 0 = kuratowskiPair hV u w ∧ P u w) :=
    ((FODefOn.eq_kuratowskiPair hV 0 1 2).and (hP.relabel ![1, 2])).ex.ex.congr fun _ ↦ Iff.rfl
  FODefOn.sepSet hV hQ ![] (cartProd hV s s)

theorem kuratowskiPair_mem_relSepSet_iff {P : V → V → Prop}
    {hP : FODefOn V (fun xs : Fin 2 → V ↦ P (xs 0) (xs 1))} {s u w : V} :
    kuratowskiPair hV u w ∈ₛ relSepSet hV P hP s ↔ u ∈ₛ s ∧ w ∈ₛ s ∧ P u w := by
  dsimp only [relSepSet]; rw [FODefOn.setMem_sepSet_iff, setMem_cartProd_iff]
  refine ⟨fun ⟨⟨_, _, hu', hw', heq₁⟩, _, _, heq₂, h⟩ ↦ ?_,
    fun ⟨hu, hw, h⟩ ↦ ⟨⟨u, w, hu, hw, rfl⟩, u, w, rfl, h⟩⟩
  obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq₁
  obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq₂; exact ⟨hu', hw', h⟩

theorem isRelOn_relSepSet {P : V → V → Prop}
    (hP : FODefOn V (fun xs : Fin 2 → V ↦ P (xs 0) (xs 1))) (s : V) :
    IsRelOn hV (relSepSet hV P hP s) s :=
  (isRelOn_iff hV).mpr fun _ hp ↦ by
    dsimp only [relSepSet] at hp
    exact (setMem_cartProd_iff hV).mp ((FODefOn.setMem_sepSet_iff (hV := hV)).mp hp).1

/-- Build `IsRegularRelOn` from a membership characterization on `s`. -/
theorem isRegularRelOn_of_mem {P : V → V → Prop} {b s : V} (hr : IsRelOn hV b s)
    (hm : ∀ u w : V, kuratowskiPair hV u w ∈ₛ b ↔ u ∈ₛ s ∧ w ∈ₛ s ∧ P u w)
    (hs : ∀ x : V, x ∈ₛ s → IsAPG hV x) (hrefl : ∀ x : V, x ∈ₛ s → P x x)
    (hsym : ∀ x y : V, x ∈ₛ s → y ∈ₛ s → P x y → P y x)
    (htr : ∀ x y z : V, x ∈ₛ s → y ∈ₛ s → z ∈ₛ s → P x y → P y z → P x z)
    (hap : ∀ x y : V, x ∈ₛ s → y ∈ₛ s → approxRel hV x y → P x y)
    (hiso : ∀ x y : V, x ∈ₛ s → y ∈ₛ s → IsGraphIso hV x y → P x y) :
    IsRegularRelOn hV b s :=
  ⟨hs, (isEquivOnRel_iff hV).mpr
    ⟨(isReflOnRel_iff hV).mpr ⟨hr, fun x hx ↦ (hm _ _).mpr ⟨hx, hx, hrefl x hx⟩⟩,
     (isSymmOnRel_iff hV).mpr ⟨hr, fun x y hx hy h ↦
       (hm _ _).mpr ⟨hy, hx, hsym x y hx hy ((hm _ _).mp h).2.2⟩⟩,
     (isTransOnRel_iff hV).mpr ⟨hr, fun x y z hx hy hz h1 h2 ↦
       (hm _ _).mpr ⟨hx, hz, htr x y z hx hy hz ((hm _ _).mp h1).2.2 ((hm _ _).mp h2).2.2⟩⟩⟩,
    fun x y hx hy h ↦ (hm _ _).mpr ⟨hx, hy, hap x y hx hy h⟩,
    fun x y hx hy h ↦ (hm _ _).mpr ⟨hx, hy, hiso x y hx hy h⟩⟩

private lemma simExRel_of_mem {Ex : V → Prop} {b s u w : V} (hs : IsDescClosedAPGSet hV s)
    (hreg : IsRegularRelOn hV b s) (h1 : RelCondExPlusOn hV Ex b s)
    (h2 : RelSetPropCond2On hV b s) (hmem : kuratowskiPair hV u w ∈ₛ b) :
    simExRel hV Ex u w := by
  rw [isDescClosedAPGSet_iff] at hs; rw [relSetPropCond2On_iff] at h2
  obtain ⟨hu_s, hw_s⟩ := mem_of_kuratowskiPair_mem_isRelOn hV hreg.2.1.isRelOn hmem
  have hu := (hs u hu_s).1; have hw := (hs w hw_s).1
  let s' := unionSet hV (descSubgraphSet hV u) (descSubgraphSet hV w)
  have hs' := (isDescClosedAPGSet_iff hV).mp (isDescClosedAPGSet_union_descSubgraphSet hV hu hw)
  have hs'_sub : ∀ z : V, z ∈ₛ s' → z ∈ₛ s := fun z hz ↦ ((setMem_unionSet_iff hV).mp hz).elim
    (descSubgraphSet_subset_of_mem hV ((isDescClosedAPGSet_iff hV).mpr hs) hu_s)
    (descSubgraphSet_subset_of_mem hV ((isDescClosedAPGSet_iff hV).mpr hs) hw_s)
  let b' := interSet hV b (cartProd hV s' s')
  have hmb : ∀ x y : V, kuratowskiPair hV x y ∈ₛ b' ↔
      kuratowskiPair hV x y ∈ₛ b ∧ x ∈ₛ s' ∧ y ∈ₛ s' := fun x y ↦ by
    rw [setMem_interSet_iff, setMem_cartProd_iff]
    refine and_congr_right fun _ ↦ ⟨fun ⟨_, _, hx, hy, e⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ⟨x, y, hx, hy, rfl⟩⟩
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e; exact ⟨hx, hy⟩
  have hrel' : IsRelOn hV b' s' := (isRelOn_iff hV).mpr fun _ hp ↦
    (setMem_cartProd_iff hV).mp ((setMem_interSet_iff hV).mp hp).2
  have hreg' : IsRegularRelOn hV b' s' :=
    ⟨fun x hx ↦ (hs' x hx).1, (isEquivOnRel_iff hV).mpr
      ⟨(isReflOnRel_iff hV).mpr ⟨hrel', fun x hx ↦
          (hmb _ _).mpr ⟨hreg.2.1.refl (hs'_sub x hx), hx, hx⟩⟩,
       (isSymmOnRel_iff hV).mpr ⟨hrel', fun x y _ _ h ↦
         (hmb _ _).mpr ⟨hreg.2.1.symm ((hmb _ _).mp h).1,
           ((hmb _ _).mp h).2.2, ((hmb _ _).mp h).2.1⟩⟩,
       (isTransOnRel_iff hV).mpr ⟨hrel', fun x y z hx _ hz h₁ h₂ ↦
         (hmb _ _).mpr ⟨hreg.2.1.trans ((hmb _ _).mp h₁).1 ((hmb _ _).mp h₂).1, hx, hz⟩⟩⟩,
      fun x y hx hy h ↦ (hmb _ _).mpr ⟨hreg.2.2.1 x y (hs'_sub x hx) (hs'_sub y hy) h, hx, hy⟩,
      fun x y hx hy h ↦ (hmb _ _).mpr ⟨hreg.2.2.2 x y (hs'_sub x hx) (hs'_sub y hy) h, hx, hy⟩⟩
  have hns : ∀ x : V, x ∈ₛ s' → ¬ IsRelSimExtOn hV b x → ¬ IsRelSimExtOn hV b' x :=
    fun x hx hne hext ↦ hne ⟨hext.1, fun a₁ a₂ h₁ h₂ hm ↦ hext.2 a₁ a₂ h₁ h₂
      ((hmb _ _).mpr ⟨hm, (hs' x hx).2 a₁ h₁, (hs' x hx).2 a₂ h₂⟩)⟩
  refine ⟨hu, hw, b', hreg', fun x y hx hy hsx hsy hni hm ↦ ?_,
    (relSetPropCond2On_iff hV).mpr fun x a hx hpp ha hne hnap hm ↦ ?_, (hmb u w).mpr ⟨hmem,
      (setMem_unionSet_iff hV).mpr (Or.inl (mem_descSubgraphSet_self hV hu)),
      (setMem_unionSet_iff hV).mpr (Or.inr (mem_descSubgraphSet_self hV hw))⟩⟩
  · have := h1 x y (hs'_sub x hx) (hs'_sub y hy) hsx hsy hni ((hmb x y).mp hm).1
    exact ⟨this.1.imp_right (hns x hx), this.2.imp_right (hns y hy)⟩
  · obtain ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, hmem'⟩ :=
      h2 x a (hs'_sub x hx) hpp ha hne hnap ((hmb _ _).mp hm).1
    exact ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc,
      (hmb _ _).mpr ⟨hmem', (hs' x hx).2 b₁ hb₁, (hs' x hx).2 c₁ hc₁⟩⟩

private lemma not_isRelSimExtOn_of_not_isGraphExt {b s x : V} (hs : IsDescClosedAPGSet hV s)
    (hreg : IsRegularRelOn hV b s) (hx : x ∈ₛ s) (hne : ¬ IsGraphExt hV x) :
    ¬ IsRelSimExtOn hV b x := fun hext ↦ hne <|
  (isGraphExt_iff_approxExt hV).mpr ⟨hext.1, fun a₁ a₂ h₁ h₂ hap ↦
    hext.2 a₁ a₂ h₁ h₂
      (hreg.2.2.1 _ _ (((isDescClosedAPGSet_iff hV).mp hs x hx).2 _ h₁)
        (((isDescClosedAPGSet_iff hV).mp hs x hx).2 _ h₂) hap)⟩

private lemma simExRel_of_starIso {Ex : V → Prop} {g g' : V} (hstar : starIso hV g g') :
    simExRel hV Ex g g' := by
  have hg := hstar.1; have hg' := hstar.2.1
  let s := unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')
  have hs := isDescClosedAPGSet_union_descSubgraphSet hV hg hg'
  have hs_app := (isDescClosedAPGSet_iff hV).mp hs
  let hP := (UniformFODef.starIso (n := 2) 0 1).foDefOn V hV
  let b := relSepSet hV (starIso hV) hP s
  have hst := isRegularGraphRel_starIso hV
  have hreg := isRegularRelOn_of_mem hV (isRelOn_relSepSet hV hP s)
    (fun _ _ ↦ kuratowskiPair_mem_relSepSet_iff hV) (fun x hx ↦ (hs_app x hx).1)
    (fun x hx ↦ hst.refl (hs_app x hx).1) (fun _ _ _ _ h ↦ hst.symm h)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ hst.trans h₁ h₂) (fun _ _ _ _ h ↦ hst.of_approxRel h)
    (fun _ _ _ _ h ↦ hst.of_isGraphIso h)
  have h1 : RelCondIPlusOn hV b s := (relCondIPlusOn_iff hV).mpr fun x y hx hy hnx hny hni hm ↦ by
    have ⟨hnex, hney⟩ := not_isGraphExt_of_starIso_nonStar hV hnx hny hni
      ((kuratowskiPair_mem_relSepSet_iff hV).mp hm).2.2
    exact ⟨not_isRelSimExtOn_of_not_isGraphExt hV hs hreg hx hnex,
      not_isRelSimExtOn_of_not_isGraphExt hV hs hreg hy hney⟩
  exact ⟨hg, hg', b, hreg, fun x y hx hy hnx hny hni hm ↦
      let ⟨h₁, h₂⟩ := (relCondIPlusOn_iff hV).mp h1 x y hx hy hnx hny hni hm
      ⟨Or.inr h₁, Or.inr h₂⟩,
    relSetPropCond2On_of_relCondIPlusOn hV hs hreg h1,
    (kuratowskiPair_mem_relSepSet_iff hV).mpr ⟨(setMem_unionSet_iff hV).mpr
      (Or.inl (mem_descSubgraphSet_self hV hg)), (setMem_unionSet_iff hV).mpr
      (Or.inr (mem_descSubgraphSet_self hV hg')), hstar⟩⟩

/-- Every definable regular graph relation satisfying `CondExPlus` and `(ii)` is contained in
`simExRel`. -/
theorem simExRel_of_condExPlus {Ex : V → Prop} {sim : V → V → Prop}
    (hdef : FODefOn V (fun xs : Fin 2 → V ↦ sim (xs 0) (xs 1)))
    (hreg : IsRegularGraphRel hV sim) (h1 : CondExPlus hV Ex sim) (h2 : SetPropCond2 hV sim)
    {g g' : V} (hgg' : sim g g') : simExRel hV Ex g g' := by
  have hg := hreg.isGraphRel.isAPG_left hgg'; have hg' := hreg.isGraphRel.isAPG_right hgg'
  let s := unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')
  have hs := (isDescClosedAPGSet_iff hV).mp (isDescClosedAPGSet_union_descSubgraphSet hV hg hg')
  let b := relSepSet hV sim hdef s
  have hrb := isRegularRelOn_of_mem hV (isRelOn_relSepSet hV hdef s)
    (fun _ _ ↦ kuratowskiPair_mem_relSepSet_iff hV) (fun x hx ↦ (hs x hx).1)
    (fun x hx ↦ hreg.refl (hs x hx).1) (fun _ _ _ _ h ↦ hreg.symm h)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ hreg.trans h₁ h₂) (fun _ _ _ _ h ↦ hreg.of_approxRel h)
    (fun _ _ _ _ h ↦ hreg.of_isGraphIso h)
  have hns : ∀ {x : V}, x ∈ₛ s → ¬ IsGraphSimExt hV sim x → ¬ IsRelSimExtOn hV b x :=
    fun {x} hx hne hext ↦ hne ⟨(hs x hx).1, fun a₁ a₂ h₁ h₂ hsim ↦ hext.2 a₁ a₂ h₁ h₂
      ((kuratowskiPair_mem_relSepSet_iff hV).mpr ⟨(hs x hx).2 _ h₁, (hs x hx).2 _ h₂, hsim⟩)⟩
  refine ⟨hg, hg', b, hrb, fun x y hx hy hnx hny hni hm ↦ ?_,
    (relSetPropCond2On_iff hV).mpr fun x a hx hpp ha hne hnap hm ↦ ?_,
    (kuratowskiPair_mem_relSepSet_iff hV).mpr
      ⟨(setMem_unionSet_iff hV).mpr (Or.inl (mem_descSubgraphSet_self hV hg)),
       (setMem_unionSet_iff hV).mpr (Or.inr (mem_descSubgraphSet_self hV hg')), hgg'⟩⟩
  · have := h1 x y hnx hny hni ((kuratowskiPair_mem_relSepSet_iff hV).mp hm).2.2
    exact ⟨this.1.imp_right (hns hx), this.2.imp_right (hns hy)⟩
  · obtain ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, hsim⟩ :=
      (setPropCond2_iff_exists_nonroot_sim hV hreg.isGraphRel).mp h2 x a hpp ha hne hnap
        ((kuratowskiPair_mem_relSepSet_iff hV).mp hm).2.2
    exact ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, (kuratowskiPair_mem_relSepSet_iff hV).mpr
      ⟨(hs x hx).2 b₁ hb₁, (hs x hx).2 c₁ hc₁, hsim⟩⟩

/-- Symmetry of reachability in symmetric directed graphs. -/
theorem reachableInGraph_symm_of_symm {G : V}
    (hsym : ∀ u w : V, kuratowskiPair hV u w ∈ₛ graphEdge hV G →
      kuratowskiPair hV w u ∈ₛ graphEdge hV G)
    {x y : V} (hr : ReachableInGraph hV G x y) : ReachableInGraph hV G y x := by
  have hP : FODefOn V (fun xs : Fin 2 → V ↦
      ∀ a b w : V, IsGraphPath hV (xs 0) (xs 1) a b w → ReachableInGraph hV (xs 0) b a) :=
    (((FODefOn.of_formula (BoundedFormula.isGraphPathB (n := 5) 0 1 2 3 4)).imp
      (FODefOn.of_formula (BoundedFormula.reachableInGraphB (n := 5) 0 3 2))).all.all.all).congr
      fun xs ↦ forall₃_congr fun a b w ↦ by
        rw [BoundedFormula.realize_isGraphPathB hV, BoundedFormula.realize_reachableInGraphB hV]
        rfl
  obtain ⟨n, v, hp⟩ := hr
  refine omegaSet_induction₁ hV
    (fun g k ↦ ∀ a b w : V, IsGraphPath hV g k a b w → ReachableInGraph hV g b a)
    hP G (fun a b w ⟨_, hw, h0, he, _⟩ ↦ ?_) (fun k hk ih a b w ⟨_, hw, h0, hs, he⟩ ↦ ?_)
    n hp.1 x y v hp
  · rw [← he, h0]; exact reachableInGraph_self hV
      (h0 ▸ (fnApp_mem_of_isMapInto hV hw (omegaSet_zero_mem_succ hV (emptySet_mem_omegaSet hV))).2)
  · have hsub : ∀ j : V, j ∈ₛ succSet hV k → j ∈ₛ succSet hV (succSet hV k) := fun _ hj ↦
      (setMem_succSet_iff hV).mpr (Or.inl hj)
    let v' := restrictFn hV w (succSet hV k)
    have hv'm : IsMapInto hV v' (succSet hV k) (graphVert hV G) :=
      (isMapInto_iff hV).mpr ⟨fun p hp ↦ by
          obtain ⟨hpw, i, _, hi, rfl⟩ := (setMem_restrictFn_iff hV).mp hp
          obtain ⟨_, z, _, hz, heq⟩ := ((isMapInto_iff hV).mp hw).1 _ hpw
          obtain ⟨_, rfl⟩ := (kuratowskiPair_inj hV).mp heq
          exact ⟨i, _, hi, hz, rfl⟩,
        fun j hj ↦
          let hm := (fnApp_mem_of_isMapInto hV hw (hsub j hj)).1
          ⟨fnApp hV w j, (setMem_restrictFn_iff hV).mpr ⟨hm, j, _, hj, rfl⟩, fun z hz ↦
            (isMapInto_isFn hV hw).2 j z _ ((setMem_restrictFn_iff hV).mp hz).1 hm⟩⟩
    have hv'a : ∀ j : V, j ∈ₛ succSet hV k → fnApp hV v' j = fnApp hV w j := fun j hj ↦
      fnApp_eq_of_mem hV (isMapInto_isFn hV hv'm) ((setMem_restrictFn_iff hV).mpr
        ⟨(fnApp_mem_of_isMapInto hV hw (hsub j hj)).1, j, _, hj, rfl⟩)
    have hk_in : k ∈ₛ succSet hV k := (setMem_succSet_iff hV).mpr (Or.inr rfl)
    have hpk : IsGraphPath hV G k a (fnApp hV w k) v' :=
      ⟨hk, hv'm, by rw [hv'a _ (omegaSet_zero_mem_succ hV hk), h0],
       hv'a k hk_in, fun j hj ↦ by
         have hjs := (setMem_succSet_iff hV).mpr (Or.inl hj)
         have hsjs : succSet hV j ∈ₛ succSet hV k := (omegaSet_succ_mem_or_eq hV hk hj).elim
           (fun h ↦ (setMem_succSet_iff hV).mpr (Or.inl h))
           (fun h ↦ (setMem_succSet_iff hV).mpr (Or.inr h))
         rw [hv'a j hjs, hv'a (succSet hV j) hsjs]; exact he j hjs⟩
    have hsk : succSet hV k ∈ₛ succSet hV (succSet hV k) := (setMem_succSet_iff hV).mpr (Or.inr rfl)
    have hby := reachableInGraph_of_edge hV (hs ▸ (fnApp_mem_of_isMapInto hV hw hsk).2)
      (fnApp_mem_of_isMapInto hV hw (hsub k hk_in)).2 (hs ▸ hsym _ _ (he k hk_in))
    exact reachableInGraph_trans hV hby (ih a (fnApp hV w k) v' hpk)

private def IsRep (u z : V) : Prop :=
  (¬ IsStarGraph hV u ∧ z = u) ∨
    (IsStarGraph hV u ∧ ¬ IsStarGraph hV z ∧ approxRel hV u z ∧
      ∃ v b : V, v = graphVert hV u ∧ b ∈ₛ v ∧ z = descSubgraph hV u b)

private lemma foDefOn_isRep : FODefOn V (fun xs : Fin 2 → V ↦ IsRep hV (xs 0) (xs 1)) :=
  (((UniformFODef.isStarGraph 0).foDefOn V hV).not.and (FODefOn.of_eq 1 0)).or
    (((UniformFODef.isStarGraph 0).foDefOn V hV).and
      (((UniformFODef.isStarGraph 1).foDefOn V hV).not.and
        (((UniformFODef.approxRel 0 1).foDefOn V hV).and
          ((((UniformFODef.eq_graphVert 2 0).foDefOn V hV).and
            ((FODefOn.of_mem 3 2).and
              ((UniformFODef.eq_descSubgraph 1 0 3).foDefOn V hV))).ex.ex))))

private lemma exists_isRep {u : V} (_hu : IsAPG hV u) : ∃ z : V, IsRep hV u z := by
  by_cases hst : IsStarGraph hV u
  · obtain ⟨b, hb, _, hap, hns⟩ := descSubgraph_child_not_isStarGraph_of_isStarGraph hV hst
    exact ⟨_, Or.inr ⟨hst, hns, hap, graphVert hV u, b, rfl, hb, rfl⟩⟩
  · exact ⟨u, Or.inl ⟨hst, rfl⟩⟩

private lemma isRep_not_star {u z : V} (h : IsRep hV u z) : ¬ IsStarGraph hV z :=
  h.elim (fun ⟨hn, e⟩ ↦ e ▸ hn) (·.2.1)

private lemma isRep_approx {u z : V} (hu : IsAPG hV u) (h : IsRep hV u z) : approxRel hV u z :=
  h.elim (fun ⟨_, e⟩ ↦ e.symm ▸ approxRel_refl hV hu) (·.2.2.1)

private lemma isRep_mem_and_rel {b s u z : V} (hs : IsDescClosedAPGSet hV s)
    (hreg : IsRegularRelOn hV b s) (hu : u ∈ₛ s) (hr : IsRep hV u z) :
    z ∈ₛ s ∧ kuratowskiPair hV z u ∈ₛ b := by
  rw [isDescClosedAPGSet_iff] at hs
  rcases hr with ⟨_, rfl⟩ | ⟨_, _, hap, _, c, rfl, hc, rfl⟩
  · exact ⟨hu, hreg.2.1.refl hu⟩
  · exact ⟨(hs u hu).2 c hc, hreg.2.1.symm (hreg.2.2.1 u _ hu ((hs u hu).2 c hc) hap)⟩

private lemma pullback_verts_of_isGraphIso {x z : V} (hiso : IsGraphIso hV x z) {d₁ d₂ : V}
    (hd₁ : d₁ ∈ₛ graphVert hV z) (hd₂ : d₂ ∈ₛ graphVert hV z) (hdne : d₁ ≠ d₂) :
    ∃ a₁ a₂ : V, a₁ ∈ₛ graphVert hV x ∧ a₂ ∈ₛ graphVert hV x ∧ a₁ ≠ a₂ ∧
      (d₁ ≠ graphPoint hV z → a₁ ≠ graphPoint hV x) ∧
      (d₂ ≠ graphPoint hV z → a₂ ≠ graphPoint hV x) ∧
      IsGraphIso hV (descSubgraph hV x a₁) (descSubgraph hV z d₁) ∧
      IsGraphIso hV (descSubgraph hV z d₂) (descSubgraph hV x a₂) := by
  obtain ⟨hx, hz, f, hf⟩ := hiso
  let g := invFn hV f (graphVert hV x) (graphVert hV z)
  have hg := isGraphIsoFun_inv hV hx.point_mem hf
  have hinj := (isInjOn_iff_fnApp hV hg.1.isMapInto).mp hg.1.isInjOn
  refine ⟨fnApp hV g d₁, fnApp hV g d₂, (fnApp_mem_of_isMapInto hV hg.1.isMapInto hd₁).2,
    (fnApp_mem_of_isMapInto hV hg.1.isMapInto hd₂).2, fun h ↦ hdne (hinj _ _ hd₁ hd₂ h),
    fun hne hpt ↦ hne (hinj _ _ hd₁ hz.point_mem (hpt.trans hg.2.1.symm)),
    fun hne hpt ↦ hne (hinj _ _ hd₂ hz.point_mem (hpt.trans hg.2.1.symm)),
    isGraphIso_symm hV (isGraphIso_descSubgraph hV hz hx hg hd₁),
    isGraphIso_descSubgraph hV hz hx hg hd₂⟩

/-- Extract distinct non-root `b`-equivalent descendants when a non-\*-graph with a parentless
point fails `IsRelSimExtOn hV b`. -/
theorem nonroot_pair_of_not_isRelSimExtOn {b s z : V} (hreg : IsRegularRelOn hV b s)
    (h2 : RelSetPropCond2On hV b s) (hz_s : z ∈ₛ s) (hpp : HasParentlessPoint hV z)
    (hns : ¬ IsStarGraph hV z) (hne : ¬ IsRelSimExtOn hV b z) :
    ∃ d₁ d₂ : V, d₁ ∈ₛ graphVert hV z ∧ d₁ ≠ graphPoint hV z ∧
      d₂ ∈ₛ graphVert hV z ∧ d₂ ≠ graphPoint hV z ∧ d₁ ≠ d₂ ∧
      kuratowskiPair hV (descSubgraph hV z d₁) (descSubgraph hV z d₂) ∈ₛ b := by
  rw [relSetPropCond2On_iff] at h2
  have hz := hreg.1 z hz_s; by_contra hno; push Not at hno
  refine hne ⟨hz, fun d₁ d₂ hd₁ hd₂ hd_mem ↦ by_contra fun hdne ↦ ?_⟩
  by_cases hp1 : d₁ = graphPoint hV z
  · have h2ne : d₂ ≠ graphPoint hV z := fun h ↦ hdne (hp1.trans h.symm)
    rw [hp1, descSubgraph_point hV hz] at hd_mem
    obtain ⟨e₁, e₂, he₁, he₁ne, he₂, he₂ne, hene, he_mem⟩ := h2 z d₂ hz_s hpp hd₂ h2ne
      (fun hap ↦ hns ((isStarGraph_iff_hasParentlessPoint_exists_approxRel hV).mpr
        ⟨hpp, d₂, hd₂, h2ne, hap⟩)) hd_mem
    exact hno e₁ e₂ he₁ he₁ne he₂ he₂ne hene he_mem
  · by_cases hp2 : d₂ = graphPoint hV z
    · rw [hp2, descSubgraph_point hV hz] at hd_mem
      obtain ⟨e₁, e₂, he₁, he₁ne, he₂, he₂ne, hene, he_mem⟩ := h2 z d₁ hz_s hpp hd₁ hp1
        (fun hap ↦ hns ((isStarGraph_iff_hasParentlessPoint_exists_approxRel hV).mpr
          ⟨hpp, d₁, hd₁, hp1, hap⟩)) (hreg.2.1.symm hd_mem)
      exact hno e₁ e₂ he₁ he₁ne he₂ he₂ne hene he_mem
    · exact hno d₁ d₂ hd₁ hp1 hd₂ hp2 hdne hd_mem

private lemma nonroot_approx_pair_of_not_isGraphExt {z : V} (hpp : HasParentlessPoint hV z)
    (hns : ¬ IsStarGraph hV z) (hne : ¬ IsGraphExt hV z) (hz : IsAPG hV z) :
    ∃ d₁ d₂ : V, d₁ ∈ₛ graphVert hV z ∧ d₁ ≠ graphPoint hV z ∧
      d₂ ∈ₛ graphVert hV z ∧ d₂ ≠ graphPoint hV z ∧ d₁ ≠ d₂ ∧
      approxRel hV (descSubgraph hV z d₁) (descSubgraph hV z d₂) := by
  by_contra hno; push Not at hno
  refine hne ((isGraphExt_iff_approxExt hV).mpr
    ⟨hz, fun d₁ d₂ hd₁ hd₂ hap ↦ by_contra fun hdne ↦ ?_⟩)
  have hp1 : d₁ ≠ graphPoint hV z := fun hp ↦ hns
    ((isStarGraph_iff_hasParentlessPoint_exists_approxRel hV).mpr ⟨hpp, d₂, hd₂,
      fun h ↦ hdne (hp.trans h.symm), by rwa [hp, descSubgraph_point hV hz] at hap⟩)
  have hp2 : d₂ ≠ graphPoint hV z := fun hp ↦ hns
    ((isStarGraph_iff_hasParentlessPoint_exists_approxRel hV).mpr ⟨hpp, d₁, hd₁, hp1,
      by rw [hp, descSubgraph_point hV hz] at hap; exact approxRel_symm hV hap⟩)
  exact hno d₁ d₂ hd₁ hp1 hd₂ hp2 hdne hap

private lemma trans_path_step {s₁ s₂ b₁ b₂ bStar G₀ x y : V}
    (hs₁ : IsDescClosedAPGSet hV s₁) (hs₂ : IsDescClosedAPGSet hV s₂)
    (hreg₁ : IsRegularRelOn hV b₁ s₁) (hreg₂ : IsRegularRelOn hV b₂ s₂)
    (hbStar : ∀ u w : V, kuratowskiPair hV u w ∈ₛ bStar ↔
      u ∈ₛ unionSet hV s₁ s₂ ∧ w ∈ₛ unionSet hV s₁ s₂ ∧ starIso hV u w)
    (hGv : graphVert hV G₀ = unionSet hV s₁ s₂)
    (hGe : graphEdge hV G₀ = unionSet hV (unionSet hV b₁ b₂) bStar)
    (hx : x ∈ₛ unionSet hV s₁ s₂) (hnx : ¬ IsStarGraph hV x) (hny : ¬ IsStarGraph hV y)
    (hni : ¬ IsGraphIso hV x y) (hreach : ReachableInGraph hV G₀ x y) :
    ∃ z₁ z₂ : V, ¬ IsStarGraph hV z₁ ∧ ¬ IsStarGraph hV z₂ ∧ ¬ IsGraphIso hV z₁ z₂ ∧
      IsGraphIso hV x z₁ ∧ ((z₁ ∈ₛ s₁ ∧ z₂ ∈ₛ s₁ ∧ kuratowskiPair hV z₁ z₂ ∈ₛ b₁) ∨
        (z₁ ∈ₛ s₂ ∧ z₂ ∈ₛ s₂ ∧ kuratowskiPair hV z₁ z₂ ∈ₛ b₂) ∨ starIso hV z₁ z₂) := by
  have hs := (isDescClosedAPGSet_iff hV).mp (isDescClosedAPGSet_union hV hs₁ hs₂)
  obtain ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩ := hreach
  have hPA : FODefOn V (fun xs : Fin 3 → V ↦ ∃ u z : V,
      kuratowskiPair hV (xs 2) u ∈ₛ xs 0 ∧ IsRep hV u z ∧ ¬ IsGraphIso hV (xs 1) z) :=
    ((FODefOn.mem_kuratowskiPair hV 0 2 3).and (((foDefOn_isRep hV).relabel ![3, 4]).and
      (((UniformFODef.isGraphIso 1 4).foDefOn V hV).not))).ex.ex
  let A := FODefOn.sepSet hV hPA ![v, x] (succSet hV n)
  have hkA : ∀ k : V, k ∈ₛ A ↔ k ∈ₛ succSet hV n ∧ ∃ u z : V,
      kuratowskiPair hV k u ∈ₛ v ∧ IsRep hV u z ∧ ¬ IsGraphIso hV x z := fun _ ↦
    FODefOn.setMem_sepSet_iff
  have hnA : n ∈ₛ A := (hkA n).mpr ⟨(setMem_succSet_iff hV).mpr (Or.inr rfl), y, y,
    hvn ▸ (fnApp_mem_of_isMapInto hV hvMap ((setMem_succSet_iff hV).mpr (Or.inr rfl))).1,
    Or.inl ⟨hny, rfl⟩, hni⟩
  obtain ⟨k₀, hk₀A, hk₀min⟩ := exists_min_omegaSet hV (fun k hk ↦
    isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hn) k ((hkA k).mp hk).1) ⟨n, hnA⟩
  have hk₀_sn := ((hkA k₀).mp hk₀A).1
  have hk₀_om := isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hn) _ hk₀_sn
  rcases omegaSet_zero_or_succ hV hk₀_om with rfl | ⟨m, hm_om, rfl⟩
  · obtain ⟨_, u, z, h0u, hz_rep, hniz⟩ := (hkA _).mp hk₀A
    have hu_eq : u = x := (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) h0u).symm.trans hv0
    rw [hu_eq] at hz_rep
    have hzx : z = x := hz_rep.elim (·.2) (fun h ↦ (hnx h.1).elim)
    exact (hniz (hzx.symm ▸ isGraphIso_refl hV (hs x hx).1)).elim
  · have hm_n : m ∈ₛ n := ((setMem_succSet_iff hV).mp hk₀_sn).elim
      (fun hlt ↦ (mem_omegaSet_isTransitiveSet hV hn).mem_trans hlt
        ((setMem_succSet_iff hV).mpr (Or.inr rfl)))
      (fun heq ↦ heq ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl))
    have hm_sn : m ∈ₛ succSet hV n := (setMem_succSet_iff hV).mpr (Or.inl hm_n)
    have hm_notA : ¬ (m ∈ₛ A) := fun h ↦ hk₀min m h ((setMem_succSet_iff hV).mpr (Or.inr rfl))
    let u₁ := fnApp hV v m; let u₂ := fnApp hV v (succSet hV m)
    have hu₁_s : u₁ ∈ₛ unionSet hV s₁ s₂ := hGv ▸ (fnApp_mem_of_isMapInto hV hvMap hm_sn).2
    obtain ⟨z₁, hz₁_rep⟩ := exists_isRep hV (hs u₁ hu₁_s).1
    have hxz₁ : IsGraphIso hV x z₁ := by_contra fun hni₁ ↦
      hm_notA ((hkA m).mpr ⟨hm_sn, u₁, z₁,
        (fnApp_mem_of_isMapInto hV hvMap hm_sn).1, hz₁_rep, hni₁⟩)
    obtain ⟨_, u₂', z₂, hku₂', hz₂_rep, hniz₂⟩ := (hkA _).mp hk₀A
    have hu₂' : u₂' = u₂ := (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hku₂').symm
    rw [hu₂'] at hz₂_rep
    have hu₂_s : u₂ ∈ₛ unionSet hV s₁ s₂ := hGv ▸ (fnApp_mem_of_isMapInto hV hvMap hk₀_sn).2
    have hni₁₂ : ¬ IsGraphIso hV z₁ z₂ := fun h ↦ hniz₂ (isGraphIso_trans hV hxz₁ h)
    refine ⟨z₁, z₂, isRep_not_star hV hz₁_rep, isRep_not_star hV hz₂_rep, hni₁₂, hxz₁, ?_⟩
    have hed := hvEdge m hm_n; rw [hGe] at hed
    rcases (setMem_unionSet_iff hV).mp hed with hb₁₂ | hbSt
    · rcases (setMem_unionSet_iff hV).mp hb₁₂ with hb1 | hb2
      · obtain ⟨hu₁₁, hu₂₁⟩ := mem_of_kuratowskiPair_mem_isRelOn hV hreg₁.2.1.isRelOn hb1
        obtain ⟨hz₁₁, hz₁_r⟩ := isRep_mem_and_rel hV hs₁ hreg₁ hu₁₁ hz₁_rep
        obtain ⟨hz₂₁, hz₂_r⟩ := isRep_mem_and_rel hV hs₁ hreg₁ hu₂₁ hz₂_rep
        exact Or.inl ⟨hz₁₁, hz₂₁, hreg₁.2.1.trans (hreg₁.2.1.trans hz₁_r hb1)
          (hreg₁.2.1.symm hz₂_r)⟩
      · obtain ⟨hu₁₂, hu₂₂⟩ := mem_of_kuratowskiPair_mem_isRelOn hV hreg₂.2.1.isRelOn hb2
        obtain ⟨hz₁₂, hz₁_r⟩ := isRep_mem_and_rel hV hs₂ hreg₂ hu₁₂ hz₁_rep
        obtain ⟨hz₂₂, hz₂_r⟩ := isRep_mem_and_rel hV hs₂ hreg₂ hu₂₂ hz₂_rep
        exact Or.inr (Or.inl ⟨hz₁₂, hz₂₂, hreg₂.2.1.trans (hreg₂.2.1.trans hz₁_r hb2)
          (hreg₂.2.1.symm hz₂_r)⟩)
    · have hst := isRegularGraphRel_starIso hV
      exact Or.inr (Or.inr (hst.trans (hst.symm (hst.of_approxRel
          (isRep_approx hV (hs u₁ hu₁_s).1 hz₁_rep)))
        (hst.trans ((hbStar u₁ u₂).mp hbSt).2.2
          (hst.of_approxRel (isRep_approx hV (hs u₂ hu₂_s).1 hz₂_rep)))))

/-- Transitivity of `simExRel hV Ex` whenever `Ex` is isomorphism-invariant and holds on at most
one isomorphism type. -/
theorem trans_simExRel {Ex : V → Prop}
    (hEx_iso : ∀ {x y : V}, IsGraphIso hV x y → Ex x → Ex y)
    (hEx_ne : ∀ {x y : V}, ¬ IsGraphIso hV x y → ¬ (Ex x ∧ Ex y))
    {g₁ g₀ g₂ : V} (h₁₂ : simExRel hV Ex g₁ g₀) (h₂₃ : simExRel hV Ex g₀ g₂) :
    simExRel hV Ex g₁ g₂ := by
  obtain ⟨hg₁, hg₀, b₁, hreg₁, hc₁, h2₁, hm₁⟩ := h₁₂
  obtain ⟨_, hg₂, b₂, hreg₂, hc₂, h2₂, hm₂⟩ := h₂₃
  let s₁ := unionSet hV (descSubgraphSet hV g₁) (descSubgraphSet hV g₀)
  let s₂ := unionSet hV (descSubgraphSet hV g₀) (descSubgraphSet hV g₂)
  have hs₁ := isDescClosedAPGSet_union_descSubgraphSet hV hg₁ hg₀
  have hs₂ := isDescClosedAPGSet_union_descSubgraphSet hV hg₀ hg₂
  let s := unionSet hV s₁ s₂; have hs := isDescClosedAPGSet_union hV hs₁ hs₂
  let s₁₂ := unionSet hV (descSubgraphSet hV g₁) (descSubgraphSet hV g₂)
  have hs₁₂ := isDescClosedAPGSet_union_descSubgraphSet hV hg₁ hg₂
  have hs₁₂_app := (isDescClosedAPGSet_iff hV).mp hs₁₂
  have hs₁₂_sub : ∀ z : V, z ∈ₛ s₁₂ → z ∈ₛ s := fun z hz ↦ ((setMem_unionSet_iff hV).mp hz).elim
    (fun h ↦ (setMem_unionSet_iff hV).mpr (Or.inl ((setMem_unionSet_iff hV).mpr (Or.inl h))))
    (fun h ↦ (setMem_unionSet_iff hV).mpr (Or.inr ((setMem_unionSet_iff hV).mpr (Or.inr h))))
  let bStar := relSepSet hV (starIso hV) ((UniformFODef.starIso (n := 2) 0 1).foDefOn V hV) s
  let r₀ := unionSet hV (unionSet hV b₁ b₂) bStar
  have hr₀_rel : IsRelOn hV r₀ s := (isRelOn_iff hV).mpr fun p hp ↦ by
    rcases (setMem_unionSet_iff hV).mp hp with hb₁₂ | hbSt
    · rcases (setMem_unionSet_iff hV).mp hb₁₂ with hb1 | hb2
      · obtain ⟨x, y, hx, hy, rfl⟩ := ((isRelOn_iff hV).mp hreg₁.2.1.isRelOn) _ hb1
        exact ⟨x, y, (setMem_unionSet_iff hV).mpr (Or.inl hx),
          (setMem_unionSet_iff hV).mpr (Or.inl hy), rfl⟩
      · obtain ⟨x, y, hx, hy, rfl⟩ := ((isRelOn_iff hV).mp hreg₂.2.1.isRelOn) _ hb2
        exact ⟨x, y, (setMem_unionSet_iff hV).mpr (Or.inr hx),
          (setMem_unionSet_iff hV).mpr (Or.inr hy), rfl⟩
    · exact ((isRelOn_iff hV).mp (isRelOn_relSepSet hV _ s)) _ hbSt
  have hg₁_s : g₁ ∈ₛ s := hs₁₂_sub _ ((setMem_unionSet_iff hV).mpr
    (Or.inl (mem_descSubgraphSet_self hV hg₁)))
  let G₀ := mkGraph hV s r₀ g₁
  have hG₀_v : graphVert hV G₀ = s := graphVert_mkGraph hV _ _ _
  have hG₀_e : graphEdge hV G₀ = r₀ := graphEdge_mkGraph hV _ _ _
  have hG₀_sym : ∀ u w : V, kuratowskiPair hV u w ∈ₛ graphEdge hV G₀ →
      kuratowskiPair hV w u ∈ₛ graphEdge hV G₀ := fun u w hed ↦ by
    rw [hG₀_e] at hed ⊢
    rcases (setMem_unionSet_iff hV).mp hed with hb₁₂ | hbSt
    · rcases (setMem_unionSet_iff hV).mp hb₁₂ with hb1 | hb2
      · exact (setMem_unionSet_iff hV).mpr (Or.inl ((setMem_unionSet_iff hV).mpr
          (Or.inl (hreg₁.2.1.symm hb1))))
      · exact (setMem_unionSet_iff hV).mpr (Or.inl ((setMem_unionSet_iff hV).mpr
          (Or.inr (hreg₂.2.1.symm hb2))))
    · obtain ⟨hu, hw, hst⟩ := (kuratowskiPair_mem_relSepSet_iff hV).mp hbSt
      exact (setMem_unionSet_iff hV).mpr (Or.inr ((kuratowskiPair_mem_relSepSet_iff hV).mpr
        ⟨hw, hu, (isRegularGraphRel_starIso hV).symm hst⟩))
  have hQ : FODefOn V (fun xs : Fin 2 → V ↦
      ∃ u w : V, xs 1 = kuratowskiPair hV u w ∧ ReachableInGraph hV (xs 0) u w) :=
    ((FODefOn.eq_kuratowskiPair hV 1 2 3).and
      ((FODefOn.of_formula (BoundedFormula.reachableInGraphB (n := 4) 0 2 3)).congr
        fun _ ↦ BoundedFormula.realize_reachableInGraphB hV _ _ _ _ _)).ex.ex
  let b := FODefOn.sepSet hV hQ ![G₀] (cartProd hV s₁₂ s₁₂)
  have hmb : ∀ u w : V, kuratowskiPair hV u w ∈ₛ b ↔
      u ∈ₛ s₁₂ ∧ w ∈ₛ s₁₂ ∧ ReachableInGraph hV G₀ u w := fun u w ↦ by
    dsimp only [b]; rw [FODefOn.setMem_sepSet_iff, setMem_cartProd_iff]
    refine ⟨fun ⟨⟨_, _, hu, hw, e₁⟩, _, _, e₂, hr⟩ ↦ ?_,
      fun ⟨hu, hw, hr⟩ ↦ ⟨⟨u, w, hu, hw, rfl⟩, u, w, rfl, hr⟩⟩
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e₁
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp e₂; exact ⟨hu, hw, hr⟩
  have hrel : IsRelOn hV b s₁₂ := (isRelOn_iff hV).mpr fun _ hp ↦ by
    dsimp only [b] at hp
    exact (setMem_cartProd_iff hV).mp ((FODefOn.setMem_sepSet_iff (hV := hV)).mp hp).1
  have hr_iso : ∀ {u w : V}, u ∈ₛ s → w ∈ₛ s → IsGraphIso hV u w → ReachableInGraph hV G₀ u w :=
    fun hu hw hiso ↦ reachableInGraph_of_edge hV (hG₀_v ▸ hu) (hG₀_v ▸ hw)
      (hG₀_e ▸ (setMem_unionSet_iff hV).mpr (Or.inr ((kuratowskiPair_mem_relSepSet_iff hV).mpr
        ⟨hu, hw, (isRegularGraphRel_starIso hV).of_isGraphIso hiso⟩)))
  have hr_ap : ∀ {u w : V}, u ∈ₛ s → w ∈ₛ s → approxRel hV u w → ReachableInGraph hV G₀ u w :=
    fun hu hw hap ↦ reachableInGraph_of_edge hV (hG₀_v ▸ hu) (hG₀_v ▸ hw)
      (hG₀_e ▸ (setMem_unionSet_iff hV).mpr (Or.inr ((kuratowskiPair_mem_relSepSet_iff hV).mpr
        ⟨hu, hw, (isRegularGraphRel_starIso hV).of_approxRel hap⟩)))
  have hreg : IsRegularRelOn hV b s₁₂ :=
    isRegularRelOn_of_mem hV hrel hmb (fun x hx ↦ (hs₁₂_app x hx).1)
      (fun x hx ↦ reachableInGraph_self hV (hG₀_v ▸ hs₁₂_sub x hx))
      (fun _ _ _ _ h ↦ reachableInGraph_symm_of_symm hV hG₀_sym h)
      (fun _ _ _ _ _ _ h₁ h₂ ↦ reachableInGraph_trans hV h₁ h₂)
      (fun _ _ hx hy hap ↦ hr_ap (hs₁₂_sub _ hx) (hs₁₂_sub _ hy) hap)
      (fun _ _ hx hy hiso ↦ hr_iso (hs₁₂_sub _ hx) (hs₁₂_sub _ hy) hiso)
  have hpb : ∀ {x₀ z₁ bδ sδ : V}, x₀ ∈ₛ s₁₂ → IsGraphIso hV x₀ z₁ → IsRelOn hV bδ sδ →
      (∀ z : V, z ∈ₛ sδ → z ∈ₛ s) →
      (∀ {u w : V}, kuratowskiPair hV u w ∈ₛ bδ → ReachableInGraph hV G₀ u w) →
      ¬ IsRelSimExtOn hV bδ z₁ → ¬ IsRelSimExtOn hV b x₀ := by
    intro x₀ z₁ bδ sδ hx₀ hiso hrelδ hsδ hrδ hne ⟨_, hext⟩
    refine hne ⟨hiso.isAPG_right, fun d₁ d₂ hd₁ hd₂ hdm ↦ by_contra fun hdne ↦ ?_⟩
    obtain ⟨a₁, a₂, ha₁, ha₂, hane, _, _, hi₁, hi₂⟩ :=
      pullback_verts_of_isGraphIso hV hiso hd₁ hd₂ hdne
    obtain ⟨hzd₁, hzd₂⟩ := mem_of_kuratowskiPair_mem_isRelOn hV hrelδ hdm
    have hx₁ := (hs₁₂_app x₀ hx₀).2 a₁ ha₁; have hx₂ := (hs₁₂_app x₀ hx₀).2 a₂ ha₂
    exact hane (hext a₁ a₂ ha₁ ha₂ ((hmb _ _).mpr ⟨hx₁, hx₂, reachableInGraph_trans hV
      (hr_iso (hs₁₂_sub _ hx₁) (hsδ _ hzd₁) hi₁)
      (reachableInGraph_trans hV (hrδ hdm) (hr_iso (hsδ _ hzd₂) (hs₁₂_sub _ hx₂) hi₂))⟩))
  have hr_left : ∀ {x₀ y₀ : V}, x₀ ∈ₛ s₁₂ → y₀ ∈ₛ s₁₂ → ¬ IsStarGraph hV x₀ → ¬ IsStarGraph hV y₀ →
      ¬ IsGraphIso hV x₀ y₀ → ReachableInGraph hV G₀ x₀ y₀ → Ex x₀ ∨ ¬ IsRelSimExtOn hV b x₀ := by
    intro x₀ y₀ hx₀ _ hnx₀ hny₀ hni₀ hreach
    by_cases hex : Ex x₀
    · exact Or.inl hex
    · right
      obtain ⟨z₁, z₂, hnz₁, hnz₂, hni₁₂, hxz₁, hst⟩ := trans_path_step hV hs₁ hs₂ hreg₁ hreg₂
        (fun _ _ ↦ kuratowskiPair_mem_relSepSet_iff hV) hG₀_v hG₀_e (hs₁₂_sub x₀ hx₀)
        hnx₀ hny₀ hni₀ hreach
      have hnex₁ : ¬ Ex z₁ := fun h ↦ hex (hEx_iso (isGraphIso_symm hV hxz₁) h)
      rcases hst with ⟨hz₁, hz₂, hbm⟩ | ⟨hz₁, hz₂, hbm⟩ | hstar
      · exact hpb hx₀ hxz₁ hreg₁.2.1.isRelOn (fun z hz ↦ (setMem_unionSet_iff hV).mpr (Or.inl hz))
          (fun h ↦ let ⟨u, w⟩ := mem_of_kuratowskiPair_mem_isRelOn hV hreg₁.2.1.isRelOn h
            reachableInGraph_of_edge hV (hG₀_v ▸ (setMem_unionSet_iff hV).mpr (Or.inl u))
              (hG₀_v ▸ (setMem_unionSet_iff hV).mpr (Or.inl w))
              (hG₀_e ▸ (setMem_unionSet_iff hV).mpr
                (Or.inl ((setMem_unionSet_iff hV).mpr (Or.inl h)))))
          ((hc₁ z₁ z₂ hz₁ hz₂ hnz₁ hnz₂ hni₁₂ hbm).1.resolve_left hnex₁)
      · exact hpb hx₀ hxz₁ hreg₂.2.1.isRelOn (fun z hz ↦ (setMem_unionSet_iff hV).mpr (Or.inr hz))
          (fun h ↦ let ⟨u, w⟩ := mem_of_kuratowskiPair_mem_isRelOn hV hreg₂.2.1.isRelOn h
            reachableInGraph_of_edge hV (hG₀_v ▸ (setMem_unionSet_iff hV).mpr (Or.inr u))
              (hG₀_v ▸ (setMem_unionSet_iff hV).mpr (Or.inr w))
              (hG₀_e ▸ (setMem_unionSet_iff hV).mpr
                (Or.inl ((setMem_unionSet_iff hV).mpr (Or.inr h)))))
          ((hc₂ z₁ z₂ hz₁ hz₂ hnz₁ hnz₂ hni₁₂ hbm).1.resolve_left hnex₁)
      · have hne_x := fun he ↦ (not_isGraphExt_of_starIso_nonStar hV hnz₁ hnz₂ hni₁₂ hstar).1
          (isGraphExt_of_isGraphIso hV (isGraphIso_symm hV hxz₁) he)
        exact not_isRelSimExtOn_of_not_isGraphExt hV hs₁₂ hreg hx₀ hne_x
  have hb₁_r : ∀ {u w : V}, kuratowskiPair hV u w ∈ₛ b₁ → ReachableInGraph hV G₀ u w := fun h ↦
    let ⟨u₁, u₂⟩ := mem_of_kuratowskiPair_mem_isRelOn hV hreg₁.2.1.isRelOn h
    reachableInGraph_of_edge hV (hG₀_v ▸ (setMem_unionSet_iff hV).mpr (Or.inl u₁))
      (hG₀_v ▸ (setMem_unionSet_iff hV).mpr (Or.inl u₂))
      (hG₀_e ▸ (setMem_unionSet_iff hV).mpr (Or.inl ((setMem_unionSet_iff hV).mpr (Or.inl h))))
  have hb₂_r : ∀ {u w : V}, kuratowskiPair hV u w ∈ₛ b₂ → ReachableInGraph hV G₀ u w := fun h ↦
    let ⟨u₁, u₂⟩ := mem_of_kuratowskiPair_mem_isRelOn hV hreg₂.2.1.isRelOn h
    reachableInGraph_of_edge hV (hG₀_v ▸ (setMem_unionSet_iff hV).mpr (Or.inr u₁))
      (hG₀_v ▸ (setMem_unionSet_iff hV).mpr (Or.inr u₂))
      (hG₀_e ▸ (setMem_unionSet_iff hV).mpr (Or.inl ((setMem_unionSet_iff hV).mpr (Or.inr h))))
  have h1 : RelCondExPlusOn hV Ex b s₁₂ := fun x₀ y₀ hx₀ hy₀ hnx₀ hny₀ hni₀ hm ↦
    ⟨hr_left hx₀ hy₀ hnx₀ hny₀ hni₀ ((hmb _ _).mp hm).2.2,
     hr_left hy₀ hx₀ hny₀ hnx₀ (fun h ↦ hni₀ (isGraphIso_symm hV h))
       (reachableInGraph_symm_of_symm hV hG₀_sym ((hmb _ _).mp hm).2.2)⟩
  have h2 : RelSetPropCond2On hV b s₁₂ := (relSetPropCond2On_iff hV).mpr
    fun x a hx hpp ha hane hnap hm ↦ by
      have hxa_s : descSubgraph hV x a ∈ₛ s₁₂ := (hs₁₂_app x hx).2 a ha
      refine condII_nonStar_step hV (R := fun u w ↦ kuratowskiPair hV u w ∈ₛ b) (hs₁₂_app x hx).1
        (fun h ↦ hreg.2.1.symm h) (fun h₁ h₂ ↦ hreg.2.1.trans h₁ h₂)
        (fun hx' hy' hap ↦ hreg.2.2.1 _ _ (descSubgraphSet_subset_of_mem hV hs₁₂ hx hx')
          (descSubgraphSet_subset_of_mem hV hs₁₂ hx hy') hap)
        (fun hx' hy' hiso ↦ hreg.2.2.2 _ _ (descSubgraphSet_subset_of_mem hV hs₁₂ hx hx')
          (descSubgraphSet_subset_of_mem hV hs₁₂ hx hy') hiso)
        hpp ha hane hnap hm fun hnx hna hni ↦ ?_
      rcases not_and_or.mp (hEx_ne hni) with hnex | hnea
      · obtain ⟨z₁, z₂, hnz₁, hnz₂, hni₁₂, hxz₁, hst⟩ := trans_path_step hV hs₁ hs₂ hreg₁ hreg₂
          (fun _ _ ↦ kuratowskiPair_mem_relSepSet_iff hV) hG₀_v hG₀_e (hs₁₂_sub x hx)
          hnx hna hni ((hmb _ _).mp hm).2.2
        have hnex₁ : ¬ Ex z₁ := fun h ↦ hnex (hEx_iso (isGraphIso_symm hV hxz₁) h)
        have hppz := (hasParentlessPoint_iff_of_isGraphIso hV hxz₁).mp hpp
        have hsub : ∀ {bδ sδ : V}, IsRegularRelOn hV bδ sδ → RelSetPropCond2On hV bδ sδ →
            (∀ z : V, z ∈ₛ sδ → z ∈ₛ s) → (∀ {u w : V}, kuratowskiPair hV u w ∈ₛ bδ →
              ReachableInGraph hV G₀ u w) → z₁ ∈ₛ sδ → ¬ IsRelSimExtOn hV bδ z₁ →
            ∃ b₀ c₀ : V, b₀ ∈ₛ graphVert hV x ∧ b₀ ≠ graphPoint hV x ∧ c₀ ∈ₛ graphVert hV x ∧
              c₀ ≠ graphPoint hV x ∧ b₀ ≠ c₀ ∧
              kuratowskiPair hV (descSubgraph hV x b₀) (descSubgraph hV x c₀) ∈ₛ b := by
          intro bδ sδ hregδ h2δ hsδ hrδ hz₁δ hne₁
          obtain ⟨d₁, d₂, hd₁, hd₁n, hd₂, hd₂n, hdne, hdm⟩ :=
            nonroot_pair_of_not_isRelSimExtOn hV hregδ h2δ hz₁δ hppz hnz₁ hne₁
          obtain ⟨a₁, a₂, ha₁, ha₂, hane, hpa₁, hpa₂, hi₁, hi₂⟩ :=
            pullback_verts_of_isGraphIso hV hxz₁ hd₁ hd₂ hdne
          obtain ⟨hzd₁, hzd₂⟩ := mem_of_kuratowskiPair_mem_isRelOn hV hregδ.2.1.isRelOn hdm
          have hx₁ := (hs₁₂_app x hx).2 a₁ ha₁; have hx₂ := (hs₁₂_app x hx).2 a₂ ha₂
          exact ⟨a₁, a₂, ha₁, hpa₁ hd₁n, ha₂, hpa₂ hd₂n, hane, (hmb _ _).mpr ⟨hx₁, hx₂,
            reachableInGraph_trans hV (hr_iso (hs₁₂_sub _ hx₁) (hsδ _ hzd₁) hi₁)
              (reachableInGraph_trans hV (hrδ hdm) (hr_iso (hsδ _ hzd₂) (hs₁₂_sub _ hx₂) hi₂))⟩⟩
        rcases hst with ⟨hz₁, hz₂, hbm⟩ | ⟨hz₁, hz₂, hbm⟩ | hstar
        · exact hsub hreg₁ h2₁ (fun z hz ↦ (setMem_unionSet_iff hV).mpr (Or.inl hz)) hb₁_r hz₁
            ((hc₁ z₁ z₂ hz₁ hz₂ hnz₁ hnz₂ hni₁₂ hbm).1.resolve_left hnex₁)
        · exact hsub hreg₂ h2₂ (fun z hz ↦ (setMem_unionSet_iff hV).mpr (Or.inr hz)) hb₂_r hz₁
            ((hc₂ z₁ z₂ hz₁ hz₂ hnz₁ hnz₂ hni₁₂ hbm).1.resolve_left hnex₁)
        · have hne_x := fun he ↦ (not_isGraphExt_of_starIso_nonStar hV hnz₁ hnz₂ hni₁₂ hstar).1
            (isGraphExt_of_isGraphIso hV (isGraphIso_symm hV hxz₁) he)
          obtain ⟨b₀, c₀, hb₀, hb₀n, hc₀, hc₀n, hbc, hap⟩ :=
            nonroot_approx_pair_of_not_isGraphExt hV hpp hnx hne_x (hs₁₂_app x hx).1
          exact ⟨b₀, c₀, hb₀, hb₀n, hc₀, hc₀n, hbc,
            hreg.2.2.1 _ _ ((hs₁₂_app x hx).2 b₀ hb₀) ((hs₁₂_app x hx).2 c₀ hc₀) hap⟩
      · obtain ⟨z₁, z₂, hnz₁, hnz₂, hni₁₂, haz₁, hst⟩ := trans_path_step hV hs₁ hs₂ hreg₁ hreg₂
          (fun _ _ ↦ kuratowskiPair_mem_relSepSet_iff hV) hG₀_v hG₀_e (hs₁₂_sub _ hxa_s)
          hna hnx (fun h ↦ hni (isGraphIso_symm hV h))
          (reachableInGraph_symm_of_symm hV hG₀_sym ((hmb _ _).mp hm).2.2)
        have hnea₁ : ¬ Ex z₁ := fun h ↦ hnea (hEx_iso (isGraphIso_symm hV haz₁) h)
        have hsub : ∀ {bδ sδ : V}, IsRelOn hV bδ sδ → (∀ z : V, z ∈ₛ sδ → z ∈ₛ s) →
            (∀ {u w : V}, kuratowskiPair hV u w ∈ₛ bδ → ReachableInGraph hV G₀ u w) →
            ¬ IsRelSimExtOn hV bδ z₁ → ∃ b₀ c₀ : V, b₀ ∈ₛ graphVert hV x ∧
              b₀ ≠ graphPoint hV x ∧ c₀ ∈ₛ graphVert hV x ∧ c₀ ≠ graphPoint hV x ∧ b₀ ≠ c₀ ∧
              kuratowskiPair hV (descSubgraph hV x b₀) (descSubgraph hV x c₀) ∈ₛ b := by
          intro bδ sδ hrelδ hsδ hrδ hne₁
          have hnea' : ¬ IsRelSimExtOn hV b (descSubgraph hV x a) :=
            hpb hxa_s haz₁ hrelδ hsδ hrδ hne₁
          by_contra hno; push Not at hno
          refine hnea' ⟨(hs₁₂_app _ hxa_s).1, fun d₁ d₂ hd₁ hd₂ hdm ↦ by_contra fun hdne ↦ ?_⟩
          have hd := descSubgraph_nonroot_witness hV (hs₁₂_app x hx).1 hpp ha hane hd₁ hd₂
          rw [hd.2.2.2.2.1, hd.2.2.2.2.2] at hdm
          exact hno d₁ d₂ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hdne hdm
        rcases hst with ⟨hz₁, hz₂, hbm⟩ | ⟨hz₁, hz₂, hbm⟩ | hstar
        · exact hsub hreg₁.2.1.isRelOn (fun z hz ↦ (setMem_unionSet_iff hV).mpr (Or.inl hz)) hb₁_r
            ((hc₁ z₁ z₂ hz₁ hz₂ hnz₁ hnz₂ hni₁₂ hbm).1.resolve_left hnea₁)
        · exact hsub hreg₂.2.1.isRelOn (fun z hz ↦ (setMem_unionSet_iff hV).mpr (Or.inr hz)) hb₂_r
            ((hc₂ z₁ z₂ hz₁ hz₂ hnz₁ hnz₂ hni₁₂ hbm).1.resolve_left hnea₁)
        · have hne_a : ¬ IsGraphExt hV (descSubgraph hV x a) := fun he ↦
            (not_isGraphExt_of_starIso_nonStar hV hnz₁ hnz₂ hni₁₂ hstar).1
              (isGraphExt_of_isGraphIso hV (isGraphIso_symm hV haz₁) he)
          by_contra hno; push Not at hno
          refine hne_a ((isGraphExt_iff_approxExt hV).mpr ⟨(hs₁₂_app _ hxa_s).1,
            fun d₁ d₂ hd₁ hd₂ hap ↦ by_contra fun hdne ↦ ?_⟩)
          have hd := descSubgraph_nonroot_witness hV (hs₁₂_app x hx).1 hpp ha hane hd₁ hd₂
          rw [hd.2.2.2.2.1, hd.2.2.2.2.2] at hap
          exact hno d₁ d₂ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hdne
            (hreg.2.2.1 _ _ ((hs₁₂_app x hx).2 d₁ hd.1) ((hs₁₂_app x hx).2 d₂ hd.2.2.1) hap)
  have hg₁_r : g₁ ∈ₛ s₁₂ := (setMem_unionSet_iff hV).mpr (Or.inl (mem_descSubgraphSet_self hV hg₁))
  have hg₂_r : g₂ ∈ₛ s₁₂ := (setMem_unionSet_iff hV).mpr (Or.inr (mem_descSubgraphSet_self hV hg₂))
  have hg₀_s : g₀ ∈ₛ s := (setMem_unionSet_iff hV).mpr (Or.inl ((setMem_unionSet_iff hV).mpr
    (Or.inr (mem_descSubgraphSet_self hV hg₀))))
  have hg₁_g₀ : ReachableInGraph hV G₀ g₁ g₀ := reachableInGraph_of_edge hV
    (hG₀_v ▸ hs₁₂_sub _ hg₁_r) (hG₀_v ▸ hg₀_s)
    (hG₀_e ▸ (setMem_unionSet_iff hV).mpr (Or.inl ((setMem_unionSet_iff hV).mpr (Or.inl hm₁))))
  have hg₀_g₂ : ReachableInGraph hV G₀ g₀ g₂ := reachableInGraph_of_edge hV
    (hG₀_v ▸ hg₀_s) (hG₀_v ▸ hs₁₂_sub _ hg₂_r)
    (hG₀_e ▸ (setMem_unionSet_iff hV).mpr (Or.inl ((setMem_unionSet_iff hV).mpr (Or.inr hm₂))))
  exact ⟨hg₁, hg₂, b, hreg, h1, h2, (hmb g₁ g₂).mpr
    ⟨hg₁_r, hg₂_r, reachableInGraph_trans hV hg₁_g₀ hg₀_g₂⟩⟩

theorem isRegularGraphRel_simExRel {Ex : V → Prop}
    (hEx_iso : ∀ {x y : V}, IsGraphIso hV x y → Ex x → Ex y)
    (hEx_ne : ∀ {x y : V}, ¬ IsGraphIso hV x y → ¬ (Ex x ∧ Ex y)) :
    IsRegularGraphRel hV (simExRel hV Ex) :=
  ⟨fun _ _ h ↦ ⟨h.1, h.2.1⟩,
   fun _ hg ↦ simExRel_of_starIso hV ((isRegularGraphRel_starIso hV).refl hg),
   fun _ _ h ↦ simExRel_symm hV h,
   fun _ _ _ h₁ h₂ ↦ trans_simExRel hV hEx_iso hEx_ne h₁ h₂,
   fun _ _ hap ↦ simExRel_of_starIso hV ((isRegularGraphRel_starIso hV).of_approxRel hap),
   fun _ _ hiso ↦ simExRel_of_starIso hV ((isRegularGraphRel_starIso hV).of_isGraphIso hiso)⟩

theorem condExPlus_simExRel {Ex : V → Prop} : CondExPlus hV Ex (simExRel hV Ex) := by
  intro g g' hng hng' hni ⟨hg, hg', b, hreg, h1, h2, hm⟩
  let s := unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')
  have hs := isDescClosedAPGSet_union_descSubgraphSet hV hg hg'
  have hns : ∀ {x : V}, x ∈ₛ s → ¬ IsRelSimExtOn hV b x → ¬ IsGraphSimExt hV (simExRel hV Ex) x :=
    fun {x} hx hne hext ↦ hne ⟨((isDescClosedAPGSet_iff hV).mp hs x hx).1,
      fun a₁ a₂ h₁ h₂ hbm ↦ hext.2 a₁ a₂ h₁ h₂ (simExRel_of_mem hV hs hreg h1 h2 hbm)⟩
  have hg_s : g ∈ₛ s := (setMem_unionSet_iff hV).mpr (Or.inl (mem_descSubgraphSet_self hV hg))
  have hg'_s : g' ∈ₛ s := (setMem_unionSet_iff hV).mpr (Or.inr (mem_descSubgraphSet_self hV hg'))
  have := h1 g g' hg_s hg'_s hng hng' hni hm
  exact ⟨this.1.imp_right (hns hg_s), this.2.imp_right (hns hg'_s)⟩

theorem setPropCond2_simExRel {Ex : V → Prop}
    (hEx_iso : ∀ {x y : V}, IsGraphIso hV x y → Ex x → Ex y)
    (hEx_ne : ∀ {x y : V}, ¬ IsGraphIso hV x y → ¬ (Ex x ∧ Ex y)) :
    SetPropCond2 hV (simExRel hV Ex) := by
  rw [setPropCond2_iff_exists_nonroot_sim hV
    (isRegularGraphRel_simExRel hV hEx_iso hEx_ne).isGraphRel]
  intro g a hpp ha hane hnap ⟨hg, _, b, hreg, h1, h2, hm⟩
  have hs := isDescClosedAPGSet_union_descSubgraphSet hV hg
    (isAPG_descSubgraph hV hg.isDirectedGraph ha)
  obtain ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, hbm⟩ :=
    (relSetPropCond2On_iff hV).mp h2 g a
      ((setMem_unionSet_iff hV).mpr (Or.inl (mem_descSubgraphSet_self hV hg)))
      hpp ha hane hnap hm
  exact ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, simExRel_of_mem hV hs hreg h1 h2 hbm⟩

theorem hasSetProperty_simExRel {Ex : V → Prop}
    (hEx_iso : ∀ {x y : V}, IsGraphIso hV x y → Ex x → Ex y)
    (hEx_ne : ∀ {x y : V}, ¬ IsGraphIso hV x y → ¬ (Ex x ∧ Ex y)) :
    HasSetProperty hV (simExRel hV Ex) := by
  have hreg := isRegularGraphRel_simExRel hV hEx_iso hEx_ne
  refine (hasSetProperty_iff_condIII hV hreg).mpr ⟨(setPropCond1_iff_nonStar hV hreg).mpr ?_,
    setPropCond2_simExRel hV hEx_iso hEx_ne⟩
  intro g g' hng hng' hni hsim
  rcases (condExPlus_simExRel hV g g' hng hng' hni hsim) with ⟨h₁, h₂⟩
  rcases not_and_or.mp (hEx_ne hni) with h | h
  · exact Or.inl (h₁.resolve_left h)
  · exact Or.inr (h₂.resolve_left h)

end ExemptCore

end Papers.arxiv_2608_21682
