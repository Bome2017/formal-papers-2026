module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daheng Ju, "A new kind of anti-foundation
   axioms", arXiv:2608.21682 (v1), https://arxiv.org/abs/2608.21682v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21682.Defs

/-!
# The Set Property and Generalization of Aczel's Theorem

This module formalizes Section 3 of Daheng Ju, *A new kind of anti-foundation axioms*
(`arXiv:2608.21682`), up to Corollary 2:

1. **Definition 4 and syntactic characterization**: `HasSetProperty`, `hasSetPropertySentence`,
   `HasSetPropertyCondII`, `SetPropCond1`, `SetPropCond2`, together with the contrapositive
   equivalences `setPropCond1_iff_not_ext` and `setPropCond2_iff_exists_nonroot_sim`.
2. **Theorem 2**: `hasSetProperty_of_isAFASim` — if $\sim$ is regular and $\mathrm{AFA}^\sim$
   holds, then $\sim$ has the set property.
3. **Quasi-extensionality and parentless-point isomorphism helpers**: `isQuasiSimExt_rootExt`,
   `isGraphSimExt_descSubgraph_of_quasi`, and `isGraphIso_of_hasParentlessPoint_approxIso`.
4. **Theorem 3**: `hasSetProperty_iff_condII`, `hasSetProperty_iff_condIII`, and
   `hasSetProperty_tfae` — equivalence of the set property with conditions (II) and (III) for
   any regular graph relation.
5. **Corollary 2**: `hasSetProperty_of_isBisimGraphRel` — every first-order definable regular
   bisimulation has the set property.

## Main declarations

* `Papers.arxiv_2608_21682.HasSetProperty`, `hasSetPropertySentence`,
  `realize_hasSetPropertySentence`
* `Papers.arxiv_2608_21682.HasSetPropertyCondII`, `SetPropCond1`, `SetPropCond2`,
  `setPropCond1_iff_not_ext`, `setPropCond2_iff_exists_nonroot_sim`
* `Papers.arxiv_2608_21682.hasSetProperty_of_isAFASim`
* `Papers.arxiv_2608_21682.isQuasiSimExt_rootExt`,
  `Papers.arxiv_2608_21682.isGraphSimExt_descSubgraph_of_quasi`,
  `Papers.arxiv_2608_21682.isGraphIso_of_hasParentlessPoint_approxIso`
* `Papers.arxiv_2608_21682.hasSetProperty_iff_condII`, `hasSetProperty_iff_condIII`,
  `hasSetProperty_tfae`
* `Papers.arxiv_2608_21682.hasSetProperty_of_isBisimGraphRel`

## Source correspondence

* `main.tex` (`arXiv:2608.21682`):
  * Definition 4 (`main.tex:231-233`): `HasSetProperty`, `hasSetPropertySentence`.
  * Theorem 2 (`main.tex:235-240`): `hasSetProperty_of_isAFASim`.
  * Theorem 3 (`main.tex:242-276`): `HasSetPropertyCondII`, `SetPropCond1`, `SetPropCond2`,
    `hasSetProperty_iff_condII`, `hasSetProperty_iff_condIII`, `hasSetProperty_tfae`.
  * Section 6 reformulation (`main.tex:418-423`): `setPropCond1_iff_not_ext`,
    `setPropCond2_iff_exists_nonroot_sim`.
  * Corollary 2 (`main.tex:278-283`): `hasSetProperty_of_isBisimGraphRel`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2608_21682

open FirstOrder FirstOrder.Language

/-! ### 1. Definition 4 (`HasSetProperty`), syntactic sentence, and Theorem 3 conditions -/

section SetPropertyDefs

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- A graph relation `sim` has the *set property* if for every internal set `X` of mutually
non-isomorphic `sim`-extensional APGs, there exists a `sim`-extensional APG `g` whose root-child
descendant subgraphs `{g[a] | a ∈ C_g(p_g)}` coincide with `X` up to graph isomorphism. -/
def HasSetProperty (sim : V → V → Prop) : Prop :=
  ∀ X : V, (∀ g : V, g ∈ₛ X → IsGraphSimExt hV sim g) →
    (∀ g₁ g₂ : V, g₁ ∈ₛ X → g₂ ∈ₛ X → IsGraphIso hV g₁ g₂ → g₁ = g₂) →
    ∃ g : V, IsGraphSimExt hV sim g ∧
      (∀ g₀ : V, g₀ ∈ₛ X → ∃ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) ∧
        IsGraphIso hV (descSubgraph hV g a) g₀) ∧
      (∀ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) →
        ∃ g₀ : V, g₀ ∈ₛ X ∧ IsGraphIso hV (descSubgraph hV g a) g₀)

@[simp]
theorem hasSetProperty_iff {sim : V → V → Prop} :
    HasSetProperty hV sim ↔
      ∀ X : V, (∀ g : V, g ∈ₛ X → IsGraphSimExt hV sim g) →
        (∀ g₁ g₂ : V, g₁ ∈ₛ X → g₂ ∈ₛ X → IsGraphIso hV g₁ g₂ → g₁ = g₂) →
        ∃ g : V, IsGraphSimExt hV sim g ∧
          (∀ g₀ : V, g₀ ∈ₛ X → ∃ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) ∧
            IsGraphIso hV (descSubgraph hV g a) g₀) ∧
          (∀ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) →
            ∃ g₀ : V, g₀ ∈ₛ X ∧ IsGraphIso hV (descSubgraph hV g a) g₀) :=
  Iff.rfl

/-- Condition (II) of Theorem 3 characterizing the set property for regular graph relations. -/
def HasSetPropertyCondII (sim : V → V → Prop) : Prop :=
  ∀ g : V, HasParentlessPoint hV g → IsQuasiSimExt hV (IsGraphIso hV) g →
    (∀ a : V, a ∈ₛ graphVert hV g → a ≠ graphPoint hV g →
      IsGraphSimExt hV sim (descSubgraph hV g a)) →
    IsGraphSimExt hV sim g ∨
      ∃ a : V, a ∈ₛ graphVert hV g ∧ a ≠ graphPoint hV g ∧ approxRel hV g (descSubgraph hV g a)

@[simp]
theorem hasSetPropertyCondII_iff {sim : V → V → Prop} :
    HasSetPropertyCondII hV sim ↔
      ∀ g : V, HasParentlessPoint hV g → IsQuasiSimExt hV (IsGraphIso hV) g →
        (∀ a : V, a ∈ₛ graphVert hV g → a ≠ graphPoint hV g →
          IsGraphSimExt hV sim (descSubgraph hV g a)) →
        IsGraphSimExt hV sim g ∨
          ∃ a : V, a ∈ₛ graphVert hV g ∧ a ≠ graphPoint hV g ∧
            approxRel hV g (descSubgraph hV g a) :=
  Iff.rfl

/-- Condition (III)(i): non-isomorphic `sim`-extensional APGs are `sim`-inequivalent. -/
def SetPropCond1 (sim : V → V → Prop) : Prop :=
  ∀ g g' : V, IsGraphSimExt hV sim g → IsGraphSimExt hV sim g' → ¬ IsGraphIso hV g g' → ¬ sim g g'

@[simp]
theorem setPropCond1_iff {sim : V → V → Prop} :
    SetPropCond1 hV sim ↔
      ∀ g g' : V, IsGraphSimExt hV sim g → IsGraphSimExt hV sim g' →
        ¬ IsGraphIso hV g g' → ¬ sim g g' :=
  Iff.rfl

/-- Contrapositive form of condition (III)(i): if `g ≇ g'` and `sim g g'`, then at least one of
`g, g'` is not `sim`-extensional. -/
theorem setPropCond1_iff_not_ext {sim : V → V → Prop} :
    SetPropCond1 hV sim ↔
      ∀ g g' : V, ¬ IsGraphIso hV g g' → sim g g' →
        ¬ IsGraphSimExt hV sim g ∨ ¬ IsGraphSimExt hV sim g' :=
  ⟨fun h g g' hniso hsim ↦
      (Classical.em (IsGraphSimExt hV sim g)).symm.imp_right
        fun hg hg' ↦ h g g' hg hg' hniso hsim,
   fun h g g' hg hg' hniso hsim ↦ (h g g' hniso hsim).elim (· hg) (· hg')⟩

/-- Condition (III)(ii): if `g` has a parentless point and is quasi-`sim`-extensional, then
`sim g (g[a])` implies `g ≈ g[a]` for every non-root vertex `a`. -/
def SetPropCond2 (sim : V → V → Prop) : Prop :=
  ∀ g a : V, HasParentlessPoint hV g → IsQuasiSimExt hV sim g →
    a ∈ₛ graphVert hV g → a ≠ graphPoint hV g →
    sim g (descSubgraph hV g a) → approxRel hV g (descSubgraph hV g a)

@[simp]
theorem setPropCond2_iff {sim : V → V → Prop} :
    SetPropCond2 hV sim ↔
      ∀ g a : V, HasParentlessPoint hV g → IsQuasiSimExt hV sim g →
        a ∈ₛ graphVert hV g → a ≠ graphPoint hV g →
        sim g (descSubgraph hV g a) → approxRel hV g (descSubgraph hV g a) :=
  Iff.rfl

/-- Contrapositive form of condition (III)(ii) for a graph relation `sim`: if `g` has a
parentless point and `sim g (g[a])` holds with `¬ (g ≈ g[a])` for some `a ∈ V_g \ {p_g}`, then
there exist distinct non-root vertices `b ≠ c` in `g` with `sim (g[b]) (g[c])`. -/
theorem setPropCond2_iff_exists_nonroot_sim {sim : V → V → Prop} (hrel : IsGraphRel hV sim) :
    SetPropCond2 hV sim ↔
      ∀ g a : V, HasParentlessPoint hV g → a ∈ₛ graphVert hV g → a ≠ graphPoint hV g →
        ¬ approxRel hV g (descSubgraph hV g a) → sim g (descSubgraph hV g a) →
        ∃ b c : V, b ∈ₛ graphVert hV g ∧ b ≠ graphPoint hV g ∧
          c ∈ₛ graphVert hV g ∧ c ≠ graphPoint hV g ∧
          b ≠ c ∧ sim (descSubgraph hV g b) (descSubgraph hV g c) := by
  refine ⟨fun h2 g a hp ha hane hnap hsim ↦ by_contra fun hno ↦ ?_,
    fun h g a hp hq ha hane hsim ↦ by_contra fun hnap ↦ ?_⟩
  · push Not at hno
    exact hnap (h2 g a hp ⟨hrel.isAPG_left hsim,
      fun b c hb hbne hc hcne hbc ↦ by_contra fun hne ↦ hno b c hb hbne hc hcne hne hbc⟩
      ha hane hsim)
  · obtain ⟨b, c, hb, hbne, hc, hcne, hne, hbc⟩ := h g a hp ha hane hnap hsim
    exact hne (hq.2 b c hb hbne hc hcne hbc)

end SetPropertyDefs

/-- Universe-free `Language.set.Sentence` expressing `HasSetProperty` for the binary relation
defined by a 2-variable formula `φ`. -/
def hasSetPropertySentence (φ : Language.set.BoundedFormula Empty 2) : Language.set.Sentence :=
  let x1 : Fin 1 := Fin.last 0
  let hXext := BoundedFormula.bdAllB x1 (BoundedFormula.isGraphSimExtB φ (Fin.last 1))
  let hXiso := BoundedFormula.bdAllB x1 (BoundedFormula.bdAllB x1.castSucc
    (BoundedFormula.isGraphIsoB (Fin.last 1).castSucc (Fin.last 2) ⟹
      beq (Fin.last 1).castSucc (Fin.last 2)))
  let x2 := x1.castSucc; let g2 : Fin 2 := Fin.last 1
  let x3 := x2.castSucc; let g3 := g2.castSucc; let pg3 : Fin 3 := Fin.last 2
  let x4 := x3.castSucc; let g4 := g3.castSucc; let cg4 : Fin 4 := Fin.last 3
  let fwd := BoundedFormula.bdAllB x4 (BoundedFormula.bdExB cg4.castSucc
    (BoundedFormula.letExistsB
      (BoundedFormula.eqDescSubgraphB (Fin.last 6) g4.castSucc.castSucc.castSucc
        (Fin.last 5).castSucc)
      (BoundedFormula.isGraphIsoB (Fin.last 6) (Fin.last 4).castSucc.castSucc)))
  let bwd := BoundedFormula.bdAllB cg4 (BoundedFormula.letExistsB
    (BoundedFormula.eqDescSubgraphB (Fin.last 5) g4.castSucc.castSucc (Fin.last 4).castSucc)
    (BoundedFormula.bdExB x4.castSucc.castSucc
      (BoundedFormula.isGraphIsoB (Fin.last 5).castSucc (Fin.last 6))))
  let gBody := BoundedFormula.isGraphSimExtB φ g2 ⊓
    BoundedFormula.letExistsB (BoundedFormula.eqGraphPointB (Fin.last 2) g2.castSucc)
      (BoundedFormula.letExistsB
        (BoundedFormula.eqGraphChildrenB (Fin.last 3) g3.castSucc pg3.castSucc) (fwd ⊓ bwd))
  ((hXext ⟹ hXiso ⟹ gBody.ex).all)

@[simp]
theorem realize_hasSetPropertySentence {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2) :
    (V ⊨ hasSetPropertySentence φ) ↔
      HasSetProperty hV (fun x y ↦ φ.Realize Empty.elim ![x, y]) := by
  simp only [Sentence.Realize, Formula.Realize, hasSetPropertySentence,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_bdAllB,
    BoundedFormula.realize_isGraphSimExtB hV, BoundedFormula.realize_isGraphIsoB hV,
    realize_beq, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_letExistsB, BoundedFormula.realize_eqGraphPointB hV,
    BoundedFormula.realize_eqGraphChildrenB hV, BoundedFormula.realize_bdExB,
    BoundedFormula.realize_eqDescSubgraphB hV, Fin.snoc_last, Fin.snoc_castSucc,
    hasSetProperty_iff]
  refine forall_congr' fun X ↦ imp_congr_right fun _ ↦
    imp_congr ⟨fun h g₁ g₂ h₁ h₂ ↦ h g₁ h₁ g₂ h₂, fun h g₁ h₁ g₂ h₂ ↦ h g₁ g₂ h₁ h₂⟩
      (exists_congr fun g ↦ and_congr_right fun _ ↦
        ⟨fun ⟨_, rfl, _, rfl, hfwd, hbwd⟩ ↦
          ⟨fun g₀ hg₀ ↦ let ⟨a, ha, _, rfl, hiso⟩ := hfwd g₀ hg₀; ⟨a, ha, hiso⟩,
           fun a ha ↦ let ⟨_, rfl, g₀, hg₀, hiso⟩ := hbwd a ha; ⟨g₀, hg₀, hiso⟩⟩,
         fun ⟨hfwd, hbwd⟩ ↦ ⟨_, rfl, _, rfl,
          fun g₀ hg₀ ↦ let ⟨a, ha, hiso⟩ := hfwd g₀ hg₀; ⟨a, ha, _, rfl, hiso⟩,
          fun a ha ↦ let ⟨g₀, hg₀, hiso⟩ := hbwd a ha; ⟨_, rfl, g₀, hg₀, hiso⟩⟩⟩)

/-! ### 2. Theorem 2: Regularity and $\mathrm{AFA}^\sim$ imply the set property -/

section Theorem2

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- **Theorem 2**: if `sim` is a regular graph relation satisfying $\mathrm{AFA}^\sim$, then
`sim` has the set property. -/
theorem hasSetProperty_of_isAFASim {sim : V → V → Prop}
    (hreg : IsRegularGraphRel hV sim) (hafa : IsAFASim hV sim) : HasSetProperty hV sim := by
  have hinj := (isNormalAFA_iff_canonicalPic_inj hV).mp (isNormalAFA_of_isAFASim hV hreg hafa)
  intro X hXext _
  let Y := FODefOn.imageSet hV ((UniformFODef.isExactPicOf 0 1).foDefOn V hV) ![] X
    fun _ _ y₁ y₂ h1 h2 ↦ hinj y₁ y₂ (isGraphIso_trans hV (isGraphIso_symm hV h1) h2)
  have hY_mem : ∀ y : V, y ∈ₛ Y ↔ ∃ g₀ : V, g₀ ∈ₛ X ∧ IsExactPicOf hV g₀ y := fun y ↦ by
    dsimp only [Y]; rw [FODefOn.setMem_imageSet_iff]; rfl
  let g := canonicalPic hV Y
  have hY_in_trcl : Y ∈ₛ trcl hV (singletonSet hV Y) :=
    subset_trcl hV (singletonSet hV Y) Y ((setMem_singletonSet_iff hV).mpr rfl)
  have hch_eq : graphChildren hV g (graphPoint hV g) = Y := by
    dsimp only [g]; rw [graphPoint_canonicalPic, graphChildren_canonicalPic hV hY_in_trcl]
  have hsub_y : ∀ y : V, y ∈ₛ Y → descSubgraph hV g y = canonicalPic hV y := fun y hy ↦ by
    dsimp only [g]; exact descSubgraph_canonicalPic hV (by
      rw [graphVert_canonicalPic]
      exact (isTransitiveSet_trcl hV (singletonSet hV Y)).mem_trans hY_in_trcl hy)
  refine ⟨g, (hafa g (isAPG_canonicalPic hV Y)).mp (isExactPic_canonicalPic hV Y),
    fun g₀ hg₀ ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨y, hy_ex⟩ := (hafa g₀ (hXext g₀ hg₀).isAPG).mpr (hXext g₀ hg₀)
    have hyY : y ∈ₛ Y := (hY_mem y).mpr ⟨g₀, hg₀, hy_ex⟩
    exact ⟨y, hch_eq.symm ▸ hyY, (hsub_y y hyY) ▸ isGraphIso_symm hV hy_ex⟩
  · rw [hch_eq] at ha; obtain ⟨g₀, hg₀, ha_ex⟩ := (hY_mem a).mp ha
    exact ⟨g₀, hg₀, (hsub_y a ha) ▸ isGraphIso_symm hV ha_ex⟩

end Theorem2

/-! ### 3. Quasi-extensionality and parentless-point isomorphism helpers -/

section Helpers

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private lemma foDefOn_eq_graphChildren {n : ℕ} (c g a : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ xs c = graphChildren hV (xs g) (xs a)) :=
  ((UniformFODef.of_formula (BoundedFormula.eqGraphChildrenB c g a)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_eqGraphChildrenB hV c g a _ _).foDefOn V hV

private lemma omegaSet_mem_of_succ_mem_succ {k n : V} (hn : n ∈ₛ omegaSet hV)
    (hsk : succSet hV k ∈ₛ succSet hV n) : k ∈ₛ n := by
  rcases (setMem_succSet_iff hV).mp hsk with hlt | heq
  · exact (mem_omegaSet_isTransitiveSet hV hn).mem_trans hlt
      ((setMem_succSet_iff hV).mpr (Or.inr rfl))
  · exact heq ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl)

/-- Every non-root vertex of an APG lies in the descendant subgraph of some root child. -/
private lemma reachable_child_of_nonroot {h u : V} (hh : IsAPG hV h) (hu : u ∈ₛ graphVert hV h)
    (hune : u ≠ graphPoint hV h) :
    ∃ c : V, c ∈ₛ graphChildren hV h (graphPoint hV h) ∧
      u ∈ₛ graphVert hV (descSubgraph hV h c) := by
  obtain ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩ := hh.reachable hu
  let ps : Fin 5 → V :=
    ![h, succSet hV n, v, graphChildren hV h (graphPoint hV h), graphPoint hV h]
  let P : (Fin 6 → V) → Prop := fun xs ↦
    xs 5 ∈ₛ xs 1 → ∃ y : V, kuratowskiPair hV (xs 5) y ∈ₛ xs 2 ∧
      (y = xs 4 ∨ ∃ c : V, c ∈ₛ xs 3 ∧ ReachableInGraph hV (xs 0) c y)
  have hP_def : FODefOn V P :=
    (FODefOn.of_mem 5 1).imp (((FODefOn.mem_kuratowskiPair hV 2 5 6).and
      ((FODefOn.of_eq 6 4).or (((FODefOn.of_mem 7 3).and
        (((UniformFODef.of_formula (BoundedFormula.reachableInGraphB (0 : Fin 8) 7 6)).congr
          fun _ _ hV _ ↦
            BoundedFormula.realize_reachableInGraphB hV 0 7 6 _ _).foDefOn V hV)).ex))).ex)
  have h0 : P (Fin.snoc ps (emptySet hV)) := fun _ ↦
    ⟨fnApp hV v (emptySet hV),
      (fnApp_mem_of_isMapInto hV hvMap (omegaSet_zero_mem_succ hV hn)).1, Or.inl hv0⟩
  have hstep : ∀ k : V, k ∈ₛ omegaSet hV →
      P (Fin.snoc ps k) → P (Fin.snoc ps (succSet hV k)) := by
    intro k _ ih hsk_in
    have hkn : k ∈ₛ n := omegaSet_mem_of_succ_mem_succ hV hn hsk_in
    obtain ⟨y, hky, hy_case⟩ := ih ((setMem_succSet_iff hV).mpr (Or.inl hkn))
    have hy_eq : y = fnApp hV v k := (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hky).symm
    subst hy_eq
    have hvsk := (fnApp_mem_of_isMapInto hV hvMap hsk_in).2
    refine ⟨_, (fnApp_mem_of_isMapInto hV hvMap hsk_in).1, Or.inr ?_⟩
    rcases hy_case with hpt | ⟨c, hc, hrc⟩
    · have hpt' : fnApp hV v k = graphPoint hV h := hpt
      exact ⟨_, (setMem_graphChildren_iff hV).mpr ⟨hvsk, hpt' ▸ hvEdge k hkn⟩,
        reachableInGraph_self hV hvsk⟩
    · exact ⟨c, hc, reachableInGraph_step hV hrc hvsk (hvEdge k hkn)⟩
  obtain ⟨y, hny, hy_case⟩ := omegaSet_induction hV hP_def ps h0 hstep n hn
    ((setMem_succSet_iff hV).mpr (Or.inr rfl))
  have hy_eq : y = u := (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hny).symm.trans hvn
  subst hy_eq
  rcases hy_case with hpt | ⟨c, hc, hrc⟩
  · exact (hune hpt).elim
  · exact ⟨c, hc, (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hu, hrc⟩⟩

private lemma not_point_mem_descSubgraph {h a : V} (hph : HasParentlessPoint hV h)
    (hane : a ≠ graphPoint hV h) :
    ¬ (graphPoint hV h ∈ₛ graphVert hV (descSubgraph hV h a)) := by
  intro hp_sub
  obtain ⟨_, n, v, hn, hvMap, hv0, hvn, hvEdge⟩ :=
    (setMem_graphVert_descSubgraph_iff hV).mp hp_sub
  obtain ⟨m, _, rfl⟩ :=
    (omegaSet_zero_or_succ hV hn).resolve_left fun h0 ↦ hane (by rw [← hv0, ← h0, hvn])
  have hm_in : m ∈ₛ succSet hV m := (setMem_succSet_iff hV).mpr (Or.inr rfl)
  exact (hasParentlessPoint_iff hV).mp hph
    ⟨fnApp hV v m, (fnApp_mem_of_isMapInto hV hvMap
      ((setMem_succSet_iff hV).mpr (Or.inl hm_in))).2, hvn ▸ hvEdge m hm_in⟩

private lemma mem_graphChildren_descSubgraph_iff {h a b : V} (ha : a ∈ₛ graphVert hV h) :
    b ∈ₛ graphChildren hV (descSubgraph hV h a) (graphPoint hV (descSubgraph hV h a)) ↔
      b ∈ₛ graphVert hV h ∧ kuratowskiPair hV a b ∈ₛ graphEdge hV h := by
  rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV
    ((setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha, reachableInGraph_self hV ha⟩),
    setMem_graphChildren_iff]

private lemma descSubgraph_child_eq {h a c : V} (hh : IsDirectedGraph hV h)
    (ha : a ∈ₛ graphVert hV h) (hc : c ∈ₛ graphVert hV h)
    (hed : kuratowskiPair hV a c ∈ₛ graphEdge hV h) :
    descSubgraph hV (descSubgraph hV h a) c = descSubgraph hV h c :=
  descSubgraph_descSubgraph hV hh ha
    ((setMem_graphVert_descSubgraph_iff hV).mpr ⟨hc, reachableInGraph_of_edge hV ha hc hed⟩)

/-- The root extension `rootExt hV g` of any `sim`-extensional APG is quasi-`sim`-extensional. -/
theorem isQuasiSimExt_rootExt {sim : V → V → Prop} {g : V} (hext : IsGraphSimExt hV sim g) :
    IsQuasiSimExt hV sim (rootExt hV g) := by
  by_cases hp : HasParent hV g (graphPoint hV g)
  · have hg := hext.1
    refine ⟨isAPG_rootExt hV hg, fun a₁ a₂ ha₁ hne₁ ha₂ hne₂ hsim ↦ ?_⟩
    rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff,
      setMem_singletonSet_iff] at ha₁ ha₂
    rw [rootExt_of_hasParent hV hp, graphPoint_mkGraph] at hne₁ hne₂
    have ha₁_g := ha₁.resolve_right hne₁; have ha₂_g := ha₂.resolve_right hne₂
    rw [descSubgraph_rootExt_of_mem hV hg ha₁_g hp,
      descSubgraph_rootExt_of_mem hV hg ha₂_g hp] at hsim
    exact hext.2 a₁ a₂ ha₁_g ha₂_g hsim
  · rw [rootExt_of_not_hasParent hV hp]; exact hext.isQuasiSimExt

/-- Every non-root descendant subgraph `g[a]` of a quasi-`sim`-extensional APG `g` with a
parentless point is `sim`-extensional. -/
theorem isGraphSimExt_descSubgraph_of_quasi {sim : V → V → Prop} {g a : V}
    (hp : HasParentlessPoint hV g) (hq : IsQuasiSimExt hV sim g)
    (ha : a ∈ₛ graphVert hV g) (hane : a ≠ graphPoint hV g) :
    IsGraphSimExt hV sim (descSubgraph hV g a) := by
  have hg := hq.1
  refine ⟨isAPG_descSubgraph hV hg.isDirectedGraph ha, fun b₁ b₂ hb₁ hb₂ hsim ↦ ?_⟩
  rw [descSubgraph_descSubgraph hV hg.isDirectedGraph ha hb₁,
    descSubgraph_descSubgraph hV hg.isDirectedGraph ha hb₂] at hsim
  exact hq.2 b₁ b₂ ((setMem_graphVert_descSubgraph_iff hV).mp hb₁).1
    (fun heq ↦ not_point_mem_descSubgraph hV hp hane (heq ▸ hb₁))
    ((setMem_graphVert_descSubgraph_iff hV).mp hb₂).1
    (fun heq ↦ not_point_mem_descSubgraph hV hp hane (heq ▸ hb₂)) hsim

private lemma child_nonroot {h c : V} (hh : IsAPG hV h) (hp : HasParentlessPoint hV h)
    (hc : c ∈ₛ graphChildren hV h (graphPoint hV h)) :
    c ∈ₛ graphVert hV h ∧ c ≠ graphPoint hV h :=
  ⟨((setMem_graphChildren_iff hV).mp hc).1, fun heq ↦
    (hasParentlessPoint_iff hV).mp hp
      ⟨_, hh.point_mem, heq ▸ ((setMem_graphChildren_iff hV).mp hc).2⟩⟩

private lemma nonroot_of_child_desc {h c x : V} (hh : IsAPG hV h)
    (hph : HasParentlessPoint hV h) (hc : c ∈ₛ graphChildren hV h (graphPoint hV h))
    (hx : x ∈ₛ graphVert hV (descSubgraph hV h c)) :
    x ∈ₛ graphVert hV h ∧ x ≠ graphPoint hV h :=
  ⟨((setMem_graphVert_descSubgraph_iff hV).mp hx).1,
    fun hxp ↦ not_point_mem_descSubgraph hV hph (child_nonroot hV hh hph hc).2 (hxp ▸ hx)⟩

private lemma iso_push_nonroot {g₁ g₂ c₁ c₂ k x : V}
    (hg₁ : IsAPG hV g₁) (hg₂ : IsAPG hV g₂)
    (hp₁ : HasParentlessPoint hV g₁) (hp₂ : HasParentlessPoint hV g₂)
    (hc₁ : c₁ ∈ₛ graphChildren hV g₁ (graphPoint hV g₁))
    (hc₂ : c₂ ∈ₛ graphChildren hV g₂ (graphPoint hV g₂))
    (hk : IsGraphIsoFun hV k (descSubgraph hV g₁ c₁) (descSubgraph hV g₂ c₂))
    (hx : x ∈ₛ graphVert hV (descSubgraph hV g₁ c₁)) :
    x ∈ₛ graphVert hV g₁ ∧ x ≠ graphPoint hV g₁ ∧
      fnApp hV k x ∈ₛ graphVert hV g₂ ∧ fnApp hV k x ≠ graphPoint hV g₂ ∧
      IsGraphIso hV (descSubgraph hV g₁ x) (descSubgraph hV g₂ (fnApp hV k x)) := by
  obtain ⟨hx₁, hx₁_ne⟩ := nonroot_of_child_desc hV hg₁ hp₁ hc₁ hx
  have hy_sub := (fnApp_mem_of_isMapInto hV hk.1.isMapInto hx).2
  obtain ⟨hy₂, hy₂_ne⟩ := nonroot_of_child_desc hV hg₂ hp₂ hc₂ hy_sub
  have hc₁_v := ((setMem_graphChildren_iff hV).mp hc₁).1
  have hc₂_v := ((setMem_graphChildren_iff hV).mp hc₂).1
  have hiso := isGraphIso_descSubgraph hV (isAPG_descSubgraph hV hg₁.isDirectedGraph hc₁_v)
    (isAPG_descSubgraph hV hg₂.isDirectedGraph hc₂_v) hk hx
  rw [descSubgraph_descSubgraph hV hg₁.isDirectedGraph hc₁_v hx,
    descSubgraph_descSubgraph hV hg₂.isDirectedGraph hc₂_v hy_sub] at hiso
  exact ⟨hx₁, hx₁_ne, hy₂, hy₂_ne, hiso⟩

/-- Two quasi-`≅`-extensional APGs with parentless points whose root-child descendant subgraphs
agree up to isomorphism are isomorphic. -/
theorem isGraphIso_of_hasParentlessPoint_approxIso {g g' : V}
    (hp : HasParentlessPoint hV g) (hp' : HasParentlessPoint hV g')
    (hq : IsQuasiSimExt hV (IsGraphIso hV) g) (hq' : IsQuasiSimExt hV (IsGraphIso hV) g')
    (hfwd : ∀ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) →
      ∃ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') ∧
        IsGraphIso hV (descSubgraph hV g a) (descSubgraph hV g' a'))
    (hbwd : ∀ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') →
      ∃ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) ∧
        IsGraphIso hV (descSubgraph hV g a) (descSubgraph hV g' a')) :
    IsGraphIso hV g g' := by
  have hg := hq.1; have hg' := hq'.1
  let nr := sdiffSet hV (graphVert hV g) (singletonSet hV (graphPoint hV g))
  let nr' := sdiffSet hV (graphVert hV g') (singletonSet hV (graphPoint hV g'))
  let Q : (Fin 3 → V) → Prop := fun xs ↦
    ∃ a a' d₁ d₂ : V, xs 2 = kuratowskiPair hV a a' ∧
      d₁ = descSubgraph hV (xs 0) a ∧ d₂ = descSubgraph hV (xs 1) a' ∧ IsGraphIso hV d₁ d₂
  have hQ_def : FODefOn V Q :=
    ((FODefOn.eq_kuratowskiPair hV 2 3 4).and
      (((UniformFODef.eq_descSubgraph 5 0 3).foDefOn V hV).and
        (((UniformFODef.eq_descSubgraph 6 1 4).foDefOn V hV).and
          ((UniformFODef.isGraphIso 5 6).foDefOn V hV)))).ex.ex.ex.ex
  let f₀ := FODefOn.sepSet hV hQ_def ![g, g'] (cartProd hV nr nr')
  let f := insertSet hV (kuratowskiPair hV (graphPoint hV g) (graphPoint hV g')) f₀
  have hf_mem : ∀ x y : V, kuratowskiPair hV x y ∈ₛ f ↔
      (x = graphPoint hV g ∧ y = graphPoint hV g') ∨
        (x ∈ₛ graphVert hV g ∧ x ≠ graphPoint hV g ∧
          y ∈ₛ graphVert hV g' ∧ y ≠ graphPoint hV g' ∧
          IsGraphIso hV (descSubgraph hV g x) (descSubgraph hV g' y)) := by
    intro x y
    simp only [f, f₀, nr, nr', setMem_insertSet_iff, kuratowskiPair_inj,
      FODefOn.setMem_sepSet_iff, setMem_cartProd_iff, setMem_sdiffSet_iff,
      setMem_singletonSet_iff]
    refine or_congr_right ⟨?_, fun ⟨hx, hxne, hy, hyne, hiso⟩ ↦
      ⟨⟨x, y, ⟨hx, hxne⟩, ⟨hy, hyne⟩, rfl, rfl⟩,
        ⟨x, y, descSubgraph hV g x, descSubgraph hV g' y, rfl, rfl, rfl, hiso⟩⟩⟩
    rintro ⟨⟨_, _, hu, hw, rfl, rfl⟩, a₁, a₂, d₁, d₂, heq₂, hd₁, hd₂, hiso⟩
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq₂
    exact ⟨hu.1, hu.2, hw.1, hw.2, hd₁ ▸ hd₂ ▸ hiso⟩
  have hf_map : IsMapInto hV f (graphVert hV g) (graphVert hV g') := by
    refine (isMapInto_iff hV).mpr ⟨fun p hpf ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [f, f₀, nr, nr', setMem_insertSet_iff, FODefOn.setMem_sepSet_iff,
        setMem_cartProd_iff, setMem_sdiffSet_iff, setMem_singletonSet_iff] at hpf
      rcases hpf with rfl | ⟨⟨x, y, ⟨hx, _⟩, ⟨hy, _⟩, rfl⟩, _⟩
      · exact ⟨_, _, hg.point_mem, hg'.point_mem, rfl⟩
      · exact ⟨x, y, hx, hy, rfl⟩
    · by_cases hxp : x = graphPoint hV g
      · exact ⟨graphPoint hV g', (hf_mem _ _).mpr (Or.inl ⟨hxp, rfl⟩), fun y hy ↦
          ((hf_mem _ y).mp hy).elim (·.2) (fun h ↦ (h.2.1 hxp).elim)⟩
      · obtain ⟨c, hc, hx_c⟩ := reachable_child_of_nonroot hV hg hx hxp
        obtain ⟨c', hc', _, _, k, hk⟩ := hfwd c hc
        obtain ⟨_, _, hy_g', hy_ne, hiso_xy⟩ := iso_push_nonroot hV hg hg' hp hp' hc hc' hk hx_c
        exact ⟨fnApp hV k x, (hf_mem x _).mpr (Or.inr ⟨hx, hxp, hy_g', hy_ne, hiso_xy⟩),
          fun y' hy' ↦ ((hf_mem x y').mp hy').elim (fun h ↦ (hxp h.1).elim)
            fun ⟨_, _, hy'_g', hy'_ne, hiso_xy'⟩ ↦ hq'.2 y' _ hy'_g' hy'_ne hy_g' hy_ne
              (isGraphIso_trans hV (isGraphIso_symm hV hiso_xy') hiso_xy)⟩
  have hf_pt : fnApp hV f (graphPoint hV g) = graphPoint hV g' :=
    fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) ((hf_mem _ _).mpr (Or.inl ⟨rfl, rfl⟩))
  have hf_nonroot : ∀ {x : V}, x ∈ₛ graphVert hV g → x ≠ graphPoint hV g →
      fnApp hV f x ≠ graphPoint hV g' ∧
        IsGraphIso hV (descSubgraph hV g x) (descSubgraph hV g' (fnApp hV f x)) :=
    fun hx hxne ↦ ((hf_mem _ _).mp (fnApp_mem_of_isMapInto hV hf_map hx).1).elim
      (fun h ↦ (hxne h.1).elim) (fun h ↦ ⟨h.2.2.2.1, h.2.2.2.2⟩)
  have hf_bij : IsBijInto hV f (graphVert hV g) (graphVert hV g') := by
    refine (isBijInto_iff_fnApp hV).mpr ⟨hf_map, fun x₁ x₂ hx₁ hx₂ heq ↦ ?_, fun y hy ↦ ?_⟩
    · by_cases h1 : x₁ = graphPoint hV g <;> by_cases h2 : x₂ = graphPoint hV g
      · exact h1.trans h2.symm
      · exact ((hf_nonroot hx₂ h2).1 (heq ▸ h1 ▸ hf_pt)).elim
      · exact ((hf_nonroot hx₁ h1).1 (heq.symm ▸ h2 ▸ hf_pt)).elim
      · exact hq.2 x₁ x₂ hx₁ h1 hx₂ h2 (isGraphIso_trans hV (hf_nonroot hx₁ h1).2
          (heq ▸ isGraphIso_symm hV (hf_nonroot hx₂ h2).2))
    · by_cases hyp : y = graphPoint hV g'
      · exact ⟨graphPoint hV g, hg.point_mem, hyp ▸ hf_pt⟩
      · obtain ⟨c', hc', hy_c'⟩ := reachable_child_of_nonroot hV hg' hy hyp
        obtain ⟨c, hc, hiso_cc'⟩ := hbwd c' hc'
        obtain ⟨_, _, k, hk⟩ := isGraphIso_symm hV hiso_cc'
        obtain ⟨_, _, hx_g, hx_ne, hiso_yx⟩ := iso_push_nonroot hV hg' hg hp' hp hc' hc hk hy_c'
        exact ⟨fnApp hV k y, hx_g, fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map)
          ((hf_mem _ y).mpr (Or.inr ⟨hx_g, hx_ne, hy, hyp, isGraphIso_symm hV hiso_yx⟩))⟩
  refine ⟨hg, hg', f, hf_bij, hf_pt, fun a b ha hb ↦ ?_⟩
  by_cases hbp : b = graphPoint hV g
  · subst hbp; rw [hf_pt]
    exact ⟨fun hed ↦ ((hasParentlessPoint_iff hV).mp hp ⟨_, ha, hed⟩).elim,
      fun hed' ↦ ((hasParentlessPoint_iff hV).mp hp'
        ⟨_, (fnApp_mem_of_isMapInto hV hf_map ha).2, hed'⟩).elim⟩
  · by_cases hap : a = graphPoint hV g
    · subst hap; rw [hf_pt]; have hfb_v := (fnApp_mem_of_isMapInto hV hf_map hb).2
      refine ⟨fun hed ↦ ?_, fun hed' ↦ ?_⟩
      · obtain ⟨b', hb', hiso_bb'⟩ := hfwd b ((setMem_graphChildren_iff hV).mpr ⟨hb, hed⟩)
        obtain ⟨hb'_v, hb'_ne⟩ := child_nonroot hV hg' hp' hb'
        rw [fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map)
          ((hf_mem b b').mpr (Or.inr ⟨hb, hbp, hb'_v, hb'_ne, hiso_bb'⟩))]
        exact ((setMem_graphChildren_iff hV).mp hb').2
      · obtain ⟨c, hc, hiso_cfb⟩ :=
          hbwd (fnApp hV f b) ((setMem_graphChildren_iff hV).mpr ⟨hfb_v, hed'⟩)
        obtain ⟨hc_v, hc_ne⟩ := child_nonroot hV hg hp hc
        rw [← hq.2 c b hc_v hc_ne hb hbp
          (isGraphIso_trans hV hiso_cfb (isGraphIso_symm hV (hf_nonroot hb hbp).2))]
        exact ((setMem_graphChildren_iff hV).mp hc).2
    · obtain ⟨c, hc, ha_c⟩ := reachable_child_of_nonroot hV hg ha hap
      obtain ⟨c', hc', _, _, k, hk⟩ := hfwd c hc
      have hf_eq_k : ∀ u : V, u ∈ₛ graphVert hV (descSubgraph hV g c) →
          fnApp hV f u = fnApp hV k u := fun u hu_c ↦ by
        obtain ⟨hu_g, hu_ne, hku_g', hku_ne, hiso_uk⟩ :=
          iso_push_nonroot hV hg hg' hp hp' hc hc' hk hu_c
        exact fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map)
          ((hf_mem u _).mpr (Or.inr ⟨hu_g, hu_ne, hku_g', hku_ne, hiso_uk⟩))
      have hfa_k := hf_eq_k a ha_c
      have hka_c' := (fnApp_mem_of_isMapInto hV hk.1.isMapInto ha_c).2
      refine ⟨fun hed ↦ ?_, fun hed' ↦ ?_⟩
      · have hb_c : b ∈ₛ graphVert hV (descSubgraph hV g c) :=
          (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hb,
            reachableInGraph_step hV ((setMem_graphVert_descSubgraph_iff hV).mp ha_c).2 hb hed⟩
        have hed_c' := (hk.2.2 a b ha_c hb_c).mp
          ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr ⟨hed, ha_c, hb_c⟩)
        rw [← hfa_k, ← hf_eq_k b hb_c] at hed_c'
        exact ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp hed_c').1
      · have hfb_c' : fnApp hV f b ∈ₛ graphVert hV (descSubgraph hV g' c') :=
          (setMem_graphVert_descSubgraph_iff hV).mpr ⟨(fnApp_mem_of_isMapInto hV hf_map hb).2,
            reachableInGraph_step hV ((setMem_graphVert_descSubgraph_iff hV).mp hka_c').2
              (fnApp_mem_of_isMapInto hV hf_map hb).2 (hfa_k ▸ hed')⟩
        obtain ⟨b₀, hb₀_c, hkb₀⟩ :=
          (isSurjOnto_iff_fnApp hV hk.1.isMapInto).mp hk.1.isSurjOnto _ hfb_c'
        have hb₀_eq : b₀ = b := (isInjOn_iff_fnApp hV hf_map).mp hf_bij.isInjOn b₀ b
          ((setMem_graphVert_descSubgraph_iff hV).mp hb₀_c).1 hb ((hf_eq_k b₀ hb₀_c).trans hkb₀)
        subst hb₀_eq
        exact ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp
          ((hk.2.2 a b₀ ha_c hb₀_c).mpr ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr
            ⟨hfa_k ▸ hkb₀ ▸ hed', hka_c', hkb₀ ▸ hfb_c'⟩))).1

end Helpers

/-! ### 4. Theorem 3: Characterization of the set property -/

section Theorem3

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private lemma condI_imp_condIII {sim : V → V → Prop}
    (hreg : IsRegularGraphRel hV sim) (hsp : HasSetProperty hV sim) :
    SetPropCond1 hV sim ∧ SetPropCond2 hV sim := by
  refine ⟨?_, ?_⟩
  · intro g g' hext hext' hniso hsim
    obtain ⟨g'', hext'', hfwd, _⟩ := hsp (pairSet hV g g')
      (fun z hz ↦ ((setMem_pairSet_iff hV).mp hz).elim (· ▸ hext) (· ▸ hext'))
      (fun z₁ z₂ hz₁ hz₂ hiso ↦ by
        rcases (setMem_pairSet_iff hV).mp hz₁ with rfl | rfl <;>
          rcases (setMem_pairSet_iff hV).mp hz₂ with rfl | rfl <;>
          first | rfl | exact (hniso hiso).elim | exact (hniso (isGraphIso_symm hV hiso)).elim)
    obtain ⟨a, ha, hiso_a⟩ := hfwd g ((setMem_pairSet_iff hV).mpr (Or.inl rfl))
    obtain ⟨b, hb, hiso_b⟩ := hfwd g' ((setMem_pairSet_iff hV).mpr (Or.inr rfl))
    have hab := hext''.2 a b ((setMem_graphChildren_iff hV).mp ha).1
      ((setMem_graphChildren_iff hV).mp hb).1 (hreg.trans (hreg.of_isGraphIso hiso_a)
        (hreg.trans hsim (hreg.symm (hreg.of_isGraphIso hiso_b))))
    subst hab; exact hniso (isGraphIso_trans hV (isGraphIso_symm hV hiso_a) hiso_b)
  · intro g a hp hq ha hane hsim
    have hg := hq.1
    let cg := graphChildren hV g (graphPoint hV g)
    let X := FODefOn.imageSet hV ((UniformFODef.eq_descSubgraph 2 0 1).foDefOn V hV) ![g] cg
      fun _ _ _ _ h1 h2 ↦ Eq.trans h1 h2.symm
    have hX_mem : ∀ d : V, d ∈ₛ X ↔ ∃ b : V, b ∈ₛ cg ∧ d = descSubgraph hV g b := fun d ↦ by
      dsimp only [X]; rw [FODefOn.setMem_imageSet_iff]; rfl
    have hch_nr : ∀ b : V, b ∈ₛ cg → b ∈ₛ graphVert hV g ∧ b ≠ graphPoint hV g :=
      fun _ hb ↦ child_nonroot hV hg hp hb
    have hXext : ∀ d : V, d ∈ₛ X → IsGraphSimExt hV sim d := fun d hd ↦ by
      obtain ⟨b, hb, rfl⟩ := (hX_mem d).mp hd
      exact isGraphSimExt_descSubgraph_of_quasi hV hp hq (hch_nr b hb).1 (hch_nr b hb).2
    have hXiso : ∀ d₁ d₂ : V, d₁ ∈ₛ X → d₂ ∈ₛ X → IsGraphIso hV d₁ d₂ → d₁ = d₂ :=
      fun d₁ d₂ hd₁ hd₂ hiso ↦ by
        obtain ⟨b₁, hb₁, rfl⟩ := (hX_mem d₁).mp hd₁
        obtain ⟨b₂, hb₂, rfl⟩ := (hX_mem d₂).mp hd₂
        rw [hq.2 b₁ b₂ (hch_nr b₁ hb₁).1 (hch_nr b₁ hb₁).2
          (hch_nr b₂ hb₂).1 (hch_nr b₂ hb₂).2 (hreg.of_isGraphIso hiso)]
    obtain ⟨g', hext', hfwd, hbwd⟩ := hsp X hXext hXiso
    have hq_iso : IsQuasiSimExt hV (IsGraphIso hV) g := ⟨hg, fun b₁ b₂ hb₁ hne₁ hb₂ hne₂ hiso ↦
      hq.2 b₁ b₂ hb₁ hne₁ hb₂ hne₂ (hreg.of_isGraphIso hiso)⟩
    have hq'_iso : IsQuasiSimExt hV (IsGraphIso hV) g' := ⟨hext'.1, fun b₁ b₂ hb₁ _ hb₂ _ hiso ↦
      hext'.2 b₁ b₂ hb₁ hb₂ (hreg.of_isGraphIso hiso)⟩
    by_cases hp' : HasParentlessPoint hV g'
    · have hext_g := isGraphSimExt_of_isGraphIso hV hreg (isGraphIso_symm hV
        (isGraphIso_of_hasParentlessPoint_approxIso hV hp' hp hq'_iso hq_iso
          (fun b' hb' ↦ let ⟨d, hd, i⟩ := hbwd b' hb'; let ⟨b, hb, h⟩ := (hX_mem d).mp hd
            ⟨b, hb, h ▸ i⟩)
          (fun b hb ↦ hfwd _ ((hX_mem _).mpr ⟨b, hb, rfl⟩)))) hext'
      conv_lhs at hsim => rw [← descSubgraph_point hV hg]
      exact (hane (hext_g.2 _ a hg.point_mem ha hsim).symm).elim
    · obtain ⟨u', hu', hu'_ed⟩ : HasParent hV g' (graphPoint hV g') :=
        of_not_not (mt (hasParentlessPoint_iff hV).mpr hp')
      obtain ⟨c', hc', hpt'_c'⟩ : ∃ c' : V, c' ∈ₛ graphChildren hV g' (graphPoint hV g') ∧
          graphPoint hV g' ∈ₛ graphVert hV (descSubgraph hV g' c') := by
        by_cases hu'_pt : u' = graphPoint hV g'
        · exact ⟨_, (setMem_graphChildren_iff hV).mpr ⟨hext'.1.point_mem, hu'_pt ▸ hu'_ed⟩,
            (setMem_graphVert_descSubgraph_iff hV).mpr
              ⟨hext'.1.point_mem, reachableInGraph_self hV hext'.1.point_mem⟩⟩
        · obtain ⟨c', hc', hu'_c'⟩ := reachable_child_of_nonroot hV hext'.1 hu' hu'_pt
          exact ⟨c', hc', (setMem_graphVert_descSubgraph_iff hV).mpr
            ⟨hext'.1.point_mem, reachableInGraph_step hV
              ((setMem_graphVert_descSubgraph_iff hV).mp hu'_c').2 hext'.1.point_mem hu'_ed⟩⟩
      obtain ⟨d, hd, _, _, k, hk⟩ := hbwd c' hc'
      obtain ⟨b₀, hb₀, rfl⟩ := (hX_mem d).mp hd
      let b := fnApp hV k (graphPoint hV g')
      have hb_sub := (fnApp_mem_of_isMapInto hV hk.1.isMapInto hpt'_c').2
      have hb_g := ((setMem_graphVert_descSubgraph_iff hV).mp hb_sub).1
      have hb_ne : b ≠ graphPoint hV g := fun heq ↦
        not_point_mem_descSubgraph hV hp (hch_nr b₀ hb₀).2 (heq ▸ hb_sub)
      have hbis := (isBisimGraphRel_isGraphIso hV).2 _ _ (by
        have hc'_v := ((setMem_graphChildren_iff hV).mp hc').1
        have hiso_k := isGraphIso_descSubgraph hV
          (isAPG_descSubgraph hV hext'.1.isDirectedGraph hc'_v)
          (isAPG_descSubgraph hV hg.isDirectedGraph (hch_nr b₀ hb₀).1) hk hpt'_c'
        rwa [descSubgraph_descSubgraph hV hext'.1.isDirectedGraph hc'_v hpt'_c',
          descSubgraph_point hV hext'.1,
          descSubgraph_descSubgraph hV hg.isDirectedGraph (hch_nr b₀ hb₀).1 hb_sub] at hiso_k)
      have hchild_gb : ∀ e : V,
          e ∈ₛ graphChildren hV (descSubgraph hV g b) (graphPoint hV (descSubgraph hV g b)) →
          e ∈ₛ graphVert hV g ∧ e ≠ graphPoint hV g ∧
            descSubgraph hV (descSubgraph hV g b) e = descSubgraph hV g e := fun e he ↦ by
        rw [graphPoint_descSubgraph] at he
        have he_sub := ((setMem_graphChildren_iff hV).mp he).1
        exact ⟨((setMem_graphVert_descSubgraph_iff hV).mp he_sub).1,
          fun h0 ↦ not_point_mem_descSubgraph hV hp hb_ne (h0 ▸ he_sub),
          descSubgraph_descSubgraph hV hg.isDirectedGraph hb_g he_sub⟩
      have hap_gb : approxRel hV g (descSubgraph hV g b) := by
        refine ⟨hg, isAPG_descSubgraph hV hg.isDirectedGraph hb_g,
          fun c hc ↦ ?_, fun c'' hc'' ↦ ?_⟩
        · obtain ⟨c'', hc'', hiso_cc''⟩ := hfwd _ ((hX_mem _).mpr ⟨c, hc, rfl⟩)
          obtain ⟨e, he, hiso_ec''⟩ := hbis.1 c'' hc''
          obtain ⟨he_g, he_ne, hdesc_e⟩ := hchild_gb e he
          rw [hdesc_e] at hiso_ec''
          have hce := hq.2 c e (hch_nr c hc).1 (hch_nr c hc).2 he_g he_ne
            (hreg.of_isGraphIso (isGraphIso_trans hV (isGraphIso_symm hV hiso_cc'') hiso_ec''))
          subst hce; exact ⟨c, he, hdesc_e.symm⟩
        · obtain ⟨hc''_g, hc''_ne, hdesc_c''⟩ := hchild_gb c'' hc''
          obtain ⟨c', hc', hiso_c'⟩ := hbis.2 c'' hc''
          obtain ⟨d', hd', hiso_d'⟩ := hbwd c' hc'
          obtain ⟨c, hc, rfl⟩ := (hX_mem d').mp hd'
          rw [hdesc_c''] at hiso_c'
          have hcc'' := hq.2 c c'' (hch_nr c hc).1 (hch_nr c hc).2 hc''_g hc''_ne
            (hreg.of_isGraphIso (isGraphIso_trans hV (isGraphIso_symm hV hiso_d') hiso_c'))
          subst hcc''; exact ⟨c, hc, hdesc_c''.symm⟩
      exact hq.2 a b ha hane hb_g hb_ne
        (hreg.trans (hreg.symm hsim) (hreg.of_approxRel hap_gb)) ▸ hap_gb

private lemma condIII_imp_condII {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim)
    (h1 : SetPropCond1 hV sim) (h2 : SetPropCond2 hV sim) :
    HasSetPropertyCondII hV sim := by
  intro g hp hq_iso hchild
  by_cases hext : IsGraphSimExt hV sim g
  · exact Or.inl hext
  · right
    have hq_sim : IsQuasiSimExt hV sim g := ⟨hq_iso.1, fun a₁ a₂ ha₁ hne₁ ha₂ hne₂ hsim ↦
      by_contra fun hne ↦ h1 (descSubgraph hV g a₁) (descSubgraph hV g a₂)
        (hchild a₁ ha₁ hne₁) (hchild a₂ ha₂ hne₂)
        (fun hiso ↦ hne (hq_iso.2 a₁ a₂ ha₁ hne₁ ha₂ hne₂ hiso)) hsim⟩
    obtain ⟨a₁, a₂, ha₁, ha₂, hne, hsim⟩ : ∃ a₁ a₂ : V, a₁ ∈ₛ graphVert hV g ∧
        a₂ ∈ₛ graphVert hV g ∧ a₁ ≠ a₂ ∧ sim (descSubgraph hV g a₁) (descSubgraph hV g a₂) := by
      by_contra hno; push Not at hno
      exact hext ⟨hq_iso.1, fun a₁ a₂ ha₁ ha₂ hsim ↦
        by_contra fun hne ↦ hno a₁ a₂ ha₁ ha₂ hne hsim⟩
    obtain ⟨a, ha, hane, hsim_a⟩ : ∃ a : V, a ∈ₛ graphVert hV g ∧ a ≠ graphPoint hV g ∧
        sim g (descSubgraph hV g a) := by
      by_cases h1pt : a₁ = graphPoint hV g
      · subst h1pt; rw [descSubgraph_point hV hq_iso.1] at hsim; exact ⟨a₂, ha₂, hne.symm, hsim⟩
      · by_cases h2pt : a₂ = graphPoint hV g
        · subst h2pt; rw [descSubgraph_point hV hq_iso.1] at hsim
          exact ⟨a₁, ha₁, h1pt, hreg.symm hsim⟩
        · exact (hne (hq_sim.2 a₁ a₂ ha₁ h1pt ha₂ h2pt hsim)).elim
    exact ⟨a, ha, hane, h2 g a hp hq_sim ha hane hsim_a⟩

/-! #### Scott minimal-rank equivalence classes and graph construction for `(II) → (I)` -/

private def IsScottIsoClass (h S : V) : Prop :=
  IsAPG hV h ∧ IsWF hV S ∧ (∃ z : V, z ∈ₛ S) ∧
    ∀ x : V, x ∈ₛ S ↔ IsWF hV x ∧ IsGraphIso hV x h ∧
      ∀ y : V, IsWF hV y → IsGraphIso hV y h →
        ∃ rx ry : V, (IsWF hV x ∧ rx = wfRank hV x) ∧ (IsWF hV y ∧ ry = wfRank hV y) ∧
          (rx ∈ₛ ry ∨ rx = ry)

private lemma foDefOn_isScottIsoClass :
    FODefOn V (fun xs : Fin 2 → V ↦ IsScottIsoClass hV (xs 0) (xs 1)) := by
  have hCmp : FODefOn V (fun xs : Fin 4 → V ↦
      ∃ rx ry : V, (IsWF hV (xs 2) ∧ rx = wfRank hV (xs 2)) ∧
        (IsWF hV (xs 3) ∧ ry = wfRank hV (xs 3)) ∧ (rx ∈ₛ ry ∨ rx = ry)) :=
    (((UniformFODef.isWF_and_eq_wfRank 4 2).foDefOn V hV).and
      (((UniformFODef.isWF_and_eq_wfRank 5 3).foDefOn V hV).and
        ((FODefOn.of_mem 4 5).or (FODefOn.of_eq 4 5)))).ex.ex
  have hY : FODefOn V (fun xs : Fin 3 → V ↦
      ∀ y : V, IsWF hV y → IsGraphIso hV y (xs 0) →
        ∃ rx ry : V, (IsWF hV (xs 2) ∧ rx = wfRank hV (xs 2)) ∧
          (IsWF hV y ∧ ry = wfRank hV y) ∧ (rx ∈ₛ ry ∨ rx = ry)) :=
    (((UniformFODef.isWF 3).foDefOn V hV).imp
      (((UniformFODef.isGraphIso 3 0).foDefOn V hV).imp hCmp)).all
  exact ((UniformFODef.isAPG 0).foDefOn V hV).and (((UniformFODef.isWF 1).foDefOn V hV).and
    (((FODefOn.of_mem 2 1).ex).and ((FODefOn.of_mem 2 1).iff
      (((UniformFODef.isWF 2).foDefOn V hV).and
        (((UniformFODef.isGraphIso 2 0).foDefOn V hV).and hY))).all))

private lemma foDefOn_isScottIsoClass_at {n : ℕ} (h s : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ IsScottIsoClass hV (xs h) (xs s)) :=
  ((foDefOn_isScottIsoClass hV).relabel ![h, s]).congr fun _ ↦ by
    simp only [Function.comp_apply]; rfl

private lemma exists_isScottIsoClass {h : V} (hh : IsAPG hV h) :
    ∃ S : V, IsScottIsoClass hV h S := by
  obtain ⟨h', hw', _, hiso⟩ := exists_wf_iso_apg hV hh
  obtain ⟨S, hSwf, hSne, hS_iff⟩ := exists_scottMinRankSet_of_FODef hV
    ((UniformFODef.isGraphIso 1 0).foDefOn V hV) ![h] ⟨h', hw', isGraphIso_symm hV hiso⟩
  refine ⟨S, hh, hSwf, hSne, fun x ↦ (hS_iff x).trans
    (and_congr_right fun hx ↦ and_congr_right fun _ ↦
      forall₂_congr fun y hy ↦ imp_congr_right fun _ ↦
        ⟨fun hle ↦ ⟨wfRank hV x, wfRank hV y, ⟨hx, rfl⟩, ⟨hy, rfl⟩, hle⟩,
         fun ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, hle⟩ ↦ hle⟩)⟩

private lemma isScottIsoClass_uniq {h S₁ S₂ : V}
    (h1 : IsScottIsoClass hV h S₁) (h2 : IsScottIsoClass hV h S₂) : S₁ = S₂ :=
  ext_of_model hV fun x ↦ (h1.2.2.2 x).trans (h2.2.2.2 x).symm

private noncomputable def scottIsoClass (h : V) : V := by
  classical
  exact if hh : IsAPG hV h then Classical.choose (exists_isScottIsoClass hV hh) else emptySet hV

private lemma isScottIsoClass_scottIsoClass {h : V} (hh : IsAPG hV h) :
    IsScottIsoClass hV h (scottIsoClass hV h) := by
  classical
  rw [scottIsoClass]; split_ifs
  exact Classical.choose_spec (exists_isScottIsoClass hV hh)

private lemma scottIsoClass_eq_iff_isScottIsoClass {h S : V} (hh : IsAPG hV h) :
    S = scottIsoClass hV h ↔ IsScottIsoClass hV h S :=
  ⟨fun hS ↦ hS ▸ isScottIsoClass_scottIsoClass hV hh,
   fun hS ↦ isScottIsoClass_uniq hV hS (isScottIsoClass_scottIsoClass hV hh)⟩

private lemma scottIsoClass_eq_iff {h₁ h₂ : V} (hh₁ : IsAPG hV h₁) (hh₂ : IsAPG hV h₂) :
    scottIsoClass hV h₁ = scottIsoClass hV h₂ ↔ IsGraphIso hV h₁ h₂ := by
  have hs₁ := isScottIsoClass_scottIsoClass hV hh₁
  have hs₂ := isScottIsoClass_scottIsoClass hV hh₂
  refine ⟨fun heq ↦ let ⟨z, hz⟩ := hs₁.2.2.1; isGraphIso_trans hV (isGraphIso_symm hV
      ((hs₁.2.2.2 z).mp hz).2.1) ((hs₂.2.2.2 z).mp (heq ▸ hz)).2.1,
    fun hiso ↦ ext_of_model hV fun x ↦ ?_⟩
  have hiff : ∀ z : V, IsGraphIso hV z h₁ ↔ IsGraphIso hV z h₂ := fun z ↦
    ⟨fun h ↦ isGraphIso_trans hV h hiso, fun h ↦ isGraphIso_trans hV h (isGraphIso_symm hV hiso)⟩
  simp only [hs₁.2.2.2 x, hs₂.2.2.2 x, hiff]

private noncomputable def scottClosure (X : V) : V :=
  sUnionSet hV (FODefOn.imageSet hV ((UniformFODef.eq_descSubgraphSet 1 0).foDefOn V hV) ![] X
    fun _ _ _ _ h1 h2 ↦ Eq.trans h1 h2.symm)

private lemma setMem_scottClosure_iff {X h : V} :
    h ∈ₛ scottClosure hV X ↔
      ∃ g : V, g ∈ₛ X ∧ ∃ a : V, a ∈ₛ graphVert hV g ∧ h = descSubgraph hV g a := by
  rw [scottClosure, setMem_sUnionSet_iff]
  constructor
  · rintro ⟨S, hS, hhS⟩
    obtain ⟨g, hgX, hgS⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hS
    have hgS' : S = descSubgraphSet hV g := hgS
    exact ⟨g, hgX, (setMem_descSubgraphSet_iff hV).mp (hgS' ▸ hhS)⟩
  · rintro ⟨g, hgX, a, ha, rfl⟩
    exact ⟨descSubgraphSet hV g, (FODefOn.setMem_imageSet_iff (hV := hV)).mpr ⟨g, hgX, rfl⟩,
      (setMem_descSubgraphSet_iff hV).mpr ⟨a, ha, rfl⟩⟩

private lemma scottClosure_isGraphSimExt {sim : V → V → Prop} {X : V}
    (hXext : ∀ g : V, g ∈ₛ X → IsGraphSimExt hV sim g) {h : V}
    (hh : h ∈ₛ scottClosure hV X) : IsGraphSimExt hV sim h :=
  let ⟨g, hgX, _, ha, heq⟩ := (setMem_scottClosure_iff hV).mp hh
  heq ▸ isGraphSimExt_descSubgraph hV (hXext g hgX) ha

private lemma scottClosure_isAPG {X : V} (hX_apg : ∀ g : V, g ∈ₛ X → IsAPG hV g) {h : V}
    (hh : h ∈ₛ scottClosure hV X) : IsAPG hV h :=
  let ⟨g, hgX, _, hb, heq⟩ := (setMem_scottClosure_iff hV).mp hh
  heq ▸ isAPG_descSubgraph hV (hX_apg g hgX).isDirectedGraph hb

private lemma subset_scottClosure {X g : V} (hg_apg : IsAPG hV g) (hgX : g ∈ₛ X) :
    g ∈ₛ scottClosure hV X :=
  (setMem_scottClosure_iff hV).mpr
    ⟨g, hgX, graphPoint hV g, hg_apg.point_mem, (descSubgraph_point hV hg_apg).symm⟩

private lemma scottClosure_closed {X : V} (hX_apg : ∀ g : V, g ∈ₛ X → IsAPG hV g) {h c : V}
    (hh : h ∈ₛ scottClosure hV X) (hc : c ∈ₛ graphVert hV h) :
    descSubgraph hV h c ∈ₛ scottClosure hV X := by
  obtain ⟨g, hgX, b, hb, rfl⟩ := (setMem_scottClosure_iff hV).mp hh
  rw [descSubgraph_descSubgraph hV (hX_apg g hgX).isDirectedGraph hb hc]
  exact (setMem_scottClosure_iff hV).mpr
    ⟨g, hgX, c, ((setMem_graphVert_descSubgraph_iff hV).mp hc).1, rfl⟩

private noncomputable def scottVertBase (D : V) : V :=
  FODefOn.imageSet hV (foDefOn_isScottIsoClass hV) ![] D
    fun _ _ _ _ h1 h2 ↦ isScottIsoClass_uniq hV h1 h2

private lemma setMem_scottVertBase_iff {D v : V} (hD_apg : ∀ h : V, h ∈ₛ D → IsAPG hV h) :
    v ∈ₛ scottVertBase hV D ↔ ∃ h : V, h ∈ₛ D ∧ v = scottIsoClass hV h := by
  rw [scottVertBase, FODefOn.setMem_imageSet_iff]
  exact exists_congr fun h ↦ and_congr_right fun hhD ↦
    (scottIsoClass_eq_iff_isScottIsoClass hV (hD_apg h hhD)).symm

private def ScottEdgeRel (p₁ X D uv : V) : Prop :=
  ∃ u v : V, uv = kuratowskiPair hV u v ∧
    ((u = p₁ ∧ ∃ g : V, g ∈ₛ X ∧ IsScottIsoClass hV g v) ∨
      (∃ h : V, h ∈ₛ D ∧ IsScottIsoClass hV h u ∧
        ∃ c : V, c ∈ₛ graphChildren hV h (graphPoint hV h) ∧
          IsScottIsoClass hV (descSubgraph hV h c) v))

private lemma foDefOn_scottEdgeRel :
    FODefOn V (fun xs : Fin 4 → V ↦ ScottEdgeRel hV (xs 0) (xs 1) (xs 2) (xs 3)) := by
  have h1 := (FODefOn.of_eq (4 : Fin 6) 0).and
    (((FODefOn.of_mem (6 : Fin 7) 1).and (foDefOn_isScottIsoClass_at hV 6 5)).ex)
  have hChBody := ((UniformFODef.eq_graphPoint (8 : Fin 11) 6).foDefOn V hV).and
    ((foDefOn_eq_graphChildren hV (9 : Fin 11) 6 8).and
      ((FODefOn.of_mem (7 : Fin 11) 9).and
        (((UniformFODef.eq_descSubgraph (10 : Fin 11) 6 7).foDefOn V hV).and
          (foDefOn_isScottIsoClass_at hV 10 5))))
  have h2 := ((FODefOn.of_mem (6 : Fin 7) 2).and
    ((foDefOn_isScottIsoClass_at hV 6 4).and hChBody.ex.ex.ex.ex)).ex
  refine (((FODefOn.eq_kuratowskiPair hV 3 4 5).and (h1.or h2)).ex.ex).congr fun xs ↦ ⟨?_, ?_⟩
  · rintro ⟨u, v, heq, hbody⟩
    refine ⟨u, v, heq, hbody.imp id fun ⟨h, hhD, huh, c, pg, cg, d, hpg, hcg, hc, hd, hvd⟩ ↦ ?_⟩
    rw [show pg = graphPoint hV h from hpg] at hcg
    rw [show cg = graphChildren hV h (graphPoint hV h) from hcg] at hc
    rw [show d = descSubgraph hV h c from hd] at hvd; exact ⟨h, hhD, huh, c, hc, hvd⟩
  · rintro ⟨u, v, heq, hbody⟩
    exact ⟨u, v, heq, hbody.imp id fun ⟨h, hhD, huh, c, hc, hvd⟩ ↦
      ⟨h, hhD, huh, c, _, _, _, rfl, rfl, hc, rfl, hvd⟩⟩

private noncomputable def scottEdgeSet (X D : V) : V :=
  let V₀ := scottVertBase hV D; let p₁ := freshElem hV V₀; let V₁ := insertSet hV p₁ V₀
  FODefOn.sepSet hV (foDefOn_scottEdgeRel hV) ![p₁, X, D] (cartProd hV V₁ V₁)

private lemma scottEdgeSet_isRelOn (X D : V) :
    IsRelOn hV (scottEdgeSet hV X D) (insertSet hV (freshElem hV (scottVertBase hV D))
      (scottVertBase hV D)) :=
  (isRelOn_iff hV).mpr fun _ hp ↦ by
    dsimp only [scottEdgeSet] at hp
    exact (setMem_cartProd_iff hV).mp ((FODefOn.setMem_sepSet_iff).mp hp).1

private lemma kuratowskiPair_mem_scottEdgeSet_iff {X : V}
    (hX_apg : ∀ g : V, g ∈ₛ X → IsAPG hV g) {u v : V} :
    kuratowskiPair hV u v ∈ₛ scottEdgeSet hV X (scottClosure hV X) ↔
      (u = freshElem hV (scottVertBase hV (scottClosure hV X)) ∧
          ∃ g : V, g ∈ₛ X ∧ v = scottIsoClass hV g) ∨
        (∃ h : V, h ∈ₛ scottClosure hV X ∧ u = scottIsoClass hV h ∧
          ∃ c : V, c ∈ₛ graphChildren hV h (graphPoint hV h) ∧
            v = scottIsoClass hV (descSubgraph hV h c)) := by
  let D := scottClosure hV X
  have hD_apg : ∀ h : V, h ∈ₛ D → IsAPG hV h := fun _ hh ↦ scottClosure_isAPG hV hX_apg hh
  have hD_closed : ∀ h c : V, h ∈ₛ D → c ∈ₛ graphVert hV h → descSubgraph hV h c ∈ₛ D :=
    fun _ _ hh hc ↦ scottClosure_closed hV hX_apg hh hc
  dsimp only [scottEdgeSet]; rw [FODefOn.setMem_sepSet_iff, setMem_cartProd_iff]
  refine ⟨fun ⟨_, u', v', heq, hbody⟩ ↦ ?_, fun hbody ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
    rcases hbody with ⟨hu_eq, g, hgX, hvg⟩ | ⟨h, hhD, huh, c, hc, hvd⟩
    · exact Or.inl ⟨hu_eq, g, hgX,
        (scottIsoClass_eq_iff_isScottIsoClass hV (hX_apg g hgX)).mpr hvg⟩
    · exact Or.inr ⟨h, hhD, (scottIsoClass_eq_iff_isScottIsoClass hV (hD_apg h hhD)).mpr huh,
        c, hc, (scottIsoClass_eq_iff_isScottIsoClass hV
          (hD_apg _ (hD_closed h c hhD ((setMem_graphChildren_iff hV).mp hc).1))).mpr hvd⟩
  · have hV₀ : ∀ {v : V}, v ∈ₛ scottVertBase hV D ↔ ∃ h : V, h ∈ₛ D ∧ v = scottIsoClass hV h :=
      setMem_scottVertBase_iff hV hD_apg
    rcases hbody with ⟨rfl, g, hgX, rfl⟩ | ⟨h, hhD, rfl, c, hc, rfl⟩
    · exact ⟨⟨_, _, (setMem_insertSet_iff hV).mpr (Or.inl rfl), (setMem_insertSet_iff hV).mpr
          (Or.inr (hV₀.mpr ⟨g, subset_scottClosure hV (hX_apg g hgX) hgX, rfl⟩)), rfl⟩,
        _, _, rfl, Or.inl ⟨rfl, g, hgX, isScottIsoClass_scottIsoClass hV (hX_apg g hgX)⟩⟩
    · have hc_mem := hD_closed h c hhD ((setMem_graphChildren_iff hV).mp hc).1
      exact ⟨⟨_, _, (setMem_insertSet_iff hV).mpr (Or.inr (hV₀.mpr ⟨h, hhD, rfl⟩)),
          (setMem_insertSet_iff hV).mpr (Or.inr (hV₀.mpr ⟨_, hc_mem, rfl⟩)), rfl⟩,
        _, _, rfl, Or.inr ⟨h, hhD, isScottIsoClass_scottIsoClass hV (hD_apg h hhD), c, hc,
          isScottIsoClass_scottIsoClass hV (hD_apg _ hc_mem)⟩⟩

private noncomputable def scottRootGraph (X : V) : V :=
  let D := scottClosure hV X; let V₀ := scottVertBase hV D; let p₁ := freshElem hV V₀
  mkGraph hV (insertSet hV p₁ V₀) (scottEdgeSet hV X D) p₁

private lemma exists_scott_desc_map {X h A v : V}
    (hX_apg : ∀ g : V, g ∈ₛ X → IsAPG hV g) (hhD : h ∈ₛ scottClosure hV X)
    (hvMap : IsMapInto hV v A (graphVert hV h)) :
    ∃ w : V, IsMapInto hV w A (graphVert hV (scottRootGraph hV X)) ∧
      ∀ k : V, k ∈ₛ A →
        fnApp hV w k = scottIsoClass hV (descSubgraph hV h (fnApp hV v k)) := by
  have hD_apg : ∀ k : V, k ∈ₛ scottClosure hV X → IsAPG hV k :=
    fun _ hk ↦ scottClosure_isAPG hV hX_apg hk
  let P_w : (Fin 4 → V) → Prop := fun xs ↦
    ∃ y d s : V, kuratowskiPair hV (xs 2) y ∈ₛ xs 0 ∧
      d = descSubgraph hV (xs 1) y ∧ IsScottIsoClass hV d s ∧ xs 3 = kuratowskiPair hV (xs 2) s
  have hP_w : FODefOn V P_w :=
    ((FODefOn.mem_kuratowskiPair hV 0 2 4).and
      (((UniformFODef.eq_descSubgraph 5 1 4).foDefOn V hV).and
        ((foDefOn_isScottIsoClass_at hV 5 6).and (FODefOn.eq_kuratowskiPair hV 3 2 6)))).ex.ex.ex
  let w := FODefOn.imageSet hV hP_w ![v, h] A fun k _ p₁ p₂ ⟨y₁, d₁, s₁, hk₁, hd₁, hs₁, hp₁⟩
      ⟨y₂, d₂, s₂, hk₂, hd₂, hs₂, hp₂⟩ ↦ by
    have hy := (isMapInto_isFn hV hvMap).2 k y₁ y₂ hk₁ hk₂; subst hy
    have hd : d₁ = d₂ := Eq.trans hd₁ hd₂.symm; subst hd
    rw [isScottIsoClass_uniq hV hs₁ hs₂] at hp₁; exact Eq.trans hp₁ hp₂.symm
  have hw_mem : ∀ k s : V, kuratowskiPair hV k s ∈ₛ w ↔
      k ∈ₛ A ∧ s = scottIsoClass hV (descSubgraph hV h (fnApp hV v k)) := by
    intro k s; dsimp only [w]; rw [FODefOn.setMem_imageSet_iff]
    constructor
    · rintro ⟨k', hk', y, d, s', hk'y, hd, hs, hp⟩
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp hp
      have hy := (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hk'y).symm; subst hy
      have hd' : d = descSubgraph hV h (fnApp hV v k) := hd; subst hd'
      exact ⟨hk', (scottIsoClass_eq_iff_isScottIsoClass hV (hD_apg _
        (scottClosure_closed hV hX_apg hhD (fnApp_mem_of_isMapInto hV hvMap hk').2))).mpr hs⟩
    · rintro ⟨hk, rfl⟩
      have hvk := fnApp_mem_of_isMapInto hV hvMap hk
      exact ⟨k, hk, _, _, _, hvk.1, rfl, isScottIsoClass_scottIsoClass hV
        (hD_apg _ (scottClosure_closed hV hX_apg hhD hvk.2)), rfl⟩
  have hw_map : IsMapInto hV w A (graphVert hV (scottRootGraph hV X)) := by
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun k hk ↦
      ⟨_, (hw_mem k _).mpr ⟨hk, rfl⟩, fun s hs ↦ ((hw_mem k s).mp hs).2⟩⟩
    dsimp only [w] at hp
    obtain ⟨k, _, _, _, s, _, _, _, hp_eq⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hp
    have hp' : p = kuratowskiPair hV k s := hp_eq
    obtain ⟨hk, hs⟩ := (hw_mem k s).mp (hp' ▸ hp)
    refine ⟨k, s, hk, ?_, hp'⟩
    dsimp only [scottRootGraph]; rw [graphVert_mkGraph, setMem_insertSet_iff, hs]
    exact Or.inr ((setMem_scottVertBase_iff hV hD_apg).mpr
      ⟨_, scottClosure_closed hV hX_apg hhD (fnApp_mem_of_isMapInto hV hvMap hk).2, rfl⟩)
  exact ⟨w, hw_map, fun k hk ↦
    fnApp_eq_of_mem hV (isMapInto_isFn hV hw_map) ((hw_mem k _).mpr ⟨hk, rfl⟩)⟩

private lemma scottRootGraph_reach_sub {X h a : V}
    (hX_apg : ∀ g : V, g ∈ₛ X → IsAPG hV g)
    (hhD : h ∈ₛ scottClosure hV X) (ha : a ∈ₛ graphVert hV h) :
    ReachableInGraph hV (scottRootGraph hV X) (scottIsoClass hV h)
      (scottIsoClass hV (descSubgraph hV h a)) := by
  have hh_apg := scottClosure_isAPG hV hX_apg hhD
  obtain ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩ := hh_apg.reachable ha
  obtain ⟨w, hw_map, hw_app⟩ := exists_scott_desc_map hV hX_apg hhD hvMap
  refine ⟨n, w, hn, hw_map,
    by rw [hw_app _ (omegaSet_zero_mem_succ hV hn), hv0, descSubgraph_point hV hh_apg],
    by rw [hw_app n ((setMem_succSet_iff hV).mpr (Or.inr rfl)), hvn], fun k hk ↦ ?_⟩
  have hk_s : k ∈ₛ succSet hV n := (setMem_succSet_iff hV).mpr (Or.inl hk)
  have hsk_s : succSet hV k ∈ₛ succSet hV n :=
    (setMem_succSet_iff hV).mpr (omegaSet_succ_mem_or_eq hV hn hk)
  rw [hw_app k hk_s, hw_app (succSet hV k) hsk_s]
  dsimp only [scottRootGraph]
  rw [graphEdge_mkGraph, kuratowskiPair_mem_scottEdgeSet_iff hV hX_apg]
  have hvk_v := (fnApp_mem_of_isMapInto hV hvMap hk_s).2
  have hvsk_v := (fnApp_mem_of_isMapInto hV hvMap hsk_s).2
  refine Or.inr ⟨_, scottClosure_closed hV hX_apg hhD hvk_v, rfl, fnApp hV v (succSet hV k),
    (mem_graphChildren_descSubgraph_iff hV hvk_v).mpr ⟨hvsk_v, hvEdge k hk⟩, ?_⟩
  rw [descSubgraph_child_eq hV hh_apg.isDirectedGraph hvk_v hvsk_v (hvEdge k hk)]

private lemma isAPG_scottRootGraph {X : V} (hX_apg : ∀ g : V, g ∈ₛ X → IsAPG hV g) :
    IsAPG hV (scottRootGraph hV X) := by
  let D := scottClosure hV X; let V₀ := scottVertBase hV D; let p₁ := freshElem hV V₀
  have hD_apg : ∀ k : V, k ∈ₛ D → IsAPG hV k := fun _ hk ↦ scottClosure_isAPG hV hX_apg hk
  dsimp only [scottRootGraph]
  refine isAPG_mkGraph hV (scottEdgeSet_isRelOn hV X D)
    ((setMem_insertSet_iff hV).mpr (Or.inl rfl)) fun v hv ↦ ?_
  have hp₁_v : p₁ ∈ₛ graphVert hV (mkGraph hV (insertSet hV p₁ V₀) (scottEdgeSet hV X D) p₁) := by
    rw [graphVert_mkGraph, setMem_insertSet_iff]; exact Or.inl rfl
  rcases (setMem_insertSet_iff hV).mp hv with rfl | hv₀
  · exact reachableInGraph_self hV hp₁_v
  · obtain ⟨k, hkD, rfl⟩ := (setMem_scottVertBase_iff hV hD_apg).mp hv₀
    obtain ⟨g₀, hg₀, a, ha, rfl⟩ := (setMem_scottClosure_iff hV).mp hkD
    have hg₀D := subset_scottClosure hV (hX_apg g₀ hg₀) hg₀
    exact reachableInGraph_trans hV (reachableInGraph_of_edge hV hp₁_v (by
        rw [graphVert_mkGraph, setMem_insertSet_iff]
        exact Or.inr ((setMem_scottVertBase_iff hV hD_apg).mpr ⟨g₀, hg₀D, rfl⟩)) (by
        rw [graphEdge_mkGraph, kuratowskiPair_mem_scottEdgeSet_iff hV hX_apg]
        exact Or.inl ⟨rfl, g₀, hg₀, rfl⟩))
      (scottRootGraph_reach_sub hV hX_apg hg₀D ha)

private lemma scottRootGraph_edge_nonroot {X k w : V}
    (hX_apg : ∀ g : V, g ∈ₛ X → IsAPG hV g) (hkD : k ∈ₛ scottClosure hV X) :
    kuratowskiPair hV (scottIsoClass hV k) w ∈ₛ graphEdge hV (scottRootGraph hV X) ↔
      ∃ c : V, c ∈ₛ graphChildren hV k (graphPoint hV k) ∧
        w = scottIsoClass hV (descSubgraph hV k c) := by
  let D := scottClosure hV X
  have hD_apg : ∀ m : V, m ∈ₛ D → IsAPG hV m := fun _ hm ↦ scottClosure_isAPG hV hX_apg hm
  dsimp only [scottRootGraph]
  rw [graphEdge_mkGraph, kuratowskiPair_mem_scottEdgeSet_iff hV hX_apg]
  refine ⟨?_, fun ⟨c, hc, heq⟩ ↦ Or.inr ⟨k, hkD, rfl, c, hc, heq⟩⟩
  rintro (⟨hp_eq, -⟩ | ⟨k', hk'D, heq, c', hc', rfl⟩)
  · exact (freshElem_not_setMem hV (scottVertBase hV D)
      (hp_eq ▸ (setMem_scottVertBase_iff hV hD_apg).mpr ⟨k, hkD, rfl⟩)).elim
  · obtain ⟨c, hc, hiso_c⟩ := ((isBisimGraphRel_isGraphIso hV).2 _ _
      ((scottIsoClass_eq_iff hV (hD_apg k hkD) (hD_apg k' hk'D)).mp heq)).2 c' hc'
    exact ⟨c, hc, ((scottIsoClass_eq_iff hV
      (hD_apg _ (scottClosure_closed hV hX_apg hkD ((setMem_graphChildren_iff hV).mp hc).1))
      (hD_apg _ (scottClosure_closed hV hX_apg hk'D
        ((setMem_graphChildren_iff hV).mp hc').1))).mpr hiso_c).symm⟩

private lemma scottRootGraph_descIso {sim : V → V → Prop} {X h : V}
    (hreg : IsRegularGraphRel hV sim) (hXext : ∀ g : V, g ∈ₛ X → IsGraphSimExt hV sim g)
    (hhD : h ∈ₛ scottClosure hV X) :
    IsGraphIso hV (descSubgraph hV (scottRootGraph hV X) (scottIsoClass hV h)) h := by
  let D := scottClosure hV X; let g₁ := scottRootGraph hV X; let s_h := scottIsoClass hV h
  have hX_apg : ∀ g : V, g ∈ₛ X → IsAPG hV g := fun g hg ↦ (hXext g hg).isAPG
  have hD_apg : ∀ k : V, k ∈ₛ D → IsAPG hV k := fun _ hk ↦ scottClosure_isAPG hV hX_apg hk
  have hh_ext := scottClosure_isGraphSimExt hV hXext hhD; have hh_apg := hh_ext.isAPG
  have hs_v : s_h ∈ₛ graphVert hV g₁ := by
    dsimp only [g₁, scottRootGraph]; rw [graphVert_mkGraph, setMem_insertSet_iff]
    exact Or.inr ((setMem_scottVertBase_iff hV hD_apg).mpr ⟨h, hhD, rfl⟩)
  have hvert_sub : ∀ v : V, v ∈ₛ graphVert hV (descSubgraph hV g₁ s_h) ↔
      ∃ a : V, a ∈ₛ graphVert hV h ∧ v = scottIsoClass hV (descSubgraph hV h a) := by
    intro v
    refine ⟨fun hv ↦ ?_, fun ⟨a, ha, heq⟩ ↦ heq ▸ (setMem_graphVert_descSubgraph_iff hV).mpr
      ⟨by dsimp only [g₁, scottRootGraph]; rw [graphVert_mkGraph, setMem_insertSet_iff]
          exact Or.inr ((setMem_scottVertBase_iff hV hD_apg).mpr
            ⟨_, scottClosure_closed hV hX_apg hhD ha, rfl⟩),
        scottRootGraph_reach_sub hV hX_apg hhD ha⟩⟩
    obtain ⟨_, n, w, hn, hwMap, hw0, hwn, hwEdge⟩ := (setMem_graphVert_descSubgraph_iff hV).mp hv
    let ps : Fin 4 → V := ![h, succSet hV n, w, graphVert hV h]
    let P_r : (Fin 5 → V) → Prop := fun xs ↦
      xs 4 ∈ₛ xs 1 → ∃ y a d : V, kuratowskiPair hV (xs 4) y ∈ₛ xs 2 ∧
        a ∈ₛ xs 3 ∧ d = descSubgraph hV (xs 0) a ∧ IsScottIsoClass hV d y
    have hP_r : FODefOn V P_r :=
      (FODefOn.of_mem 4 1).imp (((FODefOn.mem_kuratowskiPair hV 2 4 5).and
        ((FODefOn.of_mem 6 3).and (((UniformFODef.eq_descSubgraph 7 0 6).foDefOn V hV).and
          (foDefOn_isScottIsoClass_at hV 7 5)))).ex.ex.ex)
    have h0 : P_r (Fin.snoc ps (emptySet hV)) := fun _ ↦
      ⟨fnApp hV w (emptySet hV), graphPoint hV h, h,
        (fnApp_mem_of_isMapInto hV hwMap (omegaSet_zero_mem_succ hV hn)).1,
        hh_apg.point_mem, (descSubgraph_point hV hh_apg).symm,
        hw0 ▸ isScottIsoClass_scottIsoClass hV hh_apg⟩
    have hstep : ∀ k : V, k ∈ₛ omegaSet hV →
        P_r (Fin.snoc ps k) → P_r (Fin.snoc ps (succSet hV k)) := by
      intro k _ ih hsk_in
      have hkn : k ∈ₛ n := omegaSet_mem_of_succ_mem_succ hV hn hsk_in
      obtain ⟨y, a, d, hky, ha, hd, hsc⟩ := ih ((setMem_succSet_iff hV).mpr (Or.inl hkn))
      have ha' : a ∈ₛ graphVert hV h := ha; have hd' : d = descSubgraph hV h a := hd; subst hd'
      have ha_closed := scottClosure_closed hV hX_apg hhD ha'
      have hed := hwEdge k hkn
      rw [show fnApp hV w k = y from fnApp_eq_of_mem hV (isMapInto_isFn hV hwMap) hky,
        (scottIsoClass_eq_iff_isScottIsoClass hV (hD_apg _ ha_closed)).mpr hsc] at hed
      obtain ⟨c, hc, hsk_eq⟩ := (scottRootGraph_edge_nonroot hV hX_apg ha_closed).mp hed
      obtain ⟨hc_v, hed_ac⟩ := (mem_graphChildren_descSubgraph_iff hV ha').mp hc
      rw [descSubgraph_child_eq hV hh_apg.isDirectedGraph ha' hc_v hed_ac] at hsk_eq
      exact ⟨_, c, _, (fnApp_mem_of_isMapInto hV hwMap hsk_in).1, hc_v, rfl,
        hsk_eq ▸ isScottIsoClass_scottIsoClass hV
          (hD_apg _ (scottClosure_closed hV hX_apg hhD hc_v))⟩
    obtain ⟨y, a, d, hny, ha, hd, hsc⟩ := omegaSet_induction hV hP_r ps h0 hstep n hn
      ((setMem_succSet_iff hV).mpr (Or.inr rfl))
    have hd' : d = descSubgraph hV h a := hd; subst hd'
    exact ⟨a, ha, ((fnApp_eq_of_mem hV (isMapInto_isFn hV hwMap) hny).symm.trans hwn) ▸
      (scottIsoClass_eq_iff_isScottIsoClass hV
        (hD_apg _ (scottClosure_closed hV hX_apg hhD ha))).mpr hsc⟩
  obtain ⟨f, hf_map₀, hf_app₀⟩ :=
    exists_scott_desc_map hV hX_apg hhD (idFn_isBijInto hV (graphVert hV h)).isMapInto
  have hf_app : ∀ {a : V}, a ∈ₛ graphVert hV h →
      fnApp hV f a = scottIsoClass hV (descSubgraph hV h a) := fun ha ↦ by
    rw [hf_app₀ _ ha, fnApp_idFn hV ha]
  have hf_map : IsMapInto hV f (graphVert hV h) (graphVert hV (descSubgraph hV g₁ s_h)) := by
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, ((isMapInto_iff hV).mp hf_map₀).2⟩
    obtain ⟨a, s, ha, _, rfl⟩ := ((isMapInto_iff hV).mp hf_map₀).1 p hp
    exact ⟨a, s, ha, (hvert_sub s).mpr ⟨a, ha,
      (fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map₀) hp).symm.trans (hf_app ha)⟩, rfl⟩
  have hf_bij : IsBijInto hV f (graphVert hV h) (graphVert hV (descSubgraph hV g₁ s_h)) :=
    (isBijInto_iff_fnApp hV).mpr ⟨hf_map, fun a₁ a₂ ha₁ ha₂ heq ↦
      hh_ext.2 a₁ a₂ ha₁ ha₂ (hreg.of_isGraphIso ((scottIsoClass_eq_iff hV
        (hD_apg _ (scottClosure_closed hV hX_apg hhD ha₁))
        (hD_apg _ (scottClosure_closed hV hX_apg hhD ha₂))).mp
          (by rw [← hf_app ha₁, ← hf_app ha₂, heq]))),
      fun v hv ↦ let ⟨a, ha, h⟩ := (hvert_sub v).mp hv; ⟨a, ha, h ▸ hf_app ha⟩⟩
  refine isGraphIso_symm hV ⟨hh_apg, isAPG_descSubgraph hV
    (isAPG_scottRootGraph hV hX_apg).isDirectedGraph hs_v, f, hf_bij,
    by rw [hf_app hh_apg.point_mem, descSubgraph_point hV hh_apg, graphPoint_descSubgraph],
    fun a b ha hb ↦ ?_⟩
  rw [hf_app ha, hf_app hb, kuratowskiPair_mem_graphEdge_descSubgraph_iff]
  have hedge_a : ∀ {w : V}, kuratowskiPair hV (scottIsoClass hV (descSubgraph hV h a)) w ∈ₛ
      graphEdge hV g₁ ↔ ∃ c : V,
        c ∈ₛ graphChildren hV (descSubgraph hV h a) (graphPoint hV (descSubgraph hV h a)) ∧
        w = scottIsoClass hV (descSubgraph hV (descSubgraph hV h a) c) :=
    fun {w} ↦ scottRootGraph_edge_nonroot hV hX_apg (scottClosure_closed hV hX_apg hhD ha)
  refine ⟨fun hed ↦ ⟨hedge_a.mpr ⟨b, (mem_graphChildren_descSubgraph_iff hV ha).mpr ⟨hb, hed⟩,
      by rw [descSubgraph_child_eq hV hh_apg.isDirectedGraph ha hb hed]⟩,
    (hvert_sub _).mpr ⟨a, ha, rfl⟩, (hvert_sub _).mpr ⟨b, hb, rfl⟩⟩, fun ⟨hed, _, _⟩ ↦ ?_⟩
  obtain ⟨c, hc, hce⟩ := hedge_a.mp hed
  obtain ⟨hc_v, hed_ac⟩ := (mem_graphChildren_descSubgraph_iff hV ha).mp hc
  rw [descSubgraph_child_eq hV hh_apg.isDirectedGraph ha hc_v hed_ac] at hce
  rwa [hh_ext.2 b c hb hc_v (hreg.of_isGraphIso ((scottIsoClass_eq_iff hV
    (hD_apg _ (scottClosure_closed hV hX_apg hhD hb))
    (hD_apg _ (scottClosure_closed hV hX_apg hhD hc_v))).mp hce))]

private lemma condII_imp_condI {sim : V → V → Prop}
    (hreg : IsRegularGraphRel hV sim) (hcondII : HasSetPropertyCondII hV sim) :
    HasSetProperty hV sim := by
  intro X hXext _
  let D := scottClosure hV X; let V₀ := scottVertBase hV D; let g₁ := scottRootGraph hV X
  have hp₁_not : ¬ (freshElem hV (scottVertBase hV (scottClosure hV X)) ∈ₛ V₀) :=
    freshElem_not_setMem hV V₀
  have hX_apg : ∀ g : V, g ∈ₛ X → IsAPG hV g := fun g hg ↦ (hXext g hg).isAPG
  have hD_apg : ∀ h : V, h ∈ₛ D → IsAPG hV h := fun _ hh ↦ scottClosure_isAPG hV hX_apg hh
  have hV₀_mem : ∀ {v : V}, v ∈ₛ V₀ ↔ ∃ h : V, h ∈ₛ D ∧ v = scottIsoClass hV h :=
    setMem_scottVertBase_iff hV hD_apg
  have hiso_desc : ∀ {h : V}, h ∈ₛ D →
      IsGraphIso hV (descSubgraph hV g₁ (scottIsoClass hV h)) h := fun hhD ↦
    scottRootGraph_descIso hV hreg hXext hhD
  have hnr : ∀ {v : V}, v ∈ₛ graphVert hV g₁ → v ≠ graphPoint hV g₁ →
      ∃ h : V, h ∈ₛ D ∧ v = scottIsoClass hV h := fun {v} hv hvne ↦ by
    dsimp only [g₁, scottRootGraph] at hv hvne
    rw [graphVert_mkGraph, setMem_insertSet_iff] at hv; rw [graphPoint_mkGraph] at hvne
    exact hV₀_mem.mp (hv.resolve_left hvne)
  have hpp₁ : HasParentlessPoint hV g₁ := by
    rw [hasParentlessPoint_iff, hasParent_iff]; rintro ⟨_, -, hed⟩
    dsimp only [g₁, scottRootGraph] at hed
    rw [graphPoint_mkGraph, graphEdge_mkGraph, kuratowskiPair_mem_scottEdgeSet_iff hV hX_apg]
      at hed
    exact hp₁_not (hed.elim
      (fun ⟨_, g, hgX, hp_eq⟩ ↦ hp_eq ▸ hV₀_mem.mpr
        ⟨g, subset_scottClosure hV (hX_apg g hgX) hgX, rfl⟩)
      fun ⟨h, hhD, _, c, hc, hp_eq⟩ ↦ hp_eq ▸ hV₀_mem.mpr ⟨descSubgraph hV h c,
        scottClosure_closed hV hX_apg hhD ((setMem_graphChildren_iff hV).mp hc).1, rfl⟩)
  have hq₁_iso : IsQuasiSimExt hV (IsGraphIso hV) g₁ :=
    ⟨isAPG_scottRootGraph hV hX_apg, fun v₁ v₂ hv₁ h1 hv₂ h2 hiso ↦ by
      obtain ⟨h₁, hh₁, rfl⟩ := hnr hv₁ h1; obtain ⟨h₂, hh₂, rfl⟩ := hnr hv₂ h2
      exact (scottIsoClass_eq_iff hV (hD_apg h₁ hh₁) (hD_apg h₂ hh₂)).mpr
        (isGraphIso_trans hV (isGraphIso_symm hV (hiso_desc hh₁))
          (isGraphIso_trans hV hiso (hiso_desc hh₂)))⟩
  have hchild₁ : ∀ v : V, v ∈ₛ graphVert hV g₁ → v ≠ graphPoint hV g₁ →
      IsGraphSimExt hV sim (descSubgraph hV g₁ v) := fun v hv hvne ↦
    let ⟨h, hhD, heq⟩ := hnr hv hvne
    heq ▸ isGraphSimExt_of_isGraphIso hV hreg (hiso_desc hhD)
      (scottClosure_isGraphSimExt hV hXext hhD)
  have hch₁_mem : ∀ w : V, w ∈ₛ graphChildren hV g₁ (graphPoint hV g₁) ↔
      ∃ g₀ : V, g₀ ∈ₛ X ∧ w = scottIsoClass hV g₀ := fun w ↦ by
    dsimp only [g₁, scottRootGraph]
    rw [setMem_graphChildren_iff, graphVert_mkGraph, graphPoint_mkGraph, graphEdge_mkGraph,
      setMem_insertSet_iff, kuratowskiPair_mem_scottEdgeSet_iff hV hX_apg]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, g₀, hg₀, e⟩ ↦ ⟨g₀, hg₀, e⟩)
        fun ⟨h, hhD, e, _⟩ ↦ (hp₁_not (e ▸ hV₀_mem.mpr ⟨h, hhD, rfl⟩)).elim,
      fun ⟨g₀, hg₀, h⟩ ↦ ⟨Or.inr (hV₀_mem.mpr
        ⟨g₀, subset_scottClosure hV (hX_apg g₀ hg₀) hg₀, h⟩), Or.inl ⟨rfl, g₀, hg₀, h⟩⟩⟩
  rcases hcondII g₁ hpp₁ hq₁_iso hchild₁ with hext₁ | ⟨v, hv, hvne, hap⟩
  · exact ⟨g₁, hext₁,
      fun g₀ hg₀ ↦ ⟨_, (hch₁_mem _).mpr ⟨g₀, hg₀, rfl⟩,
        hiso_desc (subset_scottClosure hV (hX_apg g₀ hg₀) hg₀)⟩,
      fun a ha ↦ let ⟨g₀, hg₀, h⟩ := (hch₁_mem a).mp ha
        ⟨g₀, hg₀, h ▸ hiso_desc (subset_scottClosure hV (hX_apg g₀ hg₀) hg₀)⟩⟩
  · exact ⟨descSubgraph hV g₁ v, hchild₁ v hv hvne,
      fun g₀ hg₀ ↦ let ⟨a, ha, heq⟩ := hap.2.2.1 _ ((hch₁_mem _).mpr ⟨g₀, hg₀, rfl⟩)
        ⟨a, ha, heq ▸ hiso_desc (subset_scottClosure hV (hX_apg g₀ hg₀) hg₀)⟩,
      fun a ha ↦ let ⟨w, hw, heq⟩ := hap.2.2.2 a ha; let ⟨g₀, hg₀, h⟩ := (hch₁_mem w).mp hw
        ⟨g₀, hg₀, heq ▸ h ▸ hiso_desc (subset_scottClosure hV (hX_apg g₀ hg₀) hg₀)⟩⟩

/-- **Theorem 3 (I ↔ II)**: for a regular graph relation `sim`, `sim` has the set property if
and only if condition (II) holds. -/
theorem hasSetProperty_iff_condII {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim) :
    HasSetProperty hV sim ↔ HasSetPropertyCondII hV sim :=
  ⟨fun hsp ↦ let ⟨h1, h2⟩ := condI_imp_condIII hV hreg hsp; condIII_imp_condII hV hreg h1 h2,
   condII_imp_condI hV hreg⟩

/-- **Theorem 3 (I ↔ III)**: for a regular graph relation `sim`, `sim` has the set property if
and only if conditions (III)(i) and (III)(ii) hold. -/
theorem hasSetProperty_iff_condIII {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim) :
    HasSetProperty hV sim ↔ SetPropCond1 hV sim ∧ SetPropCond2 hV sim :=
  ⟨condI_imp_condIII hV hreg,
   fun ⟨h1, h2⟩ ↦ condII_imp_condI hV hreg (condIII_imp_condII hV hreg h1 h2)⟩

/-- **Theorem 3 (TFAE)**: for a regular graph relation `sim`, the set property (I), condition
(II), and condition (III) are mutually equivalent. -/
theorem hasSetProperty_tfae {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim) :
    List.TFAE [HasSetProperty hV sim, HasSetPropertyCondII hV sim,
      SetPropCond1 hV sim ∧ SetPropCond2 hV sim] := by
  have h12 := hasSetProperty_iff_condII hV hreg
  have h13 := hasSetProperty_iff_condIII hV hreg
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;>
    first | exact Iff.rfl | exact h12 | exact h13 | exact h12.symm | exact h13.symm |
      exact h12.symm.trans h13 | exact h13.symm.trans h12

end Theorem3

/-! ### 5. Corollary 2: Regular bisimulations have the set property -/

section Corollary2

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- **Corollary 2**: every first-order definable regular bisimulation on `V` has the set
property. -/
theorem hasSetProperty_of_isBisimGraphRel {sim : V → V → Prop}
    (hdef : FODefOn V (fun xs : Fin 2 → V ↦ sim (xs 0) (xs 1)))
    (hreg : IsRegularGraphRel hV sim) (hbisim : IsBisimGraphRel hV sim) :
    HasSetProperty hV sim :=
  (hasSetProperty_iff_condIII hV hreg).mpr
    ⟨fun _ _ hext hext' hniso hsim ↦
        hniso (isGraphIso_of_isBisimGraphRel hV hdef hreg hbisim hext hext' hsim),
     fun _ _ hp hq ha hane hsim ↦
        approxRel_descSubgraph_of_isBisimGraphRel hV hreg hbisim hp hq ha hane hsim⟩

end Corollary2

end Papers.arxiv_2608_21682
