module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daheng Ju, "A new kind of anti-foundation
   axioms", arXiv:2608.21682 (v1), https://arxiv.org/abs/2608.21682v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21682.ChainFamily
public import Papers.arxiv_2608_21682.MaximalRelations

/-!
# Maximal Regular Graph Families, Corollary 6, and Theorem 9

This module formalizes the relative consistency and separation results for $\sim_{\mathrm{m}}$ and
$\sim_{\mathrm{m}_Q}$ from Section 5 of Daheng Ju, *A new kind of anti-foundation axioms*
(`arXiv:2608.21682`), all under standard Lean axioms:

1. **Externalization absoluteness for `IsStarGraph`, `simExRel`, and $\sim_{\mathrm{m}}$**:
   `isStarGraph_extGraph_iff`, `simExRel_extGraph_iff`, `simSmallRel_extGraph_iff`,
   `isAbsGraphRel_simSmallRel`, and **Corollary 6(1)** (`cor6_1_rel_consistent`).
2. **Absoluteness schema and Corollary 6(2) for $\sim_{\mathrm{m}_Q}$**:
   `existsUniqueSentence`, `hilbertProves_isRegularGraphRel_simSmallQRel`,
   `hilbertProves_hasSetProperty_simSmallQRel`, `cor6_2_rel_consistent`,
   `isGraphIso_extGraph_gEmpty`, `simSmallQRel_extGraph_iff`, and concrete witnesses for
   $G_\varnothing$ and $Q_1$.
3. **Theorem 9(1)–(2) via $J_2$ and Remark**:
   `simSmallRel_descSubgraph_j2Graph`, `simSmallQRel_descSubgraph_j2Graph`,
   `not_isGraphSimExt_simSmallRel_j2Graph`, `not_isGraphSimExt_simSmallQRel_j2Graph`,
   `afa_simSmallRel_imp_not_afa_bisim`, `afa_simSmallQRel_imp_not_afa_bisim`,
   `thm9_1_simSmallRel`, `thm9_2_simSmallQRel`, `isAFASim_simSmallRel_iff`, and
   `isAFASim_simSmallQRel_iff`.

## Main declarations

* `Papers.arxiv_2608_21682.isStarGraph_extGraph_iff`,
  `Papers.arxiv_2608_21682.simExRel_extGraph_iff`,
  `Papers.arxiv_2608_21682.simSmallRel_extGraph_iff`,
  `Papers.arxiv_2608_21682.isAbsGraphRel_simSmallRel`,
  `Papers.arxiv_2608_21682.cor6_1_rel_consistent`
* `Papers.arxiv_2608_21682.existsUniqueSentence`,
  `Papers.arxiv_2608_21682.cor6_2_rel_consistent`,
  `Papers.arxiv_2608_21682.isGraphIso_extGraph_gEmpty`,
  `Papers.arxiv_2608_21682.simSmallQRel_extGraph_iff`,
  `Papers.arxiv_2608_21682.isAbsGraphRel_simSmallQRel_gEmpty`,
  `Papers.arxiv_2608_21682.isAbsGraphRel_simSmallQRel_qNat_one`
* `Papers.arxiv_2608_21682.simSmallRel_descSubgraph_j2Graph`,
  `Papers.arxiv_2608_21682.simSmallQRel_descSubgraph_j2Graph`,
  `Papers.arxiv_2608_21682.afa_simSmallRel_imp_not_afa_bisim`,
  `Papers.arxiv_2608_21682.afa_simSmallQRel_imp_not_afa_bisim`,
  `Papers.arxiv_2608_21682.thm9_1_simSmallRel`,
  `Papers.arxiv_2608_21682.thm9_2_simSmallQRel`,
  `Papers.arxiv_2608_21682.isAFASim_simSmallRel_iff`,
  `Papers.arxiv_2608_21682.isAFASim_simSmallQRel_iff`

## Source correspondence

* `main.tex` (`arXiv:2608.21682`): Section 5 (`514–560`).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2608_21682

open FirstOrder FirstOrder.Language

/-! ### 1. Externalization Absoluteness for `IsStarGraph`, `simExRel`, and $\sim_{\mathrm{m}}$ -/

section AbsolutenessSection

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
variable {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}

private noncomputable abbrev cPair (hR : IsRiegerClass V dom mem) (a b : classDom V dom) :=
  @kuratowskiPair _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) a b

private abbrev cDir (hR : IsRiegerClass V dom mem) (x : classDom V dom) : Prop :=
  @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x

private noncomputable abbrev cDesc (hR : IsRiegerClass V dom mem) (x a : classDom V dom) :=
  @descSubgraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x a

private abbrev cAPG (hR : IsRiegerClass V dom mem) (x : classDom V dom) : Prop :=
  @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x

private noncomputable abbrev descUnionM (hR : IsRiegerClass V dom mem) (x y : classDom V dom) :=
  @unionSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
    (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
    (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y)

private noncomputable abbrev descUnionV (hR : IsRiegerClass V dom mem) (x y : classDom V dom) :=
  unionSet hV (descSubgraphSet hV (extGraph hV hR x)) (descSubgraphSet hV (extGraph hV hR y))

private lemma mem_descUnion_iff (hR : IsRiegerClass V dom mem) {x y : classDom V dom}
    (hx : cDir hV hR x) (hy : cDir hV hR y) {u : classDom V dom}
    (hu : @setMem _ (classSetStructure V dom mem) u (descUnionM hV hR x y)) :
    cDir hV hR u ∧ extGraph hV hR u ∈ₛ descUnionV hV hR x y := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  rw [setMem_unionSet_iff]
  rcases (setMem_unionSet_iff hM).mp hu with h | h <;>
    obtain ⟨a, ha, rfl⟩ := (setMem_descSubgraphSet_iff hM).mp h
  exacts [⟨isDirectedGraph_descSubgraph hM hx ha, Or.inl ((setMem_descSubgraphSet_iff hV).mpr
    ⟨a.1, (val_setMem_graphVert_extGraph_iff hV hR hx).mpr ha,
      extGraph_descSubgraph hV hR hx ha⟩)⟩,
    ⟨isDirectedGraph_descSubgraph hM hy ha, Or.inr ((setMem_descSubgraphSet_iff hV).mpr
    ⟨a.1, (val_setMem_graphVert_extGraph_iff hV hR hy).mpr ha,
      extGraph_descSubgraph hV hR hy ha⟩)⟩]

private lemma mem_extDescUnion_iff (hR : IsRiegerClass V dom mem) {x y : classDom V dom}
    (hx : cDir hV hR x) (hy : cDir hV hR y) {w : V} (hw : w ∈ₛ descUnionV hV hR x y) :
    ∃ u : classDom V dom, @setMem _ (classSetStructure V dom mem) u (descUnionM hV hR x y) ∧
      extGraph hV hR u = w := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  rcases (setMem_unionSet_iff hV).mp hw with h | h <;>
    obtain ⟨a₀, ha₀, rfl⟩ := (setMem_descSubgraphSet_iff hV).mp h
  · obtain ⟨d, m⟩ := (setMem_graphVert_extGraph_iff hV hR hx a₀).mp ha₀
    exact ⟨_, (setMem_unionSet_iff hM).mpr (Or.inl ((setMem_descSubgraphSet_iff hM).mpr
      ⟨_, m, rfl⟩)), extGraph_descSubgraph hV hR hx m⟩
  · obtain ⟨d, m⟩ := (setMem_graphVert_extGraph_iff hV hR hy a₀).mp ha₀
    exact ⟨_, (setMem_unionSet_iff hM).mpr (Or.inr ((setMem_descSubgraphSet_iff hM).mpr
      ⟨_, m, rfl⟩)), extGraph_descSubgraph hV hR hy m⟩

private lemma descUnion_all_isAPG (hR : IsRiegerClass V dom mem) {x y : classDom V dom}
    (hx : cAPG hV hR x) (hy : cAPG hV hR y) :
    (∀ g, @setMem _ (classSetStructure V dom mem) g (descUnionM hV hR x y) → cAPG hV hR g) ∧
      (∀ g : V, g ∈ₛ descUnionV hV hR x y → IsAPG hV g) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  have hM' (g) (hg : g ∈ₛ descUnionM hV hR x y) : IsAPG hM g := by
    rcases (setMem_unionSet_iff hM).mp hg with h | h <;>
      obtain ⟨a, ha, rfl⟩ := (setMem_descSubgraphSet_iff hM).mp h
    · exact isAPG_descSubgraph hM hx.isDirectedGraph ha
    · exact isAPG_descSubgraph hM hy.isDirectedGraph ha
  exact ⟨hM', fun g hg ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_extDescUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hg
    exact (isAPG_extGraph_iff hV hR).mpr (hM' u hu)⟩

private lemma descSubgraph_mem_descUnion_of_vert (hR : IsRiegerClass V dom mem)
    {x y u a : classDom V dom} (hx : cDir hV hR x) (hy : cDir hV hR y)
    (hu : @setMem _ (classSetStructure V dom mem) u (descUnionM hV hR x y))
    (ha : @setMem _ (classSetStructure V dom mem) a
      (@graphVert _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) u)) :
    @setMem _ (classSetStructure V dom mem) (cDesc hV hR u a) (descUnionM hV hR x y) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  dsimp only [cDesc, descUnionM]
  rw [setMem_unionSet_iff]
  rcases (setMem_unionSet_iff hM).mp hu with h | h <;>
    obtain ⟨c, hc, rfl⟩ := (setMem_descSubgraphSet_iff hM).mp h
  · rw [descSubgraph_descSubgraph hM hx hc ha]
    exact Or.inl ((setMem_descSubgraphSet_iff hM).mpr
      ⟨a, ((setMem_graphVert_descSubgraph_iff hM).mp ha).1, rfl⟩)
  · rw [descSubgraph_descSubgraph hM hy hc ha]
    exact Or.inr ((setMem_descSubgraphSet_iff hM).mpr
      ⟨a, ((setMem_graphVert_descSubgraph_iff hM).mp ha).1, rfl⟩)

/-- Being a \*-graph (`IsStarGraph`) is absolute under graph externalization `extGraph`. -/
theorem isStarGraph_extGraph_iff (hR : IsRiegerClass V dom mem) {x : classDom V dom} :
    IsStarGraph hV (extGraph hV hR x) ↔
      @IsStarGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  by_cases hx : @IsAPG _ _ hM x
  · have hxd := hx.isDirectedGraph
    rw [isStarGraph_iff_hasParentlessPoint_exists_approxRel hV,
      @isStarGraph_iff_hasParentlessPoint_exists_approxRel _ _ hM,
      hasParentlessPoint_extGraph_iff hV hR hxd]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨a, ha, hane, hap⟩
      obtain ⟨had, haM⟩ := (setMem_graphVert_extGraph_iff hV hR hxd a).mp ha
      refine ⟨⟨a, had⟩, haM, fun h ↦ hane (by
          rw [graphPoint_extGraph hV hR hxd]; exact congrArg Subtype.val h), ?_⟩
      rw [← extGraph_descSubgraph hV hR hxd haM] at hap
      exact (approxRel_extGraph_iff hV hR).mp hap
    · rintro ⟨aM, haM, haneM, hapM⟩
      refine ⟨aM.1, (val_setMem_graphVert_extGraph_iff hV hR hxd).mpr haM, ?_, ?_⟩
      · rw [graphPoint_extGraph hV hR hxd]
        exact fun h ↦ haneM (Subtype.ext h)
      · rw [← extGraph_descSubgraph hV hR hxd haM]
        exact (approxRel_extGraph_iff hV hR).mpr hapM
  · exact ⟨fun h ↦ (hx ((isAPG_extGraph_iff hV hR).mp (isAPG_of_isStarGraph hV h))).elim,
      fun h ↦ (hx (@isAPG_of_isStarGraph _ _ hM _ h)).elim⟩

private lemma isRegularRelOn_intDescRel_iff (hR : IsRiegerClass V dom mem) {x y : classDom V dom}
    {B_V : V} (hx : @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
    (hy : @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y)
    (hb : IsRelOn hV B_V (descUnionV hV hR x y)) :
    @IsRegularRelOn _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
        (intDescRel hV hR x y B_V) (descUnionM hV hR x y) ↔
      IsRegularRelOn hV B_V (descUnionV hV hR x y) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  obtain ⟨hAPG_M, hAPG_V⟩ := descUnion_all_isAPG hV hR hx hy
  have htr {u w} (hu : u ∈ₛ descUnionM hV hR x y) (hw : w ∈ₛ descUnionM hV hR x y) :=
    kuratowskiPair_mem_intDescRel_iff hV hR (B_V := B_V) hu hw
  have hmu {u} (hu : u ∈ₛ descUnionM hV hR x y) :=
    (mem_descUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hu).2
  have hex {g} (hg : g ∈ₛ descUnionV hV hR x y) :=
    mem_extDescUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hg
  have hrM := intDescRel_isRelOn hV hR x y B_V
  rw [isRegularRelOn_iff hM, isRegularRelOn_iff hV, isEquivOnRel_iff hM, isEquivOnRel_iff hV,
    isReflOnRel_iff hM, isReflOnRel_iff hV, isSymmOnRel_iff hM, isSymmOnRel_iff hV,
    isTransOnRel_iff hM, isTransOnRel_iff hV]
  constructor
  · rintro ⟨_, ⟨⟨_, hrefl⟩, ⟨_, hsymm⟩, ⟨_, htrans⟩⟩, ha, hi⟩
    refine ⟨hAPG_V, ⟨⟨hb, fun g hg ↦ ?_⟩, ⟨hb, fun g₁ g₂ h1 h2 m ↦ ?_⟩,
      ⟨hb, fun g₁ g₂ g₃ h1 h2 h3 m1 m2 ↦ ?_⟩⟩, fun g₁ g₂ h1 h2 h ↦ ?_, fun g₁ g₂ h1 h2 h ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := hex hg; exact (htr hu hu).mp (hrefl u hu)
    · obtain ⟨u, hu, rfl⟩ := hex h1; obtain ⟨w, hw, rfl⟩ := hex h2
      exact (htr hw hu).mp (hsymm u w hu hw ((htr hu hw).mpr m))
    · obtain ⟨u, hu, rfl⟩ := hex h1; obtain ⟨w, hw, rfl⟩ := hex h2
      obtain ⟨z, hz, rfl⟩ := hex h3
      exact (htr hu hz).mp (htrans u w z hu hw hz ((htr hu hw).mpr m1) ((htr hw hz).mpr m2))
    · obtain ⟨u, hu, rfl⟩ := hex h1; obtain ⟨w, hw, rfl⟩ := hex h2
      exact (htr hu hw).mp (ha u w hu hw ((approxRel_extGraph_iff hV hR).mp h))
    · obtain ⟨u, hu, rfl⟩ := hex h1; obtain ⟨w, hw, rfl⟩ := hex h2
      exact (htr hu hw).mp (hi u w hu hw ((isGraphIso_extGraph_iff hV hR).mp h))
  · rintro ⟨_, ⟨⟨_, hrefl⟩, ⟨_, hsymm⟩, ⟨_, htrans⟩⟩, ha, hi⟩
    exact ⟨hAPG_M, ⟨⟨hrM, fun u hu ↦ (htr hu hu).mpr (hrefl _ (hmu hu))⟩,
      ⟨hrM, fun u w hu hw m ↦ (htr hw hu).mpr (hsymm _ _ (hmu hu) (hmu hw) ((htr hu hw).mp m))⟩,
      ⟨hrM, fun u w z hu hw hz m1 m2 ↦ (htr hu hz).mpr (htrans _ _ _ (hmu hu) (hmu hw) (hmu hz)
        ((htr hu hw).mp m1) ((htr hw hz).mp m2))⟩⟩,
      fun u w hu hw h ↦ (htr hu hw).mpr
        (ha _ _ (hmu hu) (hmu hw) ((approxRel_extGraph_iff hV hR).mpr h)),
      fun u w hu hw h ↦ (htr hu hw).mpr
        (hi _ _ (hmu hu) (hmu hw) ((isGraphIso_extGraph_iff hV hR).mpr h))⟩

private lemma isRelSimExtOn_transfer_mem (hR : IsRiegerClass V dom mem)
    {x y u : classDom V dom} {B_M : classDom V dom} {B_V : V}
    (hx : cAPG hV hR x) (hy : cAPG hV hR y)
    (hu : @setMem _ (classSetStructure V dom mem) u (descUnionM hV hR x y))
    (hp : ∀ v w : classDom V dom,
      @setMem _ (classSetStructure V dom mem) v (descUnionM hV hR x y) →
      @setMem _ (classSetStructure V dom mem) w (descUnionM hV hR x y) →
      (kuratowskiPair hV (extGraph hV hR v) (extGraph hV hR w) ∈ₛ B_V ↔
        @setMem _ (classSetStructure V dom mem) (cPair hV hR v w) B_M)) :
    IsRelSimExtOn hV B_V (extGraph hV hR u) ↔
      @IsRelSimExtOn _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) B_M u := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  have hm {a} (ha : a ∈ₛ graphVert hM u) :=
    descSubgraph_mem_descUnion_of_vert hV hR hx.isDirectedGraph hy.isDirectedGraph hu ha
  rw [isRelSimExtOn_iff hV, @isRelSimExtOn_iff _ _ hM, isAPG_extGraph_iff hV hR]
  refine and_congr_right fun hu_apg ↦ ⟨fun hext a₁ a₂ h1 h2 hB ↦ ?_, fun hext a₁ a₂ h1 h2 hB ↦ ?_⟩
  · have hud := hu_apg.isDirectedGraph
    refine Subtype.ext (hext a₁.1 a₂.1
      ((val_setMem_graphVert_extGraph_iff hV hR hud).mpr h1)
      ((val_setMem_graphVert_extGraph_iff hV hR hud).mpr h2) ?_)
    rw [← extGraph_descSubgraph hV hR hud h1, ← extGraph_descSubgraph hV hR hud h2]
    exact (hp _ _ (hm h1) (hm h2)).mpr hB
  · have hud := hu_apg.isDirectedGraph
    obtain ⟨hd₁, hm₁⟩ := (setMem_graphVert_extGraph_iff hV hR hud a₁).mp h1
    obtain ⟨hd₂, hm₂⟩ := (setMem_graphVert_extGraph_iff hV hR hud a₂).mp h2
    refine congrArg Subtype.val
      (hext ⟨a₁, hd₁⟩ ⟨a₂, hd₂⟩ hm₁ hm₂ ((hp _ _ (hm hm₁) (hm hm₂)).mp ?_))
    rwa [extGraph_descSubgraph hV hR hud hm₁, extGraph_descSubgraph hV hR hud hm₂]

private lemma isRelSimExtOn_extDescRel_mem_iff (hR : IsRiegerClass V dom mem)
    {x y B_M u : classDom V dom} (hx : cAPG hV hR x) (hy : cAPG hV hR y)
    (hu : @setMem _ (classSetStructure V dom mem) u (descUnionM hV hR x y)) :
    IsRelSimExtOn hV (extDescRel hV hR x y B_M) (extGraph hV hR u) ↔
      @IsRelSimExtOn _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) B_M u :=
  let _ := classSetStructure V dom mem
  isRelSimExtOn_transfer_mem hV hR hx hy hu fun _ _ hv hw ↦
    kuratowskiPair_mem_extDescRel_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hv hw

private lemma isRelSimExtOn_intDescRel_mem_iff (hR : IsRiegerClass V dom mem)
    {x y u : classDom V dom} {B_V : V} (hx : cAPG hV hR x) (hy : cAPG hV hR y)
    (hu : @setMem _ (classSetStructure V dom mem) u (descUnionM hV hR x y)) :
    @IsRelSimExtOn _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
        (intDescRel hV hR x y B_V) u ↔
      IsRelSimExtOn hV B_V (extGraph hV hR u) :=
  let _ := classSetStructure V dom mem
  (isRelSimExtOn_transfer_mem hV hR hx hy hu fun _ _ hv hw ↦
    (kuratowskiPair_mem_intDescRel_iff hV hR hv hw).symm).symm

private lemma relCondExPlusOn_transfer (hR : IsRiegerClass V dom mem)
    {x y B_M : classDom V dom} {B_V : V} {ExV : V → Prop} {ExM : classDom V dom → Prop}
    (hx : cAPG hV hR x) (hy : cAPG hV hR y)
    (hp : ∀ v w : classDom V dom,
      @setMem _ (classSetStructure V dom mem) v (descUnionM hV hR x y) →
      @setMem _ (classSetStructure V dom mem) w (descUnionM hV hR x y) →
      (kuratowskiPair hV (extGraph hV hR v) (extGraph hV hR w) ∈ₛ B_V ↔
        @setMem _ (classSetStructure V dom mem) (cPair hV hR v w) B_M))
    (hEx : ∀ u : classDom V dom,
      @setMem _ (classSetStructure V dom mem) u (descUnionM hV hR x y) →
      (ExV (extGraph hV hR u) ↔ ExM u))
    (hext : ∀ u : classDom V dom,
      @setMem _ (classSetStructure V dom mem) u (descUnionM hV hR x y) →
      (IsRelSimExtOn hV B_V (extGraph hV hR u) ↔
        @IsRelSimExtOn _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) B_M u)) :
    RelCondExPlusOn hV ExV B_V (descUnionV hV hR x y) ↔
      @RelCondExPlusOn _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
        ExM B_M (descUnionM hV hR x y) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  rw [relCondExPlusOn_iff hV, @relCondExPlusOn_iff _ _ hM]
  constructor
  · intro hVcond u w hu hw hnsu hnsw hni hm
    have res := hVcond (extGraph hV hR u) (extGraph hV hR w)
      (mem_descUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hu).2
      (mem_descUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hw).2
      (mt (isStarGraph_extGraph_iff hV hR).mp hnsu)
      (mt (isStarGraph_extGraph_iff hV hR).mp hnsw)
      (mt (isGraphIso_extGraph_iff hV hR).mp hni) ((hp u w hu hw).mpr hm)
    exact ⟨res.1.imp (hEx u hu).mp (mt (hext u hu).mpr),
      res.2.imp (hEx w hw).mp (mt (hext w hw).mpr)⟩
  · intro hMcond g₁ g₂ hg₁ hg₂ hns1 hns2 hni hm
    obtain ⟨u, hu, rfl⟩ := mem_extDescUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hg₁
    obtain ⟨w, hw, rfl⟩ := mem_extDescUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hg₂
    have res := hMcond u w hu hw (mt (isStarGraph_extGraph_iff hV hR).mpr hns1)
      (mt (isStarGraph_extGraph_iff hV hR).mpr hns2)
      (mt (isGraphIso_extGraph_iff hV hR).mpr hni) ((hp u w hu hw).mp hm)
    exact ⟨res.1.imp (hEx u hu).mpr (mt (hext u hu).mp),
      res.2.imp (hEx w hw).mpr (mt (hext w hw).mp)⟩

private lemma relSetPropCond2On_transfer (hR : IsRiegerClass V dom mem)
    {x y B_M : classDom V dom} {B_V : V} (hx : cAPG hV hR x) (hy : cAPG hV hR y)
    (hp : ∀ v w : classDom V dom,
      @setMem _ (classSetStructure V dom mem) v (descUnionM hV hR x y) →
      @setMem _ (classSetStructure V dom mem) w (descUnionM hV hR x y) →
      (kuratowskiPair hV (extGraph hV hR v) (extGraph hV hR w) ∈ₛ B_V ↔
        @setMem _ (classSetStructure V dom mem) (cPair hV hR v w) B_M)) :
    RelSetPropCond2On hV B_V (descUnionV hV hR x y) ↔
      @RelSetPropCond2On _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
        B_M (descUnionM hV hR x y) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  obtain ⟨hAPG_M, _⟩ := descUnion_all_isAPG hV hR hx hy
  rw [relSetPropCond2On_iff hV, @relSetPropCond2On_iff _ _ hM]
  constructor
  · intro hV2 u a hu hpp ha hane hnap hm
    have hud := (hAPG_M u hu).isDirectedGraph
    have hua :=
      descSubgraph_mem_descUnion_of_vert hV hR hx.isDirectedGraph hy.isDirectedGraph hu ha
    have hnapV : ¬ approxRel hV (extGraph hV hR u) (descSubgraph hV (extGraph hV hR u) a.1) := by
      rw [← extGraph_descSubgraph hV hR hud ha]
      exact mt (approxRel_extGraph_iff hV hR).mp hnap
    have hmV : kuratowskiPair hV (extGraph hV hR u)
        (descSubgraph hV (extGraph hV hR u) a.1) ∈ₛ B_V := by
      rw [← extGraph_descSubgraph hV hR hud ha]
      exact (hp u _ hu hua).mpr hm
    obtain ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, hmem⟩ := hV2 (extGraph hV hR u) a.1
      (mem_descUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hu).2
      ((hasParentlessPoint_extGraph_iff hV hR hud).mpr hpp)
      ((val_setMem_graphVert_extGraph_iff hV hR hud).mpr ha)
      (by rw [graphPoint_extGraph hV hR hud]; exact fun h ↦ hane (Subtype.ext h)) hnapV hmV
    obtain ⟨hb₁d, hb₁M⟩ := (setMem_graphVert_extGraph_iff hV hR hud b₁).mp hb₁
    obtain ⟨hc₁d, hc₁M⟩ := (setMem_graphVert_extGraph_iff hV hR hud c₁).mp hc₁
    have hbm :=
      descSubgraph_mem_descUnion_of_vert hV hR hx.isDirectedGraph hy.isDirectedGraph hu hb₁M
    have hcm :=
      descSubgraph_mem_descUnion_of_vert hV hR hx.isDirectedGraph hy.isDirectedGraph hu hc₁M
    refine ⟨⟨b₁, hb₁d⟩, ⟨c₁, hc₁d⟩, hb₁M, fun h ↦ hb₁ne ?_, hc₁M, fun h ↦ hc₁ne ?_,
      fun h ↦ hbc (congrArg Subtype.val h), (hp _ _ hbm hcm).mp ?_⟩
    · rw [graphPoint_extGraph hV hR hud]; exact congrArg Subtype.val h
    · rw [graphPoint_extGraph hV hR hud]; exact congrArg Subtype.val h
    · rwa [extGraph_descSubgraph hV hR hud hb₁M, extGraph_descSubgraph hV hR hud hc₁M]
  · intro hM2 g a hg hpp ha hane hnap hm
    obtain ⟨u, hu, rfl⟩ := mem_extDescUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hg
    have hud := (hAPG_M u hu).isDirectedGraph
    obtain ⟨had, haM⟩ := (setMem_graphVert_extGraph_iff hV hR hud a).mp ha
    have hua :=
      descSubgraph_mem_descUnion_of_vert hV hR hx.isDirectedGraph hy.isDirectedGraph hu haM
    have hnapM : ¬ @approxRel _ _ hM u (descSubgraph hM u ⟨a, had⟩) := by
      rw [← approxRel_extGraph_iff hV hR, extGraph_descSubgraph hV hR hud haM]; exact hnap
    have hmM : cPair hV hR u (descSubgraph hM u ⟨a, had⟩) ∈ₛ B_M :=
      (hp u _ hu hua).mp (by rwa [extGraph_descSubgraph hV hR hud haM])
    obtain ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, hmem⟩ := hM2 u ⟨a, had⟩ hu
      ((hasParentlessPoint_extGraph_iff hV hR hud).mp hpp) haM
      (fun h ↦ hane (by rw [graphPoint_extGraph hV hR hud]; exact congrArg Subtype.val h))
      hnapM hmM
    have hbm :=
      descSubgraph_mem_descUnion_of_vert hV hR hx.isDirectedGraph hy.isDirectedGraph hu hb₁
    have hcm :=
      descSubgraph_mem_descUnion_of_vert hV hR hx.isDirectedGraph hy.isDirectedGraph hu hc₁
    refine ⟨b₁.1, c₁.1, (val_setMem_graphVert_extGraph_iff hV hR hud).mpr hb₁,
      fun h ↦ hb₁ne (Subtype.ext (by rwa [graphPoint_extGraph hV hR hud] at h)),
      (val_setMem_graphVert_extGraph_iff hV hR hud).mpr hc₁,
      fun h ↦ hc₁ne (Subtype.ext (by rwa [graphPoint_extGraph hV hR hud] at h)),
      fun h ↦ hbc (Subtype.ext h), ?_⟩
    rw [← extGraph_descSubgraph hV hR hud hb₁, ← extGraph_descSubgraph hV hR hud hc₁]
    exact (hp _ _ hbm hcm).mpr hmem

/-- `simExRel` is absolute under `extGraph` whenever the exemption predicates `ExV` and `ExM`
agree on `extGraph` throughout `descSubgraphSet x ∪ descSubgraphSet y`. -/
theorem simExRel_extGraph_iff (hR : IsRiegerClass V dom mem)
    {ExV : V → Prop} {ExM : classDom V dom → Prop} {x y : classDom V dom}
    (hEx : ∀ u : classDom V dom,
      @setMem _ (classSetStructure V dom mem) u
        (@unionSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
          (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
          (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y)) →
      (ExV (extGraph hV hR u) ↔ ExM u)) :
    simExRel hV ExV (extGraph hV hR x) (extGraph hV hR y) ↔
      @simExRel _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) ExM x y := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  rw [simExRel_iff hV, @simExRel_iff _ _ hM, isAPG_extGraph_iff hV hR, isAPG_extGraph_iff hV hR]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_
  have hx_mem : x ∈ₛ descUnionM hV hR x y := (setMem_unionSet_iff hM).mpr (Or.inl
    ((setMem_descSubgraphSet_iff hM).mpr ⟨_, hx.point_mem, (descSubgraph_point hM hx).symm⟩))
  have hy_mem : y ∈ₛ descUnionM hV hR x y := (setMem_unionSet_iff hM).mpr (Or.inr
    ((setMem_descSubgraphSet_iff hM).mpr ⟨_, hy.point_mem, (descSubgraph_point hM hy).symm⟩))
  constructor
  · rintro ⟨B_V, hregV, h1V, h2V, hxyV⟩
    have hp : ∀ v w : classDom V dom, v ∈ₛ descUnionM hV hR x y → w ∈ₛ descUnionM hV hR x y →
        (kuratowskiPair hV (extGraph hV hR v) (extGraph hV hR w) ∈ₛ B_V ↔
          cPair hV hR v w ∈ₛ intDescRel hV hR x y B_V) :=
      fun _ _ hv hw ↦ (kuratowskiPair_mem_intDescRel_iff hV hR (B_V := B_V) hv hw).symm
    refine ⟨intDescRel hV hR x y B_V,
      (isRegularRelOn_intDescRel_iff hV hR hx hy hregV.2.1.isRelOn).mpr hregV,
      (relCondExPlusOn_transfer hV hR hx hy hp hEx
        (fun u hu ↦ (isRelSimExtOn_intDescRel_mem_iff hV hR hx hy hu).symm)).mp h1V,
      (relSetPropCond2On_transfer hV hR hx hy hp).mp h2V,
      (kuratowskiPair_mem_intDescRel_iff hV hR hx_mem hy_mem).mpr hxyV⟩
  · rintro ⟨B_M, hregM, h1M, h2M, hxyM⟩
    have hp : ∀ v w : classDom V dom, v ∈ₛ descUnionM hV hR x y → w ∈ₛ descUnionM hV hR x y →
        (kuratowskiPair hV (extGraph hV hR v) (extGraph hV hR w) ∈ₛ extDescRel hV hR x y B_M ↔
          cPair hV hR v w ∈ₛ B_M) :=
      fun _ _ hv hw ↦ kuratowskiPair_mem_extDescRel_iff hV hR (B_M := B_M)
        hx.isDirectedGraph hy.isDirectedGraph hv hw
    refine ⟨extDescRel hV hR x y B_M,
      (isRegularRelOn_extDescRel_iff hV hR hx hy hregM.2.1.isRelOn).mpr hregM,
      (relCondExPlusOn_transfer hV hR hx hy hp hEx
        (fun u hu ↦ isRelSimExtOn_extDescRel_mem_iff hV hR hx hy hu)).mpr h1M,
      (relSetPropCond2On_transfer hV hR hx hy hp).mpr h2M,
      (kuratowskiPair_mem_extDescRel_iff hV hR hx.isDirectedGraph hy.isDirectedGraph
        hx_mem hy_mem).mpr hxyM⟩

private lemma simSmallRel_iff_simExRel {W : Type u} [Language.set.Structure W]
    (hW : W ⊨ zfcMinusTheory) {g g' : W} :
    simSmallRel hW g g' ↔ simExRel hW (fun _ ↦ False) g g' := by
  simp only [simSmallRel_iff, simExRel_iff, relCondExPlusOn_iff, relCondIPlusOn_iff, false_or]

/-- $\sim_{\mathrm{m}}$ (`simSmallRel`) is absolute under `extGraph` for every Rieger class. -/
theorem simSmallRel_extGraph_iff (hR : IsRiegerClass V dom mem) {x y : classDom V dom} :
    simSmallRel hV (extGraph hV hR x) (extGraph hV hR y) ↔
      @simSmallRel _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x y := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  rw [simSmallRel_iff_simExRel hV, @simSmallRel_iff_simExRel _ _ hM]
  exact simExRel_extGraph_iff hV hR fun _ _ ↦ Iff.rfl

/-- `simSmallRelB 0 1` is absolute for every Rieger class `(dom, mem)` (including the Scott
quotient class $\mathbf{V}_c^{\sim_{\mathrm{m}}}$, `main.tex:517`). -/
theorem isAbsGraphRel_simSmallRel (hR : IsRiegerClass V dom mem) :
    IsAbsGraphRel hV hR (simSmallRelB 0 1) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  refine (isAbsGraphRel_iff hV hR _).mpr fun x y _ _ ↦ ?_
  simp only [@realize_simSmallRelB _ (classSetStructure V dom mem) hM, realize_simSmallRelB hV,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (simSmallRel_extGraph_iff hV hR).symm

end AbsolutenessSection

section Corollary6_1

private lemma hilbertProves_of_models {σ : Language.set.Sentence}
    (h : ∀ (V : Type) [Language.set.Structure V] [Nonempty V], V ⊨ zfcMinusTheory → V ⊨ σ) :
    zfcMinusTheory.HilbertProves σ :=
  PaperLib.FirstOrder.Language.Theory.hilbertProves_iff_models.mpr
    (Theory.models_sentence_iff.mpr fun V ↦ h V (V.is_model))

/-- $\mathrm{ZFC}^- \vdash \text{"}\sim_{\mathrm{m}}\text{ is regular"}$. -/
theorem hilbertProves_isRegularGraphRel_simSmallRel :
    zfcMinusTheory.HilbertProves (isRegularGraphRelSentence (simSmallRelB 0 1)) :=
  hilbertProves_of_models fun V _ _ hV ↦
    (realize_isRegularGraphRelSentence hV (simSmallRelB 0 1)).mpr <| by
      simpa only [realize_simSmallRelB hV, Matrix.cons_val_zero, Matrix.cons_val_one] using
        isRegularGraphRel_simSmallRel hV

/-- $\mathrm{ZFC}^- \vdash \text{"}\sim_{\mathrm{m}}\text{ has the set property"}$. -/
theorem hilbertProves_hasSetProperty_simSmallRel :
    zfcMinusTheory.HilbertProves (hasSetPropertySentence (simSmallRelB 0 1)) :=
  hilbertProves_of_models fun V _ _ hV ↦
    (realize_hasSetPropertySentence hV (simSmallRelB 0 1)).mpr <| by
      simpa only [realize_simSmallRelB hV, Matrix.cons_val_zero, Matrix.cons_val_one] using
        hasSetProperty_simSmallRel hV

/-- $\mathrm{ZFC}^- \vdash \text{"}\sim_{\mathrm{m}}\text{ is absolute for }
\mathbf{V}_c^{\sim_{\mathrm{m}}}\text{"}$. -/
theorem hilbertProves_isAbsScottQuot_simSmallRel :
    zfcMinusTheory.HilbertProves (isAbsScottQuotSentence (simSmallRelB 0 1)) :=
  hilbertProves_of_models fun V _ _ hV ↦ by
    have hsem : semGraphRel hV (simSmallRelB 0 1) = simSmallRel hV :=
      funext fun x ↦ funext fun y ↦ propext <|
        (semGraphRel_iff hV _).trans (realize_simSmallRelB hV 0 1 Empty.elim ![x, y])
    have hreg : IsRegularGraphRel hV (semGraphRel hV (simSmallRelB 0 1)) := by
      rw [hsem]; exact isRegularGraphRel_simSmallRel hV
    have hsp : HasSetProperty hV (semGraphRel hV (simSmallRelB 0 1)) := by
      rw [hsem]; exact hasSetProperty_simSmallRel hV
    exact (realize_isAbsScottQuotSentence hV (scottQuot_isRiegerClass hV _ hreg hsp)).mpr
      (isAbsGraphRel_simSmallRel hV _)

/-- **Corollary 6(1)** (`main.tex:517`): $\mathrm{ZFC}^- + \mathrm{AFA}^{\sim_{\mathrm{m}}}$ is
syntactically consistent relative to $\mathrm{ZFC}^-$. -/
theorem cor6_1_rel_consistent :
    zfcMinusTheory.IsSyntacticallyConsistent →
      Theory.IsSyntacticallyConsistent
        (insert (afaSimSentence (simSmallRelB 0 1)) zfcMinusTheory) :=
  cor3_rel_consistent (simSmallRelB 0 1) hilbertProves_isRegularGraphRel_simSmallRel
    hilbertProves_hasSetProperty_simSmallRel hilbertProves_isAbsScottQuot_simSmallRel

end Corollary6_1

/-! ### 2. Corollary 6(2) for $\sim_{\mathrm{m}_Q}$ and Concrete Absoluteness Witnesses -/

section Corollary6_2

/-- Sentence asserting that `eqQ` has a unique witness: `∃ x, eqQ(x) ∧ ∀ y, eqQ(y) → y = x`. -/
def existsUniqueSentence (eqQ : Language.set.BoundedFormula Empty 1) : Language.set.Sentence :=
  (BoundedFormula.plug1 eqQ (Fin.last 0) ⊓
    ((BoundedFormula.plug1 eqQ (Fin.last 1) ⟹ beq (Fin.last 1) (Fin.last 0).castSucc).all)).ex

@[simp]
theorem realize_existsUniqueSentence {V : Type u} [Language.set.Structure V]
    (eqQ : Language.set.BoundedFormula Empty 1) :
    (V ⊨ existsUniqueSentence eqQ) ↔
      ∃ x : V, eqQ.Realize Empty.elim ![x] ∧ ∀ y : V, eqQ.Realize Empty.elim ![y] → y = x := by
  have hv : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, existsUniqueSentence, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_plug1, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_beq, Fin.snoc_last, Fin.snoc_castSucc, hv]

private lemma exists_iff_of_existsUnique {V : Type u} [Language.set.Structure V]
    {eqQ : Language.set.BoundedFormula Empty 1} (h : V ⊨ existsUniqueSentence eqQ) :
    ∃ q : V, ∀ x : V, eqQ.Realize Empty.elim ![x] ↔ x = q := by
  obtain ⟨q, hq, huniq⟩ := (realize_existsUniqueSentence eqQ).mp h
  exact ⟨q, fun x ↦ ⟨huniq x, fun hx ↦ hx ▸ hq⟩⟩

/-- If $\mathrm{ZFC}^- \vdash \exists! x\, \mathrm{eqQ}(x)$, then $\mathrm{ZFC}^- \vdash
\text{"}\sim_{\mathrm{m}_Q}\text{ is regular"}$. -/
theorem hilbertProves_isRegularGraphRel_simSmallQRel (eqQ : Language.set.BoundedFormula Empty 1)
    (huniq : zfcMinusTheory.HilbertProves (existsUniqueSentence eqQ)) :
    zfcMinusTheory.HilbertProves (isRegularGraphRelSentence (simSmallQRelB eqQ 0 1)) :=
  hilbertProves_of_models fun V _ _ hV ↦ by
    have hV_uniq : V ⊨ existsUniqueSentence eqQ := by
      simpa only [Sentence.Realize, Formula.Realize,
        Subsingleton.elim (default : Empty → V) Empty.elim] using huniq.sound V default
    obtain ⟨q, hq⟩ := exists_iff_of_existsUnique hV_uniq
    refine (realize_isRegularGraphRelSentence hV (simSmallQRelB eqQ 0 1)).mpr ?_
    simpa only [realize_simSmallQRelB hV eqQ q hq, Matrix.cons_val_zero, Matrix.cons_val_one]
      using isRegularGraphRel_simSmallQRel hV q

/-- If $\mathrm{ZFC}^- \vdash \exists! x\, \mathrm{eqQ}(x)$, then $\mathrm{ZFC}^- \vdash
\text{"}\sim_{\mathrm{m}_Q}\text{ has the set property"}$. -/
theorem hilbertProves_hasSetProperty_simSmallQRel (eqQ : Language.set.BoundedFormula Empty 1)
    (huniq : zfcMinusTheory.HilbertProves (existsUniqueSentence eqQ)) :
    zfcMinusTheory.HilbertProves (hasSetPropertySentence (simSmallQRelB eqQ 0 1)) :=
  hilbertProves_of_models fun V _ _ hV ↦ by
    have hV_uniq : V ⊨ existsUniqueSentence eqQ := by
      simpa only [Sentence.Realize, Formula.Realize,
        Subsingleton.elim (default : Empty → V) Empty.elim] using huniq.sound V default
    obtain ⟨q, hq⟩ := exists_iff_of_existsUnique hV_uniq
    refine (realize_hasSetPropertySentence hV (simSmallQRelB eqQ 0 1)).mpr ?_
    simpa only [realize_simSmallQRelB hV eqQ q hq, Matrix.cons_val_zero, Matrix.cons_val_one]
      using hasSetProperty_simSmallQRel hV q

/-- **Corollary 6(2)** (`main.tex:518`): if $\mathrm{ZFC}^-$ proves that `eqQ` defines a unique
object and $\sim_{\mathrm{m}_Q}$ is absolute for $\mathbf{V}_c^{\sim_{\mathrm{m}_Q}}$, then
$\mathrm{ZFC}^- + \mathrm{AFA}^{\sim_{\mathrm{m}_Q}}$ is consistent relative to
$\mathrm{ZFC}^-$. -/
theorem cor6_2_rel_consistent (eqQ : Language.set.BoundedFormula Empty 1)
    (huniq : zfcMinusTheory.HilbertProves (existsUniqueSentence eqQ))
    (habs : zfcMinusTheory.HilbertProves (isAbsScottQuotSentence (simSmallQRelB eqQ 0 1))) :
    zfcMinusTheory.IsSyntacticallyConsistent →
      Theory.IsSyntacticallyConsistent
        (insert (afaSimSentence (simSmallQRelB eqQ 0 1)) zfcMinusTheory) :=
  cor3_rel_consistent (simSmallQRelB eqQ 0 1)
    (hilbertProves_isRegularGraphRel_simSmallQRel eqQ huniq)
    (hilbertProves_hasSetProperty_simSmallQRel eqQ huniq) habs

/-- Externalizing `gEmpty` built inside any Rieger class model `M` gives a graph isomorphic to
`gEmpty hV` in `V`. -/
theorem isGraphIso_extGraph_gEmpty {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hR : IsRiegerClass V dom mem) :
    let _ := classSetStructure V dom mem
    let hM := hR.model_zfcMinusTheory hV
    IsGraphIso hV (extGraph hV hR (@gEmpty _ (classSetStructure V dom mem) hM)) (gEmpty hV) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  let gM := @gEmpty _ (classSetStructure V dom mem) hM
  let e₀ := @emptySet _ (classSetStructure V dom mem) hM
  have hgm_apg : @IsAPG _ _ hM gM := @isAPG_gEmpty _ _ hM
  have hgm_dir := hgm_apg.isDirectedGraph
  have hpt_ext : graphPoint hV (extGraph hV hR gM) = e₀.1 := by
    rw [graphPoint_extGraph hV hR hgm_dir, @graphPoint_gEmpty _ _ hM]
  have hv_ext : graphVert hV (extGraph hV hR gM) = singletonSet hV e₀.1 :=
    ext_of_model hV fun w ↦ by
      rw [setMem_graphVert_extGraph_iff hV hR hgm_dir, @graphVert_gEmpty _ _ hM,
        setMem_singletonSet_iff hV]
      exact ⟨fun ⟨hw, hm⟩ ↦ congrArg Subtype.val ((setMem_singletonSet_iff hM).mp hm),
        fun hw ↦ hw ▸ ⟨e₀.2, (setMem_singletonSet_iff hM).mpr rfl⟩⟩
  have he_ext : graphEdge hV (extGraph hV hR gM) = emptySet hV := ext_of_model hV fun p ↦ by
    refine ⟨fun hp ↦ ?_, fun hp ↦ (not_setMem_emptySet hV p hp).elim⟩
    obtain ⟨u, w, hu, hw, rfl⟩ := ((isRelOn_iff hV).mp
      ((isAPG_extGraph_iff hV hR).mpr hgm_apg).edge_isRelOn) p hp
    rw [hv_ext, setMem_singletonSet_iff] at hu hw; subst hu; subst hw
    rw [kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hgm_dir, @graphEdge_gEmpty _ _ hM] at hp
    exact (not_setMem_emptySet hM _ hp).elim
  let f := singletonSet hV (kuratowskiPair hV e₀.1 (emptySet hV))
  have hf_mem : ∀ u w : V, kuratowskiPair hV u w ∈ₛ f ↔ u = e₀.1 ∧ w = emptySet hV := fun u w ↦ by
    dsimp only [f]; rw [setMem_singletonSet_iff, kuratowskiPair_inj hV]
  have hf_map : IsMapInto hV f (graphVert hV (extGraph hV hR gM)) (graphVert hV (gEmpty hV)) :=
    (isMapInto_iff hV).mpr ⟨fun p hp ↦ by
        rw [setMem_singletonSet_iff] at hp; subst hp
        exact ⟨e₀.1, emptySet hV, hv_ext.symm ▸ (setMem_singletonSet_iff hV).mpr rfl,
          (graphVert_gEmpty hV).symm ▸ (setMem_singletonSet_iff hV).mpr rfl, rfl⟩,
      fun x hx ↦ by
        rw [hv_ext, setMem_singletonSet_iff] at hx; subst hx
        exact ⟨emptySet hV, (hf_mem _ _).mpr ⟨rfl, rfl⟩, fun y hy ↦ ((hf_mem _ _).mp hy).2⟩⟩
  have hf_app : fnApp hV f e₀.1 = emptySet hV :=
    fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) ((hf_mem _ _).mpr ⟨rfl, rfl⟩)
  have hf_bij : IsBijInto hV f (graphVert hV (extGraph hV hR gM)) (graphVert hV (gEmpty hV)) :=
    (isBijInto_iff_fnApp hV).mpr ⟨hf_map, fun x₁ x₂ h1 h2 _ ↦ by
        rw [hv_ext, setMem_singletonSet_iff] at h1 h2; exact h1.trans h2.symm,
      fun y hy ↦ by
        rw [graphVert_gEmpty, setMem_singletonSet_iff] at hy; subst hy
        exact ⟨e₀.1, hv_ext.symm ▸ (setMem_singletonSet_iff hV).mpr rfl, hf_app⟩⟩
  refine ⟨(isAPG_extGraph_iff hV hR).mpr hgm_apg, isAPG_gEmpty hV, f, hf_bij, ?_, ?_⟩
  · rw [hpt_ext, graphPoint_gEmpty, hf_app]
  · intro _ _ _ _
    rw [he_ext, graphEdge_gEmpty]
    exact iff_of_false (not_setMem_emptySet hV _) (not_setMem_emptySet hV _)

private lemma simSmallQRel_iff_simExRel {W : Type u} [Language.set.Structure W]
    (hW : W ⊨ zfcMinusTheory) {q g g' : W} :
    simSmallQRel hW q g g' ↔ simExRel hW (fun z ↦ IsGraphIso hW z q) g g' := by
  simp only [simSmallQRel_iff, simExRel_iff, relCondExPlusOn_iff, relCondIQPlusOn_iff]

/-- Absoluteness of $\sim_{\mathrm{m}_Q}$ under `extGraph` whenever `extGraph hV hR qM ≅ qV`. -/
theorem simSmallQRel_extGraph_iff {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hR : IsRiegerClass V dom mem)
    {qM : classDom V dom} {qV : V}
    (hq : IsGraphIso hV (extGraph hV hR qM) qV) {x y : classDom V dom} :
    simSmallQRel hV qV (extGraph hV hR x) (extGraph hV hR y) ↔
      @simSmallQRel _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) qM x y := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  rw [simSmallQRel_iff_simExRel hV, @simSmallQRel_iff_simExRel _ _ hM]
  refine simExRel_extGraph_iff hV hR fun u _ ↦ ?_
  exact ⟨fun h ↦ (isGraphIso_extGraph_iff hV hR).mp
      (isGraphIso_trans hV h (isGraphIso_symm hV hq)),
    fun h ↦ isGraphIso_trans hV ((isGraphIso_extGraph_iff hV hR).mpr h) hq⟩

/-- `simSmallQRelB (eqGEmptyB 0) 0 1` is absolute for every Rieger class `(dom, mem)`. -/
theorem isAbsGraphRel_simSmallQRel_gEmpty {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hR : IsRiegerClass V dom mem) :
    IsAbsGraphRel hV hR (simSmallQRelB (eqGEmptyB 0) 0 1) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  refine (isAbsGraphRel_iff hV hR _).mpr fun x y _ _ ↦ ?_
  have hrM := realize_simSmallQRelB hM (eqGEmptyB 0) (@gEmpty _ _ hM)
    (fun z ↦ (realize_eqGEmptyB hM (0 : Fin 1) Empty.elim ![z]).trans Iff.rfl)
    (0 : Fin 2) 1 Empty.elim ![x, y]
  have hrV := realize_simSmallQRelB hV (eqGEmptyB 0) (gEmpty hV)
    (fun z ↦ (realize_eqGEmptyB hV (0 : Fin 1) Empty.elim ![z]).trans Iff.rfl)
    (0 : Fin 2) 1 Empty.elim ![extGraph hV hR x, extGraph hV hR y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrM hrV
  exact hrM.trans ((simSmallQRel_extGraph_iff hV hR (isGraphIso_extGraph_gEmpty hV hR)).symm.trans
    hrV.symm)

/-- `simSmallQRelB (eqQNatB 1 0) 0 1` is absolute for every Rieger class `(dom, mem)`. -/
theorem isAbsGraphRel_simSmallQRel_qNat_one {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hR : IsRiegerClass V dom mem) :
    IsAbsGraphRel hV hR (simSmallQRelB (eqQNatB 1 0) 0 1) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  refine (isAbsGraphRel_iff hV hR _).mpr fun x y _ _ ↦ ?_
  have hrM := realize_simSmallQRelB hM (eqQNatB 1 0) (@qNat _ _ hM 1)
    (fun z ↦ (realize_eqQNatB hM 1 (0 : Fin 1) Empty.elim ![z]).trans Iff.rfl)
    (0 : Fin 2) 1 Empty.elim ![x, y]
  have hrV := realize_simSmallQRelB hV (eqQNatB 1 0) (qNat hV 1)
    (fun z ↦ (realize_eqQNatB hV 1 (0 : Fin 1) Empty.elim ![z]).trans Iff.rfl)
    (0 : Fin 2) 1 Empty.elim ![extGraph hV hR x, extGraph hV hR y]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hrM hrV
  exact hrM.trans ((simSmallQRel_extGraph_iff hV hR
    (isGraphIso_extGraph_qNat hV hR (le_refl 1))).symm.trans hrV.symm)

/-- $\mathrm{ZFC}^- \vdash \exists! x\, (x = G_\varnothing)$. -/
theorem hilbertProves_existsUnique_gEmpty :
    zfcMinusTheory.HilbertProves (existsUniqueSentence (eqGEmptyB 0)) :=
  hilbertProves_of_models fun _ _ _ hV ↦
    (realize_existsUniqueSentence (eqGEmptyB 0)).mpr ⟨gEmpty hV,
      (realize_eqGEmptyB hV (0 : Fin 1) Empty.elim ![gEmpty hV]).mpr rfl,
      fun y hy ↦ (realize_eqGEmptyB hV (0 : Fin 1) Empty.elim ![y]).mp hy⟩

/-- $\mathrm{ZFC}^- \vdash \exists! x\, (x = Q_1)$. -/
theorem hilbertProves_existsUnique_qNat_one :
    zfcMinusTheory.HilbertProves (existsUniqueSentence (eqQNatB 1 0)) :=
  hilbertProves_of_models fun _ _ _ hV ↦
    (realize_existsUniqueSentence (eqQNatB 1 0)).mpr ⟨qNat hV 1,
      (realize_eqQNatB hV 1 (0 : Fin 1) Empty.elim ![qNat hV 1]).mpr rfl,
      fun y hy ↦ (realize_eqQNatB hV 1 (0 : Fin 1) Empty.elim ![y]).mp hy⟩

/-- $\mathrm{ZFC}^- \vdash \text{"}\sim_{\mathrm{m}_{G_\varnothing}}\text{ is absolute for }
\mathbf{V}_c^{\sim_{\mathrm{m}_{G_\varnothing}}}\text{"}$. -/
theorem hilbertProves_isAbsScottQuot_simSmallQRel_gEmpty :
    zfcMinusTheory.HilbertProves (isAbsScottQuotSentence (simSmallQRelB (eqGEmptyB 0) 0 1)) :=
  hilbertProves_of_models fun V _ _ hV ↦ by
    have hsem : semGraphRel hV (simSmallQRelB (eqGEmptyB 0) 0 1) = simSmallQRel hV (gEmpty hV) :=
      funext fun x ↦ funext fun y ↦ propext <| (semGraphRel_iff hV _).trans <|
        realize_simSmallQRelB hV (eqGEmptyB 0) (gEmpty hV)
          (fun z ↦ (realize_eqGEmptyB hV (0 : Fin 1) Empty.elim ![z]).trans Iff.rfl)
          (0 : Fin 2) 1 Empty.elim ![x, y]
    have hreg : IsRegularGraphRel hV (semGraphRel hV (simSmallQRelB (eqGEmptyB 0) 0 1)) := by
      rw [hsem]; exact isRegularGraphRel_simSmallQRel hV _
    have hsp : HasSetProperty hV (semGraphRel hV (simSmallQRelB (eqGEmptyB 0) 0 1)) := by
      rw [hsem]; exact hasSetProperty_simSmallQRel hV _
    exact (realize_isAbsScottQuotSentence hV (scottQuot_isRiegerClass hV _ hreg hsp)).mpr
      (isAbsGraphRel_simSmallQRel_gEmpty hV _)

/-- $\mathrm{ZFC}^- \vdash \text{"}\sim_{\mathrm{m}_{Q_1}}\text{ is absolute for }
\mathbf{V}_c^{\sim_{\mathrm{m}_{Q_1}}}\text{"}$. -/
theorem hilbertProves_isAbsScottQuot_simSmallQRel_qNat_one :
    zfcMinusTheory.HilbertProves (isAbsScottQuotSentence (simSmallQRelB (eqQNatB 1 0) 0 1)) :=
  hilbertProves_of_models fun V _ _ hV ↦ by
    have hsem : semGraphRel hV (simSmallQRelB (eqQNatB 1 0) 0 1) = simSmallQRel hV (qNat hV 1) :=
      funext fun x ↦ funext fun y ↦ propext <| (semGraphRel_iff hV _).trans <|
        realize_simSmallQRelB hV (eqQNatB 1 0) (qNat hV 1)
          (fun z ↦ (realize_eqQNatB hV 1 (0 : Fin 1) Empty.elim ![z]).trans Iff.rfl)
          (0 : Fin 2) 1 Empty.elim ![x, y]
    have hreg : IsRegularGraphRel hV (semGraphRel hV (simSmallQRelB (eqQNatB 1 0) 0 1)) := by
      rw [hsem]; exact isRegularGraphRel_simSmallQRel hV _
    have hsp : HasSetProperty hV (semGraphRel hV (simSmallQRelB (eqQNatB 1 0) 0 1)) := by
      rw [hsem]; exact hasSetProperty_simSmallQRel hV _
    exact (realize_isAbsScottQuotSentence hV (scottQuot_isRiegerClass hV _ hreg hsp)).mpr
      (isAbsGraphRel_simSmallQRel_qNat_one hV _)

end Corollary6_2

/-! ### 3. Theorem 9(1)–(2) via $J_2$ and Remark (`main.tex:522–560`) -/

section Theorem9Section

private noncomputable def j2Sub {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (k : ℕ) : V :=
  descSubgraph hV (j2Graph hV) (natEmbed hV k)

private lemma j2Sub_inj {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {i j : ℕ} (h : j2Sub hV i = j2Sub hV j) : i = j := by
  have hp := congrArg (graphPoint hV) h
  simp only [j2Sub, graphPoint_descSubgraph] at hp
  exact natEmbed_injective hV hp

private lemma j2Sub_isAPG {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {k : ℕ} (hk : k < 4) : IsAPG hV (j2Sub hV k) :=
  isAPG_descSubgraph hV (isAPG_j2Graph hV).isDirectedGraph
    ((graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr hk)

private lemma j2Sub_descSubgraph {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {i k : ℕ} (hi : i = 0 ∨ i = 1) (hk : k < 4) :
    descSubgraph hV (j2Sub hV i) (natEmbed hV k) = j2Sub hV k := by
  have hvi : natEmbed hV i ∈ₛ graphVert hV (j2Graph hV) :=
    (graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by omega)
  have hvk : natEmbed hV k ∈ₛ graphVert hV (j2Sub hV i) := by
    rcases hi with rfl | rfl
    · rw [j2Sub, graphVert_descSubgraph_j2Graph_zero]; exact (natEmbed_mem_iff_lt hV).mpr hk
    · rw [j2Sub, graphVert_descSubgraph_j2Graph_one]; exact (natEmbed_mem_iff_lt hV).mpr hk
  exact descSubgraph_descSubgraph hV (isAPG_j2Graph hV).isDirectedGraph hvi hvk

private lemma mem_s_j2_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {z : V} :
    z ∈ₛ unionSet hV (descSubgraphSet hV (j2Sub hV 0)) (descSubgraphSet hV (j2Sub hV 1)) ↔
      ∃ k < 4, z = j2Sub hV k := by
  have hgv0 : graphVert hV (j2Sub hV 0) = natEmbed hV 4 := graphVert_descSubgraph_j2Graph_zero hV
  have hgv1 : graphVert hV (j2Sub hV 1) = natEmbed hV 4 := graphVert_descSubgraph_j2Graph_one hV
  rw [setMem_unionSet_iff, setMem_descSubgraphSet_iff, setMem_descSubgraphSet_iff, hgv0, hgv1]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;>
      obtain ⟨k, hk, rfl⟩ := (mem_natEmbed_iff hV).mp ha
    · exact ⟨k, hk, j2Sub_descSubgraph hV (Or.inl rfl) hk⟩
    · exact ⟨k, hk, j2Sub_descSubgraph hV (Or.inr rfl) hk⟩
  · rintro ⟨k, hk, rfl⟩
    exact Or.inl ⟨natEmbed hV k, (natEmbed_mem_iff_lt hV).mpr hk,
      (j2Sub_descSubgraph hV (Or.inl rfl) hk).symm⟩

private lemma b_j2_witness {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) :
    let s := unionSet hV (descSubgraphSet hV (j2Sub hV 0)) (descSubgraphSet hV (j2Sub hV 1))
    let b := finSet hV (((List.range 4).map fun k ↦
        kuratowskiPair hV (j2Sub hV k) (j2Sub hV k)) ++
      [kuratowskiPair hV (j2Sub hV 0) (j2Sub hV 1),
        kuratowskiPair hV (j2Sub hV 1) (j2Sub hV 0)])
    IsRegularRelOn hV b s ∧ RelCondIPlusOn hV b s ∧ RelSetPropCond2On hV b s ∧
      kuratowskiPair hV (j2Sub hV 0) (j2Sub hV 1) ∈ₛ b := by
  intro s b
  have hb_mem : ∀ u w : V, kuratowskiPair hV u w ∈ₛ b ↔
      (∃ k < 4, u = j2Sub hV k ∧ w = j2Sub hV k) ∨
        (u = j2Sub hV 0 ∧ w = j2Sub hV 1) ∨ (u = j2Sub hV 1 ∧ w = j2Sub hV 0) := fun u w ↦ by
    dsimp only [b]
    rw [setMem_finSet_iff, List.mem_append, List.mem_map, List.mem_cons, List.mem_singleton]
    constructor
    · rintro (⟨k, hk, heq⟩ | heq | heq)
      · obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
        exact Or.inl ⟨k, List.mem_range.mp hk, rfl, rfl⟩
      · exact Or.inr (Or.inl ((kuratowskiPair_inj hV).mp heq))
      · exact Or.inr (Or.inr ((kuratowskiPair_inj hV).mp heq))
    · rintro (⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨k, List.mem_range.mpr hk, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hb_rel : IsRelOn hV b s := (isRelOn_iff hV).mpr fun p hp ↦ by
    dsimp only [b] at hp
    rw [setMem_finSet_iff, List.mem_append, List.mem_map, List.mem_cons, List.mem_singleton] at hp
    rcases hp with ⟨k, hk, rfl⟩ | rfl | rfl
    · exact ⟨_, _, (mem_s_j2_iff hV).mpr ⟨k, List.mem_range.mp hk, rfl⟩,
        (mem_s_j2_iff hV).mpr ⟨k, List.mem_range.mp hk, rfl⟩, rfl⟩
    · exact ⟨_, _, (mem_s_j2_iff hV).mpr ⟨0, by decide, rfl⟩,
        (mem_s_j2_iff hV).mpr ⟨1, by decide, rfl⟩, rfl⟩
    · exact ⟨_, _, (mem_s_j2_iff hV).mpr ⟨1, by decide, rfl⟩,
        (mem_s_j2_iff hV).mpr ⟨0, by decide, rfl⟩, rfl⟩
  have hb_eq_of_approx {u w : V} (hu : u ∈ₛ s) (hw : w ∈ₛ s)
      (hap : approxRel hV u w) : u = w := by
    obtain ⟨i, hi, rfl⟩ := (mem_s_j2_iff hV).mp hu
    obtain ⟨j, hj, rfl⟩ := (mem_s_j2_iff hV).mp hw
    by_cases hij : i = j
    · subst hij; rfl
    · exact (not_approxRel_descSubgraph_j2Graph hV hi hj hij hap).elim
  have hb_eq_of_iso {u w : V} (hu : u ∈ₛ s) (hw : w ∈ₛ s) (hiso : IsGraphIso hV u w) : u = w := by
    obtain ⟨i, hi, rfl⟩ := (mem_s_j2_iff hV).mp hu
    obtain ⟨j, hj, rfl⟩ := (mem_s_j2_iff hV).mp hw
    by_cases hij : i = j
    · subst hij; rfl
    · exact (not_isGraphIso_descSubgraph_j2Graph hV hi hj hij hiso).elim
  have hreg : IsRegularRelOn hV b s := by
    refine ⟨fun x hx ↦ let ⟨k, hk, heq⟩ := (mem_s_j2_iff hV).mp hx; heq ▸ j2Sub_isAPG hV hk,
      (isEquivOnRel_iff hV).mpr
        ⟨(isReflOnRel_iff hV).mpr ⟨hb_rel, fun x hx ↦ let ⟨k, hk, heq⟩ := (mem_s_j2_iff hV).mp hx
            (hb_mem _ _).mpr (Or.inl ⟨k, hk, heq, heq⟩)⟩,
         (isSymmOnRel_iff hV).mpr ⟨hb_rel, fun x y _ _ hxy ↦ ?_⟩,
         (isTransOnRel_iff hV).mpr ⟨hb_rel, fun x y z _ _ _ hxy hyz ↦ ?_⟩⟩,
      fun u w hu hw hap ↦ ?_, fun u w hu hw hiso ↦ ?_⟩
    · rcases (hb_mem x y).mp hxy with ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hb_mem _ _).mpr (Or.inl ⟨k, hk, rfl, rfl⟩)
      · exact (hb_mem _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact (hb_mem _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rcases (hb_mem x y).mp hxy with ⟨k, _, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hyz
      · rcases (hb_mem _ z).mp hyz with ⟨k, _, heq, rfl⟩ | ⟨heq, _⟩ | ⟨_, rfl⟩
        · obtain rfl := j2Sub_inj hV heq
          exact (hb_mem _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact ((by decide : 1 ≠ 0) (j2Sub_inj hV heq)).elim
        · exact (hb_mem _ _).mpr (Or.inl ⟨0, by decide, rfl, rfl⟩)
      · rcases (hb_mem _ z).mp hyz with ⟨k, _, heq, rfl⟩ | ⟨_, rfl⟩ | ⟨heq, _⟩
        · obtain rfl := j2Sub_inj hV heq
          exact (hb_mem _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact (hb_mem _ _).mpr (Or.inl ⟨1, by decide, rfl, rfl⟩)
        · exact ((by decide : 0 ≠ 1) (j2Sub_inj hV heq)).elim
    · rw [hb_eq_of_approx hu hw hap]
      obtain ⟨k, hk, rfl⟩ := (mem_s_j2_iff hV).mp hw
      exact (hb_mem _ _).mpr (Or.inl ⟨k, hk, rfl, rfl⟩)
    · rw [hb_eq_of_iso hu hw hiso]
      obtain ⟨k, hk, rfl⟩ := (mem_s_j2_iff hV).mp hw
      exact (hb_mem _ _).mpr (Or.inl ⟨k, hk, rfl, rfl⟩)
  have hnot_ext01 : ∀ {i : ℕ}, i = 0 ∨ i = 1 → ¬ IsRelSimExtOn hV b (j2Sub hV i) := by
    intro i hi hext
    have h0v : natEmbed hV 0 ∈ₛ graphVert hV (j2Sub hV i) := by
      rcases hi with rfl | rfl
      · rw [j2Sub, graphVert_descSubgraph_j2Graph_zero]
        exact (natEmbed_mem_iff_lt hV).mpr (by decide)
      · rw [j2Sub, graphVert_descSubgraph_j2Graph_one]
        exact (natEmbed_mem_iff_lt hV).mpr (by decide)
    have h1v : natEmbed hV 1 ∈ₛ graphVert hV (j2Sub hV i) := by
      rcases hi with rfl | rfl
      · rw [j2Sub, graphVert_descSubgraph_j2Graph_zero]
        exact (natEmbed_mem_iff_lt hV).mpr (by decide)
      · rw [j2Sub, graphVert_descSubgraph_j2Graph_one]
        exact (natEmbed_mem_iff_lt hV).mpr (by decide)
    have hrel01 : kuratowskiPair hV (descSubgraph hV (j2Sub hV i) (natEmbed hV 0))
        (descSubgraph hV (j2Sub hV i) (natEmbed hV 1)) ∈ₛ b := by
      rw [j2Sub_descSubgraph hV hi (by decide), j2Sub_descSubgraph hV hi (by decide)]
      exact (hb_mem _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    exact (by decide : 0 ≠ 1) (natEmbed_injective hV (hext.2 _ _ h0v h1v hrel01))
  have hc1 : RelCondIPlusOn hV b s :=
    (relCondIPlusOn_iff hV).mpr fun g g' _ _ _ _ hniso hm ↦ by
      rcases (hb_mem g g').mp hm with ⟨k, hk, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hniso (isGraphIso_refl hV (j2Sub_isAPG hV hk))).elim
      · exact ⟨hnot_ext01 (Or.inl rfl), hnot_ext01 (Or.inr rfl)⟩
      · exact ⟨hnot_ext01 (Or.inr rfl), hnot_ext01 (Or.inl rfl)⟩
  have hc2 : RelSetPropCond2On hV b s :=
    (relSetPropCond2On_iff hV).mpr fun g a hg hpp ha hane _ _ ↦ by
      obtain ⟨k, hk, rfl⟩ := (mem_s_j2_iff hV).mp hg
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · exact ((hasParentlessPoint_iff hV).mp hpp (hasParent_descSubgraph_j2Graph_zero hV)).elim
      · exact ((hasParentlessPoint_iff hV).mp hpp (hasParent_descSubgraph_j2Graph_one hV)).elim
      · exact ((hasParentlessPoint_iff hV).mp hpp (hasParent_descSubgraph_j2Graph_two hV)).elim
      · rw [j2Sub, graphVert_descSubgraph_j2Graph_three, setMem_singletonSet_iff] at ha
        rw [j2Sub, graphPoint_descSubgraph] at hane
        exact (hane ha).elim
  exact ⟨hreg, hc1, hc2, (hb_mem _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-- In $J_2$, $J_2[0] \sim_{\mathrm{m}} J_2[1]$ (`main.tex:547`). -/
theorem simSmallRel_descSubgraph_j2Graph {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) :
    simSmallRel hV (descSubgraph hV (j2Graph hV) (natEmbed hV 0))
      (descSubgraph hV (j2Graph hV) (natEmbed hV 1)) :=
  let hw := b_j2_witness hV
  (simSmallRel_iff hV).mpr
    ⟨j2Sub_isAPG hV (by decide), j2Sub_isAPG hV (by decide), _, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

/-- In $J_2$, $J_2[0] \sim_{\mathrm{m}_Q} J_2[1]$ for every `q : V` (`main.tex:556`). -/
theorem simSmallQRel_descSubgraph_j2Graph {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (q : V) :
    simSmallQRel hV q (descSubgraph hV (j2Graph hV) (natEmbed hV 0))
      (descSubgraph hV (j2Graph hV) (natEmbed hV 1)) :=
  let hw := b_j2_witness hV
  (simSmallQRel_iff hV).mpr ⟨j2Sub_isAPG hV (by decide), j2Sub_isAPG hV (by decide), _, hw.1,
    relCondIQPlusOn_of_relCondIPlusOn hV hw.2.1, hw.2.2.1, hw.2.2.2⟩

/-- $J_2$ is NOT $\sim_{\mathrm{m}}$-extensional (`main.tex:547`). -/
theorem not_isGraphSimExt_simSmallRel_j2Graph {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) : ¬ IsGraphSimExt hV (simSmallRel hV) (j2Graph hV) := fun hext ↦
  (by decide : 0 ≠ 1) (natEmbed_injective hV (hext.2 _ _
    ((graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide))
    ((graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide))
    (simSmallRel_descSubgraph_j2Graph hV)))

/-- $J_2$ is NOT $\sim_{\mathrm{m}_Q}$-extensional for any `q : V` (`main.tex:556`). -/
theorem not_isGraphSimExt_simSmallQRel_j2Graph {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (q : V) :
    ¬ IsGraphSimExt hV (simSmallQRel hV q) (j2Graph hV) := fun hext ↦
  (by decide : 0 ≠ 1) (natEmbed_injective hV (hext.2 _ _
    ((graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide))
    ((graphVert_j2Graph hV).symm ▸ (natEmbed_mem_iff_lt hV).mpr (by decide))
    (simSmallQRel_descSubgraph_j2Graph hV q)))

/-- Semantic separation (`main.tex:530,554`): for any bisimulation `sim`,
`IsAFASim hV (simSmallRel hV) → ¬ IsAFASim hV sim`. -/
theorem afa_simSmallRel_imp_not_afa_bisim {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {sim : V → V → Prop} (hbisim : IsBisimGraphRel hV sim) :
    IsAFASim hV (simSmallRel hV) → ¬ IsAFASim hV sim := fun hafa_m hafa_sim ↦
  not_isGraphSimExt_simSmallRel_j2Graph hV
    ((hafa_m (j2Graph hV) (isAPG_j2Graph hV)).mp
      ((hafa_sim (j2Graph hV) (isAPG_j2Graph hV)).mpr
        (isGraphSimExt_j2Graph_of_isBisimGraphRel hV hbisim)))

/-- Semantic separation (`main.tex:556`): for any `q : V` and any bisimulation `sim`,
`IsAFASim hV (simSmallQRel hV q) → ¬ IsAFASim hV sim`. -/
theorem afa_simSmallQRel_imp_not_afa_bisim {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (q : V) {sim : V → V → Prop} (hbisim : IsBisimGraphRel hV sim) :
    IsAFASim hV (simSmallQRel hV q) → ¬ IsAFASim hV sim := fun hafa_m hafa_sim ↦
  not_isGraphSimExt_simSmallQRel_j2Graph hV q
    ((hafa_m (j2Graph hV) (isAPG_j2Graph hV)).mp
      ((hafa_sim (j2Graph hV) (isAPG_j2Graph hV)).mpr
        (isGraphSimExt_j2Graph_of_isBisimGraphRel hV hbisim)))

/-- **Theorem 9(1)** (`main.tex:524`): $\sim_{\mathrm{m}}$ is provably regular in
$\mathrm{ZFC}^-$, $\mathrm{ZFC}^- + \mathrm{AFA}^{\sim_{\mathrm{m}}}$ is consistent relative to
$\mathrm{ZFC}^-$, and for every `ψ` such that $\mathrm{ZFC}^- \vdash$ "`ψ` is a regular
bisimulation", if $\mathrm{ZFC}^-$ is consistent then
$\mathrm{ZFC}^- \nvdash \mathrm{AFA}^{\sim_{\mathrm{m}}} \leftrightarrow \mathrm{AFA}^\psi$. -/
theorem thm9_1_simSmallRel :
    zfcMinusTheory.HilbertProves (isRegularGraphRelSentence (simSmallRelB 0 1)) ∧
      (zfcMinusTheory.IsSyntacticallyConsistent →
        Theory.IsSyntacticallyConsistent
          (insert (afaSimSentence (simSmallRelB 0 1)) zfcMinusTheory)) ∧
      ∀ ψ : Language.set.BoundedFormula Empty 2,
        zfcMinusTheory.HilbertProves (isRegularGraphRelSentence ψ ⊓ isBisimGraphRelSentence ψ) →
        zfcMinusTheory.IsSyntacticallyConsistent →
        ¬ zfcMinusTheory.HilbertProves
          ((afaSimSentence (simSmallRelB 0 1)).iff (afaSimSentence ψ)) := by
  refine ⟨hilbertProves_isRegularGraphRel_simSmallRel, cor6_1_rel_consistent, ?_⟩
  intro ψ hψ hcons hequiv
  obtain ⟨V⟩ :=
    PaperLib.FirstOrder.Language.Theory.isSyntacticallyConsistent_iff_isSatisfiable.mp
      (cor6_1_rel_consistent hcons)
  have hV : (V : Type) ⊨ zfcMinusTheory := (Theory.model_iff zfcMinusTheory).mpr fun σ hσ ↦
    Theory.realize_sentence_of_mem (insert (afaSimSentence (simSmallRelB 0 1)) zfcMinusTheory)
      (Set.mem_insert_of_mem _ hσ)
  have hafa_m : IsAFASim hV (simSmallRel hV) := by
    have hsat := (realize_afaSimSentence hV (simSmallRelB 0 1)).mp
      (Theory.realize_sentence_of_mem (insert (afaSimSentence (simSmallRelB 0 1)) zfcMinusTheory)
        (Set.mem_insert _ _))
    simpa only [realize_simSmallRelB hV, Matrix.cons_val_zero, Matrix.cons_val_one] using hsat
  have hbisim_ψ : IsBisimGraphRel hV (semGraphRel hV ψ) :=
    (realize_isBisimGraphRelSentence hV ψ).mp
      (by simpa only [Sentence.Realize, Formula.Realize,
            Subsingleton.elim (default : Empty → (V : Type)) Empty.elim] using
          hψ.and_right.sound (V : Type) default)
  have heqV : V ⊨ ((afaSimSentence (simSmallRelB 0 1)).iff (afaSimSentence ψ)) := by
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → (V : Type)) Empty.elim] using
      hequiv.sound (V : Type) default
  have heqV' : ((V : Type) ⊨ afaSimSentence (simSmallRelB 0 1)) ↔
      ((V : Type) ⊨ afaSimSentence ψ) := Formula.realize_iff.mp heqV
  rw [realize_afaSimSentence hV, realize_afaSimSentence hV] at heqV'
  have hafa_ψ : IsAFASim hV (semGraphRel hV ψ) :=
    heqV'.mp (by simpa only [realize_simSmallRelB hV, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hafa_m)
  exact afa_simSmallRel_imp_not_afa_bisim hV hbisim_ψ hafa_m hafa_ψ

/-- **Theorem 9(2)** (`main.tex:525`): assuming $\mathrm{ZFC}^-$ proves uniqueness of `eqQ` and
absoluteness of $\sim_{\mathrm{m}_Q}$ for $\mathbf{V}_c^{\sim_{\mathrm{m}_Q}}$,
$\sim_{\mathrm{m}_Q}$ is provably regular, $\mathrm{ZFC}^- + \mathrm{AFA}^{\sim_{\mathrm{m}_Q}}$
is consistent relative to $\mathrm{ZFC}^-$, and for every provably regular bisimulation `ψ`, if
$\mathrm{ZFC}^-$ is consistent then $\mathrm{ZFC}^- \nvdash \mathrm{AFA}^{\sim_{\mathrm{m}_Q}}
\leftrightarrow \mathrm{AFA}^\psi$. -/
theorem thm9_2_simSmallQRel (eqQ : Language.set.BoundedFormula Empty 1)
    (huniq : zfcMinusTheory.HilbertProves (existsUniqueSentence eqQ))
    (habs : zfcMinusTheory.HilbertProves (isAbsScottQuotSentence (simSmallQRelB eqQ 0 1))) :
    zfcMinusTheory.HilbertProves (isRegularGraphRelSentence (simSmallQRelB eqQ 0 1)) ∧
      (zfcMinusTheory.IsSyntacticallyConsistent →
        Theory.IsSyntacticallyConsistent
          (insert (afaSimSentence (simSmallQRelB eqQ 0 1)) zfcMinusTheory)) ∧
      ∀ ψ : Language.set.BoundedFormula Empty 2,
        zfcMinusTheory.HilbertProves (isRegularGraphRelSentence ψ ⊓ isBisimGraphRelSentence ψ) →
        zfcMinusTheory.IsSyntacticallyConsistent →
        ¬ zfcMinusTheory.HilbertProves
          ((afaSimSentence (simSmallQRelB eqQ 0 1)).iff (afaSimSentence ψ)) := by
  refine ⟨hilbertProves_isRegularGraphRel_simSmallQRel eqQ huniq,
    cor6_2_rel_consistent eqQ huniq habs, ?_⟩
  intro ψ hψ hcons hequiv
  obtain ⟨V⟩ :=
    PaperLib.FirstOrder.Language.Theory.isSyntacticallyConsistent_iff_isSatisfiable.mp
      (cor6_2_rel_consistent eqQ huniq habs hcons)
  have hV : (V : Type) ⊨ zfcMinusTheory := (Theory.model_iff zfcMinusTheory).mpr fun σ hσ ↦
    Theory.realize_sentence_of_mem
      (insert (afaSimSentence (simSmallQRelB eqQ 0 1)) zfcMinusTheory)
      (Set.mem_insert_of_mem _ hσ)
  have hV_uniq : (V : Type) ⊨ existsUniqueSentence eqQ := by
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → (V : Type)) Empty.elim] using
      huniq.sound (V : Type) default
  obtain ⟨q, hq⟩ := exists_iff_of_existsUnique hV_uniq
  have hafa_Q : IsAFASim hV (simSmallQRel hV q) := by
    have hsat := (realize_afaSimSentence hV (simSmallQRelB eqQ 0 1)).mp
      (Theory.realize_sentence_of_mem
        (insert (afaSimSentence (simSmallQRelB eqQ 0 1)) zfcMinusTheory) (Set.mem_insert _ _))
    simpa only [realize_simSmallQRelB hV eqQ q hq, Matrix.cons_val_zero, Matrix.cons_val_one]
      using hsat
  have hbisim_ψ : IsBisimGraphRel hV (semGraphRel hV ψ) :=
    (realize_isBisimGraphRelSentence hV ψ).mp
      (by simpa only [Sentence.Realize, Formula.Realize,
            Subsingleton.elim (default : Empty → (V : Type)) Empty.elim] using
          hψ.and_right.sound (V : Type) default)
  have heqV : V ⊨ ((afaSimSentence (simSmallQRelB eqQ 0 1)).iff (afaSimSentence ψ)) := by
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → (V : Type)) Empty.elim] using
      hequiv.sound (V : Type) default
  have heqV' : ((V : Type) ⊨ afaSimSentence (simSmallQRelB eqQ 0 1)) ↔
      ((V : Type) ⊨ afaSimSentence ψ) := Formula.realize_iff.mp heqV
  rw [realize_afaSimSentence hV, realize_afaSimSentence hV] at heqV'
  have hafa_ψ : IsAFASim hV (semGraphRel hV ψ) :=
    heqV'.mp (by simpa only [realize_simSmallQRelB hV eqQ q hq, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hafa_Q)
  exact afa_simSmallQRel_imp_not_afa_bisim hV q hbisim_ψ hafa_Q hafa_ψ

/-- Remark (`main.tex:559`): $\mathrm{AFA}^{\sim_{\mathrm{m}}}$ holds iff an APG is an exact
picture precisely when it is $\sim_{\mathrm{m}}$-extensional. -/
theorem isAFASim_simSmallRel_iff {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) :
    IsAFASim hV (simSmallRel hV) ↔
      ∀ g : V, IsAPG hV g → (IsExactPic hV g ↔ IsGraphSimExt hV (simSmallRel hV) g) :=
  isAFASim_iff hV

/-- Remark (`main.tex:559`): $\mathrm{AFA}^{\sim_{\mathrm{m}_Q}}$ holds iff an APG is an exact
picture precisely when it is $\sim_{\mathrm{m}_Q}$-extensional. -/
theorem isAFASim_simSmallQRel_iff {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (q : V) :
    IsAFASim hV (simSmallQRel hV q) ↔
      ∀ g : V, IsAPG hV g → (IsExactPic hV g ↔ IsGraphSimExt hV (simSmallQRel hV q) g) :=
  isAFASim_iff hV

end Theorem9Section

end Papers.arxiv_2608_21682
