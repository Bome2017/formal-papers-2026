module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daheng Ju, "A new kind of anti-foundation
   axioms", arXiv:2608.21682 (v1), https://arxiv.org/abs/2608.21682v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21682.GraphsFamily
public import Papers.arxiv_2608_21682.SetProperty

/-!
# *-Graphs and the Non-*-Graph Reformulation of Condition (i)

This module formalizes the *-graph notion and its characterization from Section 5 of Daheng Ju,
*A new kind of anti-foundation axioms* (`arXiv:2608.21682`):

1. **`IsStarGraph`**: `IsStarGraph` ($G \cong G_0^*$ for some APG $G_0$ whose point has a parent),
   closure under isomorphism, and behavior under `rootExt`.
2. **Vertex-level characterization and `(i)` reformulation**:
   `isStarGraph_iff_hasParentlessPoint_exists_approxRel`, `not_isGraphExt_of_isStarGraph`,
   `not_isGraphSimExt_of_isStarGraph`, `descSubgraph_child_not_isStarGraph_of_isStarGraph`, and
   `setPropCond1_iff_nonStar`.
3. **Syntactic formulas**: `isStarGraphB`, `UniformFODef.isStarGraph`, and `hasParentlessPointB`,
   plus singleton-vertex extensionality helpers `isGraphSimExt_of_vert_singleton` and
   `isRelSimExtOn_of_vert_singleton`.

## Main declarations

* `Papers.arxiv_2608_21682.IsStarGraph`, `isStarGraph_iff_hasParentlessPoint_exists_approxRel`
* `Papers.arxiv_2608_21682.not_isGraphExt_of_isStarGraph`,
  `Papers.arxiv_2608_21682.not_isGraphSimExt_of_isStarGraph`,
  `Papers.arxiv_2608_21682.descSubgraph_child_not_isStarGraph_of_isStarGraph`,
  `Papers.arxiv_2608_21682.setPropCond1_iff_nonStar`
* `Papers.arxiv_2608_21682.isStarGraphB`, `Papers.arxiv_2608_21682.hasParentlessPointB`

## Source correspondence

* `main.tex` (`arXiv:2608.21682`): Section 5 (`421`).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2608_21682

open FirstOrder FirstOrder.Language

section StarGraphSection

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- A pointed graph `g` is a *\*-graph* (`main.tex:421`) if `g ≅ (g₀)^*` for some APG `g₀` whose
point has a parent in `g₀`. -/
def IsStarGraph (g : V) : Prop :=
  ∃ g₀ : V, IsAPG hV g₀ ∧ HasParent hV g₀ (graphPoint hV g₀) ∧ IsGraphIso hV g (rootExt hV g₀)

theorem isStarGraph_def (g : V) : IsStarGraph hV g =
    (∃ g₀ : V, IsAPG hV g₀ ∧ HasParent hV g₀ (graphPoint hV g₀) ∧
      IsGraphIso hV g (rootExt hV g₀)) := by rw [IsStarGraph]

@[simp] theorem isStarGraph_iff {g : V} : IsStarGraph hV g ↔
    ∃ g₀ : V, IsAPG hV g₀ ∧ HasParent hV g₀ (graphPoint hV g₀) ∧
      IsGraphIso hV g (rootExt hV g₀) := Iff.rfl

/-- `IsStarGraph hV` is closed under graph isomorphism. -/
theorem isStarGraph_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g')
    (h : IsStarGraph hV g') : IsStarGraph hV g :=
  let ⟨g₀, hg₀, hp, hiso'⟩ := h; ⟨g₀, hg₀, hp, isGraphIso_trans hV hiso hiso'⟩

theorem isStarGraph_iff_of_isGraphIso {g g' : V} (hiso : IsGraphIso hV g g') :
    IsStarGraph hV g ↔ IsStarGraph hV g' :=
  ⟨isStarGraph_of_isGraphIso hV (isGraphIso_symm hV hiso), isStarGraph_of_isGraphIso hV hiso⟩

theorem isAPG_of_isStarGraph {g : V} (h : IsStarGraph hV g) : IsAPG hV g :=
  let ⟨_, _, _, hiso⟩ := h; hiso.isAPG_left

theorem hasParentlessPoint_of_isStarGraph {g : V} (h : IsStarGraph hV g) :
    HasParentlessPoint hV g :=
  let ⟨_, hg₀, _, hiso⟩ := h
  (hasParentlessPoint_iff_of_isGraphIso hV hiso).mpr (hasParentlessPoint_rootExt hV hg₀)

theorem isStarGraph_rootExt_of_hasParent {g₀ : V} (hg₀ : IsAPG hV g₀)
    (hp : HasParent hV g₀ (graphPoint hV g₀)) : IsStarGraph hV (rootExt hV g₀) :=
  ⟨g₀, hg₀, hp, isGraphIso_refl hV (isAPG_rootExt hV hg₀)⟩

theorem isStarGraph_rootExt_iff {g₀ : V} (hg₀ : IsAPG hV g₀) : IsStarGraph hV (rootExt hV g₀) ↔
    IsStarGraph hV g₀ ∨ HasParent hV g₀ (graphPoint hV g₀) := by
  by_cases hp : HasParent hV g₀ (graphPoint hV g₀)
  · exact ⟨fun _ ↦ Or.inr hp, fun _ ↦ isStarGraph_rootExt_of_hasParent hV hg₀ hp⟩
  · rw [rootExt_of_not_hasParent hV hp]
    exact ⟨Or.inl, fun h ↦ h.elim id (fun h' ↦ (hp h').elim)⟩

theorem rootExt_edge_iff_of_hasParent {g u w : V}
    (hp : HasParent hV g (graphPoint hV g)) (hu : u ∈ₛ graphVert hV g) :
    kuratowskiPair hV u w ∈ₛ graphEdge hV (rootExt hV g) ↔
      kuratowskiPair hV u w ∈ₛ graphEdge hV g := by
  rw [rootExt_of_hasParent hV hp, graphEdge_mkGraph, setMem_unionSet_iff, setMem_cartProd_iff]
  exact or_iff_left fun ⟨_, _, ha, _, heq⟩ ↦ freshElem_not_setMem hV (graphVert hV g)
    ((((kuratowskiPair_inj hV).mp heq).1.trans ((setMem_singletonSet_iff hV).mp ha)) ▸ hu)

theorem graphChildren_rootExt_vert {g u : V} (hg : IsAPG hV g)
    (hp : HasParent hV g (graphPoint hV g)) (hu : u ∈ₛ graphVert hV g) :
    graphChildren hV (rootExt hV g) u = graphChildren hV g u := ext_of_model hV fun _ ↦ by
  rw [setMem_graphChildren_iff, setMem_graphChildren_iff, rootExt_edge_iff_of_hasParent hV hp hu,
    rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff]
  exact ⟨fun ⟨_, hed⟩ ↦ ⟨(hg.edge_mem hed).2, hed⟩, fun ⟨hb, hed⟩ ↦ ⟨Or.inl hb, hed⟩⟩

theorem graphChildren_rootExt_point {g : V} (hg : IsAPG hV g)
    (hp : HasParent hV g (graphPoint hV g)) :
    graphChildren hV (rootExt hV g) (graphPoint hV (rootExt hV g)) =
      graphChildren hV g (graphPoint hV g) := ext_of_model hV fun c ↦ by
  simp only [setMem_graphChildren_iff, rootExt_of_hasParent hV hp, graphVert_mkGraph,
    graphEdge_mkGraph, graphPoint_mkGraph, setMem_unionSet_iff, setMem_singletonSet_iff,
    setMem_cartProd_iff]
  exact ⟨fun ⟨_, hed⟩ ↦ hed.elim (fun h ↦ (freshElem_not_setMem hV _ (hg.edge_mem h).1).elim)
      fun ⟨_, _, _, hy, heq⟩ ↦ ((kuratowskiPair_inj hV).mp heq).2 ▸ hy,
    fun ⟨hc, hed⟩ ↦ ⟨Or.inl hc, Or.inr ⟨_, c, rfl, ⟨hc, hed⟩, rfl⟩⟩⟩

private lemma omegaSet_mem_of_succ_mem_succ' {k n : V} (hn : n ∈ₛ omegaSet hV)
    (hsk : succSet hV k ∈ₛ succSet hV n) : k ∈ₛ n :=
  ((setMem_succSet_iff hV).mp hsk).elim
    (fun hlt ↦ (mem_omegaSet_isTransitiveSet hV hn).mem_trans hlt
      ((setMem_succSet_iff hV).mpr (Or.inr rfl)))
    (fun heq ↦ heq ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl))

/-- If `h` has a parentless point and `a ≠ p_h`, then `p_h` is not in `V_{h[a]}`. -/
theorem not_point_mem_descSubgraph {h a : V} (hph : HasParentlessPoint hV h)
    (hane : a ≠ graphPoint hV h) :
    ¬ (graphPoint hV h ∈ₛ graphVert hV (descSubgraph hV h a)) := by
  intro hp_sub
  obtain ⟨_, n, v, hn, hvMap, hv0, hvn, hvEdge⟩ := (setMem_graphVert_descSubgraph_iff hV).mp hp_sub
  obtain ⟨m, _, rfl⟩ :=
    (omegaSet_zero_or_succ hV hn).resolve_left fun h0 ↦ hane (by rw [← hv0, ← h0, hvn])
  have hm_in : m ∈ₛ succSet hV m := (setMem_succSet_iff hV).mpr (Or.inr rfl)
  exact (hasParentlessPoint_iff hV).mp hph ⟨fnApp hV v m,
    (fnApp_mem_of_isMapInto hV hvMap ((setMem_succSet_iff hV).mpr (Or.inl hm_in))).2,
    hvn ▸ hvEdge m hm_in⟩

/-- Any non-root vertex `u` of an APG `h` belongs to `V_{h[c]}` for some root child
`c ∈ C_h(p_h)`. -/
theorem reachable_child_of_nonroot {h u : V} (hh : IsAPG hV h) (hu : u ∈ₛ graphVert hV h)
    (hune : u ≠ graphPoint hV h) :
    ∃ c : V, c ∈ₛ graphChildren hV h (graphPoint hV h) ∧
      u ∈ₛ graphVert hV (descSubgraph hV h c) := by
  obtain ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩ := hh.reachable hu
  let ps : Fin 5 → V :=
    ![h, succSet hV n, v, graphChildren hV h (graphPoint hV h), graphPoint hV h]
  let P : (Fin 6 → V) → Prop := fun xs ↦ xs 5 ∈ₛ xs 1 → ∃ y : V,
    kuratowskiPair hV (xs 5) y ∈ₛ xs 2 ∧
      (y = xs 4 ∨ ∃ c : V, c ∈ₛ xs 3 ∧ ReachableInGraph hV (xs 0) c y)
  have hP_def : FODefOn V P :=
    (FODefOn.of_mem 5 1).imp (((FODefOn.mem_kuratowskiPair hV 2 5 6).and ((FODefOn.of_eq 6 4).or
      (((FODefOn.of_mem 7 3).and (((UniformFODef.of_formula (BoundedFormula.reachableInGraphB
        (0 : Fin 8) 7 6)).congr fun _ _ hV _ ↦
          BoundedFormula.realize_reachableInGraphB hV 0 7 6 _ _).foDefOn V hV)).ex))).ex)
  obtain ⟨y, hny, hy_case⟩ := omegaSet_induction hV hP_def ps
    (fun _ ↦ ⟨_, (fnApp_mem_of_isMapInto hV hvMap (omegaSet_zero_mem_succ hV hn)).1, Or.inl hv0⟩)
    (fun k _ ih hsk ↦ by
      have hkn : k ∈ₛ n := omegaSet_mem_of_succ_mem_succ' hV hn hsk
      obtain ⟨y, hky, hy_c⟩ := ih ((setMem_succSet_iff hV).mpr (Or.inl hkn))
      have hy_eq : y = fnApp hV v k := (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hky).symm
      subst hy_eq; have hvsk := (fnApp_mem_of_isMapInto hV hvMap hsk).2
      refine ⟨_, (fnApp_mem_of_isMapInto hV hvMap hsk).1, Or.inr (hy_c.elim
        (fun hpt ↦ let hpt' : fnApp hV v k = graphPoint hV h := hpt
          ⟨_, (setMem_graphChildren_iff hV).mpr ⟨hvsk, hpt' ▸ hvEdge k hkn⟩,
            reachableInGraph_self hV hvsk⟩)
        fun ⟨c, hc, hrc⟩ ↦ ⟨c, hc, reachableInGraph_step hV hrc hvsk (hvEdge k hkn)⟩)⟩)
    n hn ((setMem_succSet_iff hV).mpr (Or.inr rfl))
  have hy_eq : y = u := (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hny).symm.trans hvn
  subst hy_eq
  exact hy_case.elim (fun hpt ↦ (hune hpt).elim)
    fun ⟨c, hc, hrc⟩ ↦ ⟨c, hc, (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hu, hrc⟩⟩

private lemma hasParent_descSubgraph_of_approxRel {g a : V}
    (ha : a ∈ₛ graphVert hV g) (hane : a ≠ graphPoint hV g)
    (hap : approxRel hV g (descSubgraph hV g a)) :
    HasParent hV (descSubgraph hV g a) (graphPoint hV (descSubgraph hV g a)) := by
  obtain ⟨c, hc_ch, ha_sub⟩ := reachable_child_of_nonroot hV hap.1 ha hane
  obtain ⟨c', hc'_ch, hsub_eq⟩ := hap.2.2.1 c hc_ch
  have hcc' : c = c' := by simpa [graphPoint_descSubgraph] using congrArg (graphPoint hV) hsub_eq
  subst hcc'
  have ha_self : a ∈ₛ graphVert hV (descSubgraph hV g a) :=
    (setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha, reachableInGraph_self hV ha⟩
  rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha_self] at hc'_ch
  obtain ⟨hc'_v, hed_ac⟩ := (setMem_graphChildren_iff hV).mp hc'_ch
  obtain ⟨_, n, v, hn, hvMap, hv0, hvn, hvEdge⟩ := (setMem_graphVert_descSubgraph_iff hV).mp ha_sub
  by_cases hn0 : n = emptySet hV
  · exact ⟨a, ha_self, by rw [graphPoint_descSubgraph,
      kuratowskiPair_mem_graphEdge_descSubgraph_iff]; exact ⟨(by rw [← hv0, ← hn0, hvn] : c = a)
      ▸ hed_ac, ha_self, ha_self⟩⟩
  · obtain ⟨m, hm, rfl⟩ := (omegaSet_zero_or_succ hV hn).resolve_left hn0
    have hm_in : m ∈ₛ succSet hV m := (setMem_succSet_iff hV).mpr (Or.inr rfl)
    have hm_s : m ∈ₛ succSet hV (succSet hV m) := (setMem_succSet_iff hV).mpr (Or.inl hm_in)
    have hp_c := (setMem_graphVert_descSubgraph_iff hV).mp <|
      (setMem_graphVert_descSubgraph_iff hV).mpr ⟨(fnApp_mem_of_isMapInto hV hvMap hm_s).2,
        reachableInGraph_of_path_mem hV ⟨hn, hvMap, hv0, hvn, hvEdge⟩ hm_s⟩
    have hp_a : fnApp hV v m ∈ₛ graphVert hV (descSubgraph hV g a) :=
      (setMem_graphVert_descSubgraph_iff hV).mpr
        ⟨hp_c.1, reachableInGraph_trans hV (reachableInGraph_of_edge hV ha hc'_v hed_ac) hp_c.2⟩
    exact ⟨_, hp_a, by rw [graphPoint_descSubgraph, kuratowskiPair_mem_graphEdge_descSubgraph_iff]
                       exact ⟨hvn ▸ hvEdge m hm_in, hp_a, ha_self⟩⟩

/-- A pointed graph `g` is a *\*-graph* if and only if `g` has a parentless point and
`g ≈ g[a]` for some non-root vertex `a ∈ V_g \ {p_g}`. -/
theorem isStarGraph_iff_hasParentlessPoint_exists_approxRel {g : V} :
    IsStarGraph hV g ↔
      HasParentlessPoint hV g ∧
        ∃ a : V, a ∈ₛ graphVert hV g ∧ a ≠ graphPoint hV g ∧
          approxRel hV g (descSubgraph hV g a) := by
  constructor
  · rintro ⟨g₀, hg₀, hp₀, hg, hgstar, f, hf⟩
    let pStar := freshElem hV (graphVert hV g₀)
    have hpStar_not : ¬ (pStar ∈ₛ graphVert hV g₀) := freshElem_not_setMem hV _
    have hpt_star : graphPoint hV (rootExt hV g₀) = pStar := by
      rw [rootExt_of_hasParent hV hp₀, graphPoint_mkGraph]
    have ha₀_star : graphPoint hV g₀ ∈ₛ graphVert hV (rootExt hV g₀) := by
      rw [rootExt_of_hasParent hV hp₀, graphVert_mkGraph, setMem_unionSet_iff]
      exact Or.inl hg₀.point_mem
    let finv := invFn hV f (graphVert hV g) (graphVert hV (rootExt hV g₀))
    have hfinv := isGraphIsoFun_inv hV hg.point_mem hf
    let a := fnApp hV finv (graphPoint hV g₀)
    have ha_v : a ∈ₛ graphVert hV g := (fnApp_mem_of_isMapInto hV hfinv.1.isMapInto ha₀_star).2
    have hane : a ≠ graphPoint hV g := fun heq ↦ hpStar_not <|
      (hpt_star ▸ (isInjOn_iff_fnApp hV hfinv.1.isMapInto).mp hfinv.1.isInjOn _ _ ha₀_star
        hgstar.point_mem (heq.trans hfinv.2.1.symm)) ▸ hg₀.point_mem
    have hch_eq : graphChildren hV g (graphPoint hV g) = graphChildren hV g a :=
      ext_of_model hV fun _ ↦ by
        rw [← hfinv.2.1, isGraphIsoFun_graphChildren hV hfinv hgstar.point_mem,
          isGraphIsoFun_graphChildren hV hfinv ha₀_star,
          (graphChildren_rootExt_point hV hg₀ hp₀).trans
            (graphChildren_rootExt_vert hV hg₀ hp₀ hg₀.point_mem).symm]
    refine ⟨(hasParentlessPoint_iff_of_isGraphIso hV ⟨hg, hgstar, f, hf⟩).mpr
        (hasParentlessPoint_rootExt hV hg₀), a, ha_v, hane, ?_⟩
    conv_lhs => rw [← descSubgraph_point hV hg]
    exact (approxRel_descSubgraph_iff hV hg hg.point_mem ha_v).mpr hch_eq
  · rintro ⟨hpp, a, ha_v, hane, hap⟩
    have hg := hap.1; have hga_apg := hap.2.1; let ga := descSubgraph hV g a
    have hp_ga := hasParent_descSubgraph_of_approxRel hV ha_v hane hap
    have hp_not_ga := not_point_mem_descSubgraph hV hpp hane
    have hch_eq : graphChildren hV g (graphPoint hV g) =
        graphChildren hV ga (graphPoint hV ga) := ext_of_model hV fun _ ↦
      ⟨fun hc ↦ let ⟨c', hc', e⟩ := hap.2.2.1 _ hc
          (by simpa [graphPoint_descSubgraph] using congrArg (graphPoint hV) e) ▸ hc',
       fun hc' ↦ let ⟨c₀, hc₀, e⟩ := hap.2.2.2 _ hc'
          (by simpa [graphPoint_descSubgraph] using congrArg (graphPoint hV) e) ▸ hc₀⟩
    let pStar := freshElem hV (graphVert hV ga)
    have hpStar_not : ¬ (pStar ∈ₛ graphVert hV ga) := freshElem_not_setMem hV _
    have hpt_ext : graphPoint hV (rootExt hV ga) = pStar := by
      rw [rootExt_of_hasParent hV hp_ga, graphPoint_mkGraph]
    have hv_ext : ∀ z : V, z ∈ₛ graphVert hV (rootExt hV ga) ↔
        z ∈ₛ graphVert hV ga ∨ z = pStar := fun z ↦ by
      rw [rootExt_of_hasParent hV hp_ga, graphVert_mkGraph, setMem_unionSet_iff,
        setMem_singletonSet_iff]
    have he_ext : ∀ u w : V, kuratowskiPair hV u w ∈ₛ graphEdge hV (rootExt hV ga) ↔
        kuratowskiPair hV u w ∈ₛ graphEdge hV ga ∨
          (u = pStar ∧ w ∈ₛ graphChildren hV ga (graphPoint hV ga)) := fun u w ↦ by
      rw [rootExt_of_hasParent hV hp_ga, graphEdge_mkGraph, setMem_unionSet_iff,
        setMem_cartProd_iff]
      exact or_congr_right ⟨fun ⟨_, _, hx, hy, e⟩ ↦ let ⟨h1, h2⟩ := (kuratowskiPair_inj hV).mp e
          ⟨h1 ▸ (setMem_singletonSet_iff hV).mp hx, h2 ▸ hy⟩,
        fun ⟨hu, hw⟩ ↦ ⟨u, w, (setMem_singletonSet_iff hV).mpr hu, hw, rfl⟩⟩
    have hv_g_cases : ∀ u : V, u ∈ₛ graphVert hV g → u = graphPoint hV g ∨ u ∈ₛ graphVert hV ga :=
      fun u hu ↦ (em (u = graphPoint hV g)).elim Or.inl fun hup ↦ by
        obtain ⟨c, hc, hu_c⟩ := reachable_child_of_nonroot hV hg hu hup
        rw [hch_eq, setMem_graphChildren_iff, graphPoint_descSubgraph] at hc
        have hc_g := ((setMem_graphVert_descSubgraph_iff hV).mp hc.1).1
        exact Or.inr ((setMem_graphVert_descSubgraph_iff hV).mpr ⟨hu, reachableInGraph_trans hV
          (reachableInGraph_of_edge hV ha_v hc_g
            ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp hc.2).1)
          ((setMem_graphVert_descSubgraph_iff hV).mp hu_c).2⟩)
    let f := insertSet hV (kuratowskiPair hV (graphPoint hV g) pStar) (idFn hV (graphVert hV ga))
    have hf_mem : ∀ x y : V, kuratowskiPair hV x y ∈ₛ f ↔
        (x = graphPoint hV g ∧ y = pStar) ∨ (x ∈ₛ graphVert hV ga ∧ y = x) := fun x y ↦ by
      rw [setMem_insertSet_iff, kuratowskiPair_inj, setMem_idFn_iff]
      exact or_congr_right ⟨fun ⟨_, hz, e⟩ ↦ let ⟨h1, h2⟩ := (kuratowskiPair_inj hV).mp e
          ⟨h1 ▸ hz, h2.trans h1.symm⟩, fun ⟨hx, hy⟩ ↦ ⟨x, hx, hy ▸ rfl⟩⟩
    have hf_map : IsMapInto hV f (graphVert hV g) (graphVert hV (rootExt hV ga)) :=
      (isMapInto_iff hV).mpr ⟨fun p hpf ↦ ((setMem_insertSet_iff hV).mp hpf).elim
        (fun h ↦ h ▸ ⟨_, _, hg.point_mem, (hv_ext pStar).mpr (Or.inr rfl), rfl⟩)
        (fun hid ↦ let ⟨z, hz, h⟩ := (setMem_idFn_iff hV).mp hid; h ▸
          ⟨z, z, ((setMem_graphVert_descSubgraph_iff hV).mp hz).1,
            (hv_ext z).mpr (Or.inl hz), rfl⟩),
        fun x hx ↦ (hv_g_cases x hx).elim
          (fun hpt ↦ ⟨pStar, (hf_mem _ _).mpr (Or.inl ⟨hpt, rfl⟩), fun _ hy ↦
            ((hf_mem _ _).mp hy).elim (·.2) fun hga ↦ (hp_not_ga (hpt ▸ hga.1)).elim⟩)
          (fun hga ↦ ⟨x, (hf_mem x x).mpr (Or.inr ⟨hga, rfl⟩), fun _ hy ↦
            ((hf_mem _ _).mp hy).elim (fun hpt ↦ (hp_not_ga (hpt.1 ▸ hga)).elim) (·.2)⟩)⟩
    have hf_pt : fnApp hV f (graphPoint hV g) = pStar :=
      fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) ((hf_mem _ _).mpr (Or.inl ⟨rfl, rfl⟩))
    have hf_ga : ∀ x : V, x ∈ₛ graphVert hV ga → fnApp hV f x = x := fun x hx ↦
      fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) ((hf_mem x x).mpr (Or.inr ⟨hx, rfl⟩))
    have hf_bij : IsBijInto hV f (graphVert hV g) (graphVert hV (rootExt hV ga)) :=
      (isBijInto_iff_fnApp hV).mpr ⟨hf_map, fun x₁ x₂ hx₁ hx₂ heq ↦ by
          rcases hv_g_cases x₁ hx₁ with rfl | h1 <;> rcases hv_g_cases x₂ hx₂ with rfl | h2
          · rfl
          · rw [hf_pt, hf_ga x₂ h2] at heq; exact (hpStar_not (heq ▸ h2)).elim
          · rw [hf_ga x₁ h1, hf_pt] at heq; exact (hpStar_not (heq.symm ▸ h1)).elim
          · rwa [hf_ga x₁ h1, hf_ga x₂ h2] at heq,
        fun y hy ↦ ((hv_ext y).mp hy).elim
          (fun hga ↦ ⟨y, ((setMem_graphVert_descSubgraph_iff hV).mp hga).1, hf_ga y hga⟩)
          (fun hp ↦ ⟨graphPoint hV g, hg.point_mem, hf_pt.trans hp.symm⟩)⟩
    refine ⟨ga, hga_apg, hp_ga, hg, isAPG_rootExt hV hga_apg, f, hf_bij, hpt_ext ▸ hf_pt,
      fun u w hu hw ↦ ?_⟩
    rw [he_ext]
    rcases hv_g_cases u hu with rfl | hu_ga <;> rcases hv_g_cases w hw with rfl | hw_ga
    · rw [hf_pt]; exact ⟨fun hed ↦ ((hasParentlessPoint_iff hV).mp hpp ⟨_, hg.point_mem, hed⟩).elim,
        fun hed ↦ hed.elim (fun h ↦ (hpStar_not (hga_apg.edge_mem h).1).elim)
          fun ⟨_, hc⟩ ↦ (hpStar_not ((setMem_graphChildren_iff hV).mp hc).1).elim⟩
    · rw [hf_pt, hf_ga w hw_ga]; exact ⟨fun hed ↦ Or.inr ⟨rfl, hch_eq ▸
          (setMem_graphChildren_iff hV).mpr ⟨hw, hed⟩⟩,
        fun hed ↦ hed.elim (fun h ↦ (hpStar_not (hga_apg.edge_mem h).1).elim)
          fun ⟨_, hc⟩ ↦ ((setMem_graphChildren_iff hV).mp (hch_eq.symm ▸ hc)).2⟩
    · rw [hf_ga u hu_ga, hf_pt]; exact ⟨fun hed ↦ ((hasParentlessPoint_iff hV).mp hpp
          ⟨u, hu, hed⟩).elim,
        fun hed ↦ hed.elim (fun h ↦ (hpStar_not (hga_apg.edge_mem h).2).elim)
          fun ⟨_, hc⟩ ↦ (hpStar_not ((setMem_graphChildren_iff hV).mp hc).1).elim⟩
    · rw [hf_ga u hu_ga, hf_ga w hw_ga]; exact ⟨fun hed ↦ Or.inl
          ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr ⟨hed, hu_ga, hw_ga⟩),
        fun hed ↦ hed.elim (fun h ↦ ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp h).1)
          fun ⟨hp, _⟩ ↦ (hpStar_not (hp ▸ hu_ga)).elim⟩

/-- Every \*-graph fails extensionality (`IsGraphExt`). -/
theorem not_isGraphExt_of_isStarGraph {g : V} (h : IsStarGraph hV g) : ¬ IsGraphExt hV g := by
  intro hext
  obtain ⟨_, a, ha, hane, hap⟩ := (isStarGraph_iff_hasParentlessPoint_exists_approxRel hV).mp h
  conv_lhs at hap => rw [← descSubgraph_point hV hext.1]
  exact hane ((isGraphExt_iff_approxExt hV).mp hext |>.2 _ _ hext.1.point_mem ha hap).symm

/-- Every \*-graph fails `sim`-extensionality for any regular graph relation `sim`. -/
theorem not_isGraphSimExt_of_isStarGraph {sim : V → V → Prop}
    (hreg : IsRegularGraphRel hV sim) {g : V} (h : IsStarGraph hV g) :
    ¬ IsGraphSimExt hV sim g :=
  fun hext ↦ not_isGraphExt_of_isStarGraph hV h (isGraphExt_of_isGraphSimExt hV hreg hext)

/-- Every \*-graph `g` has a non-root vertex `b` with `g ≈ g[b]` and `g[b]` not a \*-graph. -/
theorem descSubgraph_child_not_isStarGraph_of_isStarGraph {g : V} (h : IsStarGraph hV g) :
    ∃ b : V, b ∈ₛ graphVert hV g ∧ b ≠ graphPoint hV g ∧
      approxRel hV g (descSubgraph hV g b) ∧ ¬ IsStarGraph hV (descSubgraph hV g b) := by
  obtain ⟨_, b, hb, hbne, hap⟩ :=
    (isStarGraph_iff_hasParentlessPoint_exists_approxRel hV).mp h
  refine ⟨b, hb, hbne, hap, fun hstar ↦ ?_⟩
  exact (hasParentlessPoint_iff hV).mp (hasParentlessPoint_of_isStarGraph hV hstar)
    (hasParent_descSubgraph_of_approxRel hV hb hbne hap)

/-- Non-\*-graph reformulation of condition `(i)` (`main.tex:421`). -/
theorem setPropCond1_iff_nonStar {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim) :
    SetPropCond1 hV sim ↔
      ∀ g g' : V, ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' →
        ¬ IsGraphIso hV g g' → sim g g' →
        ¬ IsGraphSimExt hV sim g ∨ ¬ IsGraphSimExt hV sim g' := by
  rw [setPropCond1_iff_not_ext]
  refine ⟨fun h g g' _ _ hniso hsim ↦ h g g' hniso hsim, fun h g g' hniso hsim ↦ ?_⟩
  by_cases hg : IsStarGraph hV g
  · exact Or.inl (not_isGraphSimExt_of_isStarGraph hV hreg hg)
  · by_cases hg' : IsStarGraph hV g'
    · exact Or.inr (not_isGraphSimExt_of_isStarGraph hV hreg hg')
    · exact h g g' hg hg' hniso hsim

/-- Any APG with a singleton vertex set `{p_g}` is `sim`-extensional for every `sim`. -/
theorem isGraphSimExt_of_vert_singleton {sim : V → V → Prop} {g : V} (hg : IsAPG hV g)
    (hvert : graphVert hV g = singletonSet hV (graphPoint hV g)) : IsGraphSimExt hV sim g :=
  ⟨hg, fun _ _ h₁ h₂ _ ↦ by rw [hvert, setMem_singletonSet_iff] at h₁ h₂; exact h₁.trans h₂.symm⟩

/-- Any APG with a singleton vertex set `{p_g}` is `b`-extensional for every internal set `b`. -/
theorem isRelSimExtOn_of_vert_singleton {b g : V} (hg : IsAPG hV g)
    (hvert : graphVert hV g = singletonSet hV (graphPoint hV g)) : IsRelSimExtOn hV b g :=
  ⟨hg, fun _ _ h₁ h₂ _ ↦ by rw [hvert, setMem_singletonSet_iff] at h₁ h₂; exact h₁.trans h₂.symm⟩

end StarGraphSection

section StarGraphFormula

private def isStarGraphB1 : Language.set.BoundedFormula Empty 1 :=
  (BoundedFormula.isAPGB (Fin.last 1) ⊓
    BoundedFormula.letExistsB (BoundedFormula.eqGraphPointB (Fin.last 2) (Fin.last 1).castSucc)
      (BoundedFormula.hasParentB (Fin.last 1).castSucc (Fin.last 2)) ⊓
    BoundedFormula.letExistsB (BoundedFormula.eqRootExtB (Fin.last 2) (Fin.last 1).castSucc)
      (BoundedFormula.isGraphIsoB (0 : Fin 1).castSucc.castSucc (Fin.last 2))).ex

/-- Syntactic `Language.set.BoundedFormula` asserting `IsStarGraph hV (xs g)`. -/
def isStarGraphB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.plug1 isStarGraphB1 g

@[simp]
theorem realize_isStarGraphB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isStarGraphB g).Realize v xs ↔ IsStarGraph hV (xs g) := by
  simp only [isStarGraphB, isStarGraphB1, BoundedFormula.realize_plug1,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_isAPGB hV,
    BoundedFormula.realize_letExistsB, BoundedFormula.realize_eqGraphPointB hV,
    BoundedFormula.realize_hasParentB hV, BoundedFormula.realize_eqRootExtB hV,
    BoundedFormula.realize_isGraphIsoB hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, isStarGraph_iff]
  refine exists_congr fun g₀ ↦ ?_
  exact ⟨fun ⟨⟨hg₀, _, rfl, hp⟩, _, rfl, hiso⟩ ↦ ⟨hg₀, hp, hiso⟩,
    fun ⟨hg₀, hp, hiso⟩ ↦ ⟨⟨hg₀, _, rfl, hp⟩, _, rfl, hiso⟩⟩

theorem UniformFODef.isStarGraph {n : ℕ} (g : Fin n) :
    FirstOrder.Language.UniformFODef
      (fun V _ hV (xs : Fin n → V) ↦ IsStarGraph hV (xs g)) :=
  (FirstOrder.Language.UniformFODef.of_formula (isStarGraphB g)).congr
    fun _ _ hV _ ↦ realize_isStarGraphB hV g _ _

/-- Syntactic `Language.set.BoundedFormula` asserting `HasParentlessPoint hV (xs g)`. -/
def hasParentlessPointB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.letExistsB (BoundedFormula.eqGraphPointB (Fin.last n) g.castSucc)
    (BoundedFormula.hasParentB g.castSucc (Fin.last n)).not

@[simp] theorem realize_hasParentlessPointB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (hasParentlessPointB g).Realize v xs ↔ HasParentlessPoint hV (xs g) := by
  simp only [hasParentlessPointB, BoundedFormula.realize_letExistsB,
    BoundedFormula.realize_eqGraphPointB hV, BoundedFormula.realize_not,
    BoundedFormula.realize_hasParentB hV, Fin.snoc_last, Fin.snoc_castSucc, hasParentlessPoint_iff]
  exact ⟨fun ⟨_, rfl, h⟩ ↦ h, fun h ↦ ⟨_, rfl, h⟩⟩

end StarGraphFormula

end Papers.arxiv_2608_21682
