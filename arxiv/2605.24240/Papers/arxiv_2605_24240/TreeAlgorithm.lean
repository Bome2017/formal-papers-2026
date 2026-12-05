module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernst Althaus, Benjamin Merlin Bumpus,
   James Fairbanks, Emilio Minichiello, Daniel Rosiak, "A Parameterized Algorithm for Testing
   whether the Limit of a Diagram is Empty", arXiv:2605.24240 (v1),
   https://arxiv.org/abs/2605.24240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24240.TreeGlueProofs

/-!
# Tree- and Forest-Shaped Structured Co-Decompositions and FPT Image Algorithms

This module formalizes the recursive tree-image and forest emptiness algorithms from the end of
Section 3 of Althaus, Bumpus, Fairbanks, Minichiello, and Rosiak (`arXiv:2605.24240`) under
standard Lean axioms, building on `Papers.«arxiv-2605.24240».TreeGlueProofs`:

1. **Diagram-Level Leaf-Peeling `treeImage` and Componentwise `forestInitial`**:
   Defines `treeImage` by induction on `|E(T)|` using leaf-edge filtering and glued sub-diagrams,
   proves `subobject_treeImage_eq_imageDiagram`, decomposes `InLim` across connected components
   (`inLim_iff_exists_connectedComponent_inLim`), and proves `forestInitial_eq_true_iff_inLim`.
2. **Step-Counted Oracle Algorithms `treeImageAlg` and `forestInLimAlg`**:
   Introduces the reusable query-translation combinators `mapOracleAlg` and `induceOracleAlg`,
   implements the step-counted oracle algorithms `treeImageAlg` and `forestInLimAlg` (using
   `finite_connectedComponent`) taking `(T, hT, obj)` / `(F, hF, obj)` and querying
   `diagramOracle d`, and proves exactness (`treeImageAlg_run`, `forestInLimAlg_run_iff_inLim`),
   `O(w² · |E|)` query bounds (`treeImageAlg_queries_le`, `forestInLimAlg_queries_le`), and
   `O(w² · |V|)` step bounds (`treeImageAlg_steps_le`, `forestInLimAlg_steps_le`).

## Main declarations

- `Papers.«arxiv-2605.24240».treeImage`,
  `Papers.«arxiv-2605.24240».subobject_treeImage_eq_imageDiagram`,
  `Papers.«arxiv-2605.24240».isTree_induce_connectedComponent_supp`,
  `Papers.«arxiv-2605.24240».inLim_iff_exists_connectedComponent_inLim`,
  `Papers.«arxiv-2605.24240».forestInitial`,
  `Papers.«arxiv-2605.24240».forestInitial_eq_true_iff_inLim`.
- `Papers.«arxiv-2605.24240».mapOracleAlg`, `Papers.«arxiv-2605.24240».induceOracleAlg`,
  `Papers.«arxiv-2605.24240».treeImageAlg`,
  `Papers.«arxiv-2605.24240».treeImageAlg_run`, `Papers.«arxiv-2605.24240».treeImageAlg_queries_le`,
  `Papers.«arxiv-2605.24240».treeImageAlg_steps_le`, `Papers.«arxiv-2605.24240».forestInLimAlg`,
  `Papers.«arxiv-2605.24240».forestInLimAlg_run_iff_inLim`,
  `Papers.«arxiv-2605.24240».forestInLimAlg_queries_le`,
  `Papers.«arxiv-2605.24240».forestInLimAlg_steps_le`.

## Source correspondence

References `main.tex` (`arXiv:2605.24240`):
- `\label{algo image}` & `\label{th tree algo correctness and running time}`
  (`main.tex:759–800`): `treeImage`, `subobject_treeImage_eq_imageDiagram`, `treeImageAlg`,
  `treeImageAlg_run`, `treeImageAlg_queries_le`, `treeImageAlg_steps_le`.
- `\label{cor inlim on forests solvable in fpt time}` & `\label{algo forestinitial}`
  (`main.tex:802–830`): `forestInitial`, `forestInitial_eq_true_iff_inLim`, `forestInLimAlg`,
  `forestInLimAlg_run_iff_inLim`, `forestInLimAlg_queries_le`, `forestInLimAlg_steps_le`.

## Formalization notes

In `arXiv:2605.24240`, Algorithm 1 chooses an arbitrary edge `e = xy` of the tree `T`, which fails
on internal edges such as `s(1, 2)` in `SimpleGraph.pathGraph 4`
(`algo1InternalEdgeCounterexampleDiagram` in `TreeGlueProofs.lean`). Restricting the edge choice to
a leaf edge `(x, y)` (supplied by `exists_isLeaf_adj_of_isTree`) yields the sound algorithm
formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2605_24240

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Papers.arxiv_2605_24240

universe u

/-! ### 1. Diagram-Level Recursive `treeImage` and `forestInitial` -/

section DiagramLevelAlgorithms

lemma eq_of_tree_edgeless {V : Type u} {G : SimpleGraph V} (hT : G.IsTree)
    (hEmpty : ¬ G.edgeSet.Nonempty) (u v : V) : u = v := by
  obtain ⟨p⟩ := hT.connected u v
  cases p with
  | nil => rfl
  | @cons _ w _ hadj _ => exact False.elim (hEmpty ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩)

lemma not_edgeSet_nonempty_of_card_le_zero {V : Type u} [Finite V] {G : SimpleGraph V}
    (hk : Nat.card G.edgeSet ≤ 0) : ¬ G.edgeSet.Nonempty := by
  have : Finite (Sym2 V) := Finite.of_surjective (Sym2.mk (α := V)).uncurry Sym2.mk_surjective
  rintro ⟨e, he⟩
  have hpos : 0 < Nat.card G.edgeSet := @Nat.card_pos G.edgeSet ⟨⟨e, he⟩⟩ _
  omega

private lemma subobject_edgeless_tree_eq {V : Type u} [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) (d : StructuredCoDecomp G FintypeCat.{0}) (hEmpty : ¬ G.edgeSet.Nonempty) :
    Subobject.mk (𝟙 d) = Subobject.mk ((imageDiagramToSelf _ _).app d) := by
  rw [subobject_mk_eq_iff_forall_range_eq]
  intro ⟨z⟩
  cases z with
  | vert v₀ =>
    rw [range_imageDiagramToSelf_app]; ext c
    simp only [NatTrans.id_app]
    change c ∈ Set.range (id : d.obj (op (.vert v₀)) → d.obj (op (.vert v₀))) ↔
      c ∈ Set.range (limit.π d (op (.vert v₀)))
    rw [Set.range_id, mem_range_limit_π_vert_iff]
    refine ⟨fun _ ↦ ⟨⟨fun v ↦ eqToHom (congrArg (fun w ↦ d.obj (op (.vert w)))
        (eq_of_tree_edgeless hT hEmpty v v₀).symm) c,
      fun e _ _ _ _ ↦ False.elim (hEmpty ⟨e.1, e.2⟩)⟩, by simp⟩, fun _ ↦ trivial⟩
  | edge e => exact False.elim (hEmpty ⟨e.1, e.2⟩)

/-- Fuel-indexed recursive leaf-peeling helper for `treeImage`. -/
noncomputable def treeImageAux :
    (k : ℕ) → {V : Type u} → [Finite V] → {G : SimpleGraph V} → G.IsTree →
      (d : StructuredCoDecomp G FintypeCat.{0}) → Nat.card G.edgeSet ≤ k → SubCoDecomp d
  | 0, _, _, _, _, d, _ => { diag := d, ι := 𝟙 d }
  | k + 1, _, _, G, hT, d, hk => by
    classical
    exact if hne : G.edgeSet.Nonempty then
      let x := (exists_isLeaf_adj_of_isTree hT hne).choose
      let hy := (exists_isLeaf_adj_of_isTree hT hne).choose_spec
      let y := hy.choose
      let hadj : G.Adj x y := hy.choose_spec.2
      let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
      let hbr : G.IsBridge s(x, y) :=
        SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
      let d' := filterDiagram d eCut
      have hcard := nat_card_edgeSet_eq_add_bridge hT hadj
      let res₁ := treeImageAux k (isTree_induce_bridgeLeftSet hT hadj)
        (restrictInduceCoDecomp d' (bridgeLeftSet G x y)) (by omega)
      let res₂ := treeImageAux k (isTree_induce_bridgeRightSet hT hadj)
        (restrictInduceCoDecomp d' (bridgeRightSet G x y)) (by omega)
      let g := glueSubdiagram d' hadj hbr res₁.diag res₁.ι res₂.diag res₂.ι
      let m := glueSubdiagramHom d' hadj hbr res₁.diag res₁.ι res₂.diag res₂.ι
      { diag := filterDiagram g eCut
        ι := filterDiagramHom g eCut ≫ m ≫ filterDiagramHom d eCut
        mono := by
          have : Mono (m ≫ filterDiagramHom d eCut) := mono_comp _ _
          exact mono_comp _ _ }
    else { diag := d, ι := 𝟙 d }

/-- Recursive leaf-peeling diagram-level `Image` computation on a finite tree `G`. -/
noncomputable def treeImage {V : Type u} [Finite V] {G : SimpleGraph V} (hT : G.IsTree)
    (d : StructuredCoDecomp G FintypeCat.{0}) : SubCoDecomp d :=
  treeImageAux (Nat.card G.edgeSet) hT d le_rfl

private lemma subobject_mk_eq_of_eq {C : Type*} [Category C] {W Z : C}
    {u v : W ⟶ Z} (h : u = v) [hm1 : Mono u] [hm2 : Mono v] :
    @Subobject.mk _ _ _ _ u hm1 = @Subobject.mk _ _ _ _ v hm2 := by
  subst h; rfl

private theorem subobject_treeImageAux_eq (k : ℕ) :
    ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (hT : G.IsTree)
      (d : StructuredCoDecomp G FintypeCat.{0}) (hk : Nat.card G.edgeSet ≤ k),
      Subobject.mk (treeImageAux k hT d hk).ι = Subobject.mk ((imageDiagramToSelf _ _).app d) := by
  induction k with
  | zero =>
    intro V _ G hT d hk
    exact subobject_edgeless_tree_eq hT d (not_edgeSet_nonempty_of_card_le_zero hk)
  | succ k ih =>
    intro V _ G hT d hk; classical
    by_cases hne : G.edgeSet.Nonempty
    · have hdite : treeImageAux (k + 1) hT d hk =
          let x := (exists_isLeaf_adj_of_isTree hT hne).choose
          let hy := (exists_isLeaf_adj_of_isTree hT hne).choose_spec
          let y := hy.choose
          let hadj : G.Adj x y := hy.choose_spec.2
          let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
          let hbr : G.IsBridge s(x, y) :=
            SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
          let d' := filterDiagram d eCut
          have hcard := nat_card_edgeSet_eq_add_bridge hT hadj
          let res₁ := treeImageAux k (isTree_induce_bridgeLeftSet hT hadj)
            (restrictInduceCoDecomp d' (bridgeLeftSet G x y)) (by omega)
          let res₂ := treeImageAux k (isTree_induce_bridgeRightSet hT hadj)
            (restrictInduceCoDecomp d' (bridgeRightSet G x y)) (by omega)
          let g := glueSubdiagram d' hadj hbr res₁.diag res₁.ι res₂.diag res₂.ι
          let m := glueSubdiagramHom d' hadj hbr res₁.diag res₁.ι res₂.diag res₂.ι
          { diag := filterDiagram g eCut
            ι := filterDiagramHom g eCut ≫ m ≫ filterDiagramHom d eCut
            mono := by
              have : Mono (m ≫ filterDiagramHom d eCut) := mono_comp _ _
              exact mono_comp _ _ } := dite_of_pos hne _ _
      let x := (exists_isLeaf_adj_of_isTree hT hne).choose
      let hy := (exists_isLeaf_adj_of_isTree hT hne).choose_spec
      let y := hy.choose
      let hx : G.IsLeaf x := hy.choose_spec.1
      let hadj : G.Adj x y := hy.choose_spec.2
      let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
      let hbr : G.IsBridge s(x, y) :=
        SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
      let d' := filterDiagram d eCut
      have hcard := nat_card_edgeSet_eq_add_bridge hT hadj
      let res₁ := treeImageAux k (isTree_induce_bridgeLeftSet hT hadj)
        (restrictInduceCoDecomp d' (bridgeLeftSet G x y)) (by omega)
      let res₂ := treeImageAux k (isTree_induce_bridgeRightSet hT hadj)
        (restrictInduceCoDecomp d' (bridgeRightSet G x y)) (by omega)
      have ih₁ := ih (isTree_induce_bridgeLeftSet hT hadj)
        (restrictInduceCoDecomp d' (bridgeLeftSet G x y)) (by omega)
      have ih₂ := ih (isTree_induce_bridgeRightSet hT hadj)
        (restrictInduceCoDecomp d' (bridgeRightSet G x y)) (by omega)
      have hcongr := subobject_filterGlueSubdiagram_congr d' hadj hbr ih₁ ih₂
      have hcomp := subobject_mk_comp_eq_of_eq (filterDiagramHom d eCut) hcongr
      have hLeaf : ∀ v ∈ bridgeLeftSet G x y, v = x := fun v hv ↦ by
        rwa [bridgeLeftSet_eq_singleton_of_isLeaf hadj hx, Set.mem_singleton_iff] at hv
      have hleaf := subobject_imageDiagram_eq_filterGlueImageDiagram_of_filtered_leaf
        d hadj hbr hLeaf
      have hSub : Subobject.mk (treeImageAux (k + 1) hT d hk).ι =
          Subobject.mk ((filterDiagramHom (glueSubdiagram d' hadj hbr res₁.diag res₁.ι
              res₂.diag res₂.ι) eCut ≫
            glueSubdiagramHom d' hadj hbr res₁.diag res₁.ι res₂.diag res₂.ι) ≫
              filterDiagramHom d eCut) :=
        (congrArg (fun r ↦ Subobject.mk r.ι) hdite).trans
          (subobject_mk_eq_of_eq (Category.assoc
            (filterDiagramHom (glueSubdiagram d' hadj hbr res₁.diag res₁.ι res₂.diag res₂.ι) eCut)
            (glueSubdiagramHom d' hadj hbr res₁.diag res₁.ι res₂.diag res₂.ι)
            (filterDiagramHom d eCut)).symm)
      exact hSub.trans (hcomp.trans hleaf.symm)
    · have hdite : treeImageAux (k + 1) hT d hk = { diag := d, ι := 𝟙 d } := dite_of_neg hne _ _
      have hSub : Subobject.mk (treeImageAux (k + 1) hT d hk).ι = Subobject.mk (𝟙 d) := by
        rw [hdite]
      exact hSub.trans (subobject_edgeless_tree_eq hT d hne)

/-- `treeImage hT d` computes the exact image subobject `Im(d)` of `d` on any finite tree `G`. -/
theorem subobject_treeImage_eq_imageDiagram {V : Type u} [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) (d : StructuredCoDecomp G FintypeCat.{0}) :
    Subobject.mk (treeImage hT d).ι = Subobject.mk ((imageDiagramToSelf _ _).app d) :=
  subobject_treeImageAux_eq (Nat.card G.edgeSet) hT d le_rfl

/-- Every connected component of a forest `G` induces a tree. -/
theorem isTree_induce_connectedComponent_supp {V : Type u} {G : SimpleGraph V}
    (hF : G.IsAcyclic) (c : G.ConnectedComponent) : (G.induce c.supp).IsTree := by
  have : Nonempty c.supp := c.nonempty_supp.to_subtype
  refine ⟨⟨fun u v ↦ ?_⟩, hF.induce c.supp⟩
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (u.2.trans v.2.symm)
  have hmem : ∀ {a b : V} (q : G.Walk a b), a ∈ c.supp → ∀ w ∈ q.support, w ∈ c.supp := by
    intro a b q ha; induction q with
    | nil => intro w hw; exact (List.mem_singleton.mp hw) ▸ ha
    | cons hadj _ ih =>
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
      · exact ha
      · exact ih ((SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans ha) w hw'
  exact ⟨p.induce c.supp (hmem p u.2)⟩

/-- For any finite simple graph `G`, `InLim d` holds if and only if the restriction of `d` to some
connected component of `G` has initial limit. -/
theorem inLim_iff_exists_connectedComponent_inLim {V : Type u} [Finite V] {G : SimpleGraph V}
    (d : StructuredCoDecomp G FintypeCat.{0}) :
    InLim d ↔ ∃ c : G.ConnectedComponent, InLim (restrictInduceCoDecomp d c.supp) := by
  simp only [inLim_fintypeCat_iff_isEmpty_limit, (limitEquivMatchingFamily _).isEmpty_congr]
  refine ⟨fun hEmpty ↦ ?_, fun ⟨c, hc⟩ ↦
    ⟨fun a ↦ hc.false (restrictMatchingFamilyInduce d c.supp a)⟩⟩
  by_contra hAll; push Not at hAll
  refine hEmpty.false
    ⟨fun v ↦ (hAll (G.connectedComponentMk v)).some ⟨v, rfl⟩, fun e u v hu hv ↦ ?_⟩
  let c := G.connectedComponentMk u
  have he_supp : ∀ z ∈ (e : Sym2 V), z ∈ c.supp := by
    rcases e with ⟨e₀, he₀⟩
    rcases Sym2.mk_surjective e₀ with ⟨⟨p, q⟩, heq⟩
    have hpq : G.Adj p q := G.mem_edgeSet.mp (by rw [← heq] at he₀; exact he₀)
    intro z hz
    have hu' : u ∈ s(p, q) := by simpa [← heq] using hu
    have hz' : z ∈ s(p, q) := by simpa [← heq] using hz
    rcases Sym2.mem_iff.mp hu' with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hz' with rfl | rfl
    · rfl
    · exact SimpleGraph.ConnectedComponent.eq.mpr hpq.symm.reachable
    · exact SimpleGraph.ConnectedComponent.eq.mpr hpq.reachable
    · rfl
  have hc := (hAll c).some.compat (liftInduceEdge e he_supp)
    (mem_liftInduceEdge e he_supp hu) (mem_liftInduceEdge e he_supp hv)
  have hmap_u := congrArg (fun k : d.obj (op (.vert u)) ⟶ d.obj (op (.edge e)) ↦
    k ((hAll c).some ⟨u, he_supp u hu⟩)) (induce_edge_map_eq d e he_supp hu)
  have hmap_v := congrArg (fun k : d.obj (op (.vert v)) ⟶ d.obj (op (.edge e)) ↦
    k ((hAll c).some ⟨v, he_supp v hv⟩)) (induce_edge_map_eq d e he_supp hv)
  simp only at hmap_u hmap_v
  have huv_c : G.connectedComponentMk v = c := he_supp v hv
  have h_eq : d.map (incHom e v hv).op ((hAll c).some ⟨v, he_supp v hv⟩) =
      d.map (incHom e v hv).op ((hAll (G.connectedComponentMk v)).some ⟨v, rfl⟩) := by
    have : ∀ (c' : G.ConnectedComponent) (hv' : v ∈ c'.supp), c' = c →
        (hAll c).some ⟨v, he_supp v hv⟩ = (hAll c').some ⟨v, hv'⟩ := by
      rintro c' hv' rfl; rfl
    rw [this (G.connectedComponentMk v) rfl huv_c]
  exact hmap_u.symm.trans ((congrArg (eqToHom (induce_edge_obj_eq d e he_supp)) hc).trans
    (hmap_v.trans h_eq))

/-- Diagram-level `ForestInitial` decision procedure running `treeImage` on each connected
component of a finite forest `G` and testing emptiness at a chosen vertex per component. -/
noncomputable def forestInitial {V : Type u} [Finite V] {G : SimpleGraph V} (hF : G.IsAcyclic)
    (d : StructuredCoDecomp G FintypeCat.{0}) : Bool := by
  classical
  exact decide (∃ c : G.ConnectedComponent,
    IsEmpty ((treeImage (isTree_induce_connectedComponent_supp hF c)
      (restrictInduceCoDecomp d c.supp)).diag.obj
      (op (.vert ⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩))))

/-- `forestInitial hF d` returns `true` if and only if `InLim d` holds. -/
theorem forestInitial_eq_true_iff_inLim {V : Type u} [Finite V] {G : SimpleGraph V}
    (hF : G.IsAcyclic) (d : StructuredCoDecomp G FintypeCat.{0}) :
    forestInitial hF d = true ↔ InLim d := by
  classical
  rw [forestInitial, decide_eq_true_iff, inLim_iff_exists_connectedComponent_inLim]
  refine exists_congr fun c ↦ ?_
  let d_c := restrictInduceCoDecomp d c.supp
  let hT_c := isTree_induce_connectedComponent_supp hF c
  let t : c.supp := ⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩
  have hRange := (subobject_mk_eq_iff_forall_range_eq _ _).mp
    (subobject_treeImage_eq_imageDiagram hT_c d_c) (op (.vert t))
  have hEmptyEq : IsEmpty ((treeImage hT_c d_c).diag.obj (op (.vert t))) ↔
      IsEmpty ((imageDiagram d_c).obj (op (.vert t))) := by
    rw [← Set.range_eq_empty_iff (f := (treeImage hT_c d_c).ι.app (op (.vert t))), hRange,
      Set.range_eq_empty_iff]
  rw [hEmptyEq, ← isInitial_fintypeCat_iff_isEmpty]
  exact ⟨inLim_of_isInitial_imageDiagram, fun h ↦ isInitial_imageDiagram_of_inLim h (op (.vert t))⟩

end DiagramLevelAlgorithms

/-! ### 2. `mapOracleAlg` Combinator and Step-Counted `treeImageAlg` & `forestInLimAlg` -/

section StepCountedAlgorithms

/-- Translate the query and answer types of a step-counted oracle algorithm along `f : Q₁ → Q₂`
and `g : ∀ q, A₂ (f q) → A₁ q`, preserving execution step and query counts. -/
def mapOracleAlg {Q₁ Q₂ : Type*} {A₁ : Q₁ → Type*} {A₂ : Q₂ → Type*} {R : Type*}
    (f : Q₁ → Q₂) (g : ∀ q, A₂ (f q) → A₁ q) :
    QueryComplexity.OracleAlg Q₁ A₁ R → QueryComplexity.OracleAlg Q₂ A₂ R
  | .pure r => .pure r
  | .step c next => .step c (mapOracleAlg f g next)
  | .query q next => .query (f q) (fun a₂ ↦ mapOracleAlg f g (next (g q a₂)))

@[simp, grind =]
theorem mapOracleAlg_run {Q₁ Q₂ : Type*} {A₁ : Q₁ → Type*} {A₂ : Q₂ → Type*} {R : Type*}
    (f : Q₁ → Q₂) (g : ∀ q, A₂ (f q) → A₁ q) (alg : QueryComplexity.OracleAlg Q₁ A₁ R)
    (O₂ : ∀ q₂ : Q₂, A₂ q₂) :
    (mapOracleAlg f g alg).run O₂ = alg.run (fun q₁ ↦ g q₁ (O₂ (f q₁))) := by
  induction alg with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q _ ih => exact ih (g q (O₂ (f q)))

@[simp, grind =]
theorem mapOracleAlg_steps {Q₁ Q₂ : Type*} {A₁ : Q₁ → Type*} {A₂ : Q₂ → Type*} {R : Type*}
    (f : Q₁ → Q₂) (g : ∀ q, A₂ (f q) → A₁ q) (alg : QueryComplexity.OracleAlg Q₁ A₁ R)
    (O₂ : ∀ q₂ : Q₂, A₂ q₂) :
    (mapOracleAlg f g alg).steps O₂ = alg.steps (fun q₁ ↦ g q₁ (O₂ (f q₁))) := by
  induction alg with
  | pure _ => rfl
  | step _ _ ih => simp only [mapOracleAlg, QueryComplexity.OracleAlg.steps_step, ih]
  | query q _ ih => simp only [mapOracleAlg, QueryComplexity.OracleAlg.steps_query, ih]

@[simp, grind =]
theorem mapOracleAlg_queries {Q₁ Q₂ : Type*} {A₁ : Q₁ → Type*} {A₂ : Q₂ → Type*} {R : Type*}
    (f : Q₁ → Q₂) (g : ∀ q, A₂ (f q) → A₁ q) (alg : QueryComplexity.OracleAlg Q₁ A₁ R)
    (O₂ : ∀ q₂ : Q₂, A₂ q₂) :
    (mapOracleAlg f g alg).queries O₂ = alg.queries (fun q₁ ↦ g q₁ (O₂ (f q₁))) := by
  induction alg with
  | pure _ => rfl
  | step _ _ ih => exact ih
  | query q _ ih => simp only [mapOracleAlg, QueryComplexity.OracleAlg.queries_query, ih]

/-- Lift a query on the induced subgraph `G.induce S` to a query on `G`. -/
def induceQueryMap {V : Type} (G : SimpleGraph V) (S : Set V)
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (q : DiagramQuery (G.induce S) (fun u ↦ obj ((barycentricInduce G S).op.obj u))) :
    DiagramQuery G obj :=
  ⟨⟨Sym2.map Subtype.val q.1.1, map_subtype_mem_edgeSet G S q.1⟩,
    ⟨q.2.1.1, sym2_mem_map_of_mem Subtype.val q.2.1.2⟩, q.2.2⟩

private lemma diagramOracle_comp_induceQueryMap {V : Type} {G : SimpleGraph V} (S : Set V)
    (d : StructuredCoDecomp G FintypeCat.{0}) :
    (fun q ↦ diagramOracle d (induceQueryMap G S d.obj q)) =
      diagramOracle (restrictInduceCoDecomp d S) := by
  funext ⟨e, ⟨v, hv⟩, a⟩
  have hm := congrArg (fun f : (restrictInduceCoDecomp d S).obj (op (.vert v)) ⟶
      (restrictInduceCoDecomp d S).obj (op (.edge e)) ↦ f a)
    (congrArg d.map (congrArg Quiver.Hom.op (barycentricInduce_map_incHom G S e v hv)))
  exact hm.symm

/-- Lift a step-counted oracle algorithm on `G.induce S` to an oracle algorithm on `G`,
preserving execution step and query counts. -/
def induceOracleAlg {V : Type} (G : SimpleGraph V) (S : Set V)
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0}) {R : Type*}
    (alg : QueryComplexity.OracleAlg
      (DiagramQuery (G.induce S) (fun u ↦ obj ((barycentricInduce G S).op.obj u)))
      (DiagramAns (G.induce S) (fun u ↦ obj ((barycentricInduce G S).op.obj u))) R) :
    QueryComplexity.OracleAlg (DiagramQuery G obj) (DiagramAns G obj) R :=
  mapOracleAlg (induceQueryMap G S obj) (fun _ a ↦ a) alg

@[simp]
lemma induceOracleAlg_run_diagramOracle {V : Type} {G : SimpleGraph V} (S : Set V)
    (d : StructuredCoDecomp G FintypeCat.{0}) {R : Type*}
    (alg : QueryComplexity.OracleAlg
      (DiagramQuery (G.induce S) (fun u ↦ d.obj ((barycentricInduce G S).op.obj u)))
      (DiagramAns (G.induce S) (fun u ↦ d.obj ((barycentricInduce G S).op.obj u))) R) :
    (induceOracleAlg G S d.obj alg).run (diagramOracle d) =
      alg.run (diagramOracle (restrictInduceCoDecomp d S)) :=
  (mapOracleAlg_run
    (A₁ := DiagramAns (G.induce S) (fun u ↦ d.obj ((barycentricInduce G S).op.obj u)))
    (A₂ := DiagramAns G d.obj) (induceQueryMap G S d.obj) (fun _ a ↦ a) alg
    (diagramOracle d)).trans (congrArg alg.run (diagramOracle_comp_induceQueryMap S d))

@[simp]
lemma induceOracleAlg_queries_diagramOracle {V : Type} {G : SimpleGraph V} (S : Set V)
    (d : StructuredCoDecomp G FintypeCat.{0}) {R : Type*}
    (alg : QueryComplexity.OracleAlg
      (DiagramQuery (G.induce S) (fun u ↦ d.obj ((barycentricInduce G S).op.obj u)))
      (DiagramAns (G.induce S) (fun u ↦ d.obj ((barycentricInduce G S).op.obj u))) R) :
    (induceOracleAlg G S d.obj alg).queries (diagramOracle d) =
      alg.queries (diagramOracle (restrictInduceCoDecomp d S)) :=
  (mapOracleAlg_queries
    (A₁ := DiagramAns (G.induce S) (fun u ↦ d.obj ((barycentricInduce G S).op.obj u)))
    (A₂ := DiagramAns G d.obj) (induceQueryMap G S d.obj) (fun _ a ↦ a) alg
    (diagramOracle d)).trans (congrArg alg.queries (diagramOracle_comp_induceQueryMap S d))

@[simp]
lemma induceOracleAlg_steps_diagramOracle {V : Type} {G : SimpleGraph V} (S : Set V)
    (d : StructuredCoDecomp G FintypeCat.{0}) {R : Type*}
    (alg : QueryComplexity.OracleAlg
      (DiagramQuery (G.induce S) (fun u ↦ d.obj ((barycentricInduce G S).op.obj u)))
      (DiagramAns (G.induce S) (fun u ↦ d.obj ((barycentricInduce G S).op.obj u))) R) :
    (induceOracleAlg G S d.obj alg).steps (diagramOracle d) =
      alg.steps (diagramOracle (restrictInduceCoDecomp d S)) :=
  (mapOracleAlg_steps
    (A₁ := DiagramAns (G.induce S) (fun u ↦ d.obj ((barycentricInduce G S).op.obj u)))
    (A₂ := DiagramAns G d.obj) (induceQueryMap G S d.obj) (fun _ a ↦ a) alg
    (diagramOracle d)).trans (congrArg alg.steps (diagramOracle_comp_induceQueryMap S d))

/-- Query the entire incidence map `d(e_v) : d(v) → d(e)` in `|d(v)|` oracle queries. -/
noncomputable def readIncMapAlg {V : Type} (T : SimpleGraph V)
    (obj : (BarycentricSubdivision T)ᵒᵖ → FintypeCat.{0})
    (e : T.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
    QueryComplexity.OracleAlg (DiagramQuery T obj) (DiagramAns T obj)
      (obj (op (.vert v)) → obj (op (.edge e))) :=
  let n := Nat.card (obj (op (.vert v)))
  let eqv : obj (op (.vert v)) ≃ Fin n := Finite.equivFin (obj (op (.vert v)))
  (QueryComplexity.OracleAlg.forRange fun i : Fin n ↦
    queryIncMap obj e v hv (eqv.symm i)).map fun arr a ↦ arr (eqv a)

private lemma readIncMapAlg_run {V : Type} {T : SimpleGraph V}
    (d : StructuredCoDecomp T FintypeCat.{0}) (e : T.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
    (readIncMapAlg T d.obj e v hv).run (diagramOracle d) = d.map (incHom e v hv).op := by
  funext a; simp [readIncMapAlg]

private lemma readIncMapAlg_queries {V : Type} {T : SimpleGraph V}
    (d : StructuredCoDecomp T FintypeCat.{0}) (e : T.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
    (readIncMapAlg T d.obj e v hv).queries (diagramOracle d) = Nat.card (d.obj (op (.vert v))) := by
  simp [readIncMapAlg]

private lemma readIncMapAlg_steps {V : Type} {T : SimpleGraph V}
    (d : StructuredCoDecomp T FintypeCat.{0}) (e : T.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
    (readIncMapAlg T d.obj e v hv).steps (diagramOracle d) = Nat.card (d.obj (op (.vert v))) := by
  simp [readIncMapAlg]

private def constrainedImage {V : Type} {G : SimpleGraph V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (U : ∀ v : V, Set (d.obj (op (.vert v)))) :
    ∀ z : BarycentricSubdivision G, Set (d.obj (op z))
  | .vert v => { c : d.obj (op (.vert v)) | ∃ a : MatchingFamily d, (∀ w, a w ∈ U w) ∧ a v = c }
  | .edge e => { c : d.obj (op (.edge e)) |
      ∃ a : MatchingFamily d, (∀ w, a w ∈ U w) ∧
        ∀ (v : V) (hv : v ∈ (e : Sym2 V)), d.map (incHom e v hv).op (a v) = c }

private lemma constrainedImage_univ_eq_range {V : Type} [Finite V] {G : SimpleGraph V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (z : BarycentricSubdivision G) :
    constrainedImage d (fun _ ↦ Set.univ) z =
      Set.range (((imageDiagramToSelf _ _).app d).app (op z)) := by
  rw [range_imageDiagramToSelf_app]
  cases z with
  | vert v =>
    ext c; rw [mem_range_limit_π_vert_iff]; simp [constrainedImage]
  | edge e =>
    obtain ⟨v₀, hv₀⟩ := exists_mem_edge_sym2 e
    ext c; rw [mem_range_limit_π_edge_iff d e hv₀]
    simp only [constrainedImage, Set.mem_univ, Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, _, ha⟩ ↦ ⟨a, ha v₀ hv₀⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, fun _ ↦ trivial, fun v hv ↦ (a.compat e hv hv₀).trans ha⟩⟩

/-- Complementarity between `bridgeRightSet` and `bridgeLeftSet`. -/
lemma mem_bridgeLeftSet_of_notMem_bridgeRightSet {V : Type} {G : SimpleGraph V}
    {x y v : V} (hvR : v ∉ bridgeRightSet G x y) : v ∈ bridgeLeftSet G x y := by
  rwa [bridgeRightSet_def, Set.mem_compl_iff, not_not] at hvR

/-- Every non-cut edge of a tree at a leaf bridge `(x, y)` lies on the right side. -/
lemma bridge_edge_forall_right_of_isLeaf {V : Type} {T : SimpleGraph V} {x y : V}
    (hx : T.IsLeaf x) (hadj : T.Adj x y) {e : T.edgeSet}
    (he : e ≠ ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩) :
    ∀ z ∈ (e : Sym2 V), z ∈ bridgeRightSet T x y := by
  rcases bridge_edge_trichotomy x y e with heSym | he₁ | he₂
  · exact False.elim (he (Subtype.ext heSym))
  · exfalso
    rcases e with ⟨e₀, he₀⟩
    rcases Sym2.mk_surjective e₀ with ⟨⟨u, v⟩, huv⟩
    have hS₁ := bridgeLeftSet_eq_singleton_of_isLeaf hadj hx
    have hu : u = x := by
      have h' : u ∈ e₀ := huv ▸ Sym2.mem_mk_left u v
      have hu1 := he₁ u h'; rwa [hS₁] at hu1
    have hv : v = x := by
      have h' : v ∈ e₀ := huv ▸ Sym2.mem_mk_right u v
      have hv1 := he₁ v h'; rwa [hS₁] at hv1
    have hadj_uv : T.Adj u v := by rw [← huv] at he₀; exact T.mem_edgeSet.mp he₀
    exact hadj_uv.ne (hu.trans hv.symm)
  · exact he₂

/-- Combine leaf-bag constraints with recursive image sets `I₂` across a leaf bridge `(x, y)`. -/
noncomputable def treeImageAlgCombine {V : Type} {T : SimpleGraph V} {x y : V}
    (hx : T.IsLeaf x) (hadj : T.Adj x y) (hbr : T.IsBridge s(x, y))
    (obj : (BarycentricSubdivision T)ᵒᵖ → FintypeCat.{0})
    (U : ∀ v : V, Set (obj (op (.vert v))))
    (fx : obj (op (.vert x)) → obj (op (.edge ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩)))
    (fy : obj (op (.vert y)) → obj (op (.edge ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩)))
    (I₂ : ∀ z : BarycentricSubdivision (T.induce (bridgeRightSet T x y)),
      Set (obj ((barycentricInduce T (bridgeRightSet T x y)).op.obj (op z)))) :
    ∀ z : BarycentricSubdivision T, Set (obj (op z)) := by
  classical
  exact fun
    | .vert v =>
      if hvR : v ∈ bridgeRightSet T x y then I₂ (.vert ⟨v, hvR⟩)
      else
        have hvx : v = x := by
          have hvL := mem_bridgeLeftSet_of_notMem_bridgeRightSet hvR
          rwa [bridgeLeftSet_eq_singleton_of_isLeaf hadj hx, Set.mem_singleton_iff] at hvL
        { a ∈ U v | ∃ b ∈ I₂ (.vert ⟨y, mem_bridgeRightSet_self hbr⟩),
          fx ((eqToHom (by subst hvx; rfl) : obj (op (.vert v)) ⟶ obj (op (.vert x))) a) =
            fy b }
    | .edge e =>
      let eCut : T.edgeSet := ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩
      if he : e = eCut then
        { c : obj (op (.edge e)) |
          ∃ a ∈ U x, ∃ b ∈ I₂ (.vert ⟨y, mem_bridgeRightSet_self hbr⟩),
            fx a = (eqToHom (by subst he; rfl) :
                obj (op (.edge e)) ⟶ obj (op (.edge eCut))) c ∧
              fy b = (eqToHom (by subst he; rfl) :
                obj (op (.edge e)) ⟶ obj (op (.edge eCut))) c }
      else
        have he₂ := bridge_edge_forall_right_of_isLeaf hx hadj he
        let hEq : obj (op (.edge e)) = obj ((barycentricInduce T (bridgeRightSet T x y)).op.obj
            (op (.edge (liftInduceEdge e he₂)))) := by
          change obj (op (.edge e)) = obj (op (.edge ⟨Sym2.map Subtype.val _, _⟩))
          congr 2; exact congrArg BarycentricSubdivision.edge
            (Subtype.ext (map_coe_liftInduceEdge e he₂).symm)
        { c : obj (op (.edge e)) |
          (eqToHom hEq : obj (op (.edge e)) ⟶ _) c ∈ I₂ (.edge (liftInduceEdge e he₂)) }

private lemma treeImageAlgCombine_vert_pos {V : Type} {T : SimpleGraph V} {x y : V}
    (hx : T.IsLeaf x) (hadj : T.Adj x y) (hbr : T.IsBridge s(x, y))
    (obj : (BarycentricSubdivision T)ᵒᵖ → FintypeCat.{0})
    (U : ∀ v : V, Set (obj (op (.vert v))))
    (fx : obj (op (.vert x)) → obj (op (.edge ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩)))
    (fy : obj (op (.vert y)) → obj (op (.edge ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩)))
    (I₂ : ∀ z : BarycentricSubdivision (T.induce (bridgeRightSet T x y)),
      Set (obj ((barycentricInduce T (bridgeRightSet T x y)).op.obj (op z))))
    {v : V} (hvR : v ∈ bridgeRightSet T x y) :
    treeImageAlgCombine hx hadj hbr obj U fx fy I₂ (.vert v) = I₂ (.vert ⟨v, hvR⟩) := by
  classical exact dite_of_pos hvR _ _

private lemma treeImageAlgCombine_vert_self {V : Type} {T : SimpleGraph V} {x y : V}
    (hx : T.IsLeaf x) (hadj : T.Adj x y) (hbr : T.IsBridge s(x, y))
    (obj : (BarycentricSubdivision T)ᵒᵖ → FintypeCat.{0})
    (U : ∀ v : V, Set (obj (op (.vert v))))
    (fx : obj (op (.vert x)) → obj (op (.edge ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩)))
    (fy : obj (op (.vert y)) → obj (op (.edge ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩)))
    (I₂ : ∀ z : BarycentricSubdivision (T.induce (bridgeRightSet T x y)),
      Set (obj ((barycentricInduce T (bridgeRightSet T x y)).op.obj (op z)))) :
    treeImageAlgCombine hx hadj hbr obj U fx fy I₂ (.vert x) =
      { a ∈ U x | ∃ b ∈ I₂ (.vert ⟨y, mem_bridgeRightSet_self hbr⟩), fx a = fy b } := by
  classical
  have hxR : x ∉ bridgeRightSet T x y := fun h ↦ h (mem_bridgeLeftSet_self T x y)
  refine (dite_of_neg hxR _ _).trans ?_
  ext a; simp

private lemma treeImageAlgCombine_edge_cut {V : Type} {T : SimpleGraph V} {x y : V}
    (hx : T.IsLeaf x) (hadj : T.Adj x y) (hbr : T.IsBridge s(x, y))
    (obj : (BarycentricSubdivision T)ᵒᵖ → FintypeCat.{0})
    (U : ∀ v : V, Set (obj (op (.vert v))))
    (fx : obj (op (.vert x)) → obj (op (.edge ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩)))
    (fy : obj (op (.vert y)) → obj (op (.edge ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩)))
    (I₂ : ∀ z : BarycentricSubdivision (T.induce (bridgeRightSet T x y)),
      Set (obj ((barycentricInduce T (bridgeRightSet T x y)).op.obj (op z)))) :
    treeImageAlgCombine hx hadj hbr obj U fx fy I₂ (.edge ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩) =
      { c | ∃ a ∈ U x, ∃ b ∈ I₂ (.vert ⟨y, mem_bridgeRightSet_self hbr⟩),
        fx a = c ∧ fy b = c } := by
  classical
  refine (dite_of_pos (rfl : (⟨s(x, y), T.mem_edgeSet.mpr hadj⟩ : T.edgeSet) = _) _ _).trans ?_
  ext c; simp

private lemma treeImageAlgCombine_edge_ne {V : Type} {T : SimpleGraph V} {x y : V}
    (hx : T.IsLeaf x) (hadj : T.Adj x y) (hbr : T.IsBridge s(x, y))
    (obj : (BarycentricSubdivision T)ᵒᵖ → FintypeCat.{0})
    (U : ∀ v : V, Set (obj (op (.vert v))))
    (fx : obj (op (.vert x)) → obj (op (.edge ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩)))
    (fy : obj (op (.vert y)) → obj (op (.edge ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩)))
    (I₂ : ∀ z : BarycentricSubdivision (T.induce (bridgeRightSet T x y)),
      Set (obj ((barycentricInduce T (bridgeRightSet T x y)).op.obj (op z))))
    {e : T.edgeSet} (he : e ≠ ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩) :
    let he₂ := bridge_edge_forall_right_of_isLeaf hx hadj he
    let hEq : obj (op (.edge e)) = obj ((barycentricInduce T (bridgeRightSet T x y)).op.obj
        (op (.edge (liftInduceEdge e he₂)))) := by
      change obj (op (.edge e)) = obj (op (.edge ⟨Sym2.map Subtype.val _, _⟩))
      congr 2; exact congrArg BarycentricSubdivision.edge
        (Subtype.ext (map_coe_liftInduceEdge e he₂).symm)
    treeImageAlgCombine hx hadj hbr obj U fx fy I₂ (.edge e) =
      { c : obj (op (.edge e)) |
        (eqToHom hEq : obj (op (.edge e)) ⟶ _) c ∈ I₂ (.edge (liftInduceEdge e he₂)) } := by
  classical exact dite_of_neg he _ _

/-- Single leaf-peeling step for `treeImageAlgAux` on a tree with at least one edge. -/
noncomputable def treeImageAlgStep {V : Type} [Finite V] (T : SimpleGraph V)
    (hT : T.IsTree) {k : ℕ} (hk : Nat.card T.edgeSet ≤ k + 1) (hne : T.edgeSet.Nonempty)
    (obj : (BarycentricSubdivision T)ᵒᵖ → FintypeCat.{0})
    (U : ∀ v : V, Set (obj (op (.vert v))))
    (rec : ∀ {W : Type} [Finite W] (T' : SimpleGraph W), T'.IsTree → Nat.card T'.edgeSet ≤ k →
      (obj' : (BarycentricSubdivision T')ᵒᵖ → FintypeCat.{0}) →
      (∀ w : W, Set (obj' (op (.vert w)))) →
      QueryComplexity.OracleAlg (DiagramQuery T' obj') (DiagramAns T' obj')
        (∀ z : BarycentricSubdivision T', Set (obj' (op z)))) :
    QueryComplexity.OracleAlg (DiagramQuery T obj) (DiagramAns T obj)
      (∀ z : BarycentricSubdivision T, Set (obj (op z))) := by
  classical
  let x := (exists_isLeaf_adj_of_isTree hT hne).choose
  let hy := (exists_isLeaf_adj_of_isTree hT hne).choose_spec
  let y := hy.choose
  let hx : T.IsLeaf x := hy.choose_spec.1
  let hadj : T.Adj x y := hy.choose_spec.2
  let eCut : T.edgeSet := ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩
  let hbr : T.IsBridge s(x, y) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  let nx := Nat.card (obj (op (.vert x)))
  let ny := Nat.card (obj (op (.vert y)))
  let S₂ := bridgeRightSet T x y
  have hcard := nat_card_edgeSet_eq_add_bridge hT hadj
  have hk₂ : Nat.card (T.induce S₂).edgeSet ≤ k := by dsimp only [S₂]; omega
  exact
    (readIncMapAlg T obj eCut x (mem_edge_left_of_eq rfl)).bind fun fx ↦
    (readIncMapAlg T obj eCut y (mem_edge_right_of_eq rfl)).bind fun fy ↦
    .step (nx * ny + 1) <|
    let U' : ∀ v : V, Set (obj (op (.vert v))) := fun v ↦
      if hv : v = y then
        { b ∈ U v | ∃ a ∈ U x, fx a = fy ((eqToHom (by subst hv; rfl) :
            obj (op (.vert v)) ⟶ obj (op (.vert y))) b) }
      else U v
    (induceOracleAlg T S₂ obj
      (rec (T.induce S₂) (isTree_induce_bridgeRightSet hT hadj) hk₂
        (fun u ↦ obj ((barycentricInduce T S₂).op.obj u)) (fun w ↦ U' w.1))).bind fun I₂ ↦
    .step (nx * ny + 1) <| .pure (treeImageAlgCombine hx hadj hbr obj U fx fy I₂)

/-- Fuel-indexed auxiliary step-counted leaf-peeling algorithm for `treeImageAlg`. -/
noncomputable def treeImageAlgAux :
    (k : ℕ) → {V : Type} → [Finite V] → (T : SimpleGraph V) → T.IsTree →
      Nat.card T.edgeSet ≤ k →
      (obj : (BarycentricSubdivision T)ᵒᵖ → FintypeCat.{0}) →
      (∀ v : V, Set (obj (op (.vert v)))) →
      QueryComplexity.OracleAlg (DiagramQuery T obj) (DiagramAns T obj)
        (∀ z : BarycentricSubdivision T, Set (obj (op z)))
  | 0, _, _, T, _, hk, _, U =>
    .pure fun
      | .vert v => U v
      | .edge e => False.elim (not_edgeSet_nonempty_of_card_le_zero hk ⟨e.1, e.2⟩)
  | k + 1, _, _, T, hT, hk, obj, U => by
    classical
    exact if hne : T.edgeSet.Nonempty then
      treeImageAlgStep T hT hk hne obj U (treeImageAlgAux k)
    else
      .pure fun
        | .vert v => U v
        | .edge e => False.elim (hne ⟨e.1, e.2⟩)

/-- Step-counted FPT oracle algorithm computing the exact image subsets of `Im(d)` on a finite tree
`T` using only `(T, hT, obj)` and incidence-map queries. -/
noncomputable def treeImageAlg {V : Type} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (obj : (BarycentricSubdivision T)ᵒᵖ → FintypeCat.{0}) :
    QueryComplexity.OracleAlg (DiagramQuery T obj) (DiagramAns T obj)
      (∀ z : BarycentricSubdivision T, Set (obj (op z))) :=
  treeImageAlgAux (Nat.card T.edgeSet) T hT le_rfl obj (fun _ ↦ Set.univ)

private def singletonLeafMatchingFamily {V : Type} {T : SimpleGraph V}
    (d : StructuredCoDecomp T FintypeCat.{0}) {x y : V} (hadj : T.Adj x y) (hx : T.IsLeaf x)
    (a_x : d.obj (op (.vert x))) :
    MatchingFamily (restrictInduceCoDecomp d (bridgeLeftSet T x y)) :=
  ⟨fun u ↦ cast (congrArg (fun v ↦ (d.obj (op (.vert v)) : Type))
      (Set.mem_singleton_iff.mp (bridgeLeftSet_eq_singleton_of_isLeaf hadj hx ▸ u.2) :
        u.1 = x).symm) a_x,
   fun e u v _ _ ↦ by
     have hS₁ := bridgeLeftSet_eq_singleton_of_isLeaf hadj hx
     have hux : u.1 = x := Set.mem_singleton_iff.mp (hS₁ ▸ u.2)
     have hvx : v.1 = x := Set.mem_singleton_iff.mp (hS₁ ▸ v.2)
     have huv : u = v := Subtype.ext (hux.trans hvx.symm); subst huv; rfl⟩

private lemma singletonLeafMatchingFamily_apply {V : Type} {T : SimpleGraph V}
    (d : StructuredCoDecomp T FintypeCat.{0}) {x y : V} (hadj : T.Adj x y) (hx : T.IsLeaf x)
    (a_x : d.obj (op (.vert x))) :
    singletonLeafMatchingFamily d hadj hx a_x ⟨x, mem_bridgeLeftSet_self T x y⟩ = a_x := rfl

private lemma constrainedImage_edgeless {V : Type} {T : SimpleGraph V}
    (hT : T.IsTree) (d : StructuredCoDecomp T FintypeCat.{0}) (hEmpty : ¬ T.edgeSet.Nonempty)
    (U : ∀ v : V, Set (d.obj (op (.vert v)))) (z : BarycentricSubdivision T) :
    (match z with
      | .vert v => U v
      | .edge e => False.elim (hEmpty ⟨e.1, e.2⟩)) = constrainedImage d U z := by
  cases z with
  | vert v₀ =>
    ext c; simp only [constrainedImage, Set.mem_ofPred_eq]
    refine ⟨fun hc ↦ ⟨⟨fun v ↦ eqToHom (congrArg (fun w ↦ d.obj (op (.vert w)))
        (eq_of_tree_edgeless hT hEmpty v v₀).symm) c,
      fun e _ _ _ _ ↦ False.elim (hEmpty ⟨e.1, e.2⟩)⟩, fun w ↦ ?_, by simp⟩,
      fun ⟨a, haU, hav⟩ ↦ hav ▸ haU v₀⟩
    have hw := eq_of_tree_edgeless hT hEmpty w v₀; subst hw; simpa using hc
  | edge e => exact False.elim (hEmpty ⟨e.1, e.2⟩)

private lemma treeImageAlgAux_succ_pos {k : ℕ} {V : Type} [Finite V] (T : SimpleGraph V)
    (hT : T.IsTree) (hk : Nat.card T.edgeSet ≤ k + 1) (hne : T.edgeSet.Nonempty)
    (obj : (BarycentricSubdivision T)ᵒᵖ → FintypeCat.{0}) (U : ∀ v : V, Set (obj (op (.vert v)))) :
    treeImageAlgAux (k + 1) T hT hk obj U =
      treeImageAlgStep T hT hk hne obj U (treeImageAlgAux k) := by
  classical dsimp only [treeImageAlgAux]; exact dite_of_pos hne _ _

private lemma treeImageAlgAux_succ_neg {k : ℕ} {V : Type} [Finite V] (T : SimpleGraph V)
    (hT : T.IsTree) (hk : Nat.card T.edgeSet ≤ k + 1) (hne : ¬ T.edgeSet.Nonempty)
    (obj : (BarycentricSubdivision T)ᵒᵖ → FintypeCat.{0}) (U : ∀ v : V, Set (obj (op (.vert v)))) :
    treeImageAlgAux (k + 1) T hT hk obj U =
      .pure (fun | .vert v => U v | .edge e => False.elim (hne ⟨e.1, e.2⟩)) := by
  classical dsimp only [treeImageAlgAux]; exact dite_of_neg hne _ _

private theorem treeImageAlgAux_run (k : ℕ) :
    ∀ {V : Type} [Finite V] (T : SimpleGraph V) (hT : T.IsTree) (hk : Nat.card T.edgeSet ≤ k)
      (d : StructuredCoDecomp T FintypeCat.{0}) (U : ∀ v : V, Set (d.obj (op (.vert v))))
      (z : BarycentricSubdivision T),
      (treeImageAlgAux k T hT hk d.obj U).run (diagramOracle d) z = constrainedImage d U z := by
  induction k with
  | zero =>
    intro V _ T hT hk d U z
    exact constrainedImage_edgeless hT d (not_edgeSet_nonempty_of_card_le_zero hk) U z
  | succ k ih =>
    intro V _ T hT hk d U z; classical
    by_cases hne : T.edgeSet.Nonempty
    · rw [treeImageAlgAux_succ_pos T hT hk hne d.obj U]
      dsimp only [treeImageAlgStep]
      let x := (exists_isLeaf_adj_of_isTree hT hne).choose
      let hy := (exists_isLeaf_adj_of_isTree hT hne).choose_spec
      let y := hy.choose
      let hx : T.IsLeaf x := hy.choose_spec.1
      let hadj : T.Adj x y := hy.choose_spec.2
      let eCut : T.edgeSet := ⟨s(x, y), T.mem_edgeSet.mpr hadj⟩
      let hbr : T.IsBridge s(x, y) :=
        SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
      let S₂ := bridgeRightSet T x y
      let d₂ := restrictInduceCoDecomp d S₂
      have hS₁ : bridgeLeftSet T x y = {x} := bridgeLeftSet_eq_singleton_of_isLeaf hadj hx
      have hcard := nat_card_edgeSet_eq_add_bridge hT hadj
      have hk₂ : Nat.card (T.induce S₂).edgeSet ≤ k := by dsimp only [S₂]; omega
      let fx := d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op
      let fy := d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op
      let U' : ∀ v : V, Set (d.obj (op (.vert v))) := fun v ↦
        if hv : v = y then
          { b ∈ U v | ∃ a ∈ U x, fx a = fy ((eqToHom (by subst hv; rfl) :
              d.obj (op (.vert v)) ⟶ d.obj (op (.vert y))) b) }
        else U v
      let U₂ : ∀ w : S₂, Set (d₂.obj (op (.vert w))) := fun w ↦ U' w.1
      simp only [QueryComplexity.OracleAlg.run_bind, QueryComplexity.OracleAlg.run_step,
        QueryComplexity.OracleAlg.run_pure, readIncMapAlg_run, induceOracleAlg_run_diagramOracle]
      let I₂ : ∀ z₂ : BarycentricSubdivision (T.induce S₂),
          Set (d.obj ((barycentricInduce T S₂).op.obj (op z₂))) :=
        (treeImageAlgAux k (T.induce S₂) (isTree_induce_bridgeRightSet hT hadj) hk₂
          (fun u ↦ d.obj ((barycentricInduce T S₂).op.obj u)) (fun w ↦ U' w.1)).run
          (diagramOracle d₂)
      change treeImageAlgCombine hx hadj hbr d.obj U fx fy I₂ z = constrainedImage d U z
      have hIH : ∀ z₂ : BarycentricSubdivision (T.induce S₂),
          I₂ z₂ = constrainedImage d₂ U₂ z₂ :=
        fun z₂ ↦ ih (T.induce S₂) (isTree_induce_bridgeRightSet hT hadj) hk₂ d₂ U₂ z₂
      have glue_U (a_x : d.obj (op (.vert x))) (hax : a_x ∈ U x) (a₂ : MatchingFamily d₂)
          (ha₂ : ∀ w : S₂, a₂ w ∈ U₂ w)
          (hcut : fx a_x = fy (a₂ ⟨y, mem_bridgeRightSet_self hbr⟩)) :
          ∃ a : MatchingFamily d, (∀ w, a w ∈ U w) ∧ a x = a_x ∧ ∀ w : S₂, a w.1 = a₂ w := by
        let a₁ := singletonLeafMatchingFamily d hadj hx a_x
        have ha₁_x : a₁ ⟨x, mem_bridgeLeftSet_self T x y⟩ = a_x :=
          singletonLeafMatchingFamily_apply d hadj hx a_x
        let a := glueMatchingFamilyAcrossBridge d hadj hbr a₁ a₂ (ha₁_x ▸ hcut)
        have ha_x : a x = a_x :=
          (dite_of_pos (mem_bridgeLeftSet_self T x y) _ _).trans ha₁_x
        have ha_R (w : S₂) : a w.1 = a₂ w := dite_of_neg w.2 _ _
        refine ⟨a, fun w ↦ ?_, ha_x, ha_R⟩
        by_cases hwR : w ∈ S₂
        · rw [ha_R ⟨w, hwR⟩]; have hwU' := ha₂ ⟨w, hwR⟩
          dsimp only [U₂, U'] at hwU'; split_ifs at hwU' with hwy
          · exact hwU'.1
          · exact hwU'
        · have hwx : w = x := by
            have hwL := mem_bridgeLeftSet_of_notMem_bridgeRightSet hwR
            rwa [hS₁, Set.mem_singleton_iff] at hwL
          subst hwx; rw [ha_x]; exact hax
      have restrict_U (a : MatchingFamily d) (haU : ∀ w, a w ∈ U w) :
          ∀ w : S₂, restrictMatchingFamilyInduce d S₂ a w ∈ U₂ w := fun ⟨w, hw⟩ ↦ by
        rw [restrictMatchingFamilyInduce_apply]
        dsimp only [U₂, U']
        split_ifs with hwy
        · subst hwy
          exact ⟨haU y, a x, haU x, a.compat eCut (mem_edge_left_of_eq rfl)
            (mem_edge_right_of_eq rfl)⟩
        · exact haU w
      cases z with
      | vert v =>
        by_cases hvR : v ∈ S₂
        · refine (treeImageAlgCombine_vert_pos hx hadj hbr d.obj U fx fy I₂ hvR).trans ?_
          refine (hIH (.vert ⟨v, hvR⟩)).trans ?_
          ext c; simp only [constrainedImage, Set.mem_ofPred_eq]
          refine ⟨fun ⟨a₂, ha₂U, ha₂v⟩ ↦ ?_, fun ⟨a, haU, hav⟩ ↦
            ⟨restrictMatchingFamilyInduce d S₂ a, restrict_U a haU, hav⟩⟩
          have hyU' := ha₂U ⟨y, mem_bridgeRightSet_self hbr⟩
          dsimp only [U₂, U'] at hyU'; rw [dite_of_pos rfl] at hyU'
          obtain ⟨_, a_x, hax, hcut⟩ := hyU'
          obtain ⟨a, haU, _, haR⟩ := glue_U a_x hax a₂ ha₂U hcut
          exact ⟨a, haU, (haR ⟨v, hvR⟩).trans ha₂v⟩
        · have hvx : v = x := by
            have hvL := mem_bridgeLeftSet_of_notMem_bridgeRightSet hvR
            rwa [hS₁, Set.mem_singleton_iff] at hvL
          subst hvx
          refine (treeImageAlgCombine_vert_self hx hadj hbr d.obj U fx fy I₂).trans ?_
          rw [hIH (.vert ⟨y, mem_bridgeRightSet_self hbr⟩)]
          ext a_x; simp only [constrainedImage, Set.mem_ofPred_eq]
          refine ⟨fun ⟨hax, b, ⟨a₂, ha₂U, hb⟩, hcut⟩ ↦ ?_, fun ⟨a, haU, hax_eq⟩ ↦ ?_⟩
          · obtain ⟨a, haU, hax_eq, _⟩ :=
              glue_U a_x hax a₂ ha₂U (hcut.trans (congrArg fy hb.symm))
            exact ⟨a, haU, hax_eq⟩
          · subst hax_eq
            exact ⟨haU x, a y, ⟨restrictMatchingFamilyInduce d S₂ a, restrict_U a haU,
              restrictMatchingFamilyInduce_apply d S₂ a _⟩,
              a.compat eCut (mem_edge_left_of_eq rfl) (mem_edge_right_of_eq rfl)⟩
      | edge e =>
        by_cases he : e = eCut
        · subst he
          refine (treeImageAlgCombine_edge_cut hx hadj hbr d.obj U fx fy I₂).trans ?_
          rw [hIH (.vert ⟨y, mem_bridgeRightSet_self hbr⟩)]
          ext c; simp only [constrainedImage, Set.mem_ofPred_eq]
          refine ⟨fun ⟨a_x, hax, b, ⟨a₂, ha₂U, hb⟩, hac, hbc⟩ ↦ ?_, fun ⟨a, haU, hae⟩ ↦ ?_⟩
          · obtain ⟨a, haU, hax_eq, _⟩ :=
              glue_U a_x hax a₂ ha₂U (hac.trans (hbc.symm.trans (congrArg fy hb.symm)))
            refine ⟨a, haU, fun v hv ↦ ?_⟩
            exact (a.compat eCut hv (mem_edge_left_of_eq rfl)).trans (hax_eq.symm ▸ hac)
          · exact ⟨a x, haU x, a y, ⟨restrictMatchingFamilyInduce d S₂ a, restrict_U a haU,
              restrictMatchingFamilyInduce_apply d S₂ a _⟩,
              hae x (mem_edge_left_of_eq rfl), hae y (mem_edge_right_of_eq rfl)⟩
        · let he₂ := bridge_edge_forall_right_of_isLeaf hx hadj he
          refine (treeImageAlgCombine_edge_ne hx hadj hbr d.obj U fx fy I₂ he).trans ?_
          rw [hIH (.edge (liftInduceEdge e he₂))]
          ext c; simp only [constrainedImage, Set.mem_ofPred_eq]
          refine ⟨fun ⟨a₂, ha₂U, ha₂e⟩ ↦ ?_, fun ⟨a, haU, hae⟩ ↦ ?_⟩
          · have hyU' := ha₂U ⟨y, mem_bridgeRightSet_self hbr⟩
            dsimp only [U₂, U'] at hyU'; rw [dite_of_pos rfl] at hyU'
            obtain ⟨_, a_x, hax, hcut⟩ := hyU'
            obtain ⟨a, haU, _, haR⟩ := glue_U a_x hax a₂ ha₂U hcut
            refine ⟨a, haU, fun v hv ↦ ?_⟩
            have hspec := ha₂e ⟨v, he₂ v hv⟩ (mem_liftInduceEdge e he₂ hv)
            have hmap := congrArg (fun k : (restrictInduceCoDecomp d S₂).obj
                (op (.vert ⟨v, he₂ v hv⟩)) ⟶ d.obj (op (.edge e)) ↦
              k (a₂ ⟨v, he₂ v hv⟩)) (induce_edge_map_eq d e he₂ hv)
            exact (congrArg (d.map (incHom e v hv).op) (haR ⟨v, he₂ v hv⟩)).trans
              (hmap.symm.trans ((congrArg (eqToHom (induce_edge_obj_eq d e he₂)) hspec).trans
                (congrArg (fun k : d.obj (op (.edge e)) ⟶ d.obj (op (.edge e)) ↦ k c)
                  (eqToHom_trans _ _))))
          · refine ⟨restrictMatchingFamilyInduce d S₂ a, restrict_U a haU,
              fun ⟨v, hvS⟩ hv_lift ↦ ?_⟩
            have hv_e : v ∈ (e : Sym2 V) := by
              rw [← map_coe_liftInduceEdge e he₂]; exact sym2_mem_map_of_mem Subtype.val hv_lift
            have hmap := congrArg (fun k : (restrictInduceCoDecomp d S₂).obj
                (op (.vert ⟨v, he₂ v hv_e⟩)) ⟶ d.obj (op (.edge e)) ↦
              k (a v)) (induce_edge_map_eq d e he₂ hv_e)
            have hinj : Function.Injective (eqToHom (induce_edge_obj_eq d e he₂)) :=
              (mono_fintypeCat_iff_injective _).mp (mono_eqToHom _)
            apply hinj
            have hrestr := congrArg (eqToHom (induce_edge_obj_eq d e he₂))
              (congrArg (d₂.map (incHom (liftInduceEdge e he₂) ⟨v, hvS⟩ hv_lift).op)
                (restrictMatchingFamilyInduce_apply d S₂ a ⟨v, hvS⟩))
            exact hrestr.trans (hmap.trans ((hae v hv_e).trans
              (congrArg (fun k : d.obj (op (.edge e)) ⟶ d.obj (op (.edge e)) ↦ k c)
                (eqToHom_trans _ _)).symm))
    · rw [treeImageAlgAux_succ_neg T hT hk hne d.obj U]
      exact constrainedImage_edgeless hT d hne U z

/-- `treeImageAlg` computes the exact set-theoretic range of `Im(d) ↪ d` at every object `z` of
`BarycentricSubdivision T`. -/
theorem treeImageAlg_run {V : Type} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (d : StructuredCoDecomp T FintypeCat.{0}) (z : BarycentricSubdivision T) :
    (treeImageAlg T hT d.obj).run (diagramOracle d) z =
      Set.range (((imageDiagramToSelf _ _).app d).app (op z)) :=
  (treeImageAlgAux_run (Nat.card T.edgeSet) T hT le_rfl d _ z).trans
    (constrainedImage_univ_eq_range d z)

private theorem treeImageAlgAux_queries_le (k : ℕ) :
    ∀ {V : Type} [Finite V] (T : SimpleGraph V) (hT : T.IsTree) (hk : Nat.card T.edgeSet ≤ k)
      (d : StructuredCoDecomp T FintypeCat.{0}) (U : ∀ v : V, Set (d.obj (op (.vert v)))),
      (treeImageAlgAux k T hT hk d.obj U).queries (diagramOracle d) ≤
        4 * maxVertexCard d ^ 2 * Nat.card T.edgeSet := by
  induction k with
  | zero => intro _ _ _ _ _ _ _; simp [treeImageAlgAux]
  | succ k ih =>
    intro V _ T hT hk d U; classical
    by_cases hne : T.edgeSet.Nonempty
    · rw [treeImageAlgAux_succ_pos T hT hk hne d.obj U]
      dsimp only [treeImageAlgStep]
      simp only [QueryComplexity.OracleAlg.queries_bind, QueryComplexity.OracleAlg.queries_step,
        QueryComplexity.OracleAlg.queries_pure, readIncMapAlg_run, readIncMapAlg_queries,
        induceOracleAlg_queries_diagramOracle, Nat.add_zero]
      have hadj := (exists_isLeaf_adj_of_isTree hT hne).choose_spec.choose_spec.2
      have hcard := nat_card_edgeSet_eq_add_bridge hT hadj
      have hx_le := nat_card_vert_le_maxVertexCard d (exists_isLeaf_adj_of_isTree hT hne).choose
      have hy_le := nat_card_vert_le_maxVertexCard d
        (exists_isLeaf_adj_of_isTree hT hne).choose_spec.choose
      have hw₂ := maxVertexCard_restrictInduce_le d
        (bridgeRightSet T (exists_isLeaf_adj_of_isTree hT hne).choose
          (exists_isLeaf_adj_of_isTree hT hne).choose_spec.choose)
      have hrec (U₂) := (ih _ (isTree_induce_bridgeRightSet hT hadj) (by omega) _ U₂).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hw₂ 2)))
      have hstep : Nat.card (d.obj (op (.vert (exists_isLeaf_adj_of_isTree hT hne).choose))) +
          Nat.card (d.obj (op (.vert
            (exists_isLeaf_adj_of_isTree hT hne).choose_spec.choose))) ≤
          4 * maxVertexCard d ^ 2 := by nlinarith
      refine (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (hrec _))).trans ?_
      have h1 : Nat.card (d.obj (op (.vert (exists_isLeaf_adj_of_isTree hT hne).choose))) +
          (Nat.card (d.obj (op (.vert (exists_isLeaf_adj_of_isTree hT hne).choose_spec.choose))) +
            4 * maxVertexCard d ^ 2 * Nat.card (T.induce (bridgeRightSet T
              (exists_isLeaf_adj_of_isTree hT hne).choose
              (exists_isLeaf_adj_of_isTree hT hne).choose_spec.choose)).edgeSet) ≤
          4 * maxVertexCard d ^ 2 * (Nat.card (T.induce (bridgeRightSet T
            (exists_isLeaf_adj_of_isTree hT hne).choose
            (exists_isLeaf_adj_of_isTree hT hne).choose_spec.choose)).edgeSet + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      exact h1.trans (Nat.mul_le_mul_left _ (by omega))
    · rw [treeImageAlgAux_succ_neg T hT hk hne d.obj U]; simp

/-- `treeImageAlg` issues at most `4 * maxVertexCard d ^ 2 * Nat.card T.edgeSet` oracle queries. -/
theorem treeImageAlg_queries_le {V : Type} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (d : StructuredCoDecomp T FintypeCat.{0}) :
    (treeImageAlg T hT d.obj).queries (diagramOracle d) ≤
      4 * maxVertexCard d ^ 2 * Nat.card T.edgeSet :=
  treeImageAlgAux_queries_le (Nat.card T.edgeSet) T hT le_rfl d _

private theorem treeImageAlgAux_steps_le (k : ℕ) :
    ∀ {V : Type} [Finite V] (T : SimpleGraph V) (hT : T.IsTree) (hk : Nat.card T.edgeSet ≤ k)
      (d : StructuredCoDecomp T FintypeCat.{0}) (U : ∀ v : V, Set (d.obj (op (.vert v)))),
      (treeImageAlgAux k T hT hk d.obj U).steps (diagramOracle d) ≤
        8 * max 1 (maxVertexCard d) ^ 2 * Nat.card T.edgeSet := by
  induction k with
  | zero => intro _ _ _ _ _ _ _; simp [treeImageAlgAux]
  | succ k ih =>
    intro V _ T hT hk d U; classical
    by_cases hne : T.edgeSet.Nonempty
    · rw [treeImageAlgAux_succ_pos T hT hk hne d.obj U]
      dsimp only [treeImageAlgStep]
      simp only [QueryComplexity.OracleAlg.steps_bind, QueryComplexity.OracleAlg.steps_step,
        QueryComplexity.OracleAlg.steps_pure, readIncMapAlg_run, readIncMapAlg_steps,
        induceOracleAlg_steps_diagramOracle, Nat.add_zero]
      let W := max 1 (maxVertexCard d)
      have h1W : 1 ≤ W := le_max_left 1 _
      have hadj := (exists_isLeaf_adj_of_isTree hT hne).choose_spec.choose_spec.2
      have hcard := nat_card_edgeSet_eq_add_bridge hT hadj
      let nx := Nat.card (d.obj (op (.vert (exists_isLeaf_adj_of_isTree hT hne).choose)))
      let ny := Nat.card (d.obj (op (.vert
        (exists_isLeaf_adj_of_isTree hT hne).choose_spec.choose)))
      have hx_le : nx ≤ W := (nat_card_vert_le_maxVertexCard d _).trans (le_max_right 1 _)
      have hy_le : ny ≤ W := (nat_card_vert_le_maxVertexCard d _).trans (le_max_right 1 _)
      have hw₂ : max 1 (maxVertexCard (restrictInduceCoDecomp d
          (bridgeRightSet T (exists_isLeaf_adj_of_isTree hT hne).choose
            (exists_isLeaf_adj_of_isTree hT hne).choose_spec.choose))) ≤ W :=
        max_le_max le_rfl (maxVertexCard_restrictInduce_le d _)
      have hrec (U₂) := (ih _ (isTree_induce_bridgeRightSet hT hadj) (by omega) _ U₂).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hw₂ 2)))
      have hlocal : nx + ny + 2 * (nx * ny + 1) ≤ 8 * W ^ 2 := by nlinarith
      refine (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl
        (Nat.add_le_add le_rfl (Nat.add_le_add (hrec _) le_rfl)))).trans ?_
      have h1 : nx + (ny + (nx * ny + 1 +
          (8 * W ^ 2 * Nat.card (T.induce (bridgeRightSet T
            (exists_isLeaf_adj_of_isTree hT hne).choose
            (exists_isLeaf_adj_of_isTree hT hne).choose_spec.choose)).edgeSet +
            (nx * ny + 1)))) ≤
          8 * W ^ 2 * (Nat.card (T.induce (bridgeRightSet T
            (exists_isLeaf_adj_of_isTree hT hne).choose
            (exists_isLeaf_adj_of_isTree hT hne).choose_spec.choose)).edgeSet + 1) := by
        rw [Nat.mul_add, mul_one]; dsimp only [nx, ny] at hlocal ⊢; omega
      exact h1.trans (Nat.mul_le_mul_left _ (by omega))
    · rw [treeImageAlgAux_succ_neg T hT hk hne d.obj U]; simp

/-- `treeImageAlg` executes in at most `8 * max 1 (maxVertexCard d) ^ 2 * max 1 (Nat.card V)`
steps (`O(w² · |V(T)|)`). -/
theorem treeImageAlg_steps_le {V : Type} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (d : StructuredCoDecomp T FintypeCat.{0}) :
    (treeImageAlg T hT d.obj).steps (diagramOracle d) ≤
      8 * max 1 (maxVertexCard d) ^ 2 * max 1 (Nat.card V) := by
  have hE := hT.ncard_edgeSet_add_one
  rw [← Nat.card_coe_set_eq] at hE
  have hle : Nat.card T.edgeSet ≤ max 1 (Nat.card V) := by omega
  exact (treeImageAlgAux_steps_le (Nat.card T.edgeSet) T hT le_rfl d _).trans
    (Nat.mul_le_mul_left _ hle)

/-- `F.ConnectedComponent` is finite whenever `V` is finite. -/
lemma finite_connectedComponent {V : Type u} [Finite V] (F : SimpleGraph V) :
    Finite F.ConnectedComponent :=
  Finite.of_surjective F.connectedComponentMk Quot.exists_rep

/-- Step-counted FPT oracle algorithm deciding `InLim` on a finite forest `F` by running
`treeImageAlg` on each connected component and checking emptiness at a representative vertex. -/
noncomputable def forestInLimAlg {V : Type} [Finite V] (F : SimpleGraph V) (hF : F.IsAcyclic)
    (obj : (BarycentricSubdivision F)ᵒᵖ → FintypeCat.{0}) :
    QueryComplexity.OracleAlg (DiagramQuery F obj) (DiagramAns F obj) Bool := by
  classical
  have := finite_connectedComponent F
  let k := Nat.card F.ConnectedComponent
  let ec : F.ConnectedComponent ≃ Fin k := Finite.equivFin F.ConnectedComponent
  exact QueryComplexity.OracleAlg.foldFin k
    (fun acc i ↦
      let c := ec.symm i
      let t : c.supp := ⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩
      (induceOracleAlg F c.supp obj
        (treeImageAlg (F.induce c.supp) (isTree_induce_connectedComponent_supp hF c)
          (fun u ↦ obj ((barycentricInduce F c.supp).op.obj u)))).mapWithCost 1
        (fun I_c ↦ acc || decide (I_c (.vert t) = ∅)))
    false

private lemma fin_foldl_or_iff (n : ℕ) (f : Fin n → Bool) (init : Bool) :
    Fin.foldl n (fun acc i ↦ acc || f i) init = true ↔ init = true ∨ ∃ i : Fin n, f i = true := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ, ih]; simp only [Bool.or_eq_true]
    refine ⟨?_, ?_⟩
    · rintro ((h | h0) | ⟨i, hi⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, h0⟩
      · exact Or.inr ⟨i.succ, hi⟩
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inl (Or.inl h)
      · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Or.inl (Or.inr hi)
        · exact Or.inr ⟨j, hi⟩

/-- `forestInLimAlg` outputs `true` against `diagramOracle d` if and only if `InLim d` holds. -/
theorem forestInLimAlg_run_iff_inLim {V : Type} [Finite V] {F : SimpleGraph V} (hF : F.IsAcyclic)
    (d : StructuredCoDecomp F FintypeCat.{0}) :
    (forestInLimAlg F hF d.obj).run (diagramOracle d) = true ↔ InLim d := by
  classical
  have := finite_connectedComponent F
  let k := Nat.card F.ConnectedComponent
  let ec : F.ConnectedComponent ≃ Fin k := Finite.equivFin F.ConnectedComponent
  dsimp only [forestInLimAlg]
  rw [QueryComplexity.OracleAlg.run_foldFin]
  simp only [QueryComplexity.OracleAlg.run_mapWithCost, induceOracleAlg_run_diagramOracle]
  rw [fin_foldl_or_iff]
  simp only [Bool.false_eq_true, false_or, decide_eq_true_iff]
  rw [inLim_iff_exists_connectedComponent_inLim]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨ec.symm i, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨ec c, ?_⟩⟩
  · let c := ec.symm i
    let t : c.supp := ⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩
    have hi0 : (treeImageAlg (F.induce c.supp) (isTree_induce_connectedComponent_supp hF c)
        (restrictInduceCoDecomp d c.supp).obj).run
        (diagramOracle (restrictInduceCoDecomp d c.supp)) (.vert t) = ∅ := hi
    rw [treeImageAlg_run, Set.range_eq_empty_iff, ← isInitial_fintypeCat_iff_isEmpty] at hi0
    exact inLim_of_isInitial_imageDiagram hi0
  · let t : c.supp := ⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩
    have hc0 : (treeImageAlg (F.induce c.supp) (isTree_induce_connectedComponent_supp hF c)
        (restrictInduceCoDecomp d c.supp).obj).run
        (diagramOracle (restrictInduceCoDecomp d c.supp)) (.vert t) = ∅ := by
      rw [treeImageAlg_run, Set.range_eq_empty_iff, ← isInitial_fintypeCat_iff_isEmpty]
      exact isInitial_imageDiagram_of_inLim hc (op (.vert t))
    suffices ∀ c' : F.ConnectedComponent, c' = c →
        (treeImageAlg (F.induce c'.supp) (isTree_induce_connectedComponent_supp hF c')
          (fun u ↦ d.obj ((barycentricInduce F c'.supp).op.obj u))).run
          (diagramOracle (restrictInduceCoDecomp d c'.supp))
          (.vert ⟨c'.nonempty_supp.some, c'.nonempty_supp.some_mem⟩) = ∅ from
      this (ec.symm (ec c)) (ec.symm_apply_apply c)
    rintro _ rfl; exact hc0

private lemma sum_card_component_edges_le {V : Type} [Finite V] (F : SimpleGraph V)
    {k : ℕ} (ec : F.ConnectedComponent ≃ Fin k) :
    (∑ i : Fin k, Nat.card (F.induce (ec.symm i).supp).edgeSet) ≤ Nat.card F.edgeSet := by
  have : Finite (Sym2 V) := Finite.of_surjective (Sym2.mk (α := V)).uncurry Sym2.mk_surjective
  have _ : ∀ i : Fin k, Finite (Sym2 (ec.symm i).supp) := fun _ ↦
    Finite.of_surjective (Sym2.mk (α := _)).uncurry Sym2.mk_surjective
  let φ : (Σ i : Fin k, (F.induce (ec.symm i).supp).edgeSet) → F.edgeSet :=
    fun ⟨i, e⟩ ↦ ⟨Sym2.map Subtype.val e.1, map_subtype_mem_edgeSet F (ec.symm i).supp e⟩
  have hinj : Function.Injective φ := by
    intro ⟨i₁, e₁⟩ ⟨i₂, e₂⟩ h
    have hSym : Sym2.map Subtype.val e₁.1 = Sym2.map Subtype.val e₂.1 := congrArg Subtype.val h
    obtain ⟨u₁, hu₁⟩ := exists_mem_edge_sym2 e₁
    have hu₂ : u₁.1 ∈ Sym2.map Subtype.val e₂.1 := hSym ▸ sym2_mem_map_of_mem Subtype.val hu₁
    obtain ⟨u₂, _, hu_eq⟩ := Sym2.mem_map.mp hu₂
    have hi : i₁ = i₂ := ec.symm.injective (u₁.2.symm.trans (hu_eq ▸ u₂.2))
    subst hi
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Sym2.map.injective Subtype.val_injective hSym)))
  have hsum : (∑ i : Fin k, Nat.card (F.induce (ec.symm i).supp).edgeSet) =
      Nat.card (Σ i : Fin k, (F.induce (ec.symm i).supp).edgeSet) := by
    rw [Nat.card_sigma]
  exact hsum ▸ Nat.card_le_card_of_injective φ hinj

private lemma sum_card_component_verts_le {V : Type} [Finite V] (F : SimpleGraph V)
    {k : ℕ} (ec : F.ConnectedComponent ≃ Fin k) :
    (∑ i : Fin k, Nat.card (ec.symm i).supp) ≤ Nat.card V := by
  let φ : (Σ i : Fin k, (ec.symm i).supp) → V := fun ⟨_, v⟩ ↦ v.1
  have hinj : Function.Injective φ := by
    intro ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ (h : v₁.1 = v₂.1)
    have hi : i₁ = i₂ := ec.symm.injective (v₁.2.symm.trans (h ▸ v₂.2))
    subst hi; exact Sigma.ext rfl (heq_of_eq (Subtype.ext h))
  have hsum : (∑ i : Fin k, Nat.card (ec.symm i).supp) =
      Nat.card (Σ i : Fin k, (ec.symm i).supp) := by rw [Nat.card_sigma]
  exact hsum ▸ Nat.card_le_card_of_injective φ hinj

/-- `forestInLimAlg` issues at most `4 * maxVertexCard d ^ 2 * Nat.card F.edgeSet` queries. -/
theorem forestInLimAlg_queries_le {V : Type} [Finite V] {F : SimpleGraph V} (hF : F.IsAcyclic)
    (d : StructuredCoDecomp F FintypeCat.{0}) :
    (forestInLimAlg F hF d.obj).queries (diagramOracle d) ≤
      4 * maxVertexCard d ^ 2 * Nat.card F.edgeSet := by
  classical
  have := finite_connectedComponent F
  let k := Nat.card F.ConnectedComponent
  let ec : F.ConnectedComponent ≃ Fin k := Finite.equivFin F.ConnectedComponent
  rw [forestInLimAlg, QueryComplexity.OracleAlg.queries_foldFin_eq_sum]
  simp only [QueryComplexity.OracleAlg.queries_mapWithCost, induceOracleAlg_queries_diagramOracle]
  calc ∑ i : Fin k, (treeImageAlg (F.induce (ec.symm i).supp)
          (isTree_induce_connectedComponent_supp hF (ec.symm i))
          (restrictInduceCoDecomp d (ec.symm i).supp).obj).queries
          (diagramOracle (restrictInduceCoDecomp d (ec.symm i).supp))
      ≤ ∑ i : Fin k, 4 * maxVertexCard d ^ 2 * Nat.card (F.induce (ec.symm i).supp).edgeSet := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (treeImageAlg_queries_le _ _).trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (maxVertexCard_restrictInduce_le d _) 2)))
    _ = 4 * maxVertexCard d ^ 2 * ∑ i : Fin k, Nat.card (F.induce (ec.symm i).supp).edgeSet := by
        rw [Finset.mul_sum]
    _ ≤ 4 * maxVertexCard d ^ 2 * Nat.card F.edgeSet :=
        Nat.mul_le_mul_left _ (sum_card_component_edges_le F ec)

/-- `forestInLimAlg` executes in at most `16 * max 1 (maxVertexCard d) ^ 2 * max 1 (Nat.card V)`
steps (`O(w² · |V(F)|)`). -/
theorem forestInLimAlg_steps_le {V : Type} [Finite V] {F : SimpleGraph V} (hF : F.IsAcyclic)
    (d : StructuredCoDecomp F FintypeCat.{0}) :
    (forestInLimAlg F hF d.obj).steps (diagramOracle d) ≤
      16 * max 1 (maxVertexCard d) ^ 2 * max 1 (Nat.card V) := by
  classical
  have := finite_connectedComponent F
  let k := Nat.card F.ConnectedComponent
  let ec : F.ConnectedComponent ≃ Fin k := Finite.equivFin F.ConnectedComponent
  let W := max 1 (maxVertexCard d)
  have h1W : 1 ≤ W ^ 2 := by have : 1 ≤ W := le_max_left 1 _; nlinarith
  rw [forestInLimAlg, QueryComplexity.OracleAlg.steps_foldFin_eq_sum]
  simp only [QueryComplexity.OracleAlg.steps_mapWithCost, induceOracleAlg_steps_diagramOracle]
  calc ∑ i : Fin k, ((treeImageAlg (F.induce (ec.symm i).supp)
          (isTree_induce_connectedComponent_supp hF (ec.symm i))
          (restrictInduceCoDecomp d (ec.symm i).supp).obj).steps
          (diagramOracle (restrictInduceCoDecomp d (ec.symm i).supp)) + 1)
      ≤ ∑ i : Fin k, 16 * W ^ 2 * Nat.card (ec.symm i).supp := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        let c := ec.symm i
        have hc_pos : 1 ≤ Nat.card c.supp :=
          @Nat.card_pos c.supp c.nonempty_supp.to_subtype _
        have hmax_c : max 1 (Nat.card c.supp) = Nat.card c.supp := max_eq_right hc_pos
        have hw_c : max 1 (maxVertexCard (restrictInduceCoDecomp d c.supp)) ≤ W :=
          max_le_max le_rfl (maxVertexCard_restrictInduce_le d c.supp)
        have hst0 := treeImageAlg_steps_le (isTree_induce_connectedComponent_supp hF c)
          (restrictInduceCoDecomp d c.supp)
        rw [hmax_c] at hst0
        have hst : (treeImageAlg (F.induce c.supp) (isTree_induce_connectedComponent_supp hF c)
            (restrictInduceCoDecomp d c.supp).obj).steps
            (diagramOracle (restrictInduceCoDecomp d c.supp)) ≤
            8 * W ^ 2 * Nat.card c.supp :=
          hst0.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hw_c 2)))
        dsimp only [c] at hst
        nlinarith
    _ = 16 * W ^ 2 * ∑ i : Fin k, Nat.card (ec.symm i).supp := by rw [Finset.mul_sum]
    _ ≤ 16 * W ^ 2 * max 1 (Nat.card V) :=
        Nat.mul_le_mul_left _ ((sum_card_component_verts_le F ec).trans (le_max_right 1 _))

end StepCountedAlgorithms

end Papers.arxiv_2605_24240
