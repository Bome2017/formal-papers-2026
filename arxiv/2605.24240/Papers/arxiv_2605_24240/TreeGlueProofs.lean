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

public import Papers.arxiv_2605_24240.TreeGlue

/-!
# Repaired Glue-Then-Filter Image Theorems and Counterexamples on Trees

This module formalizes the counterexamples and sharp repaired glue-then-filter image theorems for
Section 3 of Althaus, Bumpus, Fairbanks, Minichiello, and Rosiak (`arXiv:2605.24240`) under
standard Lean axioms:

1. **Counterexamples on `SimpleGraph.pathGraph 4`**:
   - `prop311CounterexampleDiagram` (using `pathGraph4_isTree`, `pathGraph4_adj_1_2`, and
     `pathGraph4_isBridge_1_2`) refutes the unamended inclusion-only version of
     `\label{prop glue then filter is image}` and `\label{prop im d by glue then filter}`
     (`subobject_imageDiagram_ne_filterGlueImageDiagram_prop311` and
     `subobject_imageDiagram_ne_filterGlue_filtered_prop311`): an internal bridge `s(1, 2)` on
     `0 - 1 - 2 - 3` satisfying both one-sided pullback-image inclusions can fail
     `Im(d) = Filter(Glue(Im(d₁), Im(d₂)), s(1, 2))` and
     `Im(d) = Filter(Glue(Im(d'₁), Im(d'₂)), s(1, 2))` because vertices beyond `1` (`0`) are not
     re-filtered after gluing.
   - `algo1InternalEdgeCounterexampleDiagram` exhibits an empty-limit input with nonempty bags on
     `0 - 1 - 2 - 3` where splitting at the internal edge `s(1, 2)` leaves vertex `0` nonempty
     (`nonempty_filterGlue_filtered_algo1InternalEdge_vert0`), showing that recursive filtering
     requires either a leaf-bridge split or full-component re-propagation.
2. **Sharp Repaired Glue-Then-Filter Image Theorems**:
   - Proves unconditionally that `Im(d) ≤ Filter(Glue(Im(d₁), Im(d₂)), s(x, y))` across any bridge
     (`subobject_imageDiagram_le_filterGlueImageDiagram`).
   - Proves exact equality `Im(d) = Filter(Glue(Im(d₁), Im(d₂)), s(x, y))` whenever the images of
     `(Im d₁)(x)` and `(Im d₂)(y)` in `d(s(x, y))` coincide
     (`subobject_imageDiagram_eq_filterGlueImageDiagram_of_image_eq`) and unconditionally at any
     leaf bridge (`subobject_imageDiagram_eq_filterGlueImageDiagram_of_leaf`,
     `subobject_imageDiagram_eq_filterGlueImageDiagram_of_filtered_leaf`).

## Main declarations

- `Papers.«arxiv-2605.24240».prop311CounterexampleDiagram`,
  `Papers.«arxiv-2605.24240».subobject_imageDiagram_ne_filterGlueImageDiagram_prop311`,
  `Papers.«arxiv-2605.24240».subobject_imageDiagram_ne_filterGlue_filtered_prop311`.
- `Papers.«arxiv-2605.24240».algo1InternalEdgeCounterexampleDiagram`,
  `Papers.«arxiv-2605.24240».nonempty_filterGlue_filtered_algo1InternalEdge_vert0`.
- `Papers.«arxiv-2605.24240».subobject_imageDiagram_le_filterGlueImageDiagram`,
  `Papers.«arxiv-2605.24240».subobject_imageDiagram_eq_filterGlueImageDiagram_of_image_eq`,
  `Papers.«arxiv-2605.24240».subobject_imageDiagram_eq_filterGlueImageDiagram_of_leaf`,
  `Papers.«arxiv-2605.24240».subobject_imageDiagram_eq_filterGlueImageDiagram_of_filtered_leaf`.

## Source correspondence

References `main.tex` (`arXiv:2605.24240`):
- `\label{prop glue then filter is image}` (`main.tex:691–723`),
  `\label{prop im d by glue then filter}` (`main.tex:727–753`), and `\label{algo image}`
  (`main.tex:759–785`): counterexamples for internal-edge splits and sharp repaired leaf-bridge /
  equal-image theorems.

## Formalization notes

At an internal bridge `e = xy` of a tree `T`, local filtering at `e` updates only `(x, e, y)` and
does not propagate across edges further inside `T₁` or `T₂` (`prop311CounterexampleDiagram`,
`algo1InternalEdgeCounterexampleDiagram`). Equality holds whenever `e` is a leaf bridge or the
cut-edge images of `(Im d₁)(x)` and `(Im d₂)(y)` coincide.
-/

@[expose] public section

namespace Papers.arxiv_2605_24240

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Papers.arxiv_2605_24240

universe u w v₁ u₁ v₂ u₂

/-! ### 1. Explicit Counterexamples on `SimpleGraph.pathGraph 4` -/

section PathGraph4Counterexamples

/-- `SimpleGraph.pathGraph 4` (`0 - 1 - 2 - 3`) is a tree. -/
theorem pathGraph4_isTree : (SimpleGraph.pathGraph 4).IsTree :=
  SimpleGraph.isTree_pathGraph.mpr (by decide)

/-- Adjacency of the internal vertices `1` and `2` in `SimpleGraph.pathGraph 4`. -/
theorem pathGraph4_adj_1_2 : (SimpleGraph.pathGraph 4).Adj 1 2 := by
  simp [SimpleGraph.pathGraph_adj]

/-- The internal edge `s(1, 2)` is a bridge in `SimpleGraph.pathGraph 4`. -/
theorem pathGraph4_isBridge_1_2 : (SimpleGraph.pathGraph 4).IsBridge s(1, 2) :=
  SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp pathGraph4_isTree.isAcyclic pathGraph4_adj_1_2

/-- The edge `{0, 1}` of `SimpleGraph.pathGraph 4`. -/
def pathGraph4Edge01 : (SimpleGraph.pathGraph 4).edgeSet :=
  ⟨s((0 : Fin 4), 1), by simp [SimpleGraph.pathGraph_adj]⟩

/-- The internal edge `{1, 2}` of `SimpleGraph.pathGraph 4`. -/
def pathGraph4Edge12 : (SimpleGraph.pathGraph 4).edgeSet :=
  ⟨s((1 : Fin 4), 2), (SimpleGraph.pathGraph 4).mem_edgeSet.mpr pathGraph4_adj_1_2⟩

/-- The edge `{2, 3}` of `SimpleGraph.pathGraph 4`. -/
def pathGraph4Edge23 : (SimpleGraph.pathGraph 4).edgeSet :=
  ⟨s((2 : Fin 4), 3), by simp [SimpleGraph.pathGraph_adj]⟩

private lemma zero_mem_bridgeLeftSet_pathGraph4_1_2 :
    (0 : Fin 4) ∈ bridgeLeftSet (SimpleGraph.pathGraph 4) 1 2 :=
  SimpleGraph.Adj.reachable (by rw [SimpleGraph.deleteEdges_adj]; simp [SimpleGraph.pathGraph_adj])

private lemma bridgeLeftSet_pathGraph4_1_2_subset :
    ∀ {v : Fin 4}, v ∈ bridgeLeftSet (SimpleGraph.pathGraph 4) 1 2 → v = 0 ∨ v = 1 := by
  have hclosed : ((SimpleGraph.pathGraph 4).deleteEdges {s(1, 2)}).IsCompClosed
      ({(0 : Fin 4), 1} : Set (Fin 4)) := by
    intro a b ha hab; rw [SimpleGraph.deleteEdges_adj] at hab; obtain ⟨hadj, hne⟩ := hab
    fin_cases a <;> fin_cases b <;> simp_all [SimpleGraph.pathGraph_adj]
  have hwalk : ∀ {u v : Fin 4}
      (p : ((SimpleGraph.pathGraph 4).deleteEdges {s(1, 2)}).Walk u v),
      u ∈ ({(0 : Fin 4), 1} : Set (Fin 4)) → v ∈ ({(0 : Fin 4), 1} : Set (Fin 4)) := by
    intro u v p hu
    induction p with | nil => exact hu | cons hstep _ ih => exact ih (hclosed hu hstep)
  intro v ⟨p⟩; simpa using hwalk p (Or.inr rfl)

/-- Object family of `prop311CounterexampleDiagram`: `Bool` at vertices `0, 1, 2` and all edges,
and singleton `Unit` at vertex `3`. -/
def prop311CounterexampleObj :
    (BarycentricSubdivision (SimpleGraph.pathGraph 4))ᵒᵖ → FintypeCat.{0}
  | op (.vert v) => if v = 3 then FintypeCat.of Unit else FintypeCat.of Bool
  | op (.edge _) => FintypeCat.of Bool

/-- Nonempty-limit structured co-decomposition on `SimpleGraph.pathGraph 4` (`0 - 1 - 2 - 3`)
where vertices `0, 1, 2` and all edges carry `Bool` with identity maps and vertex `3` carries
`Unit` mapping to `true` along `{2, 3}`. -/
def prop311CounterexampleDiagram :
    StructuredCoDecomp (SimpleGraph.pathGraph 4) FintypeCat.{0} :=
  mkStructuredCoDecomp prop311CounterexampleObj fun _ v _ ↦
    if hv3 : v = 3 then
      eqToHom (by simp [prop311CounterexampleObj, hv3]) ≫
        FintypeCat.homMk (X := FintypeCat.of Unit) (Y := FintypeCat.of Bool) (fun _ ↦ true)
    else eqToHom (by simp [prop311CounterexampleObj, hv3])

/-- Every bag of `prop311CounterexampleDiagram` is nonempty. -/
theorem nonempty_prop311CounterexampleDiagram_obj
    (z : (BarycentricSubdivision (SimpleGraph.pathGraph 4))ᵒᵖ) :
    Nonempty (prop311CounterexampleDiagram.obj z) := by
  rcases z with ⟨v | _⟩
  · change Nonempty (prop311CounterexampleObj (op (.vert v)))
    dsimp only [prop311CounterexampleObj]
    split_ifs <;> [exact ⟨()⟩; exact ⟨true⟩]
  · exact ⟨true⟩

lemma prop311CounterexampleDiagram_obj_vert (v : Fin 4) :
    prop311CounterexampleDiagram.obj (op (.vert v)) =
      if v = 3 then FintypeCat.of Unit else FintypeCat.of Bool := rfl

lemma prop311CounterexampleDiagram_obj_vert_eq (v : Fin 4) (hv3 : v = 3) :
    prop311CounterexampleDiagram.obj (op (.vert v)) = FintypeCat.of Unit := by
  subst hv3; rfl

lemma prop311CounterexampleDiagram_obj_vert_ne (v : Fin 4) (hv3 : v ≠ 3) :
    prop311CounterexampleDiagram.obj (op (.vert v)) = FintypeCat.of Bool := by
  change (if v = 3 then FintypeCat.of Unit else FintypeCat.of Bool) = FintypeCat.of Bool
  split_ifs with h
  · exact absurd h hv3
  · rfl

/-- Unique global matching family `(true, true, true, ())` of `prop311CounterexampleDiagram`. -/
def prop311CounterexampleMatchingFamily : MatchingFamily prop311CounterexampleDiagram :=
  ⟨fun v ↦ if hv3 : v = 3 then
      cast (congrArg (fun X : FintypeCat.{0} ↦ (X : Type))
        (prop311CounterexampleDiagram_obj_vert_eq v hv3).symm) ()
    else
      cast (congrArg (fun X : FintypeCat.{0} ↦ (X : Type))
        (prop311CounterexampleDiagram_obj_vert_ne v hv3).symm) true,
   fun e u v hu hv ↦ by
     by_cases huv : u = v
     · subst huv; rfl
     · rcases e with ⟨⟨u', v'⟩, he⟩
       have hadj' : (SimpleGraph.pathGraph 4).Adj u' v' :=
         (SimpleGraph.pathGraph 4).mem_edgeSet.mp he
       rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
       · exact absurd rfl huv
       · fin_cases u <;> fin_cases v <;>
           simp_all [SimpleGraph.pathGraph_adj, prop311CounterexampleDiagram,
             prop311CounterexampleObj]
         all_goals rfl
       · have hadj'' : (SimpleGraph.pathGraph 4).Adj u v := hadj'.symm
         fin_cases u <;> fin_cases v <;>
           simp_all [SimpleGraph.pathGraph_adj, prop311CounterexampleDiagram,
             prop311CounterexampleObj]
         all_goals rfl
       · exact absurd rfl huv⟩

private lemma prop311CounterexampleMatchingFamily_val_heq (v : Fin 4) (hv3 : v ≠ 3) :
    HEq (prop311CounterexampleMatchingFamily v) true := by
  dsimp only [prop311CounterexampleMatchingFamily]
  rw [dite_of_neg hv3]
  exact cast_heq _ true

private lemma prop311CounterexampleMatchingFamily_val_0 :
    (prop311CounterexampleMatchingFamily 0 : Bool) = true :=
  eq_of_heq (prop311CounterexampleMatchingFamily_val_heq 0 (by decide))

private lemma prop311CounterexampleMatchingFamily_val_1 :
    (prop311CounterexampleMatchingFamily 1 : Bool) = true :=
  eq_of_heq (prop311CounterexampleMatchingFamily_val_heq 1 (by decide))

private lemma prop311CounterexampleMatchingFamily_val_2 :
    (prop311CounterexampleMatchingFamily 2 : Bool) = true :=
  eq_of_heq (prop311CounterexampleMatchingFamily_val_heq 2 (by decide))

private lemma matchingFamily_prop311Counterexample_eq
    (a : MatchingFamily prop311CounterexampleDiagram) :
    a = prop311CounterexampleMatchingFamily := by
  have h23 : (a 2 : Bool) = true := a.compat pathGraph4Edge23 (x := 2) (y := 3)
    (by simp [pathGraph4Edge23]) (by simp [pathGraph4Edge23])
  have h12 : (a 1 : Bool) = (a 2 : Bool) := a.compat pathGraph4Edge12 (x := 1) (y := 2)
    (by simp [pathGraph4Edge12]) (by simp [pathGraph4Edge12])
  have h01 : (a 0 : Bool) = (a 1 : Bool) := a.compat pathGraph4Edge01 (x := 0) (y := 1)
    (by simp [pathGraph4Edge01]) (by simp [pathGraph4Edge01])
  have ha1 : (a 1 : Bool) = true := h12.trans h23
  have ha0 : (a 0 : Bool) = true := h01.trans ha1
  have ha3 : (a 3 : Unit) = () := rfl
  ext i; fin_cases i
  · exact ha0.trans prop311CounterexampleMatchingFamily_val_0.symm
  · exact ha1.trans prop311CounterexampleMatchingFamily_val_1.symm
  · exact h23.trans prop311CounterexampleMatchingFamily_val_2.symm
  · exact ha3

/-- The limit of `prop311CounterexampleDiagram` has cardinality `1`. -/
theorem nat_card_limit_prop311CounterexampleDiagram :
    Nat.card (limit prop311CounterexampleDiagram : FintypeCat.{0}) = 1 := by
  rw [Nat.card_congr (limitEquivMatchingFamily prop311CounterexampleDiagram)]
  have : Unique (MatchingFamily prop311CounterexampleDiagram) :=
    ⟨⟨prop311CounterexampleMatchingFamily⟩, matchingFamily_prop311Counterexample_eq⟩
  exact Nat.card_unique

/-- `prop311CounterexampleDiagram` has a nonempty limit (`¬ InLim`). -/
theorem not_inLim_prop311CounterexampleDiagram : ¬ InLim prop311CounterexampleDiagram := by
  rw [inLim_fintypeCat_iff_isEmpty_limit, not_isEmpty_iff]
  exact ⟨(limitEquivMatchingFamily _).symm prop311CounterexampleMatchingFamily⟩

/-- Filtering `prop311CounterexampleDiagram` at `s(1, 2)` is surjective at every object. -/
theorem range_filterDiagramHom_prop311Counterexample_univ
    (z : (BarycentricSubdivision (SimpleGraph.pathGraph 4))ᵒᵖ) :
    Set.range ((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).app z) =
      Set.univ := by
  rcases z with ⟨v | e⟩
  · by_cases hv1 : v = 1
    · subst hv1; rw [range_filterDiagramHom_app_vert_left _ pathGraph4Edge12 rfl]
      ext (b : Bool); exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨b, rfl⟩⟩
    · by_cases hv2 : v = 2
      · subst hv2; rw [range_filterDiagramHom_app_vert_right _ pathGraph4Edge12 rfl]
        ext (b : Bool); exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨b, rfl⟩⟩
      · exact range_filterDiagramHom_app_of_not_cospan _ _
          (by rw [isEdgeCospanObj_vert_iff]; simp [pathGraph4Edge12, hv1, hv2])
  · by_cases he : e = pathGraph4Edge12
    · subst he; rw [range_filterDiagramHom_app_edge _ pathGraph4Edge12 rfl]
      ext (c : Bool); exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨c, c, rfl, rfl⟩⟩
    · exact range_filterDiagramHom_app_of_not_cospan _ _
        (by simpa [isEdgeCospanObj_edge_iff] using he)

/-- Left pullback-range inclusion `(Im d₁)(1) ⊆ im(π₁)` holds for `prop311CounterexampleDiagram`. -/
theorem prop311Counterexample_left_image_subset_pullback :
    let d₁ := restrictInduceCoDecomp prop311CounterexampleDiagram
      (bridgeLeftSet (SimpleGraph.pathGraph 4) 1 2)
    Set.range ((((imageDiagramToSelf _ _).app d₁).app
        (op (.vert ⟨1, mem_bridgeLeftSet_self _ 1 2⟩))) :
        _ ⟶ prop311CounterexampleDiagram.obj (op (.vert 1))) ⊆
      Set.range ((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).app
        (op (.vert 1))) := by
  intro d₁
  have hU := range_filterDiagramHom_prop311Counterexample_univ (op (.vert 1))
  erw [hU]; exact Set.subset_univ _

/-- Right pullback-range inclusion `(Im d₂)(2) ⊆ im(π₂)` holds for `prop311CounterexampleDiagram`.
-/
theorem prop311Counterexample_right_image_subset_pullback :
    let d₂ := restrictInduceCoDecomp prop311CounterexampleDiagram
      (bridgeRightSet (SimpleGraph.pathGraph 4) 1 2)
    Set.range ((((imageDiagramToSelf _ _).app d₂).app
        (op (.vert ⟨2, mem_bridgeRightSet_self pathGraph4_isBridge_1_2⟩))) :
        _ ⟶ prop311CounterexampleDiagram.obj (op (.vert 2))) ⊆
      Set.range ((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).app
        (op (.vert 2))) := by
  intro d₂
  have hU := range_filterDiagramHom_prop311Counterexample_univ (op (.vert 2))
  erw [hU]; exact Set.subset_univ _

/-- At vertex `0`, `(Im prop311CounterexampleDiagram)(0)` has image `{true}` (size `1`). -/
theorem range_imageDiagram_prop311Counterexample_vert0 :
    Set.range ((((imageDiagramToSelf _ _).app prop311CounterexampleDiagram).app (op (.vert 0))) :
        _ ⟶ prop311CounterexampleDiagram.obj (op (.vert 0))) = ({true} : Set Bool) := by
  rw [range_imageDiagramToSelf_app]; ext (b : Bool)
  erw [mem_range_limit_π_vert_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hb ↦ ⟨prop311CounterexampleMatchingFamily, ?_⟩⟩
  · rw [matchingFamily_prop311Counterexample_eq a] at ha
    change (prop311CounterexampleMatchingFamily 0 : Bool) = b at ha
    rw [prop311CounterexampleMatchingFamily_val_0] at ha
    exact ha.symm
  · rw [prop311CounterexampleMatchingFamily_val_0]
    exact hb.symm

/-- At vertex `0`, `Filter(Glue(Im(d₁), Im(d₂)), s(1, 2))(0)` has image `Set.univ` (size `2`). -/
theorem range_filterGlueImageDiagram_prop311Counterexample_vert0 :
    Set.range (((filterGlueImageDiagramHom prop311CounterexampleDiagram
        pathGraph4_adj_1_2 pathGraph4_isBridge_1_2).app (op (.vert 0))) :
        _ ⟶ prop311CounterexampleDiagram.obj (op (.vert 0))) =
      (Set.univ : Set Bool) := by
  have hz : ¬ IsEdgeCospanObj pathGraph4Edge12 (.vert (0 : Fin 4)) := by
    rw [isEdgeCospanObj_vert_iff]; simp [pathGraph4Edge12]
  let d₁ := restrictInduceCoDecomp prop311CounterexampleDiagram
    (bridgeLeftSet (SimpleGraph.pathGraph 4) 1 2)
  let d₂ := restrictInduceCoDecomp prop311CounterexampleDiagram
    (bridgeRightSet (SimpleGraph.pathGraph 4) 1 2)
  have h1 := range_filterGlueSubdiagram_of_not_cospan prop311CounterexampleDiagram
    pathGraph4_adj_1_2 pathGraph4_isBridge_1_2 (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
    (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂) hz
  have h2 := range_glueSubdiagramHom_vert_left prop311CounterexampleDiagram
    pathGraph4_adj_1_2 pathGraph4_isBridge_1_2 (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
    (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂) zero_mem_bridgeLeftSet_pathGraph4_1_2
  rw [filterGlueImageDiagramHom_def, glueImageDiagramHom_def]
  have h0 : Set.range (((filterDiagramHom (glueSubdiagram prop311CounterexampleDiagram
      pathGraph4_adj_1_2 pathGraph4_isBridge_1_2 (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
      (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂)) pathGraph4Edge12 ≫
    glueSubdiagramHom prop311CounterexampleDiagram pathGraph4_adj_1_2 pathGraph4_isBridge_1_2
      (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
      (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂)).app (op (.vert 0))) :
      _ ⟶ prop311CounterexampleDiagram.obj (op (.vert 0))) =
    (Set.univ : Set Bool) := by
    erw [h1, h2, range_imageDiagramToSelf_app]
    ext (b : Bool)
    erw [mem_range_limit_π_vert_iff]; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hv_ne3 : ∀ w : bridgeLeftSet (SimpleGraph.pathGraph 4) 1 2, w.1 ≠ 3 := fun ⟨w, hw⟩ h3 ↦ by
      rcases bridgeLeftSet_pathGraph4_1_2_subset hw with rfl | rfl <;> simp at h3
    refine ⟨⟨fun w ↦ cast (congrArg (fun X : FintypeCat.{0} ↦ (X : Type))
        (prop311CounterexampleDiagram_obj_vert_ne w.1 (hv_ne3 w)).symm) b,
      fun e u v hu hv ↦ ?_⟩, rfl⟩
    let eG : (SimpleGraph.pathGraph 4).edgeSet :=
      ⟨Sym2.map Subtype.val e.1,
        map_subtype_mem_edgeSet _ (bridgeLeftSet (SimpleGraph.pathGraph 4) 1 2) e⟩
    have hm1 : d₁.map (incHom e u hu).op =
        prop311CounterexampleDiagram.map
          (incHom eG u.1 (sym2_mem_map_of_mem Subtype.val hu)).op :=
      congrArg prop311CounterexampleDiagram.map (congrArg Quiver.Hom.op
        (barycentricInduce_map_incHom _ (bridgeLeftSet (SimpleGraph.pathGraph 4) 1 2) e u hu))
    have hm2 : d₁.map (incHom e v hv).op =
        prop311CounterexampleDiagram.map
          (incHom eG v.1 (sym2_mem_map_of_mem Subtype.val hv)).op :=
      congrArg prop311CounterexampleDiagram.map (congrArg Quiver.Hom.op
        (barycentricInduce_map_incHom _ (bridgeLeftSet (SimpleGraph.pathGraph 4) 1 2) e v hv))
    change d₁.map (incHom e u hu).op _ = d₁.map (incHom e v hv).op _
    rw [hm1, hm2]
    have hm : ∀ (w : bridgeLeftSet (SimpleGraph.pathGraph 4) 1 2) (hw : w.1 ∈ (eG : Sym2 (Fin 4))),
        prop311CounterexampleDiagram.map (incHom eG w.1 hw).op
          (cast (congrArg (fun X : FintypeCat.{0} ↦ (X : Type))
            (prop311CounterexampleDiagram_obj_vert_ne w.1 (hv_ne3 w)).symm) b) = b := by
      intro w hw
      have hw01 := bridgeLeftSet_pathGraph4_1_2_subset w.2
      rcases w with ⟨w, hwS⟩
      rcases hw01 with rfl | rfl <;> rfl
    exact (hm u _).trans (hm v _).symm
  exact h0

/-- Counterexample on `SimpleGraph.pathGraph 4` refuting the unamended inclusion-only statement
`Im(d) = Filter(Glue(Im(d₁), Im(d₂)), e)` at internal edge `s(1, 2)`. -/
theorem subobject_imageDiagram_ne_filterGlueImageDiagram_prop311 :
    Subobject.mk ((imageDiagramToSelf _ _).app prop311CounterexampleDiagram) ≠
      Subobject.mk (filterGlueImageDiagramHom prop311CounterexampleDiagram
        pathGraph4_adj_1_2 pathGraph4_isBridge_1_2) := by
  intro hEq
  have : Mono (filterGlueImageDiagramHom prop311CounterexampleDiagram
      pathGraph4_adj_1_2 pathGraph4_isBridge_1_2) :=
    instMonoFilterGlueImageDiagramHom prop311CounterexampleDiagram
      pathGraph4_adj_1_2 pathGraph4_isBridge_1_2
  have h0 := (subobject_mk_eq_iff_forall_range_eq
    ((imageDiagramToSelf _ _).app prop311CounterexampleDiagram)
    (filterGlueImageDiagramHom prop311CounterexampleDiagram
      pathGraph4_adj_1_2 pathGraph4_isBridge_1_2)).mp hEq (op (.vert 0))
  erw [range_imageDiagram_prop311Counterexample_vert0,
    range_filterGlueImageDiagram_prop311Counterexample_vert0] at h0
  have hfalse : (false : Bool) ∈ ({true} : Set Bool) := h0.symm ▸ trivial
  simp at hfalse

/-- Counterexample on `SimpleGraph.pathGraph 4` refuting `Im(d) = Filter(Glue(Im(d'₁), Im(d'₂)), e)`
for `d' = Filter(d, e)` when `e = s(1, 2)` is an internal edge of the tree. -/
theorem subobject_imageDiagram_ne_filterGlue_filtered_prop311 :
    let d' := filterDiagram prop311CounterexampleDiagram pathGraph4Edge12
    have : Mono (filterGlueImageDiagramHom d' pathGraph4_adj_1_2 pathGraph4_isBridge_1_2 ≫
        filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12) := mono_comp _ _
    Subobject.mk ((imageDiagramToSelf _ _).app prop311CounterexampleDiagram) ≠
      Subobject.mk (filterGlueImageDiagramHom d' pathGraph4_adj_1_2 pathGraph4_isBridge_1_2 ≫
        filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12) := by
  intro d' _ hEq
  have hRange0 := (subobject_mk_eq_iff_forall_range_eq _ _).mp hEq (op (.vert 0))
  erw [range_imageDiagram_prop311Counterexample_vert0] at hRange0
  have hz : ¬ IsEdgeCospanObj pathGraph4Edge12 (.vert (0 : Fin 4)) := by
    rw [isEdgeCospanObj_vert_iff]; simp [pathGraph4Edge12]
  obtain ⟨f0, hf0⟩ : (false : Bool) ∈ Set.range ((filterDiagramHom
      prop311CounterexampleDiagram pathGraph4Edge12).app (op (.vert 0))) := by
    rw [range_filterDiagramHom_prop311Counterexample_univ]; trivial
  obtain ⟨f1, hf1⟩ : (false : Bool) ∈ Set.range ((filterDiagramHom
      prop311CounterexampleDiagram pathGraph4Edge12).app (op (.vert 1))) := by
    rw [range_filterDiagramHom_prop311Counterexample_univ]; trivial
  let S₁ := bridgeLeftSet (SimpleGraph.pathGraph 4) 1 2
  let valFn : ∀ w : S₁, d'.obj (op (.vert w.1)) := fun ⟨w, hw⟩ ↦
    if hw0 : w = 0 then cast (congrArg (fun t ↦ (d'.obj (op (.vert t))).obj) hw0.symm) f0
    else cast (congrArg (fun t ↦ (d'.obj (op (.vert t))).obj)
      ((bridgeLeftSet_pathGraph4_1_2_subset hw).resolve_left hw0).symm) f1
  let a'₁ : MatchingFamily (restrictInduceCoDecomp d' S₁) :=
    ⟨valFn, fun e u v hu hv ↦ by
       let eG : (SimpleGraph.pathGraph 4).edgeSet :=
         ⟨Sym2.map Subtype.val e.1, map_subtype_mem_edgeSet _ S₁ e⟩
       have hinj : Function.Injective ((filterDiagramHom prop311CounterexampleDiagram
           pathGraph4Edge12).app (op (.edge eG))) :=
         (mono_fintypeCat_iff_injective _).mp inferInstance
       have hm_u : (restrictInduceCoDecomp d' S₁).map (incHom e u hu).op =
           d'.map (incHom eG u.1 (sym2_mem_map_of_mem Subtype.val hu)).op :=
         congrArg d'.map (congrArg Quiver.Hom.op (barycentricInduce_map_incHom _ S₁ e u hu))
       have hm_v : (restrictInduceCoDecomp d' S₁).map (incHom e v hv).op =
           d'.map (incHom eG v.1 (sym2_mem_map_of_mem Subtype.val hv)).op :=
         congrArg d'.map (congrArg Quiver.Hom.op (barycentricInduce_map_incHom _ S₁ e v hv))
       rw [hm_u, hm_v]; apply hinj
       have hnat_u := congrArg (fun k : d'.obj (op (.vert u.1)) ⟶ _ ↦ k (valFn u))
         ((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).naturality
           (incHom eG u.1 (sym2_mem_map_of_mem Subtype.val hu)).op)
       have hnat_v := congrArg (fun k : d'.obj (op (.vert v.1)) ⟶ _ ↦ k (valFn v))
         ((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).naturality
           (incHom eG v.1 (sym2_mem_map_of_mem Subtype.val hv)).op)
       have hcomp_u : ((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).app
           (op (.edge eG))) (d'.map (incHom eG u.1
             (sym2_mem_map_of_mem Subtype.val hu)).op (valFn u)) =
           prop311CounterexampleDiagram.map (incHom eG u.1
             (sym2_mem_map_of_mem Subtype.val hu)).op
             (((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).app
               (op (.vert u.1))) (valFn u)) := hnat_u
       have hcomp_v : ((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).app
           (op (.edge eG))) (d'.map (incHom eG v.1
             (sym2_mem_map_of_mem Subtype.val hv)).op (valFn v)) =
           prop311CounterexampleDiagram.map (incHom eG v.1
             (sym2_mem_map_of_mem Subtype.val hv)).op
             (((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).app
               (op (.vert v.1))) (valFn v)) := hnat_v
       change ((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).app
           (op (.edge eG))) (d'.map (incHom eG u.1
             (sym2_mem_map_of_mem Subtype.val hu)).op (valFn u)) =
         ((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).app
           (op (.edge eG))) (d'.map (incHom eG v.1
             (sym2_mem_map_of_mem Subtype.val hv)).op (valFn v))
       rw [hcomp_u, hcomp_v]
       have hval_pt : ∀ (w : Fin 4) (hw : w ∈ S₁),
           ((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).app (op (.vert w)))
             (valFn ⟨w, hw⟩) =
           cast (congrArg (fun X : FintypeCat.{0} ↦ (X : Type))
             (prop311CounterexampleDiagram_obj_vert_ne w (fun h3 ↦ by
               rcases bridgeLeftSet_pathGraph4_1_2_subset hw with rfl | rfl <;> simp at h3)).symm)
             false := by
         intro w hw; dsimp only [valFn]
         rcases bridgeLeftSet_pathGraph4_1_2_subset hw with rfl | rfl
         · rw [dite_of_pos rfl]; exact hf0
         · rw [dite_of_neg (by decide)]; exact hf1
       rw [hval_pt u.1 u.2, hval_pt v.1 v.2]
       rcases u with ⟨u, huS⟩; rcases v with ⟨v, hvS⟩
       rcases bridgeLeftSet_pathGraph4_1_2_subset huS with rfl | rfl <;>
         rcases bridgeLeftSet_pathGraph4_1_2_subset hvS with rfl | rfl <;> rfl⟩
  let d'₁ := restrictInduceCoDecomp d' S₁
  let d'₂ := restrictInduceCoDecomp d' (bridgeRightSet (SimpleGraph.pathGraph 4) 1 2)
  have h1 := range_filterGlueSubdiagram_of_not_cospan d' pathGraph4_adj_1_2 pathGraph4_isBridge_1_2
    (imageDiagram d'₁) ((imageDiagramToSelf _ _).app d'₁)
    (imageDiagram d'₂) ((imageDiagramToSelf _ _).app d'₂) hz
  have h2 := range_glueSubdiagramHom_vert_left d' pathGraph4_adj_1_2 pathGraph4_isBridge_1_2
    (imageDiagram d'₁) ((imageDiagramToSelf _ _).app d'₁)
    (imageDiagram d'₂) ((imageDiagramToSelf _ _).app d'₂) zero_mem_bridgeLeftSet_pathGraph4_1_2
  have hmem0 : f0 ∈ Set.range ((filterGlueImageDiagramHom d' pathGraph4_adj_1_2
      pathGraph4_isBridge_1_2).app (op (.vert 0))) := by
    rw [filterGlueImageDiagramHom_def, glueImageDiagramHom_def]
    change _ ∈ Set.range ((filterDiagramHom (glueSubdiagram d' pathGraph4_adj_1_2
        pathGraph4_isBridge_1_2 (imageDiagram d'₁) ((imageDiagramToSelf _ _).app d'₁)
        (imageDiagram d'₂) ((imageDiagramToSelf _ _).app d'₂)) pathGraph4Edge12 ≫
      glueSubdiagramHom d' pathGraph4_adj_1_2 pathGraph4_isBridge_1_2
        (imageDiagram d'₁) ((imageDiagramToSelf _ _).app d'₁)
        (imageDiagram d'₂) ((imageDiagramToSelf _ _).app d'₂)).app (op (.vert 0)))
    erw [h1, h2, range_imageDiagramToSelf_app]
    exact (mem_range_limit_π_vert_iff _ _ _).mpr ⟨a'₁, rfl⟩
  obtain ⟨p, hp⟩ := hmem0
  have hfalse : (false : Bool) ∈ ({true} : Set Bool) := by
    rw [hRange0]
    exact ⟨p, by
      change ((filterDiagramHom prop311CounterexampleDiagram pathGraph4Edge12).app (op (.vert 0)))
        (((filterGlueImageDiagramHom d' pathGraph4_adj_1_2 pathGraph4_isBridge_1_2).app
          (op (.vert 0))) p) = _
      rw [hp, hf0]⟩
  simp at hfalse

/-- Object family of `algo1InternalEdgeCounterexampleDiagram`: singleton `Unit` at all vertices
and on edges `{0, 1}, {1, 2}`, and `Bool` on edge `{2, 3}`. -/
def algo1InternalEdgeCounterexampleObj :
    (BarycentricSubdivision (SimpleGraph.pathGraph 4))ᵒᵖ → FintypeCat.{0}
  | op (.vert _) => FintypeCat.of Unit
  | op (.edge e) => if e = pathGraph4Edge23 then FintypeCat.of Bool else FintypeCat.of Unit

/-- Empty-limit structured co-decomposition on `SimpleGraph.pathGraph 4` (`0 - 1 - 2 - 3`) with
nonempty bags where `2 ↦ false` and `3 ↦ true` over `{2, 3}`, witnessing that splitting at
internal edge `s(1, 2)` leaves vertex `0` nonempty after `Filter(Glue(Im(d'₁), Im(d'₂)), s(1, 2))`.
-/
def algo1InternalEdgeCounterexampleDiagram :
    StructuredCoDecomp (SimpleGraph.pathGraph 4) FintypeCat.{0} :=
  mkStructuredCoDecomp algo1InternalEdgeCounterexampleObj fun e v _ ↦
    if he : e = pathGraph4Edge23 then
      FintypeCat.homMk (X := FintypeCat.of Unit) (Y := FintypeCat.of Bool)
          (fun _ ↦ decide (v = 3)) ≫ eqToHom (by simp [algo1InternalEdgeCounterexampleObj, he])
    else
      FintypeCat.homMk (X := FintypeCat.of Unit) (Y := FintypeCat.of Unit) (fun _ ↦ ()) ≫
        eqToHom (by simp [algo1InternalEdgeCounterexampleObj, he])

/-- Every input bag of `algo1InternalEdgeCounterexampleDiagram` is nonempty. -/
theorem nonempty_algo1InternalEdgeCounterexampleDiagram_obj
    (z : (BarycentricSubdivision (SimpleGraph.pathGraph 4))ᵒᵖ) :
    Nonempty (algo1InternalEdgeCounterexampleDiagram.obj z) := by
  rcases z with ⟨_ | e⟩
  · exact ⟨()⟩
  · change Nonempty (algo1InternalEdgeCounterexampleObj (op (.edge e)))
    dsimp only [algo1InternalEdgeCounterexampleObj]
    split_ifs <;> [exact ⟨false⟩; exact ⟨()⟩]

/-- `algo1InternalEdgeCounterexampleDiagram` has an empty limit (`InLim`). -/
theorem inLim_algo1InternalEdgeCounterexampleDiagram :
    InLim algo1InternalEdgeCounterexampleDiagram := by
  rw [inLim_fintypeCat_iff_isEmpty_limit,
    (limitEquivMatchingFamily algo1InternalEdgeCounterexampleDiagram).isEmpty_congr]
  exact ⟨fun a ↦ Bool.false_ne_true (a.compat pathGraph4Edge23 (x := 2) (y := 3)
    (by simp [pathGraph4Edge23]) (by simp [pathGraph4Edge23]))⟩

/-- Despite `InLim algo1InternalEdgeCounterexampleDiagram`, splitting at internal edge `s(1, 2)`
produces a nonempty bag at vertex `0` in `Filter(Glue(Im(d'₁), Im(d'₂)), s(1, 2))`! -/
theorem nonempty_filterGlue_filtered_algo1InternalEdge_vert0 :
    let d' := filterDiagram algo1InternalEdgeCounterexampleDiagram pathGraph4Edge12
    Nonempty ((filterGlueImageDiagram d' pathGraph4_adj_1_2 pathGraph4_isBridge_1_2).obj
      (op (.vert 0))) := by
  intro d'; let S₁ := bridgeLeftSet (SimpleGraph.pathGraph 4) 1 2
  have hz : ¬ IsEdgeCospanObj pathGraph4Edge12 (.vert (0 : Fin 4)) := by
    rw [isEdgeCospanObj_vert_iff]; simp [pathGraph4Edge12]
  obtain ⟨u1, _⟩ : (() : Unit) ∈ Set.range ((filterDiagramHom
      algo1InternalEdgeCounterexampleDiagram pathGraph4Edge12).app (op (.vert 1))) := by
    rw [range_filterDiagramHom_app_vert_left _ pathGraph4Edge12 rfl]; exact ⟨(), rfl⟩
  obtain ⟨u0, _⟩ : (() : Unit) ∈ Set.range ((filterDiagramHom
      algo1InternalEdgeCounterexampleDiagram pathGraph4Edge12).app (op (.vert 0))) := by
    rw [range_filterDiagramHom_app_of_not_cospan _ pathGraph4Edge12 hz]; trivial
  let a'₁ : MatchingFamily (restrictInduceCoDecomp d' S₁) :=
    ⟨fun ⟨w, hw⟩ ↦
      if hw0 : w = 0 then cast (congrArg (fun t ↦ (d'.obj (op (.vert t))).obj) hw0.symm) u0
      else cast (congrArg (fun t ↦ (d'.obj (op (.vert t))).obj)
        ((bridgeLeftSet_pathGraph4_1_2_subset hw).resolve_left hw0).symm) u1,
     fun e u v hu hv ↦ by
       let eG : (SimpleGraph.pathGraph 4).edgeSet :=
         ⟨Sym2.map Subtype.val e.1, map_subtype_mem_edgeSet _ S₁ e⟩
       have heG_ne23 : eG ≠ pathGraph4Edge23 := fun hEq ↦ by
         have h3 : (3 : Fin 4) ∈ (eG : Sym2 (Fin 4)) := by rw [hEq]; simp [pathGraph4Edge23]
         obtain ⟨⟨w, hw⟩, _, hw3⟩ := Sym2.mem_map.mp h3; dsimp only at hw3
         rcases bridgeLeftSet_pathGraph4_1_2_subset hw with rfl | rfl <;> simp at hw3
       have hinj : Function.Injective ((filterDiagramHom algo1InternalEdgeCounterexampleDiagram
           pathGraph4Edge12).app (op (.edge eG))) :=
         (mono_fintypeCat_iff_injective _).mp inferInstance
       have hcod : Subsingleton (algo1InternalEdgeCounterexampleDiagram.obj (op (.edge eG))) := by
         change Subsingleton (algo1InternalEdgeCounterexampleObj (op (.edge eG)))
         dsimp only [algo1InternalEdgeCounterexampleObj]
         split_ifs with h
         · exact absurd h heG_ne23
         · infer_instance
       have hsub : Subsingleton (d'.obj (op (.edge eG))) := hinj.subsingleton
       have hEdge : (restrictInduceCoDecomp d' S₁).obj (op (.edge e)) = d'.obj (op (.edge eG)) :=
         rfl
       have : Subsingleton ((restrictInduceCoDecomp d' S₁).obj (op (.edge e))) :=
         hEdge.symm ▸ hsub
       exact Subsingleton.elim _ _⟩
  let d'₁ := restrictInduceCoDecomp d' S₁
  let d'₂ := restrictInduceCoDecomp d' (bridgeRightSet (SimpleGraph.pathGraph 4) 1 2)
  have h1 := range_filterGlueSubdiagram_of_not_cospan d' pathGraph4_adj_1_2 pathGraph4_isBridge_1_2
    (imageDiagram d'₁) ((imageDiagramToSelf _ _).app d'₁)
    (imageDiagram d'₂) ((imageDiagramToSelf _ _).app d'₂) hz
  have h2 := range_glueSubdiagramHom_vert_left d' pathGraph4_adj_1_2 pathGraph4_isBridge_1_2
    (imageDiagram d'₁) ((imageDiagramToSelf _ _).app d'₁)
    (imageDiagram d'₂) ((imageDiagramToSelf _ _).app d'₂) zero_mem_bridgeLeftSet_pathGraph4_1_2
  have hmem : a'₁ ⟨0, zero_mem_bridgeLeftSet_pathGraph4_1_2⟩ ∈ Set.range
      ((filterGlueImageDiagramHom d' pathGraph4_adj_1_2 pathGraph4_isBridge_1_2).app
        (op (.vert 0))) := by
    rw [filterGlueImageDiagramHom_def, glueImageDiagramHom_def]
    change _ ∈ Set.range ((filterDiagramHom (glueSubdiagram d' pathGraph4_adj_1_2
        pathGraph4_isBridge_1_2 (imageDiagram d'₁) ((imageDiagramToSelf _ _).app d'₁)
        (imageDiagram d'₂) ((imageDiagramToSelf _ _).app d'₂)) pathGraph4Edge12 ≫
      glueSubdiagramHom d' pathGraph4_adj_1_2 pathGraph4_isBridge_1_2
        (imageDiagram d'₁) ((imageDiagramToSelf _ _).app d'₁)
        (imageDiagram d'₂) ((imageDiagramToSelf _ _).app d'₂)).app (op (.vert 0)))
    erw [h1, h2, range_imageDiagramToSelf_app]
    exact (mem_range_limit_π_vert_iff _ _ _).mpr ⟨a'₁, rfl⟩
  obtain ⟨p, _⟩ := hmem; exact ⟨p⟩

end PathGraph4Counterexamples

/-! ### 2. Sharp Repaired Glue-Then-Filter Image Theorems -/

section RepairedGlueThenFilter

variable {V : Type u} [Finite V] {G : SimpleGraph V}

/-- Restrict a global matching family of `d` to any induced subgraph `G.induce S`. -/
def restrictMatchingFamilyInduce (d : StructuredCoDecomp G FintypeCat.{0})
    (S : Set V) (a : MatchingFamily d) : MatchingFamily (restrictInduceCoDecomp d S) :=
  ⟨fun u ↦ a u.1, fun e u v hu hv ↦ by
    let eG : G.edgeSet := ⟨Sym2.map Subtype.val e.1, map_subtype_mem_edgeSet G S e⟩
    have h1 : (restrictInduceCoDecomp d S).map (incHom e u hu).op =
        d.map (incHom eG u.1 (sym2_mem_map_of_mem Subtype.val hu)).op :=
      congrArg d.map (congrArg Quiver.Hom.op (barycentricInduce_map_incHom G S e u hu))
    have h2 : (restrictInduceCoDecomp d S).map (incHom e v hv).op =
        d.map (incHom eG v.1 (sym2_mem_map_of_mem Subtype.val hv)).op :=
      congrArg d.map (congrArg Quiver.Hom.op (barycentricInduce_map_incHom G S e v hv))
    change (restrictInduceCoDecomp d S).map (incHom e u hu).op (a u.1) =
      (restrictInduceCoDecomp d S).map (incHom e v hv).op (a v.1)
    rw [h1, h2]
    exact a.compat eG (sym2_mem_map_of_mem Subtype.val hu)
      (sym2_mem_map_of_mem Subtype.val hv)⟩

@[simp]
lemma restrictMatchingFamilyInduce_apply {V : Type u} {G : SimpleGraph V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V) (a : MatchingFamily d) (u : S) :
    restrictMatchingFamilyInduce d S a u = a u.1 := rfl

/-- Glue left and right matching families across a bridge `s(x, y)` whenever they agree in the
cut-edge bag `d(s(x, y))`. -/
noncomputable def glueMatchingFamilyAcrossBridge (d : StructuredCoDecomp G FintypeCat.{0})
    {x y : V} (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
    (a₁ : MatchingFamily (restrictInduceCoDecomp d (bridgeLeftSet G x y)))
    (a₂ : MatchingFamily (restrictInduceCoDecomp d (bridgeRightSet G x y)))
    (hcut : d.map (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ x (mem_edge_left_of_eq rfl)).op
        (a₁ ⟨x, mem_bridgeLeftSet_self G x y⟩) =
      d.map (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ y (mem_edge_right_of_eq rfl)).op
        (a₂ ⟨y, mem_bridgeRightSet_self hbr⟩)) : MatchingFamily d := by
  classical
  let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
  let val : ∀ v : V, d.obj (op (.vert v)) := fun v ↦
    if hv : v ∈ bridgeLeftSet G x y then a₁ ⟨v, hv⟩ else a₂ ⟨v, hv⟩
  have hval_L (v : V) (hv : v ∈ bridgeLeftSet G x y) : val v = a₁ ⟨v, hv⟩ := dite_of_pos hv _ _
  have hval_R (v : V) (hv : v ∈ bridgeRightSet G x y) : val v = a₂ ⟨v, hv⟩ := dite_of_neg hv _ _
  refine ⟨val, fun e u v hu hv ↦ ?_⟩
  rcases bridge_edge_trichotomy x y e with he | he₁ | he₂
  · have heEq : e = eCut := Subtype.ext he; subst heEq
    have hxy : d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op (val x) =
        d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op (val y) := by
      rw [hval_L x (mem_bridgeLeftSet_self G x y), hval_R y (mem_bridgeRightSet_self hbr)]
      exact hcut
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl <;>
      [rfl; exact hxy; exact hxy.symm; rfl]
  · have hc := a₁.compat (liftInduceEdge e he₁) (mem_liftInduceEdge e he₁ hu)
      (mem_liftInduceEdge e he₁ hv)
    have hmap_u := congrArg (fun k : d.obj (op (.vert u)) ⟶ d.obj (op (.edge e)) ↦
      k (a₁ ⟨u, he₁ u hu⟩)) (induce_edge_map_eq d e he₁ hu)
    have hmap_v := congrArg (fun k : d.obj (op (.vert v)) ⟶ d.obj (op (.edge e)) ↦
      k (a₁ ⟨v, he₁ v hv⟩)) (induce_edge_map_eq d e he₁ hv)
    simp only at hmap_u hmap_v
    rw [hval_L u (he₁ u hu), hval_L v (he₁ v hv)]
    exact hmap_u.symm.trans ((congrArg (eqToHom (induce_edge_obj_eq d e he₁)) hc).trans hmap_v)
  · have hc := a₂.compat (liftInduceEdge e he₂) (mem_liftInduceEdge e he₂ hu)
      (mem_liftInduceEdge e he₂ hv)
    have hmap_u := congrArg (fun k : d.obj (op (.vert u)) ⟶ d.obj (op (.edge e)) ↦
      k (a₂ ⟨u, he₂ u hu⟩)) (induce_edge_map_eq d e he₂ hu)
    have hmap_v := congrArg (fun k : d.obj (op (.vert v)) ⟶ d.obj (op (.edge e)) ↦
      k (a₂ ⟨v, he₂ v hv⟩)) (induce_edge_map_eq d e he₂ hv)
    simp only at hmap_u hmap_v
    rw [hval_R u (he₂ u hu), hval_R v (he₂ v hv)]
    exact hmap_u.symm.trans ((congrArg (eqToHom (induce_edge_obj_eq d e he₂)) hc).trans hmap_v)

/-- Unconditional subobject inclusion `Im(d) ≤ Filter(Glue(Im(d₁), Im(d₂)), s(x, y))` across any
bridge `s(x, y)` of `G`. -/
theorem subobject_imageDiagram_le_filterGlueImageDiagram
    (d : StructuredCoDecomp G FintypeCat.{0}) {x y : V}
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y)) :
    Subobject.mk ((imageDiagramToSelf _ _).app d) ≤
      Subobject.mk (filterGlueImageDiagramHom d hadj hbr) := by
  rw [subobject_mk_le_iff_forall_range_subset]
  let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
  let S₁ := bridgeLeftSet G x y; let S₂ := bridgeRightSet G x y
  let d₁ := restrictInduceCoDecomp d S₁; let d₂ := restrictInduceCoDecomp d S₂
  intro ⟨z⟩ c hc; rw [range_imageDiagramToSelf_app] at hc
  cases z with
  | vert v =>
    change c ∈ Set.range (limit.π d (op (.vert v))) at hc
    rw [mem_range_limit_π_vert_iff] at hc; obtain ⟨a, rfl⟩ := hc
    let a₁ := restrictMatchingFamilyInduce d S₁ a; let a₂ := restrictMatchingFamilyInduce d S₂ a
    have ha₁_x : a x ∈ Set.range ((((imageDiagramToSelf _ _).app d₁).app
        (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩))) : _ ⟶ d.obj (op (.vert x))) := by
      rw [range_imageDiagramToSelf_app]
      exact (mem_range_limit_π_vert_iff d₁ ⟨x, mem_bridgeLeftSet_self G x y⟩ (a x)).mpr ⟨a₁, rfl⟩
    have ha₂_y : a y ∈ Set.range ((((imageDiagramToSelf _ _).app d₂).app
        (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩))) : _ ⟶ d.obj (op (.vert y))) := by
      rw [range_imageDiagramToSelf_app]
      exact (mem_range_limit_π_vert_iff d₂ ⟨y, mem_bridgeRightSet_self hbr⟩ (a y)).mpr ⟨a₂, rfl⟩
    have hcompat := a.compat eCut (mem_edge_left_of_eq rfl) (mem_edge_right_of_eq rfl)
    rw [filterGlueImageDiagramHom_def, glueImageDiagramHom_def]
    change _ ∈ Set.range ((filterDiagramHom (glueSubdiagram d hadj hbr (imageDiagram d₁)
        ((imageDiagramToSelf _ _).app d₁) (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂))
        eCut ≫ glueSubdiagramHom d hadj hbr (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
        (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂)).app (op (.vert v)))
    by_cases hvx : v = x
    · subst hvx
      rw [range_filterGlueSubdiagram_vert_cut_left d hadj hbr _ _ _ _]
      exact ⟨ha₁_x, a y, ha₂_y, hcompat⟩
    · by_cases hvy : v = y
      · subst hvy
        rw [range_filterGlueSubdiagram_vert_cut_right d hadj hbr _ _ _ _]
        exact ⟨ha₂_y, a x, ha₁_x, hcompat⟩
      · have hz : ¬ IsEdgeCospanObj eCut (.vert v) := by
          intro hv_in
          rcases Sym2.mem_iff.mp hv_in with rfl | rfl <;> [exact hvx rfl; exact hvy rfl]
        have hnc := range_filterGlueSubdiagram_of_not_cospan d hadj hbr
          (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
          (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂) hz
        rw [hnc]
        by_cases hvL : v ∈ S₁
        · rw [range_glueSubdiagramHom_vert_left d hadj hbr _ _ _ _ hvL,
            range_imageDiagramToSelf_app]
          erw [mem_range_limit_π_vert_iff]; exact ⟨a₁, rfl⟩
        · rw [range_glueSubdiagramHom_vert_right d hadj hbr _ _ _ _ hvL,
            range_imageDiagramToSelf_app]
          erw [mem_range_limit_π_vert_iff]; exact ⟨a₂, rfl⟩
  | edge e =>
    obtain ⟨v₀, hv₀⟩ := exists_mem_edge_sym2 e
    change c ∈ Set.range (limit.π d (op (.edge e))) at hc
    rw [mem_range_limit_π_edge_iff d e hv₀] at hc; obtain ⟨a, rfl⟩ := hc
    let a₁ := restrictMatchingFamilyInduce d S₁ a; let a₂ := restrictMatchingFamilyInduce d S₂ a
    rw [filterGlueImageDiagramHom_def, glueImageDiagramHom_def]
    change _ ∈ Set.range ((filterDiagramHom (glueSubdiagram d hadj hbr (imageDiagram d₁)
        ((imageDiagramToSelf _ _).app d₁) (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂))
        eCut ≫ glueSubdiagramHom d hadj hbr (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
        (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂)).app (op (.edge e)))
    rcases bridge_edge_trichotomy x y e with he | he₁ | he₂
    · have heEq : e = eCut := Subtype.ext he; subst heEq
      rw [range_filterGlueSubdiagram_edge_cut d hadj hbr _ _ _ _]
      refine ⟨a x, ?_, a y, ?_, a.compat eCut (mem_edge_left_of_eq rfl) hv₀,
        a.compat eCut (mem_edge_right_of_eq rfl) hv₀⟩
      · rw [range_imageDiagramToSelf_app]; erw [mem_range_limit_π_vert_iff]; exact ⟨a₁, rfl⟩
      · rw [range_imageDiagramToSelf_app]; erw [mem_range_limit_π_vert_iff]; exact ⟨a₂, rfl⟩
    · have hne : e ≠ eCut := fun h ↦
        mem_bridgeRightSet_self hbr (he₁ y (h ▸ Sym2.mem_mk_right x y))
      have hz : ¬ IsEdgeCospanObj eCut (.edge e) := by simpa [isEdgeCospanObj_edge_iff] using hne
      have hnc := range_filterGlueSubdiagram_of_not_cospan d hadj hbr
        (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
        (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂) hz
      rw [hnc, range_glueSubdiagramHom_edge_left d hadj hbr _ _ _ _ e he₁]
      obtain ⟨q, hq⟩ : d₁.map (incHom (liftInduceEdge e he₁) ⟨v₀, he₁ v₀ hv₀⟩
          (mem_liftInduceEdge e he₁ hv₀)).op (a₁ ⟨v₀, he₁ v₀ hv₀⟩) ∈
          Set.range (((imageDiagramToSelf _ _).app d₁).app
            (op (.edge (liftInduceEdge e he₁)))) := by
        rw [range_imageDiagramToSelf_app]
        erw [mem_range_limit_π_edge_iff d₁ (liftInduceEdge e he₁) (mem_liftInduceEdge e he₁ hv₀)]
        exact ⟨a₁, rfl⟩
      refine ⟨q, ?_⟩
      have hmap := congrArg (fun k : d.obj (op (.vert v₀)) ⟶ d.obj (op (.edge e)) ↦
        k (a₁ ⟨v₀, he₁ v₀ hv₀⟩)) (induce_edge_map_eq d e he₁ hv₀)
      simp only [FintypeCat.comp_apply] at hmap ⊢
      erw [hq]; exact hmap
    · have hne : e ≠ eCut := fun h ↦
        he₂ x (h ▸ Sym2.mem_mk_left x y) (mem_bridgeLeftSet_self G x y)
      have hz : ¬ IsEdgeCospanObj eCut (.edge e) := by simpa [isEdgeCospanObj_edge_iff] using hne
      have hnc := range_filterGlueSubdiagram_of_not_cospan d hadj hbr
        (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
        (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂) hz
      rw [hnc, range_glueSubdiagramHom_edge_right d hadj hbr _ _ _ _ e he₂]
      obtain ⟨q, hq⟩ : d₂.map (incHom (liftInduceEdge e he₂) ⟨v₀, he₂ v₀ hv₀⟩
          (mem_liftInduceEdge e he₂ hv₀)).op (a₂ ⟨v₀, he₂ v₀ hv₀⟩) ∈
          Set.range (((imageDiagramToSelf _ _).app d₂).app
            (op (.edge (liftInduceEdge e he₂)))) := by
        rw [range_imageDiagramToSelf_app]
        erw [mem_range_limit_π_edge_iff d₂ (liftInduceEdge e he₂) (mem_liftInduceEdge e he₂ hv₀)]
        exact ⟨a₂, rfl⟩
      refine ⟨q, ?_⟩
      have hmap := congrArg (fun k : d.obj (op (.vert v₀)) ⟶ d.obj (op (.edge e)) ↦
        k (a₂ ⟨v₀, he₂ v₀ hv₀⟩)) (induce_edge_map_eq d e he₂ hv₀)
      simp only [FintypeCat.comp_apply] at hmap ⊢
      erw [hq]; exact hmap

private lemma subobject_imageDiagram_eq_filterGlueImageDiagram_of_asymmetric
    (d : StructuredCoDecomp G FintypeCat.{0}) {x y : V}
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
    (hRight : ∀ a₂ : MatchingFamily (restrictInduceCoDecomp d (bridgeRightSet G x y)),
      ∃ a₁ : MatchingFamily (restrictInduceCoDecomp d (bridgeLeftSet G x y)),
        d.map (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ x (mem_edge_left_of_eq rfl)).op
            (a₁ ⟨x, mem_bridgeLeftSet_self G x y⟩) =
          d.map (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ y (mem_edge_right_of_eq rfl)).op
            (a₂ ⟨y, mem_bridgeRightSet_self hbr⟩))
    (hLeftVert : ∀ {v : V} (_ : v ∈ bridgeLeftSet G x y), v ≠ x →
      ∀ a₁ : MatchingFamily (restrictInduceCoDecomp d (bridgeLeftSet G x y)),
        ∃ a₂ : MatchingFamily (restrictInduceCoDecomp d (bridgeRightSet G x y)),
          d.map (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ x (mem_edge_left_of_eq rfl)).op
              (a₁ ⟨x, mem_bridgeLeftSet_self G x y⟩) =
            d.map (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ y (mem_edge_right_of_eq rfl)).op
              (a₂ ⟨y, mem_bridgeRightSet_self hbr⟩))
    (hLeftEdge : ∀ (e : G.edgeSet), (∀ z ∈ (e : Sym2 V), z ∈ bridgeLeftSet G x y) →
      ∀ a₁ : MatchingFamily (restrictInduceCoDecomp d (bridgeLeftSet G x y)),
        ∃ a₂ : MatchingFamily (restrictInduceCoDecomp d (bridgeRightSet G x y)),
          d.map (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ x (mem_edge_left_of_eq rfl)).op
              (a₁ ⟨x, mem_bridgeLeftSet_self G x y⟩) =
            d.map (incHom ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ y (mem_edge_right_of_eq rfl)).op
              (a₂ ⟨y, mem_bridgeRightSet_self hbr⟩)) :
    Subobject.mk ((imageDiagramToSelf _ _).app d) =
      Subobject.mk (filterGlueImageDiagramHom d hadj hbr) := by
  refine le_antisymm (subobject_imageDiagram_le_filterGlueImageDiagram d hadj hbr) ?_
  rw [subobject_mk_le_iff_forall_range_subset]
  let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
  let S₁ := bridgeLeftSet G x y; let S₂ := bridgeRightSet G x y
  let d₁ := restrictInduceCoDecomp d S₁; let d₂ := restrictInduceCoDecomp d S₂
  intro ⟨z⟩ c hc; rw [range_imageDiagramToSelf_app]
  rw [filterGlueImageDiagramHom_def, glueImageDiagramHom_def] at hc
  cases z with
  | vert v =>
    change c ∈ Set.range (limit.π d (op (.vert v)))
    rw [mem_range_limit_π_vert_iff]
    change c ∈ Set.range ((filterDiagramHom (glueSubdiagram d hadj hbr (imageDiagram d₁)
        ((imageDiagramToSelf _ _).app d₁) (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂))
        eCut ≫ glueSubdiagramHom d hadj hbr (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
        (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂)).app (op (.vert v))) at hc
    by_cases hvx : v = x
    · subst hvx; rw [range_filterGlueSubdiagram_vert_cut_left d hadj hbr _ _ _ _] at hc
      obtain ⟨hc₁, b, hb, hcb⟩ := hc
      rw [range_imageDiagramToSelf_app] at hc₁ hb
      erw [mem_range_limit_π_vert_iff] at hc₁ hb
      obtain ⟨a₁, rfl⟩ := hc₁; obtain ⟨a₂, rfl⟩ := hb
      refine ⟨glueMatchingFamilyAcrossBridge d hadj hbr a₁ a₂ hcb, ?_⟩
      classical exact dite_of_pos (mem_bridgeLeftSet_self G v y) _ _
    · by_cases hvy : v = y
      · subst hvy; rw [range_filterGlueSubdiagram_vert_cut_right d hadj hbr _ _ _ _] at hc
        obtain ⟨hc₂, _⟩ := hc
        rw [range_imageDiagramToSelf_app] at hc₂
        erw [mem_range_limit_π_vert_iff] at hc₂
        obtain ⟨a₂, rfl⟩ := hc₂; obtain ⟨a₁, hab⟩ := hRight a₂
        refine ⟨glueMatchingFamilyAcrossBridge d hadj hbr a₁ a₂ hab, ?_⟩
        classical exact dite_of_neg (mem_bridgeRightSet_self hbr) _ _
      · have hz : ¬ IsEdgeCospanObj eCut (.vert v) := by
          intro hv_in
          rcases Sym2.mem_iff.mp hv_in with rfl | rfl <;> [exact hvx rfl; exact hvy rfl]
        have hnc := range_filterGlueSubdiagram_of_not_cospan d hadj hbr
          (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
          (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂) hz
        rw [hnc] at hc
        by_cases hvL : v ∈ S₁
        · rw [range_glueSubdiagramHom_vert_left d hadj hbr _ _ _ _ hvL,
            range_imageDiagramToSelf_app] at hc
          erw [mem_range_limit_π_vert_iff] at hc
          obtain ⟨a₁, rfl⟩ := hc; obtain ⟨a₂, hab⟩ := hLeftVert hvL hvx a₁
          refine ⟨glueMatchingFamilyAcrossBridge d hadj hbr a₁ a₂ hab, ?_⟩
          classical exact dite_of_pos hvL _ _
        · rw [range_glueSubdiagramHom_vert_right d hadj hbr _ _ _ _ hvL,
            range_imageDiagramToSelf_app] at hc
          erw [mem_range_limit_π_vert_iff] at hc
          obtain ⟨a₂, rfl⟩ := hc; obtain ⟨a₁, hab⟩ := hRight a₂
          refine ⟨glueMatchingFamilyAcrossBridge d hadj hbr a₁ a₂ hab, ?_⟩
          classical exact dite_of_neg hvL _ _
  | edge e =>
    change c ∈ Set.range ((filterDiagramHom (glueSubdiagram d hadj hbr (imageDiagram d₁)
        ((imageDiagramToSelf _ _).app d₁) (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂))
        eCut ≫ glueSubdiagramHom d hadj hbr (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
        (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂)).app (op (.edge e))) at hc
    rcases bridge_edge_trichotomy x y e with he | he₁ | he₂
    · have heEq : e = eCut := Subtype.ext he; subst heEq
      change c ∈ Set.range (limit.π d (op (.edge eCut)))
      rw [mem_range_limit_π_edge_iff d eCut (mem_edge_left_of_eq rfl)]
      rw [range_filterGlueSubdiagram_edge_cut d hadj hbr _ _ _ _] at hc
      obtain ⟨a_x, ha_x, b_y, hb_y, hax_c, hby_c⟩ := hc
      rw [range_imageDiagramToSelf_app] at ha_x hb_y
      erw [mem_range_limit_π_vert_iff] at ha_x hb_y
      obtain ⟨a₁, rfl⟩ := ha_x; obtain ⟨a₂, rfl⟩ := hb_y
      refine ⟨glueMatchingFamilyAcrossBridge d hadj hbr a₁ a₂ (hax_c.trans hby_c.symm), ?_⟩
      have hval : (glueMatchingFamilyAcrossBridge d hadj hbr a₁ a₂ (hax_c.trans hby_c.symm)) x =
          a₁ ⟨x, mem_bridgeLeftSet_self G x y⟩ := by
        classical exact dite_of_pos (mem_bridgeLeftSet_self G x y) _ _
      rw [hval]; exact hax_c
    · obtain ⟨v₀, hv₀⟩ := exists_mem_edge_sym2 e
      change c ∈ Set.range (limit.π d (op (.edge e)))
      rw [mem_range_limit_π_edge_iff d e hv₀]
      have hne : e ≠ eCut := fun h ↦
        mem_bridgeRightSet_self hbr (he₁ y (h ▸ Sym2.mem_mk_right x y))
      have hz : ¬ IsEdgeCospanObj eCut (.edge e) := by simpa [isEdgeCospanObj_edge_iff] using hne
      have hnc := range_filterGlueSubdiagram_of_not_cospan d hadj hbr
        (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
        (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂) hz
      rw [hnc, range_glueSubdiagramHom_edge_left d hadj hbr _ _ _ _ e he₁] at hc
      obtain ⟨q, rfl⟩ := hc
      have hq_mem : (((imageDiagramToSelf _ _).app d₁).app
          (op (.edge (liftInduceEdge e he₁)))) q ∈
          Set.range (((imageDiagramToSelf _ _).app d₁).app
            (op (.edge (liftInduceEdge e he₁)))) := ⟨q, rfl⟩
      rw [range_imageDiagramToSelf_app] at hq_mem
      erw [mem_range_limit_π_edge_iff d₁ (liftInduceEdge e he₁)
        (mem_liftInduceEdge e he₁ hv₀)] at hq_mem
      obtain ⟨a₁, ha₁⟩ := hq_mem; obtain ⟨a₂, hab⟩ := hLeftEdge e he₁ a₁
      let a := glueMatchingFamilyAcrossBridge d hadj hbr a₁ a₂ hab
      have ha_v₀ : a v₀ = a₁ ⟨v₀, he₁ v₀ hv₀⟩ := by classical exact dite_of_pos (he₁ v₀ hv₀) _ _
      refine ⟨a, ?_⟩; simp only [FintypeCat.comp_apply]; erw [← ha₁]; rw [ha_v₀]
      exact (congrArg (fun k : d.obj (op (.vert v₀)) ⟶ d.obj (op (.edge e)) ↦
        k (a₁ ⟨v₀, he₁ v₀ hv₀⟩)) (induce_edge_map_eq d e he₁ hv₀)).symm
    · obtain ⟨v₀, hv₀⟩ := exists_mem_edge_sym2 e
      change c ∈ Set.range (limit.π d (op (.edge e)))
      rw [mem_range_limit_π_edge_iff d e hv₀]
      have hne : e ≠ eCut := fun h ↦
        he₂ x (h ▸ Sym2.mem_mk_left x y) (mem_bridgeLeftSet_self G x y)
      have hz : ¬ IsEdgeCospanObj eCut (.edge e) := by simpa [isEdgeCospanObj_edge_iff] using hne
      have hnc := range_filterGlueSubdiagram_of_not_cospan d hadj hbr
        (imageDiagram d₁) ((imageDiagramToSelf _ _).app d₁)
        (imageDiagram d₂) ((imageDiagramToSelf _ _).app d₂) hz
      rw [hnc, range_glueSubdiagramHom_edge_right d hadj hbr _ _ _ _ e he₂] at hc
      obtain ⟨q, rfl⟩ := hc
      have hq_mem : (((imageDiagramToSelf _ _).app d₂).app
          (op (.edge (liftInduceEdge e he₂)))) q ∈
          Set.range (((imageDiagramToSelf _ _).app d₂).app
            (op (.edge (liftInduceEdge e he₂)))) := ⟨q, rfl⟩
      rw [range_imageDiagramToSelf_app] at hq_mem
      erw [mem_range_limit_π_edge_iff d₂ (liftInduceEdge e he₂)
        (mem_liftInduceEdge e he₂ hv₀)] at hq_mem
      obtain ⟨a₂, ha₂⟩ := hq_mem; obtain ⟨a₁, hab⟩ := hRight a₂
      let a := glueMatchingFamilyAcrossBridge d hadj hbr a₁ a₂ hab
      have ha_v₀ : a v₀ = a₂ ⟨v₀, he₂ v₀ hv₀⟩ := by classical exact dite_of_neg (he₂ v₀ hv₀) _ _
      refine ⟨a, ?_⟩; simp only [FintypeCat.comp_apply]; erw [← ha₂]; rw [ha_v₀]
      exact (congrArg (fun k : d.obj (op (.vert v₀)) ⟶ d.obj (op (.edge e)) ↦
        k (a₂ ⟨v₀, he₂ v₀ hv₀⟩)) (induce_edge_map_eq d e he₂ hv₀)).symm

/-- Sharp repaired glue-then-filter image theorem across any bridge `s(x, y)`: if the images of
`(Im d₁)(x)` and `(Im d₂)(y)` in `d(s(x, y))` coincide, then
`Im(d) = Filter(Glue(Im(d₁), Im(d₂)), s(x, y))` as subobjects of `d`. -/
theorem subobject_imageDiagram_eq_filterGlueImageDiagram_of_image_eq
    (d : StructuredCoDecomp G FintypeCat.{0}) {x y : V}
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
    (hImgEq :
      let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
      let d₁ := restrictInduceCoDecomp d (bridgeLeftSet G x y)
      let d₂ := restrictInduceCoDecomp d (bridgeRightSet G x y)
      d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op ''
          Set.range ((((imageDiagramToSelf _ _).app d₁).app
            (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩))) : _ ⟶ d.obj (op (.vert x))) =
        d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op ''
          Set.range ((((imageDiagramToSelf _ _).app d₂).app
            (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩))) : _ ⟶ d.obj (op (.vert y)))) :
    Subobject.mk ((imageDiagramToSelf _ _).app d) =
      Subobject.mk (filterGlueImageDiagramHom d hadj hbr) := by
  let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
  let d₁ := restrictInduceCoDecomp d (bridgeLeftSet G x y)
  let d₂ := restrictInduceCoDecomp d (bridgeRightSet G x y)
  have hRight : ∀ a₂ : MatchingFamily d₂, ∃ a₁ : MatchingFamily d₁,
      d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op (a₁ ⟨x, mem_bridgeLeftSet_self G x y⟩) =
        d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op
          (a₂ ⟨y, mem_bridgeRightSet_self hbr⟩) := by
    intro a₂
    have hmem : d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op
          (a₂ ⟨y, mem_bridgeRightSet_self hbr⟩) ∈
        d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op ''
          Set.range ((((imageDiagramToSelf _ _).app d₁).app
            (op (.vert ⟨x, mem_bridgeLeftSet_self G x y⟩))) : _ ⟶ d.obj (op (.vert x))) := by
      rw [hImgEq]; refine ⟨a₂ ⟨y, mem_bridgeRightSet_self hbr⟩, ?_, rfl⟩
      erw [range_imageDiagramToSelf_app, mem_range_limit_π_vert_iff]; exact ⟨a₂, rfl⟩
    obtain ⟨a, ha, ha_eq⟩ := hmem
    erw [range_imageDiagramToSelf_app, mem_range_limit_π_vert_iff] at ha
    obtain ⟨a₁, rfl⟩ := ha; exact ⟨a₁, ha_eq⟩
  have hLeft : ∀ a₁ : MatchingFamily d₁, ∃ a₂ : MatchingFamily d₂,
      d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op (a₁ ⟨x, mem_bridgeLeftSet_self G x y⟩) =
        d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op
          (a₂ ⟨y, mem_bridgeRightSet_self hbr⟩) := by
    intro a₁
    have hmem : d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op
          (a₁ ⟨x, mem_bridgeLeftSet_self G x y⟩) ∈
        d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op ''
          Set.range ((((imageDiagramToSelf _ _).app d₂).app
            (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩))) : _ ⟶ d.obj (op (.vert y))) := by
      rw [← hImgEq]; refine ⟨a₁ ⟨x, mem_bridgeLeftSet_self G x y⟩, ?_, rfl⟩
      erw [range_imageDiagramToSelf_app, mem_range_limit_π_vert_iff]; exact ⟨a₁, rfl⟩
    obtain ⟨b, hb, hb_eq⟩ := hmem
    erw [range_imageDiagramToSelf_app, mem_range_limit_π_vert_iff] at hb
    obtain ⟨a₂, rfl⟩ := hb; exact ⟨a₂, hb_eq.symm⟩
  exact subobject_imageDiagram_eq_filterGlueImageDiagram_of_asymmetric d hadj hbr hRight
    (fun _ _ a₁ ↦ hLeft a₁) (fun _ _ a₁ ↦ hLeft a₁)

/-- Sharp repaired glue-then-filter image theorem at a leaf bridge `s(x, y)` where `x` has no
other vertices in `bridgeLeftSet G x y`: if `(Im d₂)(y) ⊆ im(π₂)`, then
`Im(d) = Filter(Glue(Im(d₁), Im(d₂)), s(x, y))` as subobjects of `d`. -/
theorem subobject_imageDiagram_eq_filterGlueImageDiagram_of_leaf
    (d : StructuredCoDecomp G FintypeCat.{0}) {x y : V}
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
    (hLeaf : ∀ v ∈ bridgeLeftSet G x y, v = x)
    (hRightSub :
      let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
      let d₂ := restrictInduceCoDecomp d (bridgeRightSet G x y)
      Set.range ((((imageDiagramToSelf _ _).app d₂).app
          (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩))) : _ ⟶ d.obj (op (.vert y))) ⊆
        Set.range ((filterDiagramHom d eCut).app (op (.vert y)))) :
    Subobject.mk ((imageDiagramToSelf _ _).app d) =
      Subobject.mk (filterGlueImageDiagramHom d hadj hbr) := by
  let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
  let S₁ := bridgeLeftSet G x y
  let d₁ := restrictInduceCoDecomp d S₁; let d₂ := restrictInduceCoDecomp d (bridgeRightSet G x y)
  have hRight : ∀ a₂ : MatchingFamily d₂, ∃ a₁ : MatchingFamily d₁,
      d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op (a₁ ⟨x, mem_bridgeLeftSet_self G x y⟩) =
        d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op
          (a₂ ⟨y, mem_bridgeRightSet_self hbr⟩) := by
    intro a₂
    have ha₂_mem : a₂ ⟨y, mem_bridgeRightSet_self hbr⟩ ∈
        Set.range ((filterDiagramHom d eCut).app (op (.vert y))) := by
      apply hRightSub
      erw [range_imageDiagramToSelf_app, mem_range_limit_π_vert_iff]; exact ⟨a₂, rfl⟩
    rw [range_filterDiagramHom_app_vert_right d eCut rfl] at ha₂_mem
    obtain ⟨a_x, ha_x⟩ := ha₂_mem
    let a₁ : MatchingFamily d₁ := ⟨fun u ↦
        cast (congrArg (fun v ↦ (d.obj (op (.vert v)) : Type)) (hLeaf u.1 u.2).symm) a_x,
      fun e u v hu hv ↦ by
        have hux : u.1 = x := hLeaf u.1 u.2; have hvx : v.1 = x := hLeaf v.1 v.2
        have huv : u = v := Subtype.ext (hux.trans hvx.symm); subst huv; rfl⟩
    refine ⟨a₁, ?_⟩; dsimp only [a₁]; exact ha_x
  have hLeftVert : ∀ {v : V} (hv : v ∈ S₁), v ≠ x → ∀ a₁ : MatchingFamily d₁,
      ∃ a₂ : MatchingFamily d₂,
        d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op (a₁ ⟨x, mem_bridgeLeftSet_self G x y⟩) =
          d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op
            (a₂ ⟨y, mem_bridgeRightSet_self hbr⟩) :=
    fun hv hne _ ↦ absurd (hLeaf _ hv) hne
  have hLeftEdge : ∀ (e : G.edgeSet), (∀ z ∈ (e : Sym2 V), z ∈ S₁) → ∀ a₁ : MatchingFamily d₁,
      ∃ a₂ : MatchingFamily d₂,
        d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op (a₁ ⟨x, mem_bridgeLeftSet_self G x y⟩) =
          d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op
            (a₂ ⟨y, mem_bridgeRightSet_self hbr⟩) := by
    intro e he₁ _
    rcases e with ⟨⟨u, v⟩, he⟩
    have hadj_uv : G.Adj u v := G.mem_edgeSet.mp he
    exact absurd ((hLeaf u (he₁ u (Sym2.mem_mk_left u v))).trans
      (hLeaf v (he₁ v (Sym2.mem_mk_right u v))).symm) hadj_uv.ne
  exact subobject_imageDiagram_eq_filterGlueImageDiagram_of_asymmetric d hadj hbr hRight
    hLeftVert hLeftEdge

/-- Corollary for a filtered diagram `d' = Filter(d, s(x, y))` at a leaf bridge `s(x, y)`: since
`Im(d'₁)(x) = im(π₁)` and `Im(d'₂)(y) ⊆ im(π₂)` hold automatically,
`Im(d) = Filter(Glue(Im(d'₁), Im(d'₂)), s(x, y))` in `Subobject d`. -/
theorem subobject_imageDiagram_eq_filterGlueImageDiagram_of_filtered_leaf
    (d : StructuredCoDecomp G FintypeCat.{0}) {x y : V}
    (hadj : G.Adj x y) (hbr : G.IsBridge s(x, y))
    (hLeaf : ∀ v ∈ bridgeLeftSet G x y, v = x) :
    let eCut : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
    let d' := filterDiagram d eCut
    have : Mono (filterGlueImageDiagramHom d' hadj hbr ≫ filterDiagramHom d eCut) :=
      mono_comp _ _
    Subobject.mk ((imageDiagramToSelf _ _).app d) =
      Subobject.mk (filterGlueImageDiagramHom d' hadj hbr ≫ filterDiagramHom d eCut) := by
  intro eCut d' _
  have hRightSub :
      Set.range ((((imageDiagramToSelf _ _).app
          (restrictInduceCoDecomp d' (bridgeRightSet G x y))).app
          (op (.vert ⟨y, mem_bridgeRightSet_self hbr⟩))) : _ ⟶ d'.obj (op (.vert y))) ⊆
        Set.range ((filterDiagramHom d' eCut).app (op (.vert y))) := by
    intro b _
    have hb_typed : (b : d'.obj (op (.vert y))) ∈
        Set.range ((filterDiagramHom d' eCut).app (op (.vert y))) := by
      rw [range_filterDiagramHom_app_vert_right d' eCut rfl]
      let by_val := ((filterDiagramHom d eCut).app (op (.vert y))) b
      have hb0 : by_val ∈ Set.range ((filterDiagramHom d eCut).app (op (.vert y))) := ⟨b, rfl⟩
      rw [range_filterDiagramHom_app_vert_right d eCut rfl] at hb0
      obtain ⟨a0, ha0⟩ := hb0
      have ha0_cospan : d.map (incHom eCut x (mem_edge_left_of_eq rfl)).op a0 =
          d.map (incHom eCut y (mem_edge_right_of_eq rfl)).op by_val := ha0
      obtain ⟨a0', ha0'⟩ : a0 ∈ Set.range ((filterDiagramHom d eCut).app (op (.vert x))) := by
        rw [range_filterDiagramHom_app_vert_left d eCut rfl]; exact ⟨by_val, ha0_cospan⟩
      refine ⟨a0', ?_⟩
      have hm_inj : Function.Injective ((filterDiagramHom d eCut).app (op (.edge eCut))) :=
        (mono_fintypeCat_iff_injective _).mp inferInstance
      apply hm_inj
      have hnat_x := congrArg (fun k : d'.obj (op (.vert x)) ⟶ _ ↦ k a0')
        ((filterDiagramHom d eCut).naturality (incHom eCut x (mem_edge_left_of_eq rfl)).op)
      have hnat_y := congrArg (fun k : d'.obj (op (.vert y)) ⟶ _ ↦ k b)
        ((filterDiagramHom d eCut).naturality (incHom eCut y (mem_edge_right_of_eq rfl)).op)
      simp only [FintypeCat.comp_apply] at hnat_x hnat_y
      exact hnat_x.trans (by rw [ha0']; exact ha0_cospan.trans hnat_y.symm)
    exact hb_typed
  have h1 := subobject_imageDiagram_eq_filterGlueImageDiagram_of_leaf d' hadj hbr hLeaf hRightSub
  have hcomp := subobject_mk_comp_eq_of_eq (filterDiagramHom d eCut) h1
  exact (subobject_imageFilterDiagram_eq d eCut).symm.trans hcomp

end RepairedGlueThenFilter

end Papers.arxiv_2605_24240
