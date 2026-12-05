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

public import Mathlib.CategoryTheory.Category.Cat
public import Papers.arxiv_2605_24240.TreeAlgorithm
public import Papers.arxiv_2605_24240.SectionTest

/-!
# Functoriality of Barycentric Subdivision and the FPT Graph-Shaped `InLim` Algorithm

Formalizes Remark 3.3, the edge-image note in Paragraph 3.7, and the repaired feedback-vertex-set
FPT oracle algorithm for general graph-shaped diagrams (`\label{thm general shape co-decomp}`) from
Althaus, Bumpus, Fairbanks, Minichiello, and Rosiak (`arXiv:2605.24240`) under standard Lean
axioms:

1. **Remark 3.3 & Edge-Image Note (`main.tex:580–582, 603–604`)**:
   Defines `multiDigraphBarycentricMap`, the functor `multiDigraphBarycentricFunctor :
   MultiDigraph ⥤ Cat.{0, 0}`, edge-reversal `reverseMultiDigraph` with isomorphism
   `multiDigraphBarycentricReverseIso` and non-isomorphic directed graphs `cospanMultiDigraph` and
   `spanMultiDigraph`, and proves `range_imageDiagram_edge_eq_image_vert` along with the explicit
   counterexample `range_imageDiagram_example36Diagram_edge01_ne_range_map`.
2. **Repaired Graph-Shaped FPT Algorithm `graphInLimAlg` (`main.tex:980–993, 249–254`)**:
   Implements `checkInternalCompatAlg` on `G[S]`, cross-edge filtering `crossFilterSetsAlg`, and
   lifting `subSetForestAlg` of `forestInLimAlg` onto `G.induce Sᶜ` to define `graphInLimAlg`,
   proving exactness (`graphInLimAlg_run_iff_inLim`), query bounds (`graphInLimAlg_queries_le`),
   and vertex-linear FPT step bounds (`graphInLimAlg_steps_le_tuples`, `graphInLimAlg_steps_le`,
   `graphInLimAlg_steps_le_of_edge_linear`).

## Main declarations

- `Papers.«arxiv-2605.24240».multiDigraphBarycentricMap`,
  `Papers.«arxiv-2605.24240».multiDigraphBarycentricFunctor`,
  `Papers.«arxiv-2605.24240».reverseMultiDigraph`,
  `Papers.«arxiv-2605.24240».multiDigraphBarycentricReverseIso`,
  `Papers.«arxiv-2605.24240».cospanMultiDigraph`,
  `Papers.«arxiv-2605.24240».spanMultiDigraph`,
  `Papers.«arxiv-2605.24240».range_imageDiagram_edge_eq_image_vert`,
  `Papers.«arxiv-2605.24240».range_imageDiagram_example36Diagram_edge01_ne_range_map`.
- `Papers.«arxiv-2605.24240».checkInternalCompatAlg`,
  `Papers.«arxiv-2605.24240».CrossEdge`, `Papers.«arxiv-2605.24240».crossFilterSetsAlg`,
  `Papers.«arxiv-2605.24240».subSetForestObj`, `Papers.«arxiv-2605.24240».subSetForestAlg`,
  `Papers.«arxiv-2605.24240».graphInLimAlg`,
  `Papers.«arxiv-2605.24240».graphInLimAlg_run_iff_inLim`,
  `Papers.«arxiv-2605.24240».graphInLimAlg_queries_le_tuples`,
  `Papers.«arxiv-2605.24240».graphInLimAlg_queries_le`,
  `Papers.«arxiv-2605.24240».graphInLimAlg_steps_le_tuples_edges`,
  `Papers.«arxiv-2605.24240».graphInLimAlg_steps_le_edges`,
  `Papers.«arxiv-2605.24240».graphInLimAlg_steps_le_tuples`,
  `Papers.«arxiv-2605.24240».graphInLimAlg_steps_le`,
  `Papers.«arxiv-2605.24240».graphInLimAlg_steps_le_of_edge_linear`.

## Source correspondence

- Remark 3.3 (`main.tex:580–582`) & Paragraph 3.7 (`main.tex:603–604`): Part 1.
- `\label{thm general shape co-decomp}` (`main.tex:980–993` & `main.tex:249–254`): Part 2.

## Formalization notes

1. Section 3 (`main.tex:604`) asserts `(\Im(d))(e) = \mathrm{im}(d(e_x)) = \mathrm{im}(d(e_y))`,
   which fails on `example36Diagram` (`range_imageDiagram_example36Diagram_edge01_ne_range_map`);
   the exact formula is `d(e_x)((\Im(d))(x))` (`range_imageDiagram_edge_eq_image_vert`).
2. As shown in `SectionTest.lean`, Theorem 4.6 (`main.tex:980–993`) omits an `O(|E(G)|)` factor
   in general graphs and requires checking compatibility of `σ` on `G[S]`; `graphInLimAlg`
   establishes the sharp `O((k + 1) · w^(k + 2) · |V|)` step bound (and
   `O((D + 1) · w^(k + 2) · |V|)` for edge-linear graph classes).
-/

public section

namespace Papers.arxiv_2605_24240

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Papers.arxiv_2605_24240

/-! ### Part 1: Remark 3.3 Functoriality and Paragraph 3.7 Edge-Image Identity -/

section Remark33AndEdgeImage

private def multiDigraphBarycentricFn {G G' : MultiDigraph} (α : G ⟶ G') :
    MultiDigraphBarycentric G → MultiDigraphBarycentric G'
  | .edge e => .edge (α.app .zero e)
  | .vert v => .vert (α.app .one v)

private lemma multiDigraphBarycentricFn_monotone {G G' : MultiDigraph} (α : G ⟶ G') :
    Monotone (multiDigraphBarycentricFn α) := by
  intro a b hab
  cases a with
  | edge e =>
    cases b with
    | edge e' =>
      obtain rfl : e = e' := hab; exact le_rfl
    | vert v =>
      have hnatL := FunctorToFintypeCat.naturality _ _ α .left e
      have hnatR := FunctorToFintypeCat.naturality _ _ α .right e
      rcases (hab : multiDigraphSrc G e = v ∨ multiDigraphTgt G e = v) with h | h
      · exact Or.inl (hnatL.symm.trans (congrArg (α.app .one) h))
      · exact Or.inr (hnatR.symm.trans (congrArg (α.app .one) h))
  | vert v =>
    cases b with
    | edge e => exact False.elim hab
    | vert v' => obtain rfl : v = v' := hab; exact le_rfl

/-- Functorial action of `MultiDigraphBarycentric` on morphisms of finite multi-digraphs. -/
def multiDigraphBarycentricMap {G G' : MultiDigraph} (α : G ⟶ G') :
    MultiDigraphBarycentric G ⥤ MultiDigraphBarycentric G' :=
  (multiDigraphBarycentricFn_monotone α).functor

@[simp]
lemma multiDigraphBarycentricMap_obj_edge {G G' : MultiDigraph} (α : G ⟶ G')
    (e : multiDigraphEdges G) :
    (multiDigraphBarycentricMap α).obj (.edge e) = .edge (α.app .zero e) := by
  change multiDigraphBarycentricFn α (.edge e) = _
  rfl

@[simp]
lemma multiDigraphBarycentricMap_obj_vert {G G' : MultiDigraph} (α : G ⟶ G')
    (v : multiDigraphVerts G) :
    (multiDigraphBarycentricMap α).obj (.vert v) = .vert (α.app .one v) := by
  change multiDigraphBarycentricFn α (.vert v) = _
  rfl

private lemma functor_ext_multiDigraphBarycentric {G G' : MultiDigraph}
    {F H : MultiDigraphBarycentric G ⥤ MultiDigraphBarycentric G'}
    (h : ∀ x : MultiDigraphBarycentric G, F.obj x = H.obj x) : F = H :=
  CategoryTheory.Functor.ext h fun _ _ _ ↦ Subsingleton.elim _ _

/-- Functor from finite multi-digraphs to `Cat.{0, 0}` taking `G` to `MultiDigraphBarycentric G`. -/
def multiDigraphBarycentricFunctor : MultiDigraph ⥤ Cat.{0, 0} where
  obj G := Cat.of (MultiDigraphBarycentric G)
  map α := (multiDigraphBarycentricMap α).toCatHom
  map_id G :=
    show (multiDigraphBarycentricMap (𝟙 G)).toCatHom =
        (𝟭 (MultiDigraphBarycentric G)).toCatHom from
      congrArg Functor.toCatHom
        (functor_ext_multiDigraphBarycentric fun x ↦ by cases x <;> rfl)
  map_comp α β :=
    show (multiDigraphBarycentricMap (α ≫ β)).toCatHom =
        (multiDigraphBarycentricMap α ⋙ multiDigraphBarycentricMap β).toCatHom from
      congrArg Functor.toCatHom
        (functor_ext_multiDigraphBarycentric fun x ↦ by cases x <;> rfl)

/-- Endofunctor reversing every edge direction of a finite multi-digraph (swapping source and
target). -/
def reverseMultiDigraph : MultiDigraph ⥤ MultiDigraph where
  obj G :=
    { obj := G.obj
      map := fun {X Y} f ↦ match X, Y, f with
        | .zero, .zero, .id .zero => G.map (.id .zero)
        | .one, .one, .id .one => G.map (.id .one)
        | .zero, .one, .left => G.map .right
        | .zero, .one, .right => G.map .left
      map_id := fun | .zero => G.map_id .zero | .one => G.map_id .one
      map_comp := fun {X Y Z} f g ↦ match X, Y, Z, f, g with
        | .zero, .zero, .zero, .id _, .id _ => G.map_comp (.id .zero) (.id .zero)
        | .one, .one, .one, .id _, .id _ => G.map_comp (.id .one) (.id .one)
        | .zero, .zero, .one, .id _, .left => by simp
        | .zero, .zero, .one, .id _, .right => by simp
        | .zero, .one, .one, .left, .id _ => by simp
        | .zero, .one, .one, .right, .id _ => by simp }
  map α :=
    { app := α.app
      naturality := fun {X Y} f ↦ match X, Y, f with
        | .zero, .zero, .id _ => α.naturality (.id .zero)
        | .one, .one, .id _ => α.naturality (.id .one)
        | .zero, .one, .left => α.naturality .right
        | .zero, .one, .right => α.naturality .left }
  map_id _ := rfl
  map_comp _ _ := rfl

private def reverseBarycentricFn (G : MultiDigraph) :
    MultiDigraphBarycentric G → MultiDigraphBarycentric (reverseMultiDigraph.obj G)
  | .edge e => .edge e
  | .vert v => .vert v

private def reverseBarycentricInvFn (G : MultiDigraph) :
    MultiDigraphBarycentric (reverseMultiDigraph.obj G) → MultiDigraphBarycentric G
  | .edge e => .edge e
  | .vert v => .vert v

private lemma reverseBarycentric_monotone {G : MultiDigraph} :
    Monotone (reverseBarycentricFn G) := fun a b hab ↦ by
  cases a <;> cases b <;> first | exact hab | exact hab.symm

private lemma reverseBarycentricInv_monotone {G : MultiDigraph} :
    Monotone (reverseBarycentricInvFn G) := fun a b hab ↦ by
  cases a <;> cases b <;> first | exact hab | exact hab.symm

/-- Barycentric subdivision of `G` is isomorphic in `Cat.{0, 0}` to that of
`reverseMultiDigraph.obj G`. -/
def multiDigraphBarycentricReverseIso (G : MultiDigraph) :
    multiDigraphBarycentricFunctor.obj G ≅
      multiDigraphBarycentricFunctor.obj (reverseMultiDigraph.obj G) where
  hom := (reverseBarycentric_monotone (G := G)).functor.toCatHom
  inv := (reverseBarycentricInv_monotone (G := G)).functor.toCatHom
  hom_inv_id :=
    show (reverseBarycentric_monotone (G := G)).functor.toCatHom ≫
        (reverseBarycentricInv_monotone (G := G)).functor.toCatHom =
        (𝟭 (MultiDigraphBarycentric G)).toCatHom from
      congrArg Functor.toCatHom
        (functor_ext_multiDigraphBarycentric fun x ↦ by cases x <;> rfl)
  inv_hom_id :=
    show (reverseBarycentricInv_monotone (G := G)).functor.toCatHom ≫
        (reverseBarycentric_monotone (G := G)).functor.toCatHom =
        (𝟭 (MultiDigraphBarycentric (reverseMultiDigraph.obj G))).toCatHom from
      congrArg Functor.toCatHom
        (functor_ext_multiDigraphBarycentric fun x ↦ by cases x <;> rfl)

/-- Directed cospan multi-digraph `0 → 1 ← 2` on `Fin 3`. -/
def cospanMultiDigraph : MultiDigraph where
  obj | .zero => FintypeCat.of (Fin 2) | .one => FintypeCat.of (Fin 3)
  map {X Y} f := match X, Y, f with
    | .zero, .zero, .id _ => 𝟙 _
    | .one, .one, .id _ => 𝟙 _
    | .zero, .one, .left => FintypeCat.homMk fun | 0 => 0 | 1 => 2
    | .zero, .one, .right => FintypeCat.homMk fun _ => 1
  map_id := fun | .zero => rfl | .one => rfl
  map_comp := fun {X Y Z} f g ↦ match X, Y, Z, f, g with
    | .zero, .zero, .zero, .id _, .id _ | .one, .one, .one, .id _, .id _
    | .zero, .zero, .one, .id _, .left | .zero, .zero, .one, .id _, .right
    | .zero, .one, .one, .left, .id _ | .zero, .one, .one, .right, .id _ => rfl

/-- Directed span multi-digraph `0 ← 1 → 2` on `Fin 3`. -/
def spanMultiDigraph : MultiDigraph := reverseMultiDigraph.obj cospanMultiDigraph

/-- `cospanMultiDigraph` and `spanMultiDigraph` are not isomorphic in `MultiDigraph`. -/
theorem not_iso_cospanMultiDigraph_spanMultiDigraph :
    ¬ Nonempty (cospanMultiDigraph ≅ spanMultiDigraph) := by
  rintro ⟨iso⟩
  let f : Fin 2 → Fin 2 := iso.hom.app .zero
  let g : Fin 3 → Fin 3 := iso.hom.app .one
  have hinjE : Function.Injective f := (mono_fintypeCat_iff_injective _).mp inferInstance
  have hnatR : ∀ e : Fin 2, g (cospanMultiDigraph.map .right e) =
      spanMultiDigraph.map .right (f e) :=
    fun e ↦ FunctorToFintypeCat.naturality cospanMultiDigraph spanMultiDigraph iso.hom .right e
  have h0 := hnatR 0; have h1 := hnatR 1
  have htgt : spanMultiDigraph.map .right (f 0) = spanMultiDigraph.map .right (f 1) :=
    h0.symm.trans h1
  have hne : f 0 ≠ f 1 := fun h ↦ absurd (hinjE h) (by decide)
  have h0_eval : spanMultiDigraph.map .right (0 : Fin 2) = (0 : Fin 3) := rfl
  have h1_eval : spanMultiDigraph.map .right (1 : Fin 2) = (2 : Fin 3) := rfl
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases hfin2 (f 0) with hf0 | hf0 <;> rcases hfin2 (f 1) with hf1 | hf1
  · exact hne (hf0.trans hf1.symm)
  · rw [hf0, hf1, h0_eval, h1_eval] at htgt; cases htgt
  · rw [hf0, hf1, h0_eval, h1_eval] at htgt; cases htgt
  · exact hne (hf0.trans hf1.symm)

/-- Yet their barycentric subdivisions are isomorphic in `Cat.{0, 0}`. -/
theorem nonempty_iso_barycentric_cospan_span :
    Nonempty (multiDigraphBarycentricFunctor.obj cospanMultiDigraph ≅
      multiDigraphBarycentricFunctor.obj spanMultiDigraph) :=
  ⟨multiDigraphBarycentricReverseIso cospanMultiDigraph⟩

/-- Exact formula for `(\Im(d))(e)` as the image under `d(e_x)` of `(\Im(d))(x)`. -/
theorem range_imageDiagram_edge_eq_image_vert {V : Type*} [Finite V] {G : SimpleGraph V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (e : G.edgeSet) {x : V} (hx : x ∈ (e : Sym2 V)) :
    Set.range (((imageDiagramToSelf _ _).app d).app (op (.edge e))) =
      (d.map (incHom e x hx).op) ''
        Set.range (((imageDiagramToSelf _ _).app d).app (op (.vert x))) := by
  rw [range_imageDiagramToSelf_app, range_imageDiagramToSelf_app]
  ext c
  rw [mem_range_limit_π_edge_iff d e hx c]
  simp only [Set.mem_image, mem_range_limit_π_vert_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a x, ⟨a, rfl⟩, ha⟩, fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨a, ha⟩⟩

/-- Counterexample refuting the literal prose equality `(\Im(d))(e) = \mathrm{im}(d(e_x))` from
Paragraph 3.7 on `example36Diagram` at edge `{0, 1}`. -/
theorem range_imageDiagram_example36Diagram_edge01_ne_range_map :
    Set.range (((imageDiagramToSelf _ _).app example36Diagram).app (op (.edge example36Edge01))) ≠
      Set.range (example36Diagram.map (incHom example36Edge01 0
        (by simp [example36Edge01])).op) ∧
    Set.range (((imageDiagramToSelf _ _).app example36Diagram).app (op (.edge example36Edge01))) ≠
      Set.range (example36Diagram.map (incHom example36Edge01 1
        (by simp [example36Edge01])).op) := by
  rw [range_imageDiagramToSelf_app, range_limit_π_example36Diagram_edge01]
  constructor <;> intro h
  · have hx : Example36E01.x ∈ ({Example36E01.y} : Set Example36E01) := by
      rw [h]; exact ⟨Example36V0.a, rfl⟩
    cases hx
  · have hx : Example36E01.x ∈ ({Example36E01.y} : Set Example36E01) := by
      rw [h]; exact ⟨Example36V1.alpha, rfl⟩
    cases hx

end Remark33AndEdgeImage

/-! ### Part 2: Repaired Graph-Shaped FPT Oracle Algorithm (`graphInLimAlg`) -/

section GraphInLimAlgorithm

private lemma readIncMapAlg_def {V : Type} {T : SimpleGraph V}
    (d : StructuredCoDecomp T FintypeCat.{0}) (e : T.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
    readIncMapAlg T d.obj e v hv =
      (QueryComplexity.OracleAlg.forRange
        fun i : Fin (Nat.card (d.obj (op (.vert v)))) ↦
          queryIncMap d.obj e v hv ((Finite.equivFin (d.obj (op (.vert v)))).symm i)).map
        fun arr a ↦ arr (Finite.equivFin (d.obj (op (.vert v))) a) := rfl

private lemma readIncMapAlg_run_eq {V : Type} {T : SimpleGraph V}
    (d : StructuredCoDecomp T FintypeCat.{0}) (e : T.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
    (readIncMapAlg T d.obj e v hv).run (diagramOracle d) = d.map (incHom e v hv).op := by
  funext a
  rw [readIncMapAlg_def, QueryComplexity.OracleAlg.run_map, QueryComplexity.OracleAlg.run_forRange]
  simp only [QueryComplexity.OracleAlg.run_singleQuery, diagramOracle_apply,
    Equiv.symm_apply_apply]

private lemma readIncMapAlg_queries_eq {V : Type} {T : SimpleGraph V}
    (d : StructuredCoDecomp T FintypeCat.{0}) (e : T.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
    (readIncMapAlg T d.obj e v hv).queries (diagramOracle d) =
      Nat.card (d.obj (op (.vert v))) := by
  rw [readIncMapAlg_def, QueryComplexity.OracleAlg.queries_map,
    QueryComplexity.OracleAlg.queries_forRange]
  simp

private lemma readIncMapAlg_steps_eq {V : Type} {T : SimpleGraph V}
    (d : StructuredCoDecomp T FintypeCat.{0}) (e : T.edgeSet) (v : V) (hv : v ∈ (e : Sym2 V)) :
    (readIncMapAlg T d.obj e v hv).steps (diagramOracle d) =
      Nat.card (d.obj (op (.vert v))) := by
  rw [readIncMapAlg_def, QueryComplexity.OracleAlg.steps_map,
    QueryComplexity.OracleAlg.steps_forRange]
  simp

private lemma exists_edge_endpoints {V : Type} {G : SimpleGraph V} (S : Set V)
    (e_S : (G.induce S).edgeSet) : ∃ p : S × S, e_S.1 = s(p.1, p.2) :=
  let ⟨u, v⟩ := Sym2.mk_surjective e_S.1; ⟨u, v.symm⟩

private lemma foldl_and_eq_true_iff (n : ℕ) (f : Fin n → Bool) (init : Bool) :
    Fin.foldl n (fun acc i ↦ acc && f i) init = true ↔ init = true ∧ ∀ i : Fin n, f i = true := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ, ih, Bool.and_eq_true]
    refine ⟨fun ⟨⟨hi, h0⟩, hr⟩ ↦ ⟨hi, fun i ↦ ?_⟩, fun ⟨hi, ha⟩ ↦ ⟨⟨hi, ha 0⟩, fun i ↦ ha i.succ⟩⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact h0
    · exact hr j

private noncomputable def checkInternalCompatStep {V : Type} (G : SimpleGraph V) (S : Set V)
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (σ : ∀ s : S, obj (op (.vert s.1))) (acc : Bool) (e_S : (G.induce S).edgeSet) :
    QueryComplexity.OracleAlg (DiagramQuery G obj) (DiagramAns G obj) Bool := by
  classical
  let p : S × S := (exists_edge_endpoints S e_S).choose
  let hp : e_S.1 = s(p.1, p.2) := (exists_edge_endpoints S e_S).choose_spec
  let eG : G.edgeSet := ⟨Sym2.map Subtype.val e_S.1, map_subtype_mem_edgeSet G S e_S⟩
  let hs₁ : p.1.1 ∈ (eG : Sym2 V) :=
    sym2_mem_map_of_mem Subtype.val (hp ▸ Sym2.mem_mk_left p.1 p.2)
  let hs₂ : p.2.1 ∈ (eG : Sym2 V) :=
    sym2_mem_map_of_mem Subtype.val (hp ▸ Sym2.mem_mk_right p.1 p.2)
  exact (queryIncMap obj eG p.1.1 hs₁ (σ p.1)).bind fun c₁ ↦
    (queryIncMap obj eG p.2.1 hs₂ (σ p.2)).mapWithCost 1 fun c₂ ↦
      acc && decide (c₁ = c₂)

/-- Oracle algorithm testing whether a vertex tuple `σ` on `S` is a matching family on `G[S]`. -/
noncomputable def checkInternalCompatAlg {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V)
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (σ : ∀ s : S, obj (op (.vert s.1))) :
    QueryComplexity.OracleAlg (DiagramQuery G obj) (DiagramAns G obj) Bool := by
  classical
  let _ : Finite (Sym2 S) := Finite.of_surjective (Sym2.mk (α := S)).uncurry Sym2.mk_surjective
  let m := Nat.card (G.induce S).edgeSet
  let eqE : (G.induce S).edgeSet ≃ Fin m := Finite.equivFin (G.induce S).edgeSet
  exact QueryComplexity.OracleAlg.foldFin m
    (fun acc i ↦ checkInternalCompatStep G S obj σ acc (eqE.symm i))
    true

private lemma restrictInduce_map_incHom_eq {V : Type} {G : SimpleGraph V} {S : Set V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (e_S : (G.induce S).edgeSet) (s : S) (hs : s ∈ (e_S : Sym2 S)) :
    (restrictInduceCoDecomp d S).map (incHom e_S s hs).op (σ s) =
      d.map (incHom ⟨Sym2.map Subtype.val e_S.1, map_subtype_mem_edgeSet G S e_S⟩ s.1
        (sym2_mem_map_of_mem Subtype.val hs)).op (σ s) :=
  congrArg (fun f : (restrictInduceCoDecomp d S).obj (op (.vert s)) ⟶
      (restrictInduceCoDecomp d S).obj (op (.edge e_S)) ↦ f (σ s))
    (congrArg d.map (congrArg Quiver.Hom.op (barycentricInduce_map_incHom G S e_S s hs)))

private lemma compat_induce_of_endpoints_eq {V : Type} {G : SimpleGraph V} {S : Set V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (e_S : (G.induce S).edgeSet) {p₁ p₂ : S} (hp : e_S.1 = s(p₁, p₂))
    (heq : d.map (incHom ⟨Sym2.map Subtype.val e_S.1, map_subtype_mem_edgeSet G S e_S⟩
        p₁.1 (sym2_mem_map_of_mem Subtype.val (hp ▸ Sym2.mem_mk_left p₁ p₂))).op (σ p₁) =
      d.map (incHom ⟨Sym2.map Subtype.val e_S.1, map_subtype_mem_edgeSet G S e_S⟩
        p₂.1 (sym2_mem_map_of_mem Subtype.val (hp ▸ Sym2.mem_mk_right p₁ p₂))).op (σ p₂)) :
    ∀ (s₁ s₂ : S) (hs₁ : s₁ ∈ (e_S : Sym2 S)) (hs₂ : s₂ ∈ (e_S : Sym2 S)),
      (restrictInduceCoDecomp d S).map (incHom e_S s₁ hs₁).op (σ s₁) =
        (restrictInduceCoDecomp d S).map (incHom e_S s₂ hs₂).op (σ s₂) := by
  intro s₁ s₂ hs₁ hs₂
  have hs₁' : s₁ ∈ s(p₁, p₂) := hp ▸ hs₁
  have hs₂' : s₂ ∈ s(p₁, p₂) := hp ▸ hs₂
  have hp₁ : p₁ ∈ (e_S : Sym2 S) := hp ▸ Sym2.mem_mk_left p₁ p₂
  have hp₂ : p₂ ∈ (e_S : Sym2 S) := hp ▸ Sym2.mem_mk_right p₁ p₂
  have hc₁ : (restrictInduceCoDecomp d S).map (incHom e_S p₁ hp₁).op (σ p₁) =
      (restrictInduceCoDecomp d S).map (incHom e_S p₂ hp₂).op (σ p₂) :=
    (restrictInduce_map_incHom_eq d σ e_S p₁ hp₁).trans
      (heq.trans (restrictInduce_map_incHom_eq d σ e_S p₂ hp₂).symm)
  rcases Sym2.mem_iff.mp hs₁' with rfl | rfl <;> rcases Sym2.mem_iff.mp hs₂' with rfl | rfl
  · rfl
  · exact hc₁
  · exact hc₁.symm
  · rfl

private lemma checkInternalCompatStep_run_eq {V : Type} {G : SimpleGraph V} {S : Set V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (acc : Bool) (e_S : (G.induce S).edgeSet) :
    (checkInternalCompatStep G S d.obj σ acc e_S).run (diagramOracle d) =
      (acc && (checkInternalCompatStep G S d.obj σ true e_S).run (diagramOracle d)) := by
  classical
  let p : S × S := (exists_edge_endpoints S e_S).choose
  let hp : e_S.1 = s(p.1, p.2) := (exists_edge_endpoints S e_S).choose_spec
  let eG : G.edgeSet := ⟨Sym2.map Subtype.val e_S.1, map_subtype_mem_edgeSet G S e_S⟩
  let hs₁ : p.1.1 ∈ (eG : Sym2 V) :=
    sym2_mem_map_of_mem Subtype.val (hp ▸ Sym2.mem_mk_left p.1 p.2)
  let hs₂ : p.2.1 ∈ (eG : Sym2 V) :=
    sym2_mem_map_of_mem Subtype.val (hp ▸ Sym2.mem_mk_right p.1 p.2)
  let q₁ := queryIncMap d.obj eG p.1.1 hs₁ (σ p.1)
  let q₂ := queryIncMap d.obj eG p.2.1 hs₂ (σ p.2)
  have hrun (b : Bool) : (checkInternalCompatStep G S d.obj σ b e_S).run (diagramOracle d) =
      (b && decide (q₁.run (diagramOracle d) = q₂.run (diagramOracle d))) := by
    dsimp only [checkInternalCompatStep]
    rw [QueryComplexity.OracleAlg.run_bind, QueryComplexity.OracleAlg.run_mapWithCost]
  rw [hrun acc, hrun true, Bool.true_and]

private lemma checkInternalCompatStep_true_iff {V : Type} {G : SimpleGraph V} {S : Set V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (e_S : (G.induce S).edgeSet) :
    (checkInternalCompatStep G S d.obj σ true e_S).run (diagramOracle d) = true ↔
      ∀ (s₁ s₂ : S) (hs₁ : s₁ ∈ (e_S : Sym2 S)) (hs₂ : s₂ ∈ (e_S : Sym2 S)),
        (restrictInduceCoDecomp d S).map (incHom e_S s₁ hs₁).op (σ s₁) =
          (restrictInduceCoDecomp d S).map (incHom e_S s₂ hs₂).op (σ s₂) := by
  classical
  dsimp only [checkInternalCompatStep]
  rw [QueryComplexity.OracleAlg.run_bind, QueryComplexity.OracleAlg.run_mapWithCost,
    QueryComplexity.OracleAlg.run_singleQuery, QueryComplexity.OracleAlg.run_singleQuery,
    diagramOracle_apply, diagramOracle_apply, Bool.true_and, decide_eq_true_iff]
  let p : S × S := (exists_edge_endpoints S e_S).choose
  let hp : e_S.1 = s(p.1, p.2) := (exists_edge_endpoints S e_S).choose_spec
  refine ⟨compat_induce_of_endpoints_eq d σ e_S hp, fun hc ↦ ?_⟩
  have hp₁ : p.1 ∈ (e_S : Sym2 S) := hp ▸ Sym2.mem_mk_left p.1 p.2
  have hp₂ : p.2 ∈ (e_S : Sym2 S) := hp ▸ Sym2.mem_mk_right p.1 p.2
  exact (restrictInduce_map_incHom_eq d σ e_S p.1 hp₁).symm.trans
    ((hc p.1 p.2 hp₁ hp₂).trans (restrictInduce_map_incHom_eq d σ e_S p.2 hp₂))

private lemma checkInternalCompat_fold_iff {V : Type} {G : SimpleGraph V} {S : Set V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (n : ℕ) (f : Fin n → (G.induce S).edgeSet) :
    Fin.foldl n
        (fun acc i ↦ (checkInternalCompatStep G S d.obj σ acc (f i)).run (diagramOracle d))
        true = true ↔
      ∀ i : Fin n, ∀ (s₁ s₂ : S) (hs₁ : s₁ ∈ (f i : Sym2 S)) (hs₂ : s₂ ∈ (f i : Sym2 S)),
        (restrictInduceCoDecomp d S).map (incHom (f i) s₁ hs₁).op (σ s₁) =
          (restrictInduceCoDecomp d S).map (incHom (f i) s₂ hs₂).op (σ s₂) := by
  have hfn : (fun acc i ↦ (checkInternalCompatStep G S d.obj σ acc (f i)).run (diagramOracle d)) =
      fun acc i ↦ acc && (checkInternalCompatStep G S d.obj σ true (f i)).run (diagramOracle d) :=
    funext fun acc ↦ funext fun i ↦ checkInternalCompatStep_run_eq d σ acc (f i)
  rw [hfn, foldl_and_eq_true_iff]
  exact ⟨fun ⟨_, ha⟩ i ↦ (checkInternalCompatStep_true_iff d σ (f i)).mp (ha i),
    fun ha ↦ ⟨rfl, fun i ↦ (checkInternalCompatStep_true_iff d σ (f i)).mpr (ha i)⟩⟩

/-- `checkInternalCompatAlg` accepts `σ` iff `σ` forms a matching family on `G[S]`. -/
theorem checkInternalCompatAlg_run_eq_true_iff {V : Type} [Finite V] {G : SimpleGraph V}
    (S : Set V) (d : StructuredCoDecomp G FintypeCat.{0})
    (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    (checkInternalCompatAlg G S d.obj σ).run (diagramOracle d) = true ↔
      ∃ hcompat : ∀ (e_S : (G.induce S).edgeSet) (s₁ s₂ : S) (hs₁ : s₁ ∈ (e_S : Sym2 S))
          (hs₂ : s₂ ∈ (e_S : Sym2 S)),
        (restrictInduceCoDecomp d S).map (incHom e_S s₁ hs₁).op (σ s₁) =
          (restrictInduceCoDecomp d S).map (incHom e_S s₂ hs₂).op (σ s₂),
        (⟨σ, hcompat⟩ : MatchingFamily (restrictInduceCoDecomp d S)).1 = σ := by
  classical
  let _ : Finite (Sym2 S) := Finite.of_surjective (Sym2.mk (α := S)).uncurry Sym2.mk_surjective
  dsimp only [checkInternalCompatAlg]
  rw [QueryComplexity.OracleAlg.run_foldFin, checkInternalCompat_fold_iff]
  let eqE := Finite.equivFin (G.induce S).edgeSet
  refine ⟨fun h ↦ ⟨fun e_S ↦ ?_, rfl⟩, fun ⟨hcompat, _⟩ i ↦ hcompat _⟩
  have hcongr : ∀ {e₁ e₂ : (G.induce S).edgeSet}, e₁ = e₂ →
      (∀ (s₁ s₂ : S) (hs₁ : s₁ ∈ (e₁ : Sym2 S)) (hs₂ : s₂ ∈ (e₁ : Sym2 S)),
        (restrictInduceCoDecomp d S).map (incHom e₁ s₁ hs₁).op (σ s₁) =
          (restrictInduceCoDecomp d S).map (incHom e₁ s₂ hs₂).op (σ s₂)) →
      ∀ (s₁ s₂ : S) (hs₁ : s₁ ∈ (e₂ : Sym2 S)) (hs₂ : s₂ ∈ (e₂ : Sym2 S)),
        (restrictInduceCoDecomp d S).map (incHom e₂ s₁ hs₁).op (σ s₁) =
          (restrictInduceCoDecomp d S).map (incHom e₂ s₂ hs₂).op (σ s₂) := by
    rintro e₁ e₂ rfl hc; exact hc
  exact hcongr (eqE.symm_apply_apply e_S) (h (eqE e_S))

private lemma nat_card_induce_edgeSet_le {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V) :
    Nat.card (G.induce S).edgeSet ≤ Nat.card G.edgeSet := by
  have _ : Finite (Sym2 V) := Finite.of_surjective (Sym2.mk (α := V)).uncurry Sym2.mk_surjective
  have _ : Finite (Sym2 S) := Finite.of_surjective (Sym2.mk (α := S)).uncurry Sym2.mk_surjective
  let φ : (G.induce S).edgeSet → G.edgeSet :=
    fun e ↦ ⟨Sym2.map Subtype.val e.1, map_subtype_mem_edgeSet G S e⟩
  refine Nat.card_le_card_of_injective φ fun e₁ e₂ h ↦ Subtype.ext ?_
  exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)

private lemma one_le_maxVertexCard_of_induce_edge {V : Type} [Finite V] {G : SimpleGraph V}
    {S : Set V} (d : StructuredCoDecomp G FintypeCat.{0})
    (σ : ∀ s : S, d.obj (op (.vert s.1))) (e_S : (G.induce S).edgeSet) :
    1 ≤ maxVertexCard d := by
  obtain ⟨s, _⟩ := exists_mem_edge_sym2 e_S
  have hpos : 1 ≤ Nat.card (d.obj (op (.vert s.1))) := @Nat.card_pos _ ⟨σ s⟩ _
  exact hpos.trans (nat_card_vert_le_maxVertexCard d s.1)

/-- `checkInternalCompatAlg` issues at most `2 * Nat.card (G.induce S).edgeSet` queries. -/
theorem checkInternalCompatAlg_queries_le {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V)
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    (checkInternalCompatAlg G S d.obj σ).queries (diagramOracle d) ≤
      2 * Nat.card (G.induce S).edgeSet := by
  classical
  dsimp only [checkInternalCompatAlg]
  refine (QueryComplexity.OracleAlg.queries_foldFin_le (B := 2) fun acc i ↦ ?_).trans ?_
  · dsimp only [checkInternalCompatStep]
    rw [QueryComplexity.OracleAlg.queries_bind, QueryComplexity.OracleAlg.queries_mapWithCost,
      QueryComplexity.OracleAlg.queries_singleQuery, QueryComplexity.OracleAlg.queries_singleQuery]
  · rw [Nat.mul_comm]

/-- `checkInternalCompatAlg` issues at most `2 * maxVertexCard d ^ 2 * Nat.card G.edgeSet`
queries. -/
theorem checkInternalCompatAlg_queries_le_card {V : Type} [Finite V] (G : SimpleGraph V)
    (S : Set V) (d : StructuredCoDecomp G FintypeCat.{0})
    (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    (checkInternalCompatAlg G S d.obj σ).queries (diagramOracle d) ≤
      2 * maxVertexCard d ^ 2 * Nat.card G.edgeSet := by
  by_cases hne : (G.induce S).edgeSet.Nonempty
  · obtain ⟨e_S, he_S⟩ := hne
    have h1W : 1 ≤ maxVertexCard d ^ 2 := by
      have := one_le_maxVertexCard_of_induce_edge d σ ⟨e_S, he_S⟩; nlinarith
    have hE := nat_card_induce_edgeSet_le G S
    have hq := checkInternalCompatAlg_queries_le G S d σ
    nlinarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have _ : IsEmpty (G.induce S).edgeSet := hne ▸ Set.isEmpty_coe_sort.mpr rfl
    have hz : Nat.card (G.induce S).edgeSet = 0 := Nat.card_of_isEmpty
    have hq := checkInternalCompatAlg_queries_le G S d σ
    rw [hz] at hq
    omega

/-- `checkInternalCompatAlg` executes in at most `4 * Nat.card G.edgeSet` steps. -/
theorem checkInternalCompatAlg_steps_le {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V)
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    (checkInternalCompatAlg G S d.obj σ).steps (diagramOracle d) ≤ 4 * Nat.card G.edgeSet := by
  classical
  dsimp only [checkInternalCompatAlg]
  refine (QueryComplexity.OracleAlg.steps_foldFin_le (B := 4) fun acc i ↦ ?_).trans ?_
  · dsimp only [checkInternalCompatStep]
    rw [QueryComplexity.OracleAlg.steps_bind, QueryComplexity.OracleAlg.steps_mapWithCost,
      QueryComplexity.OracleAlg.steps_singleQuery, QueryComplexity.OracleAlg.steps_singleQuery]
    omega
  · have hE := nat_card_induce_edgeSet_le G S
    nlinarith

/-- Edges of `G` with one endpoint in `S` and the other in `Sᶜ`. -/
def CrossEdge {V : Type*} (G : SimpleGraph V) (S : Set V) : Type _ :=
  { e : G.edgeSet // ∃ (s : S) (t : (Sᶜ : Set V)), (e : Sym2 V) = s(s.1, t.1) }

private lemma crossEdge_endpoints_exists {V : Type*} {G : SimpleGraph V} {S : Set V}
    (ce : CrossEdge G S) : ∃ p : S × (Sᶜ : Set V), (ce.1 : Sym2 V) = s(p.1.1, p.2.1) :=
  ⟨(ce.2.choose, ce.2.choose_spec.choose), ce.2.choose_spec.choose_spec⟩

private lemma finite_crossEdge {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    Finite (CrossEdge G S) := by
  have _ : Finite (Sym2 V) := Finite.of_surjective (Sym2.mk (α := V)).uncurry Sym2.mk_surjective
  exact Subtype.finite

private lemma nat_card_crossEdge_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    Nat.card (CrossEdge G S) ≤ Nat.card G.edgeSet := by
  have _ : Finite (Sym2 V) := Finite.of_surjective (Sym2.mk (α := V)).uncurry Sym2.mk_surjective
  exact Nat.card_le_card_of_injective (fun ce : CrossEdge G S ↦ ce.1) Subtype.val_injective

private noncomputable def crossFilterStep {V : Type} (G : SimpleGraph V) (S : Set V)
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (σ : ∀ s : S, obj (op (.vert s.1)))
    (U : ∀ t : (Sᶜ : Set V), Set (obj (op (.vert t.1)))) (ce : CrossEdge G S) :
    QueryComplexity.OracleAlg (DiagramQuery G obj) (DiagramAns G obj)
      (∀ t : (Sᶜ : Set V), Set (obj (op (.vert t.1)))) := by
  classical
  let p : S × (Sᶜ : Set V) := (crossEdge_endpoints_exists ce).choose
  let hp : (ce.1 : Sym2 V) = s(p.1.1, p.2.1) := (crossEdge_endpoints_exists ce).choose_spec
  let hs : p.1.1 ∈ (ce.1 : Sym2 V) := mem_edge_left_of_eq hp
  let ht : p.2.1 ∈ (ce.1 : Sym2 V) := mem_edge_right_of_eq hp
  exact (queryIncMap obj ce.1 p.1.1 hs (σ p.1)).bind fun c_s ↦
    (readIncMapAlg G obj ce.1 p.2.1 ht).mapWithCost (Nat.card (obj (op (.vert p.2.1))) + 1)
      fun ft t' ↦
        if ht' : t' = p.2 then
          { b : obj (op (.vert t'.1)) | b ∈ U t' ∧
            ft (cast (congrArg (fun z : (Sᶜ : Set V) ↦ (obj (op (.vert z.1)) : Type)) ht') b) =
              c_s }
        else U t'

/-- Oracle algorithm starting from `fun _ ↦ Set.univ` on `Sᶜ` and filtering each vertex bag `d(t)`
against every incident cross-edge `(s, t)` via `σ s`. -/
noncomputable def crossFilterSetsAlg {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V)
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (σ : ∀ s : S, obj (op (.vert s.1))) :
    QueryComplexity.OracleAlg (DiagramQuery G obj) (DiagramAns G obj)
      (∀ t : (Sᶜ : Set V), Set (obj (op (.vert t.1)))) := by
  classical
  have _ : Finite (CrossEdge G S) := finite_crossEdge G S
  let k := Nat.card (CrossEdge G S)
  let eqC : CrossEdge G S ≃ Fin k := Finite.equivFin (CrossEdge G S)
  exact QueryComplexity.OracleAlg.foldFin k
    (fun U i ↦ crossFilterStep G S obj σ U (eqC.symm i))
    (fun _ ↦ Set.univ)

private lemma crossFilterStep_run {V : Type} {G : SimpleGraph V} {S : Set V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (U : ∀ t : (Sᶜ : Set V), Set (d.obj (op (.vert t.1)))) (ce : CrossEdge G S)
    (t : (Sᶜ : Set V)) (b : d.obj (op (.vert t.1))) :
    b ∈ (crossFilterStep G S d.obj σ U ce).run (diagramOracle d) t ↔
      b ∈ U t ∧
        (∀ h_eq : t = (crossEdge_endpoints_exists ce).choose.2,
          d.map (incHom ce.1 t.1
            (h_eq ▸ mem_edge_right_of_eq (crossEdge_endpoints_exists ce).choose_spec)).op b =
            d.map (incHom ce.1 (crossEdge_endpoints_exists ce).choose.1.1
              (mem_edge_left_of_eq (crossEdge_endpoints_exists ce).choose_spec)).op
              (σ (crossEdge_endpoints_exists ce).choose.1)) := by
  classical
  dsimp only [crossFilterStep]
  rw [QueryComplexity.OracleAlg.run_bind, QueryComplexity.OracleAlg.run_mapWithCost,
    QueryComplexity.OracleAlg.run_singleQuery, diagramOracle_apply, readIncMapAlg_run_eq]
  let p := (crossEdge_endpoints_exists ce).choose
  by_cases ht : t = p.2
  · rw [dite_of_pos ht]
    subst ht
    simp [p]
  · rw [dite_of_neg ht]
    simp [ht, p]

private lemma crossFilter_fold_mem {V : Type} {G : SimpleGraph V} {S : Set V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (n : ℕ) (f : Fin n → CrossEdge G S)
    (t : (Sᶜ : Set V)) (b : d.obj (op (.vert t.1))) :
    b ∈ Fin.foldl n
        (fun U i ↦ (crossFilterStep G S d.obj σ U (f i)).run (diagramOracle d))
        (fun _ ↦ Set.univ) t ↔
      ∀ i : Fin n,
        ∀ h_eq : t = (crossEdge_endpoints_exists (f i)).choose.2,
          d.map (incHom (f i).1 t.1
            (h_eq ▸ mem_edge_right_of_eq (crossEdge_endpoints_exists (f i)).choose_spec)).op b =
            d.map (incHom (f i).1 (crossEdge_endpoints_exists (f i)).choose.1.1
              (mem_edge_left_of_eq (crossEdge_endpoints_exists (f i)).choose_spec)).op
              (σ (crossEdge_endpoints_exists (f i)).choose.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, crossFilterStep_run, ih]
    constructor
    · rintro ⟨hprev, hlast⟩ i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact hprev j
      · exact hlast
    · intro hall
      exact ⟨fun j ↦ hall j.castSucc, hall (Fin.last n)⟩

private lemma sym2_eq_mk_of_mem_ne' {α : Type*} {z : Sym2 α} {x y : α}
    (hx : x ∈ z) (hy : y ∈ z) (hxy : x ≠ y) : z = s(x, y) := by
  revert hx hy
  refine Sym2.ind (fun a b ha hb ↦ ?_) z
  rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
  · exact False.elim (hxy rfl)
  · rfl
  · exact Sym2.eq_swap
  · exact False.elim (hxy rfl)

private lemma crossFilter_congr_step {V : Type} {G : SimpleGraph V} {S : Set V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    {ce₁ ce₂ : CrossEdge G S} (hce : ce₁ = ce₂)
    {s : S} {t : (Sᶜ : Set V)} {e : G.edgeSet} (he : ce₂.1 = e)
    (hs : s.1 ∈ (e : Sym2 V)) (ht : t.1 ∈ (e : Sym2 V))
    (b : d.obj (op (.vert t.1)))
    (hstep : ∀ h_eq : t = (crossEdge_endpoints_exists ce₁).choose.2,
      d.map (incHom ce₁.1 t.1
        (h_eq ▸ mem_edge_right_of_eq (crossEdge_endpoints_exists ce₁).choose_spec)).op b =
      d.map (incHom ce₁.1 (crossEdge_endpoints_exists ce₁).choose.1.1
        (mem_edge_left_of_eq (crossEdge_endpoints_exists ce₁).choose_spec)).op
        (σ (crossEdge_endpoints_exists ce₁).choose.1)) :
    d.map (incHom e t.1 ht).op b = d.map (incHom e s.1 hs).op (σ s) := by
  subst hce; subst he
  let p := (crossEdge_endpoints_exists ce₁).choose
  have hp : (ce₁.1 : Sym2 V) = s(p.1.1, p.2.1) := (crossEdge_endpoints_exists ce₁).choose_spec
  have hsym : s(p.1.1, p.2.1) = s(s.1, t.1) :=
    hp.symm.trans (sym2_eq_mk_of_mem_ne' hs ht (fun hst ↦ t.2 (hst ▸ s.2)))
  have hpt : p.2 = t := by
    rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Subtype.ext h2
    · exact False.elim (p.2.2 (h2.symm ▸ s.2))
  have hps : p.1 = s := by
    rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Subtype.ext h1
    · exact False.elim (p.2.2 (h2.symm ▸ s.2))
  have hs_eq := hstep hpt.symm
  have hL : d.map (incHom ce₁.1 t.1
        (hpt.symm ▸ mem_edge_right_of_eq hp)).op b = d.map (incHom ce₁.1 t.1 ht).op b := rfl
  have hR : d.map (incHom ce₁.1 p.1.1 (mem_edge_left_of_eq hp)).op (σ p.1) =
      d.map (incHom ce₁.1 s.1 hs).op (σ s) := by
    cases hps; rfl
  exact hL.symm.trans (hs_eq.trans hR)

/-- `crossFilterSetsAlg` computes the exact subset `{ b | IsCrossCompatible d S σ t.1 b }` at
every vertex `t ∈ Sᶜ`. -/
theorem crossFilterSetsAlg_run {V : Type} [Finite V] {G : SimpleGraph V} (S : Set V)
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (t : (Sᶜ : Set V)) :
    (crossFilterSetsAlg G S d.obj σ).run (diagramOracle d) t =
      { b : d.obj (op (.vert t.1)) | IsCrossCompatible d S σ t.1 b } := by
  classical
  have _ : Finite (CrossEdge G S) := finite_crossEdge G S
  ext b
  dsimp only [crossFilterSetsAlg]
  rw [QueryComplexity.OracleAlg.run_foldFin, crossFilter_fold_mem]
  simp only [Set.mem_ofPred_eq, isCrossCompatible_iff]
  let eqC := Finite.equivFin (CrossEdge G S)
  constructor
  · intro h s e hs ht
    have hSym : (e : Sym2 V) = s(s.1, t.1) :=
      sym2_eq_mk_of_mem_ne' hs ht (fun hst ↦ t.2 (hst ▸ s.2))
    let ce : CrossEdge G S := ⟨e, ⟨s, t, hSym⟩⟩
    exact crossFilter_congr_step d σ (eqC.symm_apply_apply ce) rfl hs ht b (h (eqC ce))
  · intro h i h_eq
    exact h _ (eqC.symm i).1 _ _

private lemma crossFilterStep_queries_le {V : Type} [Finite V] {G : SimpleGraph V} {S : Set V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (U : ∀ t : (Sᶜ : Set V), Set (d.obj (op (.vert t.1)))) (ce : CrossEdge G S) :
    (crossFilterStep G S d.obj σ U ce).queries (diagramOracle d) ≤ 2 * maxVertexCard d ^ 2 := by
  dsimp only [crossFilterStep]
  rw [QueryComplexity.OracleAlg.queries_bind, QueryComplexity.OracleAlg.queries_singleQuery,
    QueryComplexity.OracleAlg.queries_mapWithCost, readIncMapAlg_queries_eq]
  have hpos : 1 ≤ Nat.card (d.obj (op (.vert (crossEdge_endpoints_exists ce).choose.1.1))) :=
    @Nat.card_pos _ ⟨σ (crossEdge_endpoints_exists ce).choose.1⟩ _
  have hW1 : 1 ≤ maxVertexCard d := hpos.trans (nat_card_vert_le_maxVertexCard d _)
  have hW2 : Nat.card (d.obj (op (.vert (crossEdge_endpoints_exists ce).choose.2.1))) ≤
      maxVertexCard d :=
    nat_card_vert_le_maxVertexCard d _
  nlinarith

/-- `crossFilterSetsAlg` issues at most `2 * maxVertexCard d ^ 2 * Nat.card G.edgeSet` queries. -/
theorem crossFilterSetsAlg_queries_le {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V)
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    (crossFilterSetsAlg G S d.obj σ).queries (diagramOracle d) ≤
      2 * maxVertexCard d ^ 2 * Nat.card G.edgeSet := by
  classical
  have _ : Finite (CrossEdge G S) := finite_crossEdge G S
  dsimp only [crossFilterSetsAlg]
  refine (QueryComplexity.OracleAlg.queries_foldFin_le
    (B := 2 * maxVertexCard d ^ 2) fun U i ↦ crossFilterStep_queries_le d σ U _).trans ?_
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (nat_card_crossEdge_le G S)

private lemma crossFilterStep_steps_le {V : Type} [Finite V] {G : SimpleGraph V} {S : Set V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (U : ∀ t : (Sᶜ : Set V), Set (d.obj (op (.vert t.1)))) (ce : CrossEdge G S) :
    (crossFilterStep G S d.obj σ U ce).steps (diagramOracle d) ≤
      4 * max 1 (maxVertexCard d) := by
  dsimp only [crossFilterStep]
  rw [QueryComplexity.OracleAlg.steps_bind, QueryComplexity.OracleAlg.steps_singleQuery,
    QueryComplexity.OracleAlg.steps_mapWithCost, readIncMapAlg_steps_eq]
  have hW : Nat.card (d.obj (op (.vert (crossEdge_endpoints_exists ce).choose.2.1))) ≤
      max 1 (maxVertexCard d) :=
    (nat_card_vert_le_maxVertexCard d _).trans (le_max_right 1 _)
  have h1 : 1 ≤ max 1 (maxVertexCard d) := le_max_left 1 _
  omega

/-- `crossFilterSetsAlg` executes in at most `4 * max 1 (maxVertexCard d) * Nat.card G.edgeSet`
steps. -/
theorem crossFilterSetsAlg_steps_le {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V)
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    (crossFilterSetsAlg G S d.obj σ).steps (diagramOracle d) ≤
      4 * max 1 (maxVertexCard d) * Nat.card G.edgeSet := by
  classical
  have _ : Finite (CrossEdge G S) := finite_crossEdge G S
  dsimp only [crossFilterSetsAlg]
  refine (QueryComplexity.OracleAlg.steps_foldFin_le
    (B := 4 * max 1 (maxVertexCard d)) fun U i ↦ crossFilterStep_steps_le d σ U _).trans ?_
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (nat_card_crossEdge_le G S)

/-- Object assignment of the cross-filtered forest sub-diagram on `G.induce Sᶜ` defined by vertex
subsets `U : ∀ t : Sᶜ, Set (obj (op (.vert t.1)))`. -/
@[expose] noncomputable def subSetForestObj {V : Type} (G : SimpleGraph V) (S : Set V)
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (U : ∀ t : (Sᶜ : Set V), Set (obj (op (.vert t.1)))) :
    (BarycentricSubdivision (G.induce Sᶜ))ᵒᵖ → FintypeCat.{0}
  | op (.vert t) => by classical exact FintypeCat.of (U t)
  | op (.edge e_F) =>
    obj (op (.edge ⟨Sym2.map Subtype.val e_F.1, map_subtype_mem_edgeSet G Sᶜ e_F⟩))

/-- Lift a query on `subSetForestObj G S obj U` to a query on `G`. -/
def subSetForestQueryMap {V : Type} (G : SimpleGraph V) (S : Set V)
    (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (U : ∀ t : (Sᶜ : Set V), Set (obj (op (.vert t.1))))
    (q : DiagramQuery (G.induce Sᶜ) (subSetForestObj G S obj U)) : DiagramQuery G obj :=
  ⟨⟨Sym2.map Subtype.val q.1.1, map_subtype_mem_edgeSet G Sᶜ q.1⟩,
    ⟨q.2.1.1.1, sym2_mem_map_of_mem Subtype.val q.2.1.2⟩, q.2.2.1⟩

/-- Oracle algorithm deciding `InLim` on the cross-filtered forest `G.induce Sᶜ` with vertex
subsets `U`, lifted via `mapOracleAlg` to `DiagramQuery G obj`. -/
noncomputable def subSetForestAlg {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V)
    (hS : G.IsFeedbackVertexSet S) (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (U : ∀ t : (Sᶜ : Set V), Set (obj (op (.vert t.1)))) :
    QueryComplexity.OracleAlg (DiagramQuery G obj) (DiagramAns G obj) Bool :=
  mapOracleAlg (subSetForestQueryMap G S obj U) (fun _ a ↦ a)
    (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
      (subSetForestObj G S obj U))

private lemma subSetForestObj_canonical_eq {V : Type} {G : SimpleGraph V} {S : Set V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    subSetForestObj G S d.obj (fun t ↦ { b | IsCrossCompatible d S σ t.1 b }) =
      (canonicalSectionTestDiagram d S σ).obj := by
  classical
  funext ⟨u⟩
  cases u <;> rfl

private lemma oracle_subSetForest_transport {V : Type} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsFeedbackVertexSet S)
    (d : StructuredCoDecomp G FintypeCat.{0}) (σ : ∀ s : S, d.obj (op (.vert s.1)))
    (U : ∀ t : (Sᶜ : Set V), Set (d.obj (op (.vert t.1))))
    (hU : U = fun t ↦ { b | IsCrossCompatible d S σ t.1 b }) :
    (subSetForestAlg G S hS d.obj U).run (diagramOracle d) =
      (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
        (canonicalSectionTestDiagram d S σ).obj).run
        (diagramOracle (canonicalSectionTestDiagram d S σ)) ∧
    (subSetForestAlg G S hS d.obj U).queries (diagramOracle d) =
      (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
        (canonicalSectionTestDiagram d S σ).obj).queries
        (diagramOracle (canonicalSectionTestDiagram d S σ)) ∧
    (subSetForestAlg G S hS d.obj U).steps (diagramOracle d) =
      (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
        (canonicalSectionTestDiagram d S σ).obj).steps
        (diagramOracle (canonicalSectionTestDiagram d S σ)) := by
  subst hU
  let U₀ : ∀ t : (Sᶜ : Set V), Set (d.obj (op (.vert t.1))) :=
    fun t ↦ { b | IsCrossCompatible d S σ t.1 b }
  have hobj : subSetForestObj G S d.obj U₀ = (canonicalSectionTestDiagram d S σ).obj :=
    subSetForestObj_canonical_eq d σ
  have hrun : (subSetForestAlg G S hS d.obj U₀).run (diagramOracle d) =
      (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
        (subSetForestObj G S d.obj U₀)).run
        (fun q ↦ diagramOracle d (subSetForestQueryMap G S d.obj U₀ q)) :=
    mapOracleAlg_run (A₁ := DiagramAns (G.induce Sᶜ) (subSetForestObj G S d.obj U₀))
      (A₂ := DiagramAns G d.obj) (subSetForestQueryMap G S d.obj U₀) (fun _ a ↦ a) _ _
  have hq : (subSetForestAlg G S hS d.obj U₀).queries (diagramOracle d) =
      (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
        (subSetForestObj G S d.obj U₀)).queries
        (fun q ↦ diagramOracle d (subSetForestQueryMap G S d.obj U₀ q)) :=
    mapOracleAlg_queries (A₁ := DiagramAns (G.induce Sᶜ) (subSetForestObj G S d.obj U₀))
      (A₂ := DiagramAns G d.obj) (subSetForestQueryMap G S d.obj U₀) (fun _ a ↦ a) _ _
  have hs : (subSetForestAlg G S hS d.obj U₀).steps (diagramOracle d) =
      (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
        (subSetForestObj G S d.obj U₀)).steps
        (fun q ↦ diagramOracle d (subSetForestQueryMap G S d.obj U₀ q)) :=
    mapOracleAlg_steps (A₁ := DiagramAns (G.induce Sᶜ) (subSetForestObj G S d.obj U₀))
      (A₂ := DiagramAns G d.obj) (subSetForestQueryMap G S d.obj U₀) (fun _ a ↦ a) _ _
  have hgen : ∀ (obj' : (BarycentricSubdivision (G.induce Sᶜ))ᵒᵖ → FintypeCat.{0})
      (heq : subSetForestObj G S d.obj U₀ = obj')
      (O : ∀ q : DiagramQuery (G.induce Sᶜ) obj', DiagramAns (G.induce Sᶜ) obj' q),
      (∀ (q : DiagramQuery (G.induce Sᶜ) (subSetForestObj G S d.obj U₀)),
        diagramOracle d (subSetForestQueryMap G S d.obj U₀ q) =
          cast (congrArg (fun f : (BarycentricSubdivision (G.induce Sᶜ))ᵒᵖ → FintypeCat.{0} ↦
            (f (op (.edge q.1)) : Type)) heq.symm)
            (O ⟨q.1, q.2.1, cast (congrArg (fun f : (BarycentricSubdivision (G.induce Sᶜ))ᵒᵖ →
              FintypeCat.{0} ↦ (f (op (.vert q.2.1.1)) : Type)) heq) q.2.2⟩)) →
      (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
          (subSetForestObj G S d.obj U₀)).run
          (fun q ↦ diagramOracle d (subSetForestQueryMap G S d.obj U₀ q)) =
        (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS) obj').run O ∧
      (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
          (subSetForestObj G S d.obj U₀)).queries
          (fun q ↦ diagramOracle d (subSetForestQueryMap G S d.obj U₀ q)) =
        (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS) obj').queries
          O ∧
      (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
          (subSetForestObj G S d.obj U₀)).steps
          (fun q ↦ diagramOracle d (subSetForestQueryMap G S d.obj U₀ q)) =
        (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS) obj').steps
          O := by
    rintro obj' rfl O hO
    have hOfun : (fun q ↦ diagramOracle d (subSetForestQueryMap G S d.obj U₀ q)) = O := funext hO
    rw [hOfun]
    exact ⟨rfl, rfl, rfl⟩
  have htr := hgen _ hobj (diagramOracle (canonicalSectionTestDiagram d S σ))
    fun ⟨e_F, ⟨t, ht⟩, b⟩ ↦ by classical rfl
  exact ⟨hrun.trans htr.1, hq.trans htr.2.1, hs.trans htr.2.2⟩

private noncomputable def graphInLimIter {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V)
    (hS : G.IsFeedbackVertexSet S) (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0})
    (acc : Bool) (σ : ∀ s : S, obj (op (.vert s.1))) :
    QueryComplexity.OracleAlg (DiagramQuery G obj) (DiagramAns G obj) Bool :=
  (checkInternalCompatAlg G S obj σ).bind fun ok ↦
    if ok then
      (crossFilterSetsAlg G S obj σ).bind fun U ↦
        (subSetForestAlg G S hS obj U).mapWithCost 1 fun res ↦ acc && res
    else .step 1 (.pure acc)

/-- Repaired step-counted FPT oracle algorithm deciding `InLim` on any finite graph `G` with
feedback vertex set `S`. Enumerates tuples `σ` on `S`, checks internal compatibility on `G[S]`,
cross-filters bags on `Sᶜ`, and invokes `forestInLimAlg` on `G.induce Sᶜ`. -/
noncomputable def graphInLimAlg {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V)
    (hS : G.IsFeedbackVertexSet S) (obj : (BarycentricSubdivision G)ᵒᵖ → FintypeCat.{0}) :
    QueryComplexity.OracleAlg (DiagramQuery G obj) (DiagramAns G obj) Bool := by
  classical
  let N := Nat.card (∀ s : S, obj (op (.vert s.1)))
  let eqS : (∀ s : S, obj (op (.vert s.1))) ≃ Fin N :=
    Finite.equivFin (∀ s : S, obj (op (.vert s.1)))
  exact QueryComplexity.OracleAlg.foldFin N
    (fun acc i ↦ graphInLimIter G S hS obj acc (eqS.symm i))
    true

private lemma inLim_canonicalSectionTestDiagram_congr {V : Type} [Finite V] {G : SimpleGraph V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    {σ₁ σ₂ : ∀ s : S, d.obj (op (.vert s.1))} (h : σ₁ = σ₂) :
    InLim (canonicalSectionTestDiagram d S σ₁) ↔ InLim (canonicalSectionTestDiagram d S σ₂) := by
  subst h; rfl

private lemma graphInLimIter_run {V : Type} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFeedbackVertexSet S) (d : StructuredCoDecomp G FintypeCat.{0}) (acc : Bool)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    (graphInLimIter G S hS d.obj acc σ).run (diagramOracle d) =
      (acc && (if (checkInternalCompatAlg G S d.obj σ).run (diagramOracle d) = true then
        (subSetForestAlg G S hS d.obj
          ((crossFilterSetsAlg G S d.obj σ).run (diagramOracle d))).run (diagramOracle d)
      else true)) := by
  have hbind : (graphInLimIter G S hS d.obj acc σ).run (diagramOracle d) =
      (if (checkInternalCompatAlg G S d.obj σ).run (diagramOracle d) = true then
        (crossFilterSetsAlg G S d.obj σ).bind (fun U ↦
          (subSetForestAlg G S hS d.obj U).mapWithCost 1 fun res ↦ acc && res)
      else QueryComplexity.OracleAlg.step 1 (QueryComplexity.OracleAlg.pure acc)).run
        (diagramOracle d) :=
    QueryComplexity.OracleAlg.run_bind _ _ _
  rw [hbind]
  cases hok : (checkInternalCompatAlg G S d.obj σ).run (diagramOracle d)
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Bool.false_ne_true h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (Bool.false_ne_true h)), Bool.and_true,
      QueryComplexity.OracleAlg.run_step, QueryComplexity.OracleAlg.run_pure]
  · simp only [↓reduceIte, QueryComplexity.OracleAlg.run_bind,
      QueryComplexity.OracleAlg.run_mapWithCost]

/-- `graphInLimAlg` returns `true` against `diagramOracle d` if and only if `InLim d` holds. -/
theorem graphInLimAlg_run_iff_inLim {V : Type} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFeedbackVertexSet S) (d : StructuredCoDecomp G FintypeCat.{0}) :
    (graphInLimAlg G S hS d.obj).run (diagramOracle d) = true ↔ InLim d := by
  classical
  dsimp only [graphInLimAlg]
  rw [QueryComplexity.OracleAlg.run_foldFin]
  let eqS := Finite.equivFin (∀ s : S, d.obj (op (.vert s.1)))
  have hiter : (fun acc i ↦
        (graphInLimIter G S hS d.obj acc (eqS.symm i)).run (diagramOracle d)) =
      fun acc i ↦
        acc && (if (checkInternalCompatAlg G S d.obj (eqS.symm i)).run (diagramOracle d) = true
        then
          (subSetForestAlg G S hS d.obj
            ((crossFilterSetsAlg G S d.obj (eqS.symm i)).run (diagramOracle d))).run
            (diagramOracle d)
        else true) :=
    funext fun acc ↦ funext fun i ↦ graphInLimIter_run hS d acc (eqS.symm i)
  rw [hiter, foldl_and_eq_true_iff]
  simp only [true_and]
  rw [inLim_iff_forall_matchingFamily_canonicalSectionTestDiagram d S]
  constructor
  · intro h σ
    have hi := h (eqS σ.1)
    have hok : (checkInternalCompatAlg G S d.obj (eqS.symm (eqS σ.1))).run (diagramOracle d) =
        true := by
      rw [checkInternalCompatAlg_run_eq_true_iff]
      refine ⟨fun e_S s₁ s₂ hs₁ hs₂ ↦ ?_, rfl⟩
      rw [eqS.symm_apply_apply σ.1]
      exact σ.2 e_S s₁ s₂ hs₁ hs₂
    rw [hok] at hi
    simp only [↓reduceIte] at hi
    have htr := (oracle_subSetForest_transport hS d (eqS.symm (eqS σ.1)) _
      (funext (crossFilterSetsAlg_run S d _))).1
    rw [htr, forestInLimAlg_run_iff_inLim] at hi
    exact (inLim_canonicalSectionTestDiagram_congr d S (eqS.symm_apply_apply σ.1)).mp hi
  · intro h i
    cases hok : (checkInternalCompatAlg G S d.obj (eqS.symm i)).run (diagramOracle d)
    · rfl
    · simp only [↓reduceIte]
      obtain ⟨hcompat, _⟩ := (checkInternalCompatAlg_run_eq_true_iff S d (eqS.symm i)).mp hok
      have htr := (oracle_subSetForest_transport hS d (eqS.symm i) _
        (funext (crossFilterSetsAlg_run S d _))).1
      rw [htr, forestInLimAlg_run_iff_inLim]
      exact h ⟨eqS.symm i, hcompat⟩

/-- Number of vertex tuples on `S` is at most `maxVertexCard d ^ Nat.card S`. -/
theorem nat_card_sectionTuples_le {V : Type} [Finite V] {G : SimpleGraph V}
    (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V) :
    Nat.card (∀ s : S, d.obj (op (.vert s.1))) ≤ maxVertexCard d ^ Nat.card S := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [Nat.card_pi, Nat.card_eq_fintype_card]
  calc ∏ s : S, Nat.card (d.obj (op (.vert s.1)))
      ≤ ∏ _ : S, maxVertexCard d :=
        Finset.prod_le_prod fun s _ ↦ nat_card_vert_le_maxVertexCard d s.1
    _ = maxVertexCard d ^ Fintype.card S := by simp

private lemma maxVertexCard_canonicalSectionTestDiagram_le {V : Type} [Finite V]
    {G : SimpleGraph V} (d : StructuredCoDecomp G FintypeCat.{0}) (S : Set V)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    maxVertexCard (canonicalSectionTestDiagram d S σ) ≤ maxVertexCard d :=
  (maxVertexCard_le_iff _ _).mpr fun t ↦
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (nat_card_vert_le_maxVertexCard d t.1)

private lemma graphInLimIter_queries_le {V : Type} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFeedbackVertexSet S) (d : StructuredCoDecomp G FintypeCat.{0}) (acc : Bool)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    (graphInLimIter G S hS d.obj acc σ).queries (diagramOracle d) ≤
      8 * maxVertexCard d ^ 2 * Nat.card G.edgeSet := by
  dsimp only [graphInLimIter]
  rw [QueryComplexity.OracleAlg.queries_bind]
  have hq1 := checkInternalCompatAlg_queries_le_card G S d σ
  cases (checkInternalCompatAlg G S d.obj σ).run (diagramOracle d)
  · simp only [Bool.false_eq_true, ↓reduceIte, QueryComplexity.OracleAlg.queries_step,
      QueryComplexity.OracleAlg.queries_pure, Nat.add_zero]
    linarith
  · simp only [↓reduceIte, QueryComplexity.OracleAlg.queries_bind,
      QueryComplexity.OracleAlg.queries_mapWithCost]
    have hq2 := crossFilterSetsAlg_queries_le G S d σ
    have htr := (oracle_subSetForest_transport hS d σ _
      (funext (crossFilterSetsAlg_run S d _))).2.1
    have hq3 : (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
        (canonicalSectionTestDiagram d S σ).obj).queries
        (diagramOracle (canonicalSectionTestDiagram d S σ)) ≤
        4 * maxVertexCard d ^ 2 * Nat.card G.edgeSet := by
      have hf := forestInLimAlg_queries_le (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
        (canonicalSectionTestDiagram d S σ)
      have hw := Nat.pow_le_pow_left (maxVertexCard_canonicalSectionTestDiagram_le d S σ) 2
      have he := nat_card_induce_edgeSet_le G Sᶜ
      nlinarith
    rw [htr]
    linarith

/-- `graphInLimAlg` issues at most
`8 * Nat.card (∀ s : S, d.obj (op (.vert s.1))) * maxVertexCard d ^ 2 * Nat.card G.edgeSet`
queries. -/
theorem graphInLimAlg_queries_le_tuples {V : Type} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFeedbackVertexSet S) (d : StructuredCoDecomp G FintypeCat.{0}) :
    (graphInLimAlg G S hS d.obj).queries (diagramOracle d) ≤
      8 * Nat.card (∀ s : S, d.obj (op (.vert s.1))) * maxVertexCard d ^ 2 *
        Nat.card G.edgeSet := by
  classical
  dsimp only [graphInLimAlg]
  refine (QueryComplexity.OracleAlg.queries_foldFin_le
    (B := 8 * maxVertexCard d ^ 2 * Nat.card G.edgeSet)
    fun acc i ↦ graphInLimIter_queries_le hS d acc _).trans_eq ?_
  ring

/-- `graphInLimAlg` issues at most
`8 * maxVertexCard d ^ Nat.card S * maxVertexCard d ^ 2 * Nat.card G.edgeSet` queries. -/
theorem graphInLimAlg_queries_le {V : Type} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFeedbackVertexSet S) (d : StructuredCoDecomp G FintypeCat.{0}) :
    (graphInLimAlg G S hS d.obj).queries (diagramOracle d) ≤
      8 * maxVertexCard d ^ Nat.card S * maxVertexCard d ^ 2 * Nat.card G.edgeSet := by
  have h1 := graphInLimAlg_queries_le_tuples hS d
  have h2 := nat_card_sectionTuples_le d S
  refine h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
  exact Nat.mul_le_mul_left 8 h2

private lemma nat_card_compl_le {V : Type} [Finite V] (S : Set V) :
    Nat.card (Sᶜ : Set V) ≤ Nat.card V :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private lemma graphInLimIter_steps_le {V : Type} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFeedbackVertexSet S) (d : StructuredCoDecomp G FintypeCat.{0}) (acc : Bool)
    (σ : ∀ s : S, d.obj (op (.vert s.1))) :
    (graphInLimIter G S hS d.obj acc σ).steps (diagramOracle d) ≤
      28 * max 1 (maxVertexCard d) ^ 2 * (Nat.card G.edgeSet + max 1 (Nat.card V)) := by
  let W := max 1 (maxVertexCard d)
  let nV := max 1 (Nat.card V)
  have h1W : 1 ≤ W := le_max_left 1 _
  have h1W2 : 1 ≤ W ^ 2 := by nlinarith
  have h1nV : 1 ≤ nV := le_max_left 1 _
  have h1_le : 1 ≤ W ^ 2 * nV := by nlinarith
  dsimp only [graphInLimIter]
  rw [QueryComplexity.OracleAlg.steps_bind]
  have hs1 : (checkInternalCompatAlg G S d.obj σ).steps (diagramOracle d) ≤
      4 * Nat.card G.edgeSet := checkInternalCompatAlg_steps_le G S d σ
  have hs1' : (checkInternalCompatAlg G S d.obj σ).steps (diagramOracle d) ≤
      4 * W ^ 2 * Nat.card G.edgeSet := by nlinarith
  cases (checkInternalCompatAlg G S d.obj σ).run (diagramOracle d)
  · simp only [Bool.false_eq_true, ↓reduceIte, QueryComplexity.OracleAlg.steps_step,
      QueryComplexity.OracleAlg.steps_pure, Nat.add_zero]
    have hmul : 4 * W ^ 2 * Nat.card G.edgeSet + 1 ≤ 28 * W ^ 2 * (Nat.card G.edgeSet + nV) := by
      nlinarith
    exact (Nat.add_le_add_right hs1' 1).trans hmul
  · simp only [↓reduceIte, QueryComplexity.OracleAlg.steps_bind,
      QueryComplexity.OracleAlg.steps_mapWithCost]
    have hs2 : (crossFilterSetsAlg G S d.obj σ).steps (diagramOracle d) ≤
        4 * W * Nat.card G.edgeSet := crossFilterSetsAlg_steps_le G S d σ
    have hs2' : (crossFilterSetsAlg G S d.obj σ).steps (diagramOracle d) ≤
        4 * W ^ 2 * Nat.card G.edgeSet := by nlinarith
    have htr := (oracle_subSetForest_transport hS d σ _
      (funext (crossFilterSetsAlg_run S d _))).2.2
    have hf := forestInLimAlg_steps_le (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
      (canonicalSectionTestDiagram d S σ)
    have hw : max 1 (maxVertexCard (canonicalSectionTestDiagram d S σ)) ≤ W :=
      max_le_max le_rfl (maxVertexCard_canonicalSectionTestDiagram_le d S σ)
    have hv : max 1 (Nat.card (Sᶜ : Set V)) ≤ nV :=
      max_le_max le_rfl (nat_card_compl_le S)
    have hs3 : (forestInLimAlg (G.induce Sᶜ) (SimpleGraph.isFeedbackVertexSet_iff.mp hS)
        (canonicalSectionTestDiagram d S σ).obj).steps
        (diagramOracle (canonicalSectionTestDiagram d S σ)) ≤ 16 * W ^ 2 * nV :=
      hf.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hw 2)) hv)
    rw [htr]
    have hsum : 4 * W ^ 2 * Nat.card G.edgeSet + (4 * W ^ 2 * Nat.card G.edgeSet +
        (16 * W ^ 2 * nV + 1)) ≤ 28 * W ^ 2 * (Nat.card G.edgeSet + nV) := by nlinarith
    exact (Nat.add_le_add hs1' (Nat.add_le_add hs2' (Nat.add_le_add hs3 le_rfl))).trans hsum

/-- Tuple-indexed edge-plus-vertex step bound for `graphInLimAlg`: at most
`28 * Nat.card (∀ s : S, d.obj (op (.vert s.1))) * max 1 (maxVertexCard d) ^ 2 *
(Nat.card G.edgeSet + max 1 (Nat.card V))` steps. -/
theorem graphInLimAlg_steps_le_tuples_edges {V : Type} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsFeedbackVertexSet S) (d : StructuredCoDecomp G FintypeCat.{0}) :
    (graphInLimAlg G S hS d.obj).steps (diagramOracle d) ≤
      28 * Nat.card (∀ s : S, d.obj (op (.vert s.1))) * max 1 (maxVertexCard d) ^ 2 *
        (Nat.card G.edgeSet + max 1 (Nat.card V)) := by
  classical
  dsimp only [graphInLimAlg]
  refine (QueryComplexity.OracleAlg.steps_foldFin_le
    (B := 28 * max 1 (maxVertexCard d) ^ 2 * (Nat.card G.edgeSet + max 1 (Nat.card V)))
    fun acc i ↦ graphInLimIter_steps_le hS d acc _).trans_eq ?_
  ring

/-- Edge-plus-vertex FPT step bound for `graphInLimAlg`. -/
theorem graphInLimAlg_steps_le_edges {V : Type} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFeedbackVertexSet S) (d : StructuredCoDecomp G FintypeCat.{0}) :
    (graphInLimAlg G S hS d.obj).steps (diagramOracle d) ≤
      28 * max 1 (maxVertexCard d) ^ Nat.card S * max 1 (maxVertexCard d) ^ 2 *
        (Nat.card G.edgeSet + max 1 (Nat.card V)) := by
  have h1 := graphInLimAlg_steps_le_tuples_edges hS d
  have h2 : Nat.card (∀ s : S, d.obj (op (.vert s.1))) ≤
      max 1 (maxVertexCard d) ^ Nat.card S :=
    (nat_card_sectionTuples_le d S).trans (Nat.pow_le_pow_left (le_max_right 1 _) _)
  refine h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
  exact Nat.mul_le_mul_left 28 h2

/-- Tuple-indexed vertex-linear FPT step bound for `graphInLimAlg`:
`≤ 56 * (Nat.card S + 1) * Nat.card (∀ s : S, d.obj (op (.vert s.1))) *
max 1 (maxVertexCard d) ^ 2 * max 1 (Nat.card V)`. -/
theorem graphInLimAlg_steps_le_tuples {V : Type} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFeedbackVertexSet S) (d : StructuredCoDecomp G FintypeCat.{0}) :
    (graphInLimAlg G S hS d.obj).steps (diagramOracle d) ≤
      56 * (Nat.card S + 1) * Nat.card (∀ s : S, d.obj (op (.vert s.1))) *
        max 1 (maxVertexCard d) ^ 2 * max 1 (Nat.card V) := by
  have hE := nat_card_edgeSet_le_of_isFeedbackVertexSet hS
  have hEnV : Nat.card G.edgeSet + max 1 (Nat.card V) ≤
      2 * (Nat.card S + 1) * max 1 (Nat.card V) := by
    have hV : Nat.card V ≤ max 1 (Nat.card V) := le_max_right 1 _
    nlinarith
  refine (graphInLimAlg_steps_le_tuples_edges hS d).trans ((Nat.mul_le_mul_left _ hEnV).trans_eq ?_)
  ring

/-- Sharp vertex-linear FPT step bound for `graphInLimAlg` (matching the $K_{m,m}$ lower bound):
`≤ 56 * (Nat.card S + 1) * max 1 (maxVertexCard d) ^ Nat.card S *
max 1 (maxVertexCard d) ^ 2 * max 1 (Nat.card V)`. -/
theorem graphInLimAlg_steps_le {V : Type} [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsFeedbackVertexSet S) (d : StructuredCoDecomp G FintypeCat.{0}) :
    (graphInLimAlg G S hS d.obj).steps (diagramOracle d) ≤
      56 * (Nat.card S + 1) * max 1 (maxVertexCard d) ^ Nat.card S *
        max 1 (maxVertexCard d) ^ 2 * max 1 (Nat.card V) := by
  have h1 := graphInLimAlg_steps_le_tuples hS d
  have h2 : Nat.card (∀ s : S, d.obj (op (.vert s.1))) ≤
      max 1 (maxVertexCard d) ^ Nat.card S :=
    (nat_card_sectionTuples_le d S).trans (Nat.pow_le_pow_left (le_max_right 1 _) _)
  refine h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_))
  exact Nat.mul_le_mul_left _ h2

/-- Linear-in-`|V|` FPT step bound when `Nat.card G.edgeSet ≤ D * Nat.card V` (e.g. graphs of
bounded feedback vertex number $k$ with $D = k + 1$, or planar/bounded-treewidth classes). -/
theorem graphInLimAlg_steps_le_of_edge_linear {V : Type} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsFeedbackVertexSet S) (d : StructuredCoDecomp G FintypeCat.{0})
    {D : ℕ} (hD : Nat.card G.edgeSet ≤ D * Nat.card V) :
    (graphInLimAlg G S hS d.obj).steps (diagramOracle d) ≤
      28 * (D + 1) * max 1 (maxVertexCard d) ^ Nat.card S *
        max 1 (maxVertexCard d) ^ 2 * max 1 (Nat.card V) := by
  have hEnV : Nat.card G.edgeSet + max 1 (Nat.card V) ≤ (D + 1) * max 1 (Nat.card V) := by
    have hV : Nat.card V ≤ max 1 (Nat.card V) := le_max_right 1 _
    nlinarith
  refine (graphInLimAlg_steps_le_edges hS d).trans ((Nat.mul_le_mul_left _ hEnV).trans_eq ?_)
  ring

end GraphInLimAlgorithm

end Papers.arxiv_2605_24240
