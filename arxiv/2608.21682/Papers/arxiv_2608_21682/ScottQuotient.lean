module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daheng Ju, "A new kind of anti-foundation
   axioms", arXiv:2608.21682 (v1), https://arxiv.org/abs/2608.21682v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21682.SetProperty
public import PaperLib.SetTheory.AntiFoundation.GraphExternalization

/-!
# Class-Model Absoluteness, the Scott Quotient Class, and Relative Consistency

This module formalizes Definition 3, Theorem 1, Corollary 1, Theorem 4, and Corollary 3(1)–(2)
of Daheng Ju, *A new kind of anti-foundation axioms* (`arXiv:2608.21682`):

1. **Definition 3 (`main.tex:191-196`)**: `IsAbsGraphRel`, its simplifications when $\varphi$ is
   a graph relation (`isAbsGraphRel_iff_forall_of_isGraphRel`) or the class model is transitive
   (`isAbsGraphRel_iff_val_of_isTransitiveRiegerClass`), and the syntactic externalization formula
   `eqExtGraphB` and sentence `isAbsClassSentence`.
2. **Scott Quotient Class $(\mathbf{V}_c^\sim, \leftarrow)$ (`main.tex:199,202,286,289`)**:
   `IsScottSimClass`, `IsScottIsoClass`, their equivalence `isScottSimClass_iff_isScottIsoClass`
   under regularity and condition (III)(i), uniform definability `scottQuotDomF`, internal
   membership `scottQuotMemB` / `scottQuotMemF`, absoluteness sentence `isAbsScottQuotSentence`,
   and the quotient map `scottQuotClass`.
3. **Rieger Conditions, $\pi_G$, `(i)–(iii)`, Thms 4 & 1 (`main.tex:198-221,285-293`)**:
   `scottQuot_isRiegerClass`, the map `isGraphIso_rep_extGraph_canonicalPic`, properties
   `(i)–(iii)` (`scottQuot_prop_i`, `scottQuot_prop_ii`, `scottQuot_prop_iii`), Theorem 4
   (`scottQuot_model_zfcMinusTheory`, `scottQuot_model_afaSim_of_hasSetProperty`), and Theorem 1
   (`scottQuot_model_zfcMinusTheory_of_bisim`, `scottQuot_model_afaSim_of_bisim`).
4. **Finitary Arithmetic Corollaries (`main.tex:223-225,295-301`)**: Corollary 1
   (`cor1_consistent_of_consistent`, `cor1_rel_consistent`) and Corollary 3(1)–(2)
   (`cor3_inconsistent_of_not_hasSetProperty`, `cor3_consistent_of_consistent`,
   `cor3_rel_consistent`).

## Main declarations

* `Papers.arxiv_2608_21682.IsAbsGraphRel`, `eqExtGraphB`, `isAbsClassSentence`
* `Papers.arxiv_2608_21682.IsScottSimClass`, `IsScottIsoClass`, `scottQuotDomF`,
  `scottQuotMemB`, `scottQuotMemF`, `isAbsScottQuotSentence`, `scottQuotClass`
* `Papers.arxiv_2608_21682.scottQuot_isRiegerClass`,
  `Papers.arxiv_2608_21682.isGraphIso_rep_extGraph_canonicalPic`,
  `Papers.arxiv_2608_21682.scottQuot_prop_i`, `scottQuot_prop_ii`, `scottQuot_prop_iii`
* `Papers.arxiv_2608_21682.scottQuot_model_zfcMinusTheory`,
  `Papers.arxiv_2608_21682.scottQuot_model_afaSim_of_hasSetProperty`,
  `Papers.arxiv_2608_21682.scottQuot_model_zfcMinusTheory_of_bisim`,
  `Papers.arxiv_2608_21682.scottQuot_model_afaSim_of_bisim`
* `Papers.arxiv_2608_21682.cor1_consistent_of_consistent`, `cor1_rel_consistent`,
  `cor3_inconsistent_of_not_hasSetProperty`, `cor3_consistent_of_consistent`,
  `cor3_rel_consistent`

## Source correspondence

* `main.tex` (`arXiv:2608.21682`):
  * Definition 3 (`main.tex:191-196`): `IsAbsGraphRel`,
    `isAbsGraphRel_iff_val_of_isTransitiveRiegerClass`, `eqExtGraphB`, `isAbsClassSentence`.
  * Theorem 1 (`main.tex:198-200`, `202-221`): `scottQuotDomF`, `scottQuotMemF`,
    `scottQuotClass`, `isScottSimClass_iff_isScottIsoClass`,
    `isGraphIso_rep_extGraph_canonicalPic`, `scottQuot_prop_i`–`scottQuot_prop_iii`,
    `scottQuot_model_zfcMinusTheory_of_bisim`, `scottQuot_model_afaSim_of_bisim`.
  * Corollary 1 (`main.tex:223-225`): `cor1_consistent_of_consistent`, `cor1_rel_consistent`.
  * Theorem 4 (`main.tex:285-293`): `scottQuot_isRiegerClass`, `scottQuot_model_zfcMinusTheory`,
    `scottQuot_model_afaSim_of_hasSetProperty`.
  * Corollary 3 (`main.tex:295-301`): `cor3_inconsistent_of_not_hasSetProperty`,
    `cor3_consistent_of_consistent`, `cor3_rel_consistent`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2608_21682

open FirstOrder FirstOrder.Language

/-! ### 1. Definition 3: Absoluteness of a graph relation and syntactic externalization -/

section AbsolutenessDefs

/-- **Definition 3** (`main.tex:191-194`): a 2-variable graph formula `φ` is *absolute* for a
Rieger class model `M := (classDom V dom, classSetStructure V dom mem)` inside `V` if for every
internal APG `x, y ∈ M`, `M ⊨ φ(x, y) ↔ V ⊨ φ(ext_M(x), ext_M(y))`. -/
def IsAbsGraphRel {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (hR : IsRiegerClass V dom mem) (φ : Language.set.BoundedFormula Empty 2) : Prop :=
  ∀ x y : classDom V dom,
    @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x →
    @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y →
    ((@BoundedFormula.Realize _ _ (classSetStructure V dom mem) _ 2 φ Empty.elim ![x, y]) ↔
      φ.Realize Empty.elim ![extGraph hV hR x, extGraph hV hR y])

@[simp]
theorem isAbsGraphRel_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (hR : IsRiegerClass V dom mem) (φ : Language.set.BoundedFormula Empty 2) :
    IsAbsGraphRel hV hR φ ↔
      ∀ x y : classDom V dom,
        @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x →
        @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y →
        ((@BoundedFormula.Realize _ _ (classSetStructure V dom mem) _ 2 φ Empty.elim ![x, y]) ↔
          φ.Realize Empty.elim ![extGraph hV hR x, extGraph hV hR y]) :=
  Iff.rfl

/-- When `φ` defines a graph relation in both `V` and the class model `M`, the `IsAPG` guards in
`IsAbsGraphRel` drop out (`∀ x y ∈ M, φ^M(x, y) ↔ φ(ext_M(x), ext_M(y))`). -/
theorem isAbsGraphRel_iff_forall_of_isGraphRel {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hR : IsRiegerClass V dom mem)
    {φ : Language.set.BoundedFormula Empty 2}
    (hrelV : IsGraphRel hV (semGraphRel hV φ))
    (hrelM : @IsGraphRel _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
      (@semGraphRel _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) φ)) :
    IsAbsGraphRel hV hR φ ↔
      ∀ x y : classDom V dom,
        (@BoundedFormula.Realize _ _ (classSetStructure V dom mem) _ 2 φ Empty.elim ![x, y]) ↔
          φ.Realize Empty.elim ![extGraph hV hR x, extGraph hV hR y] := by
  refine ⟨fun habs x y ↦ ⟨fun hφM ↦ ?_, fun hφV ↦ ?_⟩, fun h x y _ _ ↦ h x y⟩
  · have hxy := hrelM x y hφM
    exact (habs x y hxy.1 hxy.2).mp hφM
  · have hxy := hrelV (extGraph hV hR x) (extGraph hV hR y) hφV
    exact (habs x y ((isAPG_extGraph_iff hV hR).mp hxy.1)
      ((isAPG_extGraph_iff hV hR).mp hxy.2)).mpr hφV

/-- Specialization of Definition 3 (`main.tex:196`) to a transitive Rieger class: since
`ext_M(x) = x.1`, `IsAbsGraphRel` reduces to `φ^M(x, y) ↔ φ^V(x.1, y.1)` for APGs `x, y ∈ M`. -/
theorem isAbsGraphRel_iff_val_of_isTransitiveRiegerClass {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hT : IsTransitiveRiegerClass V dom mem)
    (φ : Language.set.BoundedFormula Empty 2) :
    IsAbsGraphRel hV hT.isRiegerClass φ ↔
      ∀ x y : classDom V dom,
        @IsAPG _ (classSetStructure V dom mem) (hT.isRiegerClass.model_zfcMinusTheory hV) x →
        @IsAPG _ (classSetStructure V dom mem) (hT.isRiegerClass.model_zfcMinusTheory hV) y →
        ((@BoundedFormula.Realize _ _ (classSetStructure V dom mem) _ 2 φ Empty.elim ![x, y]) ↔
          φ.Realize Empty.elim ![x.1, y.1]) := by
  let _ := classSetStructure V dom mem
  refine (isAbsGraphRel_iff hV hT.isRiegerClass φ).trans
    (forall₂_congr fun x y ↦ imp_congr_right fun hx ↦ imp_congr_right fun hy ↦ ?_)
  rw [extGraph_eq_val_of_isTransitiveRiegerClass hV hT hx.isDirectedGraph,
    extGraph_eq_val_of_isTransitiveRiegerClass hV hT hy.isDirectedGraph]

private lemma realize_rel1 {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (φ : Language.set.BoundedFormula Empty 1) (a : classDom V dom) :
    (BoundedFormula.relativizeSet dom mem φ).Realize Empty.elim ![a.1] ↔
      @BoundedFormula.Realize _ _ (classSetStructure V dom mem) _ 1 φ Empty.elim ![a] := by
  rw [show (![a.1] : Fin 1 → V) = Subtype.val ∘ ![a] by funext i; fin_cases i; rfl,
    BoundedFormula.realize_relativizeSet]

private lemma realize_rel2 {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (φ : Language.set.BoundedFormula Empty 2) (a b : classDom V dom) :
    (BoundedFormula.relativizeSet dom mem φ).Realize Empty.elim ![a.1, b.1] ↔
      @BoundedFormula.Realize _ _ (classSetStructure V dom mem) _ 2 φ Empty.elim ![a, b] := by
  rw [show (![a.1, b.1] : Fin 2 → V) = Subtype.val ∘ ![a, b] by
    funext i; fin_cases i <;> rfl, BoundedFormula.realize_relativizeSet]

private lemma realize_rel3 {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (φ : Language.set.BoundedFormula Empty 3) (a b c : classDom V dom) :
    (BoundedFormula.relativizeSet dom mem φ).Realize Empty.elim ![a.1, b.1, c.1] ↔
      @BoundedFormula.Realize _ _ (classSetStructure V dom mem) _ 3 φ Empty.elim ![a, b, c] := by
  rw [show (![a.1, b.1, c.1] : Fin 3 → V) = Subtype.val ∘ ![a, b, c] by
    funext i; fin_cases i <;> rfl, BoundedFormula.realize_relativizeSet]

private def eqExtGraphB2 (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2) : Language.set.BoundedFormula Empty 2 :=
  let rel {k} (ψ : Language.set.BoundedFormula Empty k) := BoundedFormula.relativizeSet dom mem ψ
  let dirR := rel (BoundedFormula.isDirectedGraphB (Fin.last 0))
  let appR := rel (BoundedFormula.isAppliedB (0 : Fin 3) 1 2)
  let fV := rel (BoundedFormula.eqGraphVertB (0 : Fin 2) 1)
  let fE := rel (BoundedFormula.eqGraphEdgeB (0 : Fin 2) 1)
  let fP := rel (BoundedFormula.eqGraphPointB (0 : Fin 2) 1)
  let x2 : Fin 2 := (Fin.last 0).castSucc
  let e2 : Fin 2 := Fin.last 1
  let x7 : Fin 7 := x2.castSucc.castSucc.castSucc.castSucc.castSucc
  let e7 : Fin 7 := e2.castSucc.castSucc.castSucc.castSucc.castSucc
  let vx7 : Fin 7 := (Fin.last 2).castSucc.castSucc.castSucc.castSucc
  let ex7 : Fin 7 := (Fin.last 3).castSucc.castSucc.castSucc
  let px7 : Fin 7 := (Fin.last 4).castSucc.castSucc
  let ve7 : Fin 7 := (Fin.last 5).castSucc
  let ee7 : Fin 7 := Fin.last 6
  let hve : Language.set.BoundedFormula Empty 7 :=
    ((bmem (Fin.last 7) ve7.castSucc).iff
      (BoundedFormula.plug1 dom (Fin.last 7) ⊓
        BoundedFormula.plug2 mem (Fin.last 7) vx7.castSucc)).all
  let hee : Language.set.BoundedFormula Empty 7 :=
    ((bmem (Fin.last 7) ee7.castSucc).iff
      ((bmem (Fin.last 8).castSucc ve7.castSucc.castSucc.castSucc ⊓
        (bmem (Fin.last 9) ve7.castSucc.castSucc.castSucc ⊓
        (isPairB (Fin.last 7).castSucc.castSucc (Fin.last 8).castSucc (Fin.last 9) ⊓
        BoundedFormula.plug3 appR ex7.castSucc.castSucc.castSucc
          (Fin.last 8).castSucc (Fin.last 9)))).ex.ex)).all
  let posBody : Language.set.BoundedFormula Empty 7 :=
    BoundedFormula.plug1 dom vx7 ⊓ (BoundedFormula.plug2 fV vx7 x7 ⊓
    (BoundedFormula.plug1 dom ex7 ⊓ (BoundedFormula.plug2 fE ex7 x7 ⊓
    (BoundedFormula.plug1 dom px7 ⊓ (BoundedFormula.plug2 fP px7 x7 ⊓
    (hve ⊓ (hee ⊓ BoundedFormula.isTripleB e7 ve7 ee7 px7)))))))
  let negBranch :=
    (BoundedFormula.plug1 dirR x2).not ⊓ BoundedFormula.isEmptyB e2
  let posBranch := BoundedFormula.plug1 dirR x2 ⊓ posBody.ex.ex.ex.ex.ex
  BoundedFormula.plug1 dom x2 ⊓ (negBranch ⊔ posBranch)

/-- Universe-free bounded formula asserting `xs e = extGraph hV hR ⟨xs x, hx⟩` for some witness
`hx : dom.Realize Empty.elim ![xs x]`. -/
def eqExtGraphB (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2) {n : ℕ} (e x : Fin n) :
    Language.set.BoundedFormula Empty n :=
  BoundedFormula.plug2 (eqExtGraphB2 dom mem) x e

@[simp]
theorem realize_eqExtGraphB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (hR : IsRiegerClass V dom mem) {n : ℕ} (e x : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqExtGraphB dom mem e x).Realize v xs ↔
      ∃ hx : dom.Realize Empty.elim ![xs x], xs e = extGraph hV hR ⟨xs x, hx⟩ := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  have hv : v = Empty.elim := Subsingleton.elim _ _; subst hv
  let rel {k} (ψ : Language.set.BoundedFormula Empty k) := BoundedFormula.relativizeSet dom mem ψ
  let isC (w vx : V) := dom.Realize Empty.elim ![w] ∧ mem.Realize Empty.elim ![w, vx]
  let isE (p ve ex : V) := ∃ a b : V, a ∈ₛ ve ∧ b ∈ₛ ve ∧ p = kuratowskiPair hV a b ∧
    (rel (BoundedFormula.isAppliedB (0 : Fin 3) 1 2)).Realize Empty.elim ![ex, a, b]
  have hdir_iff (xM : classDom V dom) :
      (rel (BoundedFormula.isDirectedGraphB (Fin.last 0))).Realize Empty.elim ![xM.1] ↔
        @IsDirectedGraph _ _ hM xM := by
    dsimp only [rel]
    rw [realize_rel1, BoundedFormula.realize_isDirectedGraphB hM]
    rfl
  have isApp_iff (f a b : classDom V dom) :
      (rel (BoundedFormula.isAppliedB (0 : Fin 3) 1 2)).Realize Empty.elim ![f.1, a.1, b.1] ↔
        @setMem _ (classSetStructure V dom mem) (@kuratowskiPair _ _ hM a b) f := by
    dsimp only [rel]; rw [realize_rel3, BoundedFormula.realize_isAppliedB]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      isKuratowskiPair_iff_eq hM]
    exact ⟨fun ⟨_, hp, rfl⟩ ↦ hp, (⟨_, ·, rfl⟩)⟩
  have hedge {xM : classDom V dom} (hdM : @IsDirectedGraph _ _ hM xM) (p : V) :
      p ∈ₛ graphEdge hV (extGraph hV hR xM) ↔
        isE p (graphVert hV (extGraph hV hR xM)) (@graphEdge _ _ hM xM).1 :=
    (setMem_graphEdge_extGraph_iff hV hR hdM p).trans ⟨fun ⟨a, b, heq, hed⟩ ↦ by
        obtain ⟨ha, hb⟩ := hdM.edge_mem hed
        exact ⟨a.1, b.1, (val_setMem_graphVert_extGraph_iff hV hR hdM).mpr ha,
          (val_setMem_graphVert_extGraph_iff hV hR hdM).mpr hb, heq,
          (isApp_iff _ a b).mpr hed⟩,
      fun ⟨a, b, ha, hb, heq, happ⟩ ↦
        ⟨⟨a, ((setMem_graphVert_extGraph_iff hV hR hdM a).mp ha).1⟩,
          ⟨b, ((setMem_graphVert_extGraph_iff hV hR hdM b).mp hb).1⟩, heq,
          (isApp_iff _ _ _).mp happ⟩⟩
  have hvec0 : ∀ a b : V, (![a, b] : Fin 2 → V) (Fin.last 0).castSucc = a := fun _ _ ↦ rfl
  have hvec1 : ∀ a b : V, (![a, b] : Fin 2 → V) (Fin.last 1) = b := fun _ _ ↦ rfl
  simp only [eqExtGraphB, eqExtGraphB2, BoundedFormula.realize_plug2, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_plug1,
    BoundedFormula.realize_plug3, BoundedFormula.realize_isEmptyB,
    BoundedFormula.realize_isTripleB, realize_isPairB_iff_isKuratowskiPair,
    realize_bmem, isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc, hvec0, hvec1]
  refine ⟨fun ⟨hx0, hb⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hx1⟩ ↦ ⟨hx0, ?_⟩⟩
  · let xM : classDom V dom := ⟨xs x, hx0⟩
    rcases hb with ⟨hnd, he⟩ |
        ⟨hd, vx, ex, px, ve, ee, hvx, hvr, hex, her, hpx, hpr, hve, hee, _, rfl, htr⟩
    · have he_eq : xs e = emptySet hV := ext_of_model hV fun z ↦
        ⟨fun hz ↦ (he z hz).elim, fun hz ↦ (not_setMem_emptySet hV z hz).elim⟩
      exact he_eq.trans (extGraph_of_not_isDirectedGraph hV hR (hnd ∘ (hdir_iff xM).mpr)).symm
    · have hdM := (hdir_iff xM).mp hd
      have hvx_eq : (⟨vx, hvx⟩ : classDom V dom) = @graphVert _ _ hM xM :=
        (BoundedFormula.realize_eqGraphVertB hM 0 1 Empty.elim _).mp ((realize_rel2 _ _ _).mp hvr)
      have hex_eq : (⟨ex, hex⟩ : classDom V dom) = @graphEdge _ _ hM xM :=
        (BoundedFormula.realize_eqGraphEdgeB hM 0 1 Empty.elim _).mp ((realize_rel2 _ _ _).mp her)
      have hpx_eq : (⟨px, hpx⟩ : classDom V dom) = @graphPoint _ _ hM xM :=
        (BoundedFormula.realize_eqGraphPointB hM 0 1 Empty.elim _).mp
          ((realize_rel2 _ _ _).mp hpr)
      have hex_val : ex = (@graphEdge _ _ hM xM).1 := congrArg Subtype.val hex_eq
      have hpx_val : px = (@graphPoint _ _ hM xM).1 := congrArg Subtype.val hpx_eq
      have hve_eq : ve = graphVert hV (extGraph hV hR xM) := graphVert_extGraph hV hR hdM ▸
        ext_of_model hV fun w ↦ (hve w).trans (by rw [setMem_classChildren_iff, ← hvx_eq])
      have hee_eq : ee = graphEdge hV (extGraph hV hR xM) := ext_of_model hV fun p ↦ (hee p).trans
        (by rw [hve_eq, hex_val]; exact (hedge hdM p).symm)
      rw [htr, ← mkGraph_def, hve_eq, hee_eq, hpx_val,
        ← graphPoint_extGraph hV hR hdM, ((isDirectedGraph_extGraph_iff hV hR).mpr hdM).mkGraph_eq]
  · let xM : classDom V dom := ⟨xs x, hx0⟩
    by_cases hdM : @IsDirectedGraph _ _ hM xM
    · right
      refine ⟨(hdir_iff xM).mpr hdM, (@graphVert _ _ hM xM).1, (@graphEdge _ _ hM xM).1,
        (@graphPoint _ _ hM xM).1, graphVert hV (extGraph hV hR xM),
        graphEdge hV (extGraph hV hR xM), (@graphVert _ _ hM xM).2,
        (realize_rel2 _ _ xM).mpr
          ((BoundedFormula.realize_eqGraphVertB hM 0 1 Empty.elim
            ![@graphVert _ _ hM xM, xM]).mpr rfl),
        (@graphEdge _ _ hM xM).2,
        (realize_rel2 _ _ xM).mpr
          ((BoundedFormula.realize_eqGraphEdgeB hM 0 1 Empty.elim
            ![@graphEdge _ _ hM xM, xM]).mpr rfl),
        (@graphPoint _ _ hM xM).2,
        (realize_rel2 _ _ xM).mpr
          ((BoundedFormula.realize_eqGraphPointB hM 0 1 Empty.elim
            ![@graphPoint _ _ hM xM, xM]).mpr rfl),
        fun w ↦ by rw [graphVert_extGraph hV hR hdM, setMem_classChildren_iff],
        fun p ↦ (hedge hdM p), _, rfl, ?_⟩
      rw [hx1, ← mkGraph_def, ← graphPoint_extGraph hV hR hdM,
        ((isDirectedGraph_extGraph_iff hV hR).mpr hdM).mkGraph_eq]
    · left
      refine ⟨fun hd ↦ hdM ((hdir_iff xM).mp hd), fun z hz ↦ ?_⟩
      rw [hx1, extGraph_of_not_isDirectedGraph hV hR hdM] at hz
      exact not_setMem_emptySet hV z hz

/-- Universe-free `Language.set.Sentence` asserting `IsAbsGraphRel hV hR φ` for the definable class
`(dom, mem)`. -/
def isAbsClassSentence (dom : Language.set.BoundedFormula Empty 1)
    (mem φ : Language.set.BoundedFormula Empty 2) : Language.set.Sentence :=
  let apgR := BoundedFormula.relativizeSet dom mem (BoundedFormula.isAPGB (0 : Fin 1))
  let x0 : Fin 2 := (Fin.last 0).castSucc
  let y0 : Fin 2 := Fin.last 1
  let gX := BoundedFormula.plug1 dom x0 ⊓ BoundedFormula.plug1 apgR x0
  let gY := BoundedFormula.plug1 dom y0 ⊓ BoundedFormula.plug1 apgR y0
  let body := BoundedFormula.letExistsB (eqExtGraphB dom mem (Fin.last 2) x0.castSucc)
    (BoundedFormula.letExistsB (eqExtGraphB dom mem (Fin.last 3) y0.castSucc.castSucc)
      ((BoundedFormula.plug2 (BoundedFormula.relativizeSet dom mem φ)
          x0.castSucc.castSucc y0.castSucc.castSucc).iff
        (BoundedFormula.plug2 φ (Fin.last 2).castSucc (Fin.last 3))))
  ((gX ⟹ gY ⟹ body).all).all

@[simp]
theorem realize_isAbsClassSentence {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hR : IsRiegerClass V dom mem)
    (φ : Language.set.BoundedFormula Empty 2) :
    (V ⊨ isAbsClassSentence dom mem φ) ↔ IsAbsGraphRel hV hR φ := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  have hdef : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, isAbsClassSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_plug1,
    BoundedFormula.realize_letExistsB, realize_eqExtGraphB hV hR, BoundedFormula.realize_iff,
    BoundedFormula.realize_plug2, Fin.snoc_last, Fin.snoc_castSucc, hdef, isAbsGraphRel_iff]
  constructor
  · intro h x y hx hy
    have h1 := (realize_rel1 (BoundedFormula.isAPGB 0) x).mpr
      ((BoundedFormula.realize_isAPGB hM 0 Empty.elim ![x]).mpr hx)
    have h2 := (realize_rel1 (BoundedFormula.isAPGB 0) y).mpr
      ((BoundedFormula.realize_isAPGB hM 0 Empty.elim ![y]).mpr hy)
    obtain ⟨ex, ⟨_, hex⟩, ey, ⟨_, hey⟩, hres⟩ := h x.1 y.1 ⟨x.2, h1⟩ ⟨y.2, h2⟩
    rw [hex, hey] at hres
    rwa [realize_rel2 φ x y] at hres
  · intro h x y ⟨hx, hax⟩ ⟨hy, hay⟩
    have hxAPG := (BoundedFormula.realize_isAPGB hM 0 Empty.elim ![⟨x, hx⟩]).mp
      ((realize_rel1 (BoundedFormula.isAPGB 0) ⟨x, hx⟩).mp hax)
    have hyAPG := (BoundedFormula.realize_isAPGB hM 0 Empty.elim ![⟨y, hy⟩]).mp
      ((realize_rel1 (BoundedFormula.isAPGB 0) ⟨y, hy⟩).mp hay)
    have hres := h ⟨x, hx⟩ ⟨y, hy⟩ hxAPG hyAPG
    rw [← realize_rel2 φ ⟨x, hx⟩ ⟨y, hy⟩] at hres
    exact ⟨extGraph hV hR ⟨x, hx⟩, ⟨hx, rfl⟩, extGraph hV hR ⟨y, hy⟩, ⟨hy, rfl⟩, hres⟩

end AbsolutenessDefs

/-! ### 2. The Scott Quotient Class `(scottQuotDomF, scottQuotMemF)` -/

section ScottQuotientDefs

/-- Minimal-rank Scott equivalence class of a `sim`-extensional APG `h` modulo `sim`. -/
def IsScottSimClass {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (sim : V → V → Prop) (h S : V) : Prop :=
  IsGraphSimExt hV sim h ∧ IsWF hV S ∧ (∃ z : V, z ∈ₛ S) ∧
    ∀ x : V, x ∈ₛ S ↔ IsWF hV x ∧ IsGraphSimExt hV sim x ∧ sim x h ∧
      ∀ y : V, IsWF hV y → IsGraphSimExt hV sim y → sim y h →
        wfRank hV x ∈ₛ wfRank hV y ∨ wfRank hV x = wfRank hV y

@[simp]
theorem isScottSimClass_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {sim : V → V → Prop} {h S : V} :
    IsScottSimClass hV sim h S ↔
      IsGraphSimExt hV sim h ∧ IsWF hV S ∧ (∃ z : V, z ∈ₛ S) ∧
        ∀ x : V, x ∈ₛ S ↔ IsWF hV x ∧ IsGraphSimExt hV sim x ∧ sim x h ∧
          ∀ y : V, IsWF hV y → IsGraphSimExt hV sim y → sim y h →
            wfRank hV x ∈ₛ wfRank hV y ∨ wfRank hV x = wfRank hV y :=
  Iff.rfl

/-- Minimal-rank Scott equivalence class of an APG `h` modulo graph isomorphism `≅`. -/
def IsScottIsoClass {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (h S : V) : Prop :=
  IsAPG hV h ∧ IsWF hV S ∧ (∃ z : V, z ∈ₛ S) ∧
    ∀ x : V, x ∈ₛ S ↔ IsWF hV x ∧ IsGraphIso hV x h ∧
      ∀ y : V, IsWF hV y → IsGraphIso hV y h →
        wfRank hV x ∈ₛ wfRank hV y ∨ wfRank hV x = wfRank hV y

@[simp]
theorem isScottIsoClass_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {h S : V} :
    IsScottIsoClass hV h S ↔
      IsAPG hV h ∧ IsWF hV S ∧ (∃ z : V, z ∈ₛ S) ∧
        ∀ x : V, x ∈ₛ S ↔ IsWF hV x ∧ IsGraphIso hV x h ∧
          ∀ y : V, IsWF hV y → IsGraphIso hV y h →
            wfRank hV x ∈ₛ wfRank hV y ∨ wfRank hV x = wfRank hV y :=
  Iff.rfl

/-- Under regularity and condition `(III)(i)` (`SetPropCond1`), the minimal-rank Scott class of
a `sim`-extensional APG `h` modulo `sim` coincides with its minimal-rank Scott class modulo
graph isomorphism (`main.tex:202,289`). -/
theorem isScottSimClass_iff_isScottIsoClass {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim)
    (hc1 : SetPropCond1 hV sim) {h S : V} (hh : IsGraphSimExt hV sim h) :
    IsScottSimClass hV sim h S ↔ IsScottIsoClass hV h S := by
  have heq : ∀ z : V, (IsGraphSimExt hV sim z ∧ sim z h) ↔ IsGraphIso hV z h := fun z ↦
    ⟨fun ⟨hz, hzh⟩ ↦ by_contra fun hniso ↦ (setPropCond1_iff hV).mp hc1 z h hz hh hniso hzh,
     fun hiso ↦ ⟨isGraphSimExt_of_isGraphIso hV hreg hiso hh, hreg.of_isGraphIso hiso⟩⟩
  refine ⟨fun ⟨_, hwf, hne, hmem⟩ ↦ ⟨hh.isAPG, hwf, hne, fun x ↦ (hmem x).trans
      (and_congr_right fun _ ↦ ⟨fun ⟨hx, hxh, hmin⟩ ↦ ⟨(heq x).mp ⟨hx, hxh⟩, fun y hy hiso ↦
        let ⟨hyx, hyh⟩ := (heq y).mpr hiso; hmin y hy hyx hyh⟩,
        fun ⟨hiso, hmin⟩ ↦ let ⟨hx, hxh⟩ := (heq x).mpr hiso
        ⟨hx, hxh, fun y hy hyx hyh ↦ hmin y hy ((heq y).mp ⟨hyx, hyh⟩)⟩⟩)⟩,
    fun ⟨_, hwf, hne, hmem⟩ ↦ ⟨hh, hwf, hne, fun x ↦ (hmem x).trans
      (and_congr_right fun _ ↦ ⟨fun ⟨hiso, hmin⟩ ↦ let ⟨hx, hxh⟩ := (heq x).mpr hiso
        ⟨hx, hxh, fun y hy hyx hyh ↦ hmin y hy ((heq y).mp ⟨hyx, hyh⟩)⟩,
        fun ⟨hx, hxh, hmin⟩ ↦ ⟨(heq x).mp ⟨hx, hxh⟩, fun y hy hiso ↦
          let ⟨hyx, hyh⟩ := (heq y).mpr hiso; hmin y hy hyx hyh⟩⟩)⟩⟩

/-- Existential form of `isScottSimClass_iff_isScottIsoClass`: `S` is a Scott `sim`-class iff it
is the Scott `≅`-class of some `sim`-extensional APG. -/
theorem exists_isScottSimClass_iff_exists_isScottIsoClass {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim)
    (hc1 : SetPropCond1 hV sim) {S : V} :
    (∃ h : V, IsScottSimClass hV sim h S) ↔
      (∃ h : V, IsGraphSimExt hV sim h ∧ IsScottIsoClass hV h S) :=
  ⟨fun ⟨h, hh⟩ ↦ ⟨h, hh.1, (isScottSimClass_iff_isScottIsoClass hV hreg hc1 hh.1).mp hh⟩,
   fun ⟨h, hext, hh⟩ ↦ ⟨h, (isScottSimClass_iff_isScottIsoClass hV hreg hc1 hext).mpr hh⟩⟩

private lemma uniformFODef_isScottSimClass (φ : Language.set.BoundedFormula Empty 2) :
    UniformFODef (fun V _ hV (xs : Fin 2 → V) ↦
      IsScottSimClass hV (semGraphRel hV φ) (xs 0) (xs 1)) := by
  have hCmp : UniformFODef (fun V _ hV (xs : Fin 4 → V) ↦
      ∃ rx ry : V, (IsWF hV (xs 2) ∧ rx = wfRank hV (xs 2)) ∧
        (IsWF hV (xs 3) ∧ ry = wfRank hV (xs 3)) ∧ (rx ∈ₛ ry ∨ rx = ry)) :=
    ((UniformFODef.isWF_and_eq_wfRank 4 2).and
      ((UniformFODef.isWF_and_eq_wfRank 5 3).and
        ((UniformFODef.of_mem 4 5).or (UniformFODef.of_eq 4 5)))).ex.ex
  have hExt : ∀ {m : ℕ} (i : Fin m),
      UniformFODef (fun V _ hV (xs : Fin m → V) ↦ IsGraphSimExt hV (semGraphRel hV φ) (xs i)) :=
    fun i ↦ (UniformFODef.of_formula (BoundedFormula.isGraphSimExtB φ i)).congr
      fun _ _ hV _ ↦ BoundedFormula.realize_isGraphSimExtB hV φ i _ _
  have hPhi : ∀ {m : ℕ} (i j : Fin m),
      UniformFODef (fun V _ hV (xs : Fin m → V) ↦ semGraphRel hV φ (xs i) (xs j)) :=
    fun i j ↦ (UniformFODef.of_formula (BoundedFormula.plug2 φ i j)).congr
      fun _ _ _ _ ↦ by rw [BoundedFormula.realize_plug2]; rfl
  have hY : UniformFODef (fun V _ hV (xs : Fin 3 → V) ↦
      ∀ y : V, IsWF hV y → IsGraphSimExt hV (semGraphRel hV φ) y →
        semGraphRel hV φ y (xs 0) →
          ∃ rx ry : V, (IsWF hV (xs 2) ∧ rx = wfRank hV (xs 2)) ∧
            (IsWF hV y ∧ ry = wfRank hV y) ∧ (rx ∈ₛ ry ∨ rx = ry)) :=
    ((UniformFODef.isWF 3).imp ((hExt 3).imp ((hPhi 3 0).imp hCmp))).all
  refine ((hExt 0).and ((UniformFODef.isWF 1).and (((UniformFODef.of_mem 2 1).ex).and
    ((UniformFODef.of_mem 2 1).iff ((UniformFODef.isWF 2).and ((hExt 2).and
      ((hPhi 2 0).and hY)))).all))).congr fun V _ hV xs ↦ ?_
  simp only [isScottSimClass_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ iff_congr Iff.rfl (and_congr_right fun hx ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall₂_congr fun y hy ↦ imp_congr_right fun _ ↦
        imp_congr_right fun _ ↦ ⟨fun ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, h⟩ ↦ h,
          fun h ↦ ⟨wfRank hV x, wfRank hV y, ⟨hx, rfl⟩, ⟨hy, rfl⟩, h⟩⟩)

/-- Semantic domain predicate for the Scott quotient class $\mathbf{V}_c^\sim$: `S` is the
minimal-rank Scott `sim`-class of some `sim`-extensional APG `h`. -/
def scottQuotDomPred {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (φ : Language.set.BoundedFormula Empty 2) (S : V) : Prop :=
  ∃ h : V, IsScottSimClass hV (semGraphRel hV φ) h S

theorem uniformFODef_scottQuotDomPred (φ : Language.set.BoundedFormula Empty 2) :
    UniformFODef (fun V _ hV (xs : Fin 1 → V) ↦ scottQuotDomPred hV φ (xs 0)) :=
  ((uniformFODef_isScottSimClass φ).relabel ![1, 0]).ex.congr fun _ _ _ _ ↦ Iff.rfl

/-- Uniform 1-ary formula defining the Scott quotient class $\mathbf{V}_c^\sim$ (mirroring
`wfDomFormula.{u}`). -/
noncomputable def scottQuotDomF (φ : Language.set.BoundedFormula Empty 2) :
    Language.set.BoundedFormula Empty 1 :=
  Classical.choose (uniformFODef_scottQuotDomPred.{u} φ)

@[simp]
theorem realize_scottQuotDomF {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (φ : Language.set.BoundedFormula Empty 2) (S : V) :
    (scottQuotDomF.{u} φ).Realize Empty.elim ![S] ↔
      ∃ h : V, IsScottSimClass hV (semGraphRel hV φ) h S :=
  Classical.choose_spec (uniformFODef_scottQuotDomPred.{u} φ) V hV ![S]

private def scottQuotMemB2 (φ : Language.set.BoundedFormula Empty 2) :
    Language.set.BoundedFormula Empty 2 :=
  let g2 : Fin 4 := Fin.last 3
  let step4 : Language.set.BoundedFormula Empty 4 :=
    BoundedFormula.letExistsB (BoundedFormula.eqGraphPointB (Fin.last 4) g2.castSucc)
      (BoundedFormula.letExistsB
        (BoundedFormula.eqGraphChildrenB (Fin.last 5) g2.castSucc.castSucc (Fin.last 4).castSucc)
        (BoundedFormula.bdExB (Fin.last 5)
          (BoundedFormula.letExistsB
            (BoundedFormula.eqDescSubgraphB (Fin.last 7)
              g2.castSucc.castSucc.castSucc.castSucc (Fin.last 6).castSucc)
            (BoundedFormula.plug2 φ
              (Fin.last 2).castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last 7)))))
  BoundedFormula.bdExB (0 : Fin 2) (BoundedFormula.bdExB (1 : Fin 2).castSucc step4)

/-- Universe-free bounded formula defining the induced membership relation `a ← b` on the Scott
quotient class: `∃ g₁ ∈ a, ∃ g₂ ∈ b, ∃ c ∈ C_{g₂}(p_{g₂}), φ(g₁, g₂[c])`. -/
def scottQuotMemB (φ : Language.set.BoundedFormula Empty 2) {n : ℕ} (a b : Fin n) :
    Language.set.BoundedFormula Empty n :=
  BoundedFormula.plug2 (scottQuotMemB2 φ) a b

@[simp]
theorem realize_scottQuotMemB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (φ : Language.set.BoundedFormula Empty 2) {n : ℕ} (a b : Fin n) (v : Empty → V)
    (xs : Fin n → V) :
    (scottQuotMemB φ a b).Realize v xs ↔
      ∃ g₁ : V, g₁ ∈ₛ xs a ∧ ∃ g₂ : V, g₂ ∈ₛ xs b ∧
        ∃ c : V, c ∈ₛ graphChildren hV g₂ (graphPoint hV g₂) ∧
          φ.Realize Empty.elim ![g₁, descSubgraph hV g₂ c] := by
  have hv : v = Empty.elim := Subsingleton.elim _ _; subst hv
  simp only [scottQuotMemB, scottQuotMemB2, BoundedFormula.realize_plug2,
    BoundedFormula.realize_bdExB, BoundedFormula.realize_letExistsB,
    BoundedFormula.realize_eqGraphPointB hV, BoundedFormula.realize_eqGraphChildrenB hV,
    BoundedFormula.realize_eqDescSubgraphB hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact exists_congr fun g₁ ↦ and_congr_right fun _ ↦ exists_congr fun g₂ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨_, rfl, _, rfl, c, hc, _, rfl, h⟩ ↦ ⟨c, hc, h⟩,
      fun ⟨c, hc, h⟩ ↦ ⟨_, rfl, _, rfl, c, hc, _, rfl, h⟩⟩

/-- Binary membership formula `scottQuotMemF φ` (`←`) on the Scott quotient class. -/
def scottQuotMemF (φ : Language.set.BoundedFormula Empty 2) :
    Language.set.BoundedFormula Empty 2 :=
  scottQuotMemB φ 0 1

@[simp]
theorem realize_scottQuotMemF {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (φ : Language.set.BoundedFormula Empty 2) (S₁ S₂ : V) :
    (scottQuotMemF φ).Realize Empty.elim ![S₁, S₂] ↔
      ∃ g₁ : V, g₁ ∈ₛ S₁ ∧ ∃ g₂ : V, g₂ ∈ₛ S₂ ∧
        ∃ c : V, c ∈ₛ graphChildren hV g₂ (graphPoint hV g₂) ∧
          φ.Realize Empty.elim ![g₁, descSubgraph hV g₂ c] := by
  simp [scottQuotMemF]

/-- Sentence asserting that the graph relation defined by `φ` is absolute for its Scott quotient
class `(scottQuotDomF.{0} φ, scottQuotMemF φ)`. -/
noncomputable def isAbsScottQuotSentence (φ : Language.set.BoundedFormula Empty 2) :
    Language.set.Sentence :=
  isAbsClassSentence (scottQuotDomF.{0} φ) (scottQuotMemF φ) φ

@[simp]
theorem realize_isAbsScottQuotSentence {V : Type} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {φ : Language.set.BoundedFormula Empty 2}
    (hR : IsRiegerClass V (scottQuotDomF.{0} φ) (scottQuotMemF φ)) :
    (V ⊨ isAbsScottQuotSentence φ) ↔ IsAbsGraphRel hV hR φ :=
  realize_isAbsClassSentence hV hR φ

private lemma isScottSimClass_uniq {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {sim : V → V → Prop} {h S₁ S₂ : V}
    (h1 : IsScottSimClass hV sim h S₁) (h2 : IsScottSimClass hV sim h S₂) : S₁ = S₂ :=
  ext_of_model hV fun x ↦ (h1.2.2.2 x).trans (h2.2.2.2 x).symm

private lemma isScottSimClass_congr {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim)
    {h₁ h₂ S : V} (hh₁ : IsGraphSimExt hV sim h₁) (hh₂ : IsGraphSimExt hV sim h₂)
    (hsim : sim h₁ h₂) :
    IsScottSimClass hV sim h₁ S ↔ IsScottSimClass hV sim h₂ S := by
  have heq : ∀ x : V, sim x h₁ ↔ sim x h₂ := fun x ↦
    ⟨fun h ↦ hreg.trans h hsim, fun h ↦ hreg.trans h (hreg.symm hsim)⟩
  refine ⟨fun ⟨_, hwf, hne, hmem⟩ ↦ ⟨hh₂, hwf, hne, fun x ↦ (hmem x).trans ?_⟩,
    fun ⟨_, hwf, hne, hmem⟩ ↦ ⟨hh₁, hwf, hne, fun x ↦ (hmem x).trans ?_⟩⟩ <;>
  · refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨hx, hmin⟩ ↦ ⟨by simpa only [heq] using hx, fun y hy hyx hyh ↦
        hmin y hy hyx (by simpa only [heq] using hyh)⟩,
       fun ⟨hx, hmin⟩ ↦ ⟨by simpa only [heq] using hx, fun y hy hyx hyh ↦
        hmin y hy hyx (by simpa only [heq] using hyh)⟩⟩

private lemma exists_isScottSimClass {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ)) {h : V}
    (hh : IsGraphSimExt hV (semGraphRel hV φ) h) :
    ∃ S : V, IsScottSimClass hV (semGraphRel hV φ) h S := by
  obtain ⟨h', hw', _, hiso⟩ := exists_wf_iso_apg hV hh.isAPG
  have hP : FODefOn V (fun xs : Fin 2 → V ↦
      IsGraphSimExt hV (semGraphRel hV φ) (xs (Fin.last 1)) ∧
        semGraphRel hV φ (xs (Fin.last 1)) (xs (Fin.last 0).castSucc)) :=
    ((FODefOn.of_formula (BoundedFormula.isGraphSimExtB φ (Fin.last 1))).and
      (FODefOn.of_formula (BoundedFormula.plug2 φ (Fin.last 1) (Fin.last 0).castSucc))).congr
        fun _ ↦ by rw [BoundedFormula.realize_isGraphSimExtB hV, BoundedFormula.realize_plug2]; rfl
  have hne : ∃ x : V, IsWF hV x ∧ IsGraphSimExt hV (semGraphRel hV φ) x ∧
      semGraphRel hV φ x h :=
    ⟨h', hw', isGraphSimExt_of_isGraphIso hV hreg (isGraphIso_symm hV hiso) hh,
      hreg.of_isGraphIso (isGraphIso_symm hV hiso)⟩
  obtain ⟨S, hSwf, hSne, hSmem⟩ := exists_scottMinRankSet_of_FODef hV hP ![h] hne
  refine ⟨S, hh, hSwf, hSne, fun x ↦ (hSmem x).trans ?_⟩
  have h0 : (![h] : Fin 1 → V) (Fin.last 0) = h := rfl
  simp only [Fin.snoc_last, Fin.snoc_castSucc, h0, and_imp, and_assoc]

/-- Quotient map `π(h)` sending any `sim`-extensional APG `h` to its minimal-rank Scott class in
`classDom V (scottQuotDomF.{u} φ)`. -/
noncomputable def scottQuotClass {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ)) {h : V}
    (hh : IsGraphSimExt hV (semGraphRel hV φ) h) : classDom V (scottQuotDomF.{u} φ) :=
  ⟨Classical.choose (exists_isScottSimClass hV φ hreg hh),
    (realize_scottQuotDomF hV φ _).mpr
      ⟨h, Classical.choose_spec (exists_isScottSimClass hV φ hreg hh)⟩⟩

theorem isScottSimClass_scottQuotClass {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ)) {h : V}
    (hh : IsGraphSimExt hV (semGraphRel hV φ) h) :
    IsScottSimClass hV (semGraphRel hV φ) h (scottQuotClass hV φ hreg hh).1 :=
  Classical.choose_spec (exists_isScottSimClass hV φ hreg hh)

@[simp]
theorem mem_scottQuotClass_iff {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ)) {h : V}
    (hh : IsGraphSimExt hV (semGraphRel hV φ) h) (x : V) :
    x ∈ₛ (scottQuotClass hV φ hreg hh).1 ↔
      IsWF hV x ∧ IsGraphSimExt hV (semGraphRel hV φ) x ∧ semGraphRel hV φ x h ∧
        ∀ y : V, IsWF hV y → IsGraphSimExt hV (semGraphRel hV φ) y →
          semGraphRel hV φ y h → wfRank hV x ∈ₛ wfRank hV y ∨ wfRank hV x = wfRank hV y :=
  (isScottSimClass_scottQuotClass hV φ hreg hh).2.2.2 x

theorem scottQuotClass_eq_iff {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ)) {h₁ h₂ : V}
    (hh₁ : IsGraphSimExt hV (semGraphRel hV φ) h₁)
    (hh₂ : IsGraphSimExt hV (semGraphRel hV φ) h₂) :
    scottQuotClass hV φ hreg hh₁ = scottQuotClass hV φ hreg hh₂ ↔ semGraphRel hV φ h₁ h₂ := by
  have hs₁ := isScottSimClass_scottQuotClass hV φ hreg hh₁
  have hs₂ := isScottSimClass_scottQuotClass hV φ hreg hh₂
  refine ⟨fun heq ↦ ?_, fun hsim ↦ Subtype.ext (isScottSimClass_uniq hV
    ((isScottSimClass_congr hV hreg hh₁ hh₂ hsim).mp hs₁) hs₂)⟩
  obtain ⟨z, hz⟩ := hs₁.2.2.1
  have hz₁ := ((hs₁.2.2.2 z).mp hz).2.2.1
  have hz₂ := ((hs₂.2.2.2 z).mp (congrArg Subtype.val heq ▸ hz)).2.2.1
  exact hreg.trans (hreg.symm hz₁) hz₂

theorem scottQuotClass_inj_of_cond1 {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hc1 : SetPropCond1 hV (semGraphRel hV φ)) {h₁ h₂ : V}
    (hh₁ : IsGraphSimExt hV (semGraphRel hV φ) h₁)
    (hh₂ : IsGraphSimExt hV (semGraphRel hV φ) h₂) :
    scottQuotClass hV φ hreg hh₁ = scottQuotClass hV φ hreg hh₂ ↔ IsGraphIso hV h₁ h₂ := by
  rw [scottQuotClass_eq_iff]
  exact ⟨fun hsim ↦ by_contra fun hniso ↦ (setPropCond1_iff hV).mp hc1 h₁ h₂ hh₁ hh₂ hniso hsim,
    hreg.of_isGraphIso⟩

end ScottQuotientDefs

/-! ### 3. Rieger conditions, canonical embedding $\pi_G$, `(i)–(iii)`, Thm 4, and Thm 1 -/

section ScottQuotientModel

private lemma foDefOn_isScottSimClass_at {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    {n : ℕ} (h s : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ IsScottSimClass hV (semGraphRel hV φ) (xs h) (xs s)) :=
  (((uniformFODef_isScottSimClass φ).foDefOn V hV).relabel ![h, s]).congr fun _ ↦ by
    simp only [Function.comp_apply]; rfl

private lemma scottQuotClass_of_mem {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    {y : classDom V (scottQuotDomF.{u} φ)} {g : V} (hg_mem : g ∈ₛ y.1) :
    ∃ hg : IsGraphSimExt hV (semGraphRel hV φ) g, y = scottQuotClass hV φ hreg hg := by
  obtain ⟨h, hh⟩ := (realize_scottQuotDomF hV φ y.1).mp y.2
  have hmem := (hh.2.2.2 g).mp hg_mem
  have hge := hmem.2.1
  refine ⟨hge, Subtype.ext (isScottSimClass_uniq hV ?_
    (isScottSimClass_scottQuotClass hV φ hreg hge))⟩
  exact (isScottSimClass_congr hV hreg hh.1 hge (hreg.symm hmem.2.2.1)).mp hh

private lemma scottQuotDom_exists_rep {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (y : classDom V (scottQuotDomF.{u} φ)) :
    ∃ (g : V) (hg : IsGraphSimExt hV (semGraphRel hV φ) g),
      g ∈ₛ y.1 ∧ y = scottQuotClass hV φ hreg hg := by
  obtain ⟨h, hh⟩ := (realize_scottQuotDomF hV φ y.1).mp y.2
  obtain ⟨g, hg_mem⟩ := hh.2.2.1
  obtain ⟨hg, hy⟩ := scottQuotClass_of_mem hV φ hreg hg_mem
  exact ⟨g, hg, hg_mem, hy⟩

private lemma scottQuotMem_iff_child_of_rep {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hc1 : SetPropCond1 hV (semGraphRel hV φ))
    {g₂ : V} (hg₂ : IsGraphSimExt hV (semGraphRel hV φ) g₂)
    {z w : classDom V (scottQuotDomF.{u} φ)} (hw : w = scottQuotClass hV φ hreg hg₂) :
    (scottQuotMemF φ).Realize Empty.elim ![z.1, w.1] ↔
      ∃ (c : V) (hc : c ∈ₛ graphChildren hV g₂ (graphPoint hV g₂)),
        z = scottQuotClass hV φ hreg
          (isGraphSimExt_descSubgraph hV hg₂ ((setMem_graphChildren_iff hV).mp hc).1) := by
  rw [realize_scottQuotMemF hV]
  constructor
  · rintro ⟨g₁, hg₁_z, g₂', hg₂'_w, c', hc', hφ⟩
    obtain ⟨hg₁, hz_eq⟩ := scottQuotClass_of_mem hV φ hreg hg₁_z
    rw [hw] at hg₂'_w
    have hm₂ := (mem_scottQuotClass_iff hV φ hreg hg₂ g₂').mp hg₂'_w
    have hiso₂ : IsGraphIso hV g₂' g₂ :=
      by_contra fun hn ↦ (setPropCond1_iff hV).mp hc1 g₂' g₂ hm₂.2.1 hg₂ hn hm₂.2.2.1
    obtain ⟨c, hc, hiso_c⟩ := ((isBisimGraphRel_isGraphIso hV).2 _ _ hiso₂).1 c' hc'
    have hsim_sub : semGraphRel hV φ g₁ (descSubgraph hV g₂ c) :=
      hreg.trans hφ (hreg.of_isGraphIso hiso_c)
    refine ⟨c, hc, hz_eq.trans ((scottQuotClass_eq_iff hV φ hreg hg₁
      (isGraphSimExt_descSubgraph hV hg₂ ((setMem_graphChildren_iff hV).mp hc).1)).mpr
        hsim_sub)⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨g₂', hg₂', hg₂'_w, hw'⟩ := scottQuotDom_exists_rep hV φ hreg w
    have hiso₂ : IsGraphIso hV g₂ g₂' :=
      (scottQuotClass_inj_of_cond1 hV φ hreg hc1 hg₂ hg₂').mp (hw.symm.trans hw')
    obtain ⟨c', hc', hiso_c⟩ := ((isBisimGraphRel_isGraphIso hV).2 _ _ hiso₂).1 c hc
    let hsub := isGraphSimExt_descSubgraph hV hg₂ ((setMem_graphChildren_iff hV).mp hc).1
    obtain ⟨g₁, _, hg₁_mem, _⟩ := scottQuotDom_exists_rep hV φ hreg (scottQuotClass hV φ hreg hsub)
    have hsim₁ := ((mem_scottQuotClass_iff hV φ hreg hsub g₁).mp hg₁_mem).2.2.1
    exact ⟨g₁, hg₁_mem, g₂', hg₂'_w, c', hc', hreg.trans hsim₁ (hreg.of_isGraphIso hiso_c)⟩

private lemma omegaSet_mem_of_succ_mem_succ {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {k n : V} (hn : n ∈ₛ omegaSet hV)
    (hsk : succSet hV k ∈ₛ succSet hV n) : k ∈ₛ n := by
  rcases (setMem_succSet_iff hV).mp hsk with hlt | heq
  · exact (mem_omegaSet_isTransitiveSet hV hn).mem_trans hlt
      ((setMem_succSet_iff hV).mpr (Or.inr rfl))
  · exact heq ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl)

private lemma reachable_child_of_nonroot {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {h u : V} (hh : IsAPG hV h) (hu : u ∈ₛ graphVert hV h)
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
        ((FODefOn.of_formula (BoundedFormula.reachableInGraphB (0 : Fin 8) 7 6)).congr
          fun _ ↦ BoundedFormula.realize_reachableInGraphB hV 0 7 6 _ _)).ex))).ex)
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

private lemma isGraphIso_of_hasParent_approxIso {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {g₁ g₂ : V}
    (hg₁ : IsAPG hV g₁) (hp₁ : HasParent hV g₁ (graphPoint hV g₁))
    (hext₂ : IsGraphExt hV g₂) (hisoext₂ : IsGraphIsoExt hV g₂)
    (hfwd : ∀ a : V, a ∈ₛ graphChildren hV g₁ (graphPoint hV g₁) →
      ∃ b : V, b ∈ₛ graphChildren hV g₂ (graphPoint hV g₂) ∧
        IsGraphIso hV (descSubgraph hV g₁ a) (descSubgraph hV g₂ b))
    (hbwd : ∀ b : V, b ∈ₛ graphChildren hV g₂ (graphPoint hV g₂) →
      ∃ a : V, a ∈ₛ graphChildren hV g₁ (graphPoint hV g₁) ∧
        IsGraphIso hV (descSubgraph hV g₁ a) (descSubgraph hV g₂ b)) :
    IsGraphIso hV g₁ g₂ := by
  have hg₂ := hext₂.1
  obtain ⟨q, hq_v, hiso_q⟩ :
      ∃ q : V, q ∈ₛ graphVert hV g₂ ∧ IsGraphIso hV g₁ (descSubgraph hV g₂ q) := by
    obtain ⟨u, hu, hed⟩ := (hasParent_iff hV).mp hp₁
    by_cases hup : u = graphPoint hV g₁
    · obtain ⟨q, hq, hiso⟩ := hfwd (graphPoint hV g₁)
        ((setMem_graphChildren_iff hV).mpr ⟨hg₁.point_mem, hup ▸ hed⟩)
      rw [descSubgraph_point hV hg₁] at hiso
      exact ⟨q, ((setMem_graphChildren_iff hV).mp hq).1, hiso⟩
    · obtain ⟨c₁, hc₁, huc₁⟩ := reachable_child_of_nonroot hV hg₁ hu hup
      have hc₁_v := ((setMem_graphChildren_iff hV).mp hc₁).1
      have hp_c₁ : graphPoint hV g₁ ∈ₛ graphVert hV (descSubgraph hV g₁ c₁) :=
        (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hg₁.point_mem, reachableInGraph_step hV
          ((setMem_graphVert_descSubgraph_iff hV).mp huc₁).2 hg₁.point_mem hed⟩
      obtain ⟨c₂, hc₂, _, _, k, hk⟩ := hfwd c₁ hc₁
      have hc₂_v := ((setMem_graphChildren_iff hV).mp hc₂).1
      have hqc₂ := (fnApp_mem_of_isMapInto hV hk.1.isMapInto hp_c₁).2
      have hiso := isGraphIso_descSubgraph hV
        (isAPG_descSubgraph hV hg₁.isDirectedGraph hc₁_v)
        (isAPG_descSubgraph hV hg₂.isDirectedGraph hc₂_v) hk hp_c₁
      rw [descSubgraph_descSubgraph hV hg₁.isDirectedGraph hc₁_v hp_c₁,
        descSubgraph_point hV hg₁,
        descSubgraph_descSubgraph hV hg₂.isDirectedGraph hc₂_v hqc₂] at hiso
      exact ⟨fnApp hV k (graphPoint hV g₁),
        ((setMem_graphVert_descSubgraph_iff hV).mp hqc₂).1, hiso⟩
  have hq_sub : q ∈ₛ graphVert hV (descSubgraph hV g₂ q) :=
    (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hq_v, reachableInGraph_self hV hq_v⟩
  have hch_eq : graphChildren hV g₂ q = graphChildren hV g₂ (graphPoint hV g₂) := by
    refine ext_of_model hV fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hz' : z ∈ₛ graphChildren hV (descSubgraph hV g₂ q)
          (graphPoint hV (descSubgraph hV g₂ q)) := by
        rwa [graphPoint_descSubgraph, graphChildren_descSubgraph hV hq_sub]
      obtain ⟨a, ha, hiso_za⟩ := ((isBisimGraphRel_isGraphIso hV).2 _ _
        (isGraphIso_symm hV hiso_q)).1 z hz'
      obtain ⟨b, hb, hiso_ab⟩ := hfwd a ha
      have hz_sub := ((setMem_graphChildren_iff hV).mp hz').1
      have hz_v := ((setMem_graphVert_descSubgraph_iff hV).mp hz_sub).1
      have hb_v := ((setMem_graphChildren_iff hV).mp hb).1
      rw [descSubgraph_descSubgraph hV hg₂.isDirectedGraph hq_v hz_sub] at hiso_za
      rwa [hisoext₂.2 z b hz_v hb_v (isGraphIso_trans hV hiso_za hiso_ab)]
    · obtain ⟨a, ha, hiso_az⟩ := hbwd z hz
      obtain ⟨b, hb, hiso_ab⟩ := ((isBisimGraphRel_isGraphIso hV).2 _ _ hiso_q).1 a ha
      have hb_sub := ((setMem_graphChildren_iff hV).mp hb).1
      have hb_v := ((setMem_graphVert_descSubgraph_iff hV).mp hb_sub).1
      have hz_v := ((setMem_graphChildren_iff hV).mp hz).1
      rw [descSubgraph_descSubgraph hV hg₂.isDirectedGraph hq_v hb_sub] at hiso_ab
      rw [hisoext₂.2 z b hz_v hb_v
        (isGraphIso_trans hV (isGraphIso_symm hV hiso_az) hiso_ab)]
      rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV hq_sub] at hb
      exact hb
  have hqp : q = graphPoint hV g₂ := hext₂.2 q (graphPoint hV g₂) hq_v hg₂.point_mem hch_eq
  rwa [hqp, descSubgraph_point hV hg₂] at hiso_q

/-- Two `IsGraphExt` + `IsGraphIsoExt` APGs whose root-child descendant subgraphs agree up to
graph isomorphism are themselves isomorphic. -/
theorem isGraphIso_of_simExt_approxIso {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {g₁ g₂ : V}
    (hext₁ : IsGraphExt hV g₁) (hisoext₁ : IsGraphIsoExt hV g₁)
    (hext₂ : IsGraphExt hV g₂) (hisoext₂ : IsGraphIsoExt hV g₂)
    (hfwd : ∀ a : V, a ∈ₛ graphChildren hV g₁ (graphPoint hV g₁) →
      ∃ b : V, b ∈ₛ graphChildren hV g₂ (graphPoint hV g₂) ∧
        IsGraphIso hV (descSubgraph hV g₁ a) (descSubgraph hV g₂ b))
    (hbwd : ∀ b : V, b ∈ₛ graphChildren hV g₂ (graphPoint hV g₂) →
      ∃ a : V, a ∈ₛ graphChildren hV g₁ (graphPoint hV g₁) ∧
        IsGraphIso hV (descSubgraph hV g₁ a) (descSubgraph hV g₂ b)) :
    IsGraphIso hV g₁ g₂ := by
  by_cases hp₁ : HasParent hV g₁ (graphPoint hV g₁)
  · exact isGraphIso_of_hasParent_approxIso hV hext₁.1 hp₁ hext₂ hisoext₂ hfwd hbwd
  · by_cases hp₂ : HasParent hV g₂ (graphPoint hV g₂)
    · exact isGraphIso_symm hV (isGraphIso_of_hasParent_approxIso hV hext₂.1 hp₂ hext₁ hisoext₁
        (fun b hb ↦ let ⟨a, ha, hi⟩ := hbwd b hb; ⟨a, ha, isGraphIso_symm hV hi⟩)
        (fun a ha ↦ let ⟨b, hb, hi⟩ := hfwd a ha; ⟨b, hb, isGraphIso_symm hV hi⟩))
    · have hq₁ : IsQuasiSimExt hV (IsGraphIso hV) g₁ :=
        ⟨hisoext₁.1, fun a₁ a₂ ha₁ _ ha₂ _ hi ↦ hisoext₁.2 a₁ a₂ ha₁ ha₂ hi⟩
      have hq₂ : IsQuasiSimExt hV (IsGraphIso hV) g₂ :=
        ⟨hisoext₂.1, fun a₁ a₂ ha₁ _ ha₂ _ hi ↦ hisoext₂.2 a₁ a₂ ha₁ ha₂ hi⟩
      exact isGraphIso_of_hasParentlessPoint_approxIso hV
        ((hasParentlessPoint_iff hV).mpr hp₁) ((hasParentlessPoint_iff hV).mpr hp₂)
        hq₁ hq₂ hfwd hbwd

private noncomputable def scottDescImage {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2) (g A : V) : V :=
  let P : (Fin 3 → V) → Prop := fun xs ↦
    ∃ d : V, d = descSubgraph hV (xs 0) (xs 1) ∧ IsScottSimClass hV (semGraphRel hV φ) d (xs 2)
  have hP : FODefOn V P :=
    (((UniformFODef.eq_descSubgraph 3 0 1).foDefOn V hV).and
      (foDefOn_isScottSimClass_at hV φ 3 2)).ex.congr fun _ ↦ Iff.rfl
  FODefOn.imageSet hV hP ![g] A fun _ _ _ _ ⟨_, hd₁, hs₁⟩ ⟨_, hd₂, hs₂⟩ ↦
    isScottSimClass_uniq hV hs₁ ((hd₁.trans hd₂.symm) ▸ hs₂)

private lemma mem_scottDescImage_iff {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    {g A : V} (hg : IsGraphSimExt hV (semGraphRel hV φ) g)
    (hA : ∀ a : V, a ∈ₛ A → a ∈ₛ graphVert hV g) (S : V) :
    S ∈ₛ scottDescImage hV φ g A ↔
      ∃ (a : V) (ha : a ∈ₛ A),
        S = (scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg (hA a ha))).1 := by
  dsimp only [scottDescImage]
  rw [FODefOn.setMem_imageSet_iff]
  exact ⟨fun ⟨a, ha, _, rfl, hs⟩ ↦ ⟨a, ha,
      isScottSimClass_uniq hV hs (isScottSimClass_scottQuotClass hV φ hreg _)⟩,
    fun ⟨a, ha, hS⟩ ↦ ⟨a, ha, _, rfl, hS ▸ isScottSimClass_scottQuotClass hV φ hreg _⟩⟩

/-- The Scott quotient class `(scottQuotDomF.{u} φ, scottQuotMemF φ)` satisfies Rieger's three
class-model conditions whenever `semGraphRel hV φ` is regular and has the set property. -/
theorem scottQuot_isRiegerClass {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hsp : HasSetProperty hV (semGraphRel hV φ)) :
    IsRiegerClass V (scottQuotDomF.{u} φ) (scottQuotMemF φ) := by
  have hc1 : SetPropCond1 hV (semGraphRel hV φ) :=
    ((hasSetProperty_iff_condIII hV hreg).mp hsp).1
  rw [isRiegerClass_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x y hmem
    obtain ⟨g₁, hg₁, _, rfl⟩ := scottQuotDom_exists_rep hV φ hreg x
    obtain ⟨g₂, hg₂, _, rfl⟩ := scottQuotDom_exists_rep hV φ hreg y
    refine (scottQuotClass_inj_of_cond1 hV φ hreg hc1 hg₁ hg₂).mpr
      (isGraphIso_of_simExt_approxIso hV (hg₁.isGraphExt hreg) (hg₁.isGraphIsoExt hreg)
        (hg₂.isGraphExt hreg) (hg₂.isGraphIsoExt hreg) (fun a ha ↦ ?_) (fun b hb ↦ ?_))
    · have ha_v := ((setMem_graphChildren_iff hV).mp ha).1
      let z := scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg₁ ha_v)
      have hzx : (scottQuotMemF φ).Realize Empty.elim
          ![z.1, (scottQuotClass hV φ hreg hg₁).1] :=
        (scottQuotMem_iff_child_of_rep hV φ hreg hc1 hg₁ rfl).mpr ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hz_eq⟩ :=
        (scottQuotMem_iff_child_of_rep hV φ hreg hc1 hg₂ rfl).mp ((hmem z).mp hzx)
      exact ⟨b, hb, (scottQuotClass_inj_of_cond1 hV φ hreg hc1 _ _).mp hz_eq⟩
    · have hb_v := ((setMem_graphChildren_iff hV).mp hb).1
      let z := scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg₂ hb_v)
      have hzy : (scottQuotMemF φ).Realize Empty.elim
          ![z.1, (scottQuotClass hV φ hreg hg₂).1] :=
        (scottQuotMem_iff_child_of_rep hV φ hreg hc1 hg₂ rfl).mpr ⟨b, hb, rfl⟩
      obtain ⟨a, ha, hz_eq⟩ :=
        (scottQuotMem_iff_child_of_rep hV φ hreg hc1 hg₁ rfl).mp ((hmem z).mpr hzy)
      exact ⟨a, ha, isGraphIso_symm hV ((scottQuotClass_inj_of_cond1 hV φ hreg hc1 _ _).mp hz_eq)⟩
  · intro x
    obtain ⟨g, hg, _, rfl⟩ := scottQuotDom_exists_rep hV φ hreg x
    refine ⟨scottDescImage hV φ g (graphChildren hV g (graphPoint hV g)), fun z ↦ ?_⟩
    rw [scottQuotMem_iff_child_of_rep hV φ hreg hc1 hg rfl,
      mem_scottDescImage_iff hV φ hreg hg (fun _ ha ↦ ((setMem_graphChildren_iff hV).mp ha).1)]
    exact exists_congr fun a ↦ exists_congr fun _ ↦ Subtype.ext_iff
  · intro s hs
    have hs_ne : ∀ y : V, y ∈ₛ s → ∃ z : V, z ∈ₛ y := fun y hy ↦ by
      obtain ⟨h, hh⟩ := (realize_scottQuotDomF hV φ y).mp (hs y hy)
      exact hh.2.2.1
    obtain ⟨f, hf1, hf2, hf3⟩ := exists_choice_of_model hV s hs_ne
    let X := FODefOn.imageSet hV (FODefOn.mem_kuratowskiPair hV 0 1 2) ![f] s
      (fun w _ z₁ z₂ h1 h2 ↦ hf3 w z₁ z₂ _ _ h1 h2
        (isKuratowskiPair_kuratowskiPair hV w z₁) (isKuratowskiPair_kuratowskiPair hV w z₂))
    have hX_mem : ∀ g : V, g ∈ₛ X ↔ ∃ w : V, w ∈ₛ s ∧ kuratowskiPair hV w g ∈ₛ f := fun g ↦ by
      dsimp only [X]; rw [FODefOn.setMem_imageSet_iff]; rfl
    have hX_rep : ∀ {w g : V}, w ∈ₛ s → kuratowskiPair hV w g ∈ₛ f →
        ∃ (hw : (scottQuotDomF.{u} φ).Realize Empty.elim ![w])
          (hg : IsGraphSimExt hV (semGraphRel hV φ) g),
          g ∈ₛ w ∧ (⟨w, hw⟩ : classDom V (scottQuotDomF.{u} φ)) = scottQuotClass hV φ hreg hg := by
      intro w g _ hwf
      obtain ⟨y', hy', z', hz', st1, st2, hs', ht', hp'⟩ := hf1 _ hwf
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp
        ((isKuratowskiPair_iff_eq hV).mp ⟨st1, st2, hs', ht', hp'⟩)
      obtain ⟨hg, hw_eq⟩ := scottQuotClass_of_mem hV φ hreg (y := ⟨w, hs w hy'⟩) hz'
      exact ⟨hs w hy', hg, hz', hw_eq⟩
    have hXext : ∀ g : V, g ∈ₛ X → IsGraphSimExt hV (semGraphRel hV φ) g := fun g hgX ↦ by
      obtain ⟨w, hws, hwf⟩ := (hX_mem g).mp hgX
      exact (hX_rep hws hwf).2.1
    have hXiso : ∀ g₁ g₂ : V, g₁ ∈ₛ X → g₂ ∈ₛ X → IsGraphIso hV g₁ g₂ → g₁ = g₂ := by
      intro g₁ g₂ hg₁X hg₂X hiso
      obtain ⟨w₁, hw₁s, hw₁f⟩ := (hX_mem g₁).mp hg₁X
      obtain ⟨w₂, hw₂s, hw₂f⟩ := (hX_mem g₂).mp hg₂X
      obtain ⟨_, hg₁, _, hw₁_eq⟩ := hX_rep hw₁s hw₁f
      obtain ⟨_, hg₂, _, hw₂_eq⟩ := hX_rep hw₂s hw₂f
      have heq : w₁ = w₂ := congrArg Subtype.val
        (hw₁_eq.trans (((scottQuotClass_inj_of_cond1 hV φ hreg hc1 hg₁ hg₂).mpr hiso).trans
          hw₂_eq.symm))
      exact hf3 w₁ g₁ g₂ _ _ hw₁f (heq ▸ hw₂f)
        (isKuratowskiPair_kuratowskiPair hV w₁ g₁) (isKuratowskiPair_kuratowskiPair hV w₁ g₂)
    obtain ⟨g, hg, hfwd, hbwd⟩ := (hasSetProperty_iff hV).mp hsp X hXext hXiso
    refine ⟨scottQuotClass hV φ hreg hg, fun z ↦ ?_⟩
    rw [scottQuotMem_iff_child_of_rep hV φ hreg hc1 hg rfl]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨g₀, hg₀X, hiso_ag⟩ := hbwd a ha
      obtain ⟨w, hws, hwf⟩ := (hX_mem g₀).mp hg₀X
      obtain ⟨_, hg₀, _, hw_eq⟩ := hX_rep hws hwf
      have hz_eq := (scottQuotClass_inj_of_cond1 hV φ hreg hc1
        (isGraphSimExt_descSubgraph hV hg ((setMem_graphChildren_iff hV).mp ha).1) hg₀).mpr
        hiso_ag
      rwa [congrArg Subtype.val (hz_eq.trans hw_eq.symm)]
    · intro hzs
      obtain ⟨g₀, hg₀z, p, hpf, s', t', hs', ht', hp'⟩ := hf2 z.1 hzs
      have hp_eq : p = kuratowskiPair hV z.1 g₀ :=
        (isKuratowskiPair_iff_eq hV).mp ⟨s', t', hs', ht', hp'⟩
      have hgf : kuratowskiPair hV z.1 g₀ ∈ₛ f := hp_eq ▸ hpf
      obtain ⟨a, ha, hiso_ag⟩ := hfwd g₀ ((hX_mem g₀).mpr ⟨z.1, hzs, hgf⟩)
      obtain ⟨hg₀, hz_eq⟩ := scottQuotClass_of_mem hV φ hreg hg₀z
      exact ⟨a, ha, hz_eq.trans ((scottQuotClass_inj_of_cond1 hV φ hreg hc1 hg₀ _).mpr
        (isGraphIso_symm hV hiso_ag))⟩

/-- **Canonical embedding $\pi_G$ (`main.tex:204`)**: every `g ∈ y` (`y ∈ V_c^~`) is isomorphic
to the externalized canonical picture `extGraph hV hR (canonicalPic hM y)` inside the Scott quotient
model `M`. -/
theorem isGraphIso_rep_extGraph_canonicalPic {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hsp : HasSetProperty hV (semGraphRel hV φ))
    {y : classDom V (scottQuotDomF.{u} φ)} {g : V} (hg_mem : g ∈ₛ y.1) :
    let hR := scottQuot_isRiegerClass hV φ hreg hsp
    let _ := classSetStructure V (scottQuotDomF.{u} φ) (scottQuotMemF φ)
    let hM := hR.model_zfcMinusTheory hV
    IsGraphIso hV g (extGraph hV hR (@canonicalPic _ _ hM y)) := by
  let hR := scottQuot_isRiegerClass hV φ hreg hsp
  let _ := classSetStructure V (scottQuotDomF.{u} φ) (scottQuotMemF φ)
  let hM := hR.model_zfcMinusTheory hV
  have hc1 : SetPropCond1 hV (semGraphRel hV φ) :=
    ((hasSetProperty_iff_condIII hV hreg).mp hsp).1
  obtain ⟨hg, hy_eq⟩ := scottQuotClass_of_mem hV φ hreg hg_mem
  have hcanM := @isAPG_canonicalPic _ _ hM y
  have hcdirM := hcanM.isDirectedGraph
  let Gy := extGraph hV hR (@canonicalPic _ _ hM y)
  have hGy_apg : IsAPG hV Gy := (isAPG_extGraph_iff hV hR).mpr hcanM
  let T_trclM := @trcl _ _ hM (@singletonSet _ _ hM y)
  have htrcl_fwd : ∀ z : classDom V (scottQuotDomF.{u} φ), z ∈ₛ T_trclM →
      ∃ (a : V) (ha : a ∈ₛ graphVert hV g),
        z = scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg ha) := by
    let T := realizeClassSet hV hR (scottDescImage hV φ g (graphVert hV g))
    have hT_mem : ∀ z : classDom V (scottQuotDomF.{u} φ), z ∈ₛ T ↔
        ∃ (a : V) (ha : a ∈ₛ graphVert hV g),
          z = scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg ha) := fun z ↦ by
      rw [classDom_setMem_iff, mem_realizeClassSet_iff,
        mem_scottDescImage_iff hV φ hreg hg (fun _ ha ↦ ha)]
      exact exists_congr fun _ ↦ exists_congr fun _ ↦ Subtype.ext_iff.symm
    have hT_sub : ∀ z : classDom V (scottQuotDomF.{u} φ),
        z ∈ₛ (@singletonSet _ _ hM y) → z ∈ₛ T := fun z hz ↦ by
      rw [(setMem_singletonSet_iff hM).mp hz]
      refine (hT_mem y).mpr ⟨graphPoint hV g, hg.isAPG.point_mem, hy_eq.trans ?_⟩
      congr 1; exact (descSubgraph_point hV hg.isAPG).symm
    have hT_trans : @IsTransitiveSet _ _ T := (@isTransitiveSet_iff _ _ T).mpr fun w hw z hzw ↦ by
      obtain ⟨a, ha, rfl⟩ := (hT_mem w).mp hw
      have hzw' : (scottQuotMemF φ).Realize Empty.elim ![z.1, (scottQuotClass hV φ hreg
          (isGraphSimExt_descSubgraph hV hg ha)).1] := classDom_setMem_iff.mp hzw
      obtain ⟨c, hc, rfl⟩ := (scottQuotMem_iff_child_of_rep hV φ hreg hc1 _ rfl).mp hzw'
      have hc_sub := ((setMem_graphChildren_iff hV).mp hc).1
      have hc_v := ((setMem_graphVert_descSubgraph_iff hV).mp hc_sub).1
      refine (hT_mem _).mpr ⟨c, hc_v, ?_⟩
      congr 1; exact descSubgraph_descSubgraph hV hg.isAPG.isDirectedGraph ha hc_sub
    exact fun z hz ↦ (hT_mem z).mp (trcl_min_of_isTransitiveSet hM hT_trans hT_sub z hz)
  have htrcl_bwd : ∀ {a : V} (ha : a ∈ₛ graphVert hV g),
      scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg ha) ∈ₛ T_trclM := by
    intro a ha
    obtain ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩ := hg.isAPG.reachable ha
    let Tc := classChildren hV hR T_trclM
    have hTc_iff : ∀ {z : classDom V (scottQuotDomF.{u} φ)}, z ∈ₛ T_trclM ↔ z.1 ∈ₛ Tc :=
      fun {z} ↦ classDom_setMem_iff.trans (val_setMem_classChildren_iff hV hR).symm
    let ps : Fin 4 → V := ![g, succSet hV n, v, Tc]
    let P : (Fin 5 → V) → Prop := fun xs ↦
      xs 4 ∈ₛ xs 1 → ∃ yk Sk d : V, kuratowskiPair hV (xs 4) yk ∈ₛ xs 2 ∧
        yk ∈ₛ graphVert hV (xs 0) ∧ d = descSubgraph hV (xs 0) yk ∧
        IsScottSimClass hV (semGraphRel hV φ) d Sk ∧ Sk ∈ₛ xs 3
    have hP_def : FODefOn V P :=
      (FODefOn.of_mem (4 : Fin 5) 1).imp (((FODefOn.mem_kuratowskiPair hV (2 : Fin 8) 4 5).and
        ((FODefOn.letUnique₁ (fun ys : Fin 8 → V ↦ graphVert hV (ys 0))
            ((UniformFODef.eq_graphVert (Fin.last 8) (0 : Fin 9)).foDefOn V hV)
            (FODefOn.of_mem (5 : Fin 9) (Fin.last 8))).and
          (((UniformFODef.eq_descSubgraph (7 : Fin 8) 0 5).foDefOn V hV).and
            ((foDefOn_isScottSimClass_at hV φ (7 : Fin 8) 6).and
              (FODefOn.of_mem (6 : Fin 8) 3))))).ex.ex.ex)
    have h0 : P (Fin.snoc ps (emptySet hV)) := fun _ ↦ by
      refine ⟨graphPoint hV g, y.1, g, hv0 ▸ (fnApp_mem_of_isMapInto hV hvMap
          (omegaSet_zero_mem_succ hV hn)).1, hg.isAPG.point_mem,
        (descSubgraph_point hV hg.isAPG).symm,
        hy_eq ▸ isScottSimClass_scottQuotClass hV φ hreg hg, ?_⟩
      exact hTc_iff.mp (subset_trcl hM _ y ((setMem_singletonSet_iff hM).mpr rfl))
    have hstep : ∀ k : V, k ∈ₛ omegaSet hV →
        P (Fin.snoc ps k) → P (Fin.snoc ps (succSet hV k)) := by
      intro k _ ih hsk_in
      have hkn : k ∈ₛ n := omegaSet_mem_of_succ_mem_succ hV hn hsk_in
      obtain ⟨yk, Sk, d, hky, hyk_v, hd, hSk, hSk_Tc⟩ :=
        ih ((setMem_succSet_iff hV).mpr (Or.inl hkn))
      have hd' : d = descSubgraph hV g yk := hd; subst hd'
      have hyk_v' : yk ∈ₛ graphVert hV g := hyk_v
      have hyk_eq : yk = fnApp hV v k :=
        (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hky).symm
      have hSk_dom : (scottQuotDomF.{u} φ).Realize Empty.elim ![Sk] :=
        (realize_scottQuotDomF hV φ Sk).mpr ⟨_, hSk⟩
      have hSk_eq : (⟨Sk, hSk_dom⟩ : classDom V (scottQuotDomF.{u} φ)) =
          scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg hyk_v') :=
        Subtype.ext (isScottSimClass_uniq hV hSk (isScottSimClass_scottQuotClass hV φ hreg _))
      have hSk_trcl : (⟨Sk, hSk_dom⟩ : classDom V (scottQuotDomF.{u} φ)) ∈ₛ T_trclM :=
        hTc_iff.mpr hSk_Tc
      have hsk_mem := fnApp_mem_of_isMapInto hV hvMap hsk_in
      let ysk := fnApp hV v (succSet hV k)
      have hyk_sub : yk ∈ₛ graphVert hV (descSubgraph hV g yk) :=
        (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hyk_v', reachableInGraph_self hV hyk_v'⟩
      have hysk_ch : ysk ∈ₛ graphChildren hV (descSubgraph hV g yk)
          (graphPoint hV (descSubgraph hV g yk)) := by
        rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV hyk_sub,
          setMem_graphChildren_iff]
        exact ⟨hsk_mem.2, hyk_eq ▸ hvEdge k hkn⟩
      let SskM := scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg hsk_mem.2)
      have hSsk_in_Sk : SskM ∈ₛ (⟨Sk, hSk_dom⟩ : classDom V (scottQuotDomF.{u} φ)) := by
        have hysk_sub := ((setMem_graphChildren_iff hV).mp hysk_ch).1
        rw [classDom_setMem_iff, scottQuotMem_iff_child_of_rep hV φ hreg hc1 _ hSk_eq]
        refine ⟨ysk, hysk_ch, (scottQuotClass_eq_iff hV φ hreg _ _).mpr ?_⟩
        rw [descSubgraph_descSubgraph hV hg.isAPG.isDirectedGraph hyk_v' hysk_sub]
        exact hreg.refl (isAPG_descSubgraph hV hg.isAPG.isDirectedGraph hsk_mem.2)
      have hSsk_trcl : SskM ∈ₛ T_trclM :=
        (isTransitiveSet_trcl hM (@singletonSet _ _ hM y)).mem_trans hSk_trcl hSsk_in_Sk
      exact ⟨ysk, SskM.1, descSubgraph hV g ysk, hsk_mem.1, hsk_mem.2, rfl,
        isScottSimClass_scottQuotClass hV φ hreg _, hTc_iff.mp hSsk_trcl⟩
    obtain ⟨yn, Sn, d, hny, hyn_v, hd, hSn, hSn_Tc⟩ :=
      omegaSet_induction hV hP_def ps h0 hstep n hn ((setMem_succSet_iff hV).mpr (Or.inr rfl))
    have hyn_eq : yn = a := (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hny).symm.trans hvn
    subst hyn_eq; have hd' : d = descSubgraph hV g yn := hd; subst hd'
    have hSn_dom : (scottQuotDomF.{u} φ).Realize Empty.elim ![Sn] :=
      (realize_scottQuotDomF hV φ Sn).mpr ⟨_, hSn⟩
    have hSn_eq : (⟨Sn, hSn_dom⟩ : classDom V (scottQuotDomF.{u} φ)) =
        scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg hyn_v) :=
      Subtype.ext (isScottSimClass_uniq hV hSn (isScottSimClass_scottQuotClass hV φ hreg _))
    exact hSn_eq ▸ hTc_iff.mpr hSn_Tc
  let P_f : (Fin 3 → V) → Prop := fun xs ↦ ∃ d S : V,
    d = descSubgraph hV (xs 0) (xs 1) ∧ IsScottSimClass hV (semGraphRel hV φ) d S ∧
      xs 2 = kuratowskiPair hV (xs 1) S
  have hPf_def : FODefOn V P_f :=
    (((UniformFODef.eq_descSubgraph 3 0 1).foDefOn V hV).and
      ((foDefOn_isScottSimClass_at hV φ 3 4).and
        (FODefOn.eq_kuratowskiPair hV 2 1 4))).ex.ex.congr fun _ ↦ Iff.rfl
  let f := FODefOn.imageSet hV hPf_def ![g] (graphVert hV g)
    fun a _ _ _ ⟨_, _, hd₁, hs₁, hp₁⟩ ⟨_, _, hd₂, hs₂, hp₂⟩ ↦
      hp₁.trans ((congrArg (kuratowskiPair hV a)
        (isScottSimClass_uniq hV hs₁ ((hd₁.trans hd₂.symm) ▸ hs₂))).trans hp₂.symm)
  have hf_mem : ∀ a S : V, kuratowskiPair hV a S ∈ₛ f ↔
      ∃ ha : a ∈ₛ graphVert hV g,
        S = (scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg ha)).1 := fun a S ↦ by
    dsimp only [f]; rw [FODefOn.setMem_imageSet_iff]
    constructor
    · rintro ⟨a', ha', d, S', hd, hs, hp⟩
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp hp
      have hd' : d = descSubgraph hV g a := hd; subst hd'
      exact ⟨ha', isScottSimClass_uniq hV hs (isScottSimClass_scottQuotClass hV φ hreg _)⟩
    · rintro ⟨ha, rfl⟩
      exact ⟨a, ha, descSubgraph hV g a, _, rfl, isScottSimClass_scottQuotClass hV φ hreg _, rfl⟩
  have hvert_Gy : ∀ w : V, w ∈ₛ graphVert hV Gy ↔
      ∃ (a : V) (ha : a ∈ₛ graphVert hV g),
        w = (scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg ha)).1 := fun w ↦ by
    dsimp only [Gy]
    rw [setMem_graphVert_extGraph_iff hV hR hcdirM, graphVert_canonicalPic hM]
    constructor
    · rintro ⟨hw, hm⟩
      obtain ⟨a, ha, heq⟩ := htrcl_fwd ⟨w, hw⟩ hm
      exact ⟨a, ha, congrArg Subtype.val heq⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨_, htrcl_bwd ha⟩
  have hf_map : IsMapInto hV f (graphVert hV g) (graphVert hV Gy) := by
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
    · dsimp only [f] at hp
      obtain ⟨a, ha, d, S, hd, hs, hp_eq⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hp
      have hd' : d = descSubgraph hV g a := hd; subst hd'
      have hp' : p = kuratowskiPair hV a S := hp_eq
      have hS_eq := isScottSimClass_uniq hV hs
        (isScottSimClass_scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg ha))
      exact ⟨a, S, ha, (hvert_Gy S).mpr ⟨a, ha, hS_eq⟩, hp'⟩
    · refine ⟨_, (hf_mem a _).mpr ⟨ha, rfl⟩, fun S hS ↦ ((hf_mem a S).mp hS).2⟩
  have hf_app : ∀ {a : V} (ha : a ∈ₛ graphVert hV g),
      fnApp hV f a = (scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg ha)).1 :=
    fun ha ↦ fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) ((hf_mem _ _).mpr ⟨ha, rfl⟩)
  have hf_bij : IsBijInto hV f (graphVert hV g) (graphVert hV Gy) :=
    (isBijInto_iff_fnApp hV).mpr ⟨hf_map, fun a₁ a₂ ha₁ ha₂ heq ↦ by
      rw [hf_app ha₁, hf_app ha₂] at heq
      exact hg.2 a₁ a₂ ha₁ ha₂ (hreg.of_isGraphIso
        ((scottQuotClass_inj_of_cond1 hV φ hreg hc1 _ _).mp (Subtype.ext heq))),
      fun w hw ↦ let ⟨a, ha, heq⟩ := (hvert_Gy w).mp hw; ⟨a, ha, heq ▸ hf_app ha⟩⟩
  refine ⟨hg.isAPG, hGy_apg, f, hf_bij, ?_, fun a b ha hb ↦ ?_⟩
  · rw [hf_app hg.isAPG.point_mem]
    rw [graphPoint_extGraph hV hR hcdirM, graphPoint_canonicalPic hM]
    refine congrArg Subtype.val ((scottQuotClass_eq_iff hV φ hreg _ _).mpr ?_ |>.trans hy_eq.symm)
    rw [descSubgraph_point hV hg.isAPG]
    exact hreg.refl hg.isAPG
  · rw [hf_app ha, hf_app hb]
    rw [kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hcdirM
        (a := scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg ha))
        (b := scottQuotClass hV φ hreg (isGraphSimExt_descSubgraph hV hg hb)),
      kuratowskiPair_mem_graphEdge_canonicalPic_iff hM,
      and_iff_right (htrcl_bwd hb), and_iff_right (htrcl_bwd ha), classDom_setMem_iff,
      scottQuotMem_iff_child_of_rep hV φ hreg hc1 _ rfl]
    have ha_sub : a ∈ₛ graphVert hV (descSubgraph hV g a) :=
      (setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha, reachableInGraph_self hV ha⟩
    refine ⟨fun hed ↦ ?_, fun ⟨c, hc, heq⟩ ↦ ?_⟩
    · have hb_ch : b ∈ₛ graphChildren hV (descSubgraph hV g a)
          (graphPoint hV (descSubgraph hV g a)) := by
        rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha_sub,
          setMem_graphChildren_iff]
        exact ⟨hb, hed⟩
      have hb_sub := ((setMem_graphChildren_iff hV).mp hb_ch).1
      refine ⟨b, hb_ch, (scottQuotClass_eq_iff hV φ hreg _ _).mpr ?_⟩
      rw [descSubgraph_descSubgraph hV hg.isAPG.isDirectedGraph ha hb_sub]
      exact hreg.refl (isAPG_descSubgraph hV hg.isAPG.isDirectedGraph hb)
    · have hc_sub := ((setMem_graphChildren_iff hV).mp hc).1
      rw [graphPoint_descSubgraph, graphChildren_descSubgraph hV ha_sub,
        setMem_graphChildren_iff] at hc
      have hsim : semGraphRel hV φ (descSubgraph hV g b)
          (descSubgraph hV (descSubgraph hV g a) c) :=
        (scottQuotClass_eq_iff hV φ hreg _ _).mp heq
      rw [descSubgraph_descSubgraph hV hg.isAPG.isDirectedGraph ha hc_sub] at hsim
      rw [hg.2 b c hb hc.1 hsim]
      exact hc.2

/-- **Property `(i)` (`main.tex:209`)**: every descendant subgraph of
`extGraph hV hR (canonicalPic hM y)` is `sim`-extensional. -/
theorem scottQuot_prop_i {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hsp : HasSetProperty hV (semGraphRel hV φ))
    (y : classDom V (scottQuotDomF.{u} φ)) :
    let hR := scottQuot_isRiegerClass hV φ hreg hsp
    let _ := classSetStructure V (scottQuotDomF.{u} φ) (scottQuotMemF φ)
    let hM := hR.model_zfcMinusTheory hV
    IsGraphSimExt hV (semGraphRel hV φ) (extGraph hV hR (@canonicalPic _ _ hM y)) ∧
      ∀ a : V, a ∈ₛ graphVert hV (extGraph hV hR (@canonicalPic _ _ hM y)) →
        IsGraphSimExt hV (semGraphRel hV φ)
          (descSubgraph hV (extGraph hV hR (@canonicalPic _ _ hM y)) a) := by
  let hR := scottQuot_isRiegerClass hV φ hreg hsp
  let _ := classSetStructure V (scottQuotDomF.{u} φ) (scottQuotMemF φ)
  let hM := hR.model_zfcMinusTheory hV
  obtain ⟨g, hg, hg_mem, _⟩ := scottQuotDom_exists_rep hV φ hreg y
  have hext : IsGraphSimExt hV (semGraphRel hV φ) (extGraph hV hR (@canonicalPic _ _ hM y)) :=
    isGraphSimExt_of_isGraphIso hV hreg
      (isGraphIso_symm hV (isGraphIso_rep_extGraph_canonicalPic hV φ hreg hsp hg_mem)) hg
  exact ⟨hext, fun _ ha ↦ isGraphSimExt_descSubgraph hV hext ha⟩

/-- **Property `(ii)` (`main.tex:210`)**: every `sim`-extensional APG `g` is isomorphic to
`extGraph hV hR (canonicalPic hM (scottQuotClass hV φ hreg hg))`. -/
theorem scottQuot_prop_ii {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hsp : HasSetProperty hV (semGraphRel hV φ)) {g : V}
    (hg : IsGraphSimExt hV (semGraphRel hV φ) g) :
    let hR := scottQuot_isRiegerClass hV φ hreg hsp
    let _ := classSetStructure V (scottQuotDomF.{u} φ) (scottQuotMemF φ)
    let hM := hR.model_zfcMinusTheory hV
    IsGraphIso hV g (extGraph hV hR (@canonicalPic _ _ hM (scottQuotClass hV φ hreg hg))) := by
  have hc1 : SetPropCond1 hV (semGraphRel hV φ) :=
    ((hasSetProperty_iff_condIII hV hreg).mp hsp).1
  obtain ⟨g', hg', hg'_mem, hy_eq⟩ :=
    scottQuotDom_exists_rep hV φ hreg (scottQuotClass hV φ hreg hg)
  have hiso₁ := (scottQuotClass_inj_of_cond1 hV φ hreg hc1 hg hg').mp hy_eq
  exact isGraphIso_trans hV hiso₁ (isGraphIso_rep_extGraph_canonicalPic hV φ hreg hsp hg'_mem)

/-- **Property `(iii)` (`main.tex:211`)**: every internal set `s` of elements of `V_c^~` is
realized as the `←`-children of some element `x ∈ V_c^~`. -/
theorem scottQuot_prop_iii {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hsp : HasSetProperty hV (semGraphRel hV φ)) (s : V)
    (hs : ∀ w : V, w ∈ₛ s → (scottQuotDomF.{u} φ).Realize Empty.elim ![w]) :
    let _ := classSetStructure V (scottQuotDomF.{u} φ) (scottQuotMemF φ)
    ∃ x : classDom V (scottQuotDomF.{u} φ),
      ∀ z : classDom V (scottQuotDomF.{u} φ), z ∈ₛ x ↔ z.1 ∈ₛ s := by
  obtain ⟨x, hx⟩ := (scottQuot_isRiegerClass hV φ hreg hsp).realize_subset s hs
  exact ⟨x, fun z ↦ classDom_setMem_iff.trans (hx z)⟩

private lemma isGraphSimExt_extGraph_iff_of_isAbsGraphRel {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hR : IsRiegerClass V dom mem)
    {φ : Language.set.BoundedFormula Empty 2} (habs : IsAbsGraphRel hV hR φ)
    {x : classDom V dom} :
    IsGraphSimExt hV (semGraphRel hV φ) (extGraph hV hR x) ↔
      @IsGraphSimExt _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
        (fun u w ↦ @BoundedFormula.Realize _ _ (classSetStructure V dom mem) _ 2 φ
          Empty.elim ![u, w]) x := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  rw [isGraphSimExt_iff hV, @isGraphSimExt_iff _ _ hM, isAPG_extGraph_iff hV hR]
  refine and_congr_right fun hx ↦ ⟨fun hext a₁ a₂ ha₁ ha₂ hφM ↦ ?_, fun hext a₁ a₂ ha₁ ha₂ hφV ↦ ?_⟩
  · have hd₁ := isAPG_descSubgraph hM hx.isDirectedGraph ha₁
    have hd₂ := isAPG_descSubgraph hM hx.isDirectedGraph ha₂
    have hφV := (habs _ _ hd₁ hd₂).mp hφM
    rw [extGraph_descSubgraph hV hR hx.isDirectedGraph ha₁,
      extGraph_descSubgraph hV hR hx.isDirectedGraph ha₂] at hφV
    exact Subtype.ext (hext a₁.1 a₂.1
      ((val_setMem_graphVert_extGraph_iff hV hR hx.isDirectedGraph).mpr ha₁)
      ((val_setMem_graphVert_extGraph_iff hV hR hx.isDirectedGraph).mpr ha₂) hφV)
  · obtain ⟨ha₁d, ha₁M⟩ := (setMem_graphVert_extGraph_iff hV hR hx.isDirectedGraph a₁).mp ha₁
    obtain ⟨ha₂d, ha₂M⟩ := (setMem_graphVert_extGraph_iff hV hR hx.isDirectedGraph a₂).mp ha₂
    have hφV' : φ.Realize Empty.elim
        ![extGraph hV hR (descSubgraph hM x ⟨a₁, ha₁d⟩),
          extGraph hV hR (descSubgraph hM x ⟨a₂, ha₂d⟩)] := by
      rw [extGraph_descSubgraph hV hR hx.isDirectedGraph ha₁M,
        extGraph_descSubgraph hV hR hx.isDirectedGraph ha₂M]
      exact hφV
    have hd₁ := isAPG_descSubgraph hM hx.isDirectedGraph ha₁M
    have hd₂ := isAPG_descSubgraph hM hx.isDirectedGraph ha₂M
    exact congrArg Subtype.val
      (hext ⟨a₁, ha₁d⟩ ⟨a₂, ha₂d⟩ ha₁M ha₂M ((habs _ _ hd₁ hd₂).mpr hφV'))

/-- **Theorem 4 (`main.tex:285-287`, $\mathrm{ZFC}^-$ part)**: if `semGraphRel hV φ` is regular
and has the set property, then the Scott quotient class `(scottQuotDomF.{u} φ, scottQuotMemF φ)` is
a class model of `zfcMinusTheory`. -/
theorem scottQuot_model_zfcMinusTheory {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hsp : HasSetProperty hV (semGraphRel hV φ)) :
    @Theory.Model Language.set (classDom V (scottQuotDomF.{u} φ))
      (classSetStructure V (scottQuotDomF.{u} φ) (scottQuotMemF φ)) zfcMinusTheory :=
  (scottQuot_isRiegerClass hV φ hreg hsp).model_zfcMinusTheory hV

/-- **Theorem 4 (`main.tex:285-287`, $\mathrm{AFA}^\sim$ part)**: if in addition `φ` is absolute
for the Scott quotient class, then `(scottQuotDomF.{u} φ, scottQuotMemF φ)` models
`afaSimSentence φ`. -/
theorem scottQuot_model_afaSim_of_hasSetProperty {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hsp : HasSetProperty hV (semGraphRel hV φ))
    (habs : IsAbsGraphRel hV (scottQuot_isRiegerClass hV φ hreg hsp) φ) :
    @Sentence.Realize Language.set (classDom V (scottQuotDomF.{u} φ))
      (classSetStructure V (scottQuotDomF.{u} φ) (scottQuotMemF φ)) (afaSimSentence φ) := by
  let hR := scottQuot_isRiegerClass hV φ hreg hsp
  let _ := classSetStructure V (scottQuotDomF.{u} φ) (scottQuotMemF φ)
  let hM := hR.model_zfcMinusTheory hV
  rw [realize_afaSimSentence hM, isAFASim_iff]
  intro g hgM
  constructor
  · intro hexM
    obtain ⟨y, hy⟩ := (isExactPic_iff hM).mp hexM
    have hisoV := (isGraphIso_extGraph_iff hV hR).mpr hy
    have hextV := isGraphSimExt_of_isGraphIso hV hreg hisoV
      (scottQuot_prop_i hV φ hreg hsp y).1
    exact (isGraphSimExt_extGraph_iff_of_isAbsGraphRel hV hR habs).mp hextV
  · intro hextM
    have hextV := (isGraphSimExt_extGraph_iff_of_isAbsGraphRel hV hR habs).mpr hextM
    exact ⟨scottQuotClass hV φ hreg hextV,
      (isGraphIso_extGraph_iff hV hR).mp (scottQuot_prop_ii hV φ hreg hsp hextV)⟩

private lemma foDefOn_semGraphRel {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2) :
    FODefOn V (fun xs : Fin 2 → V ↦ semGraphRel hV φ (xs 0) (xs 1)) :=
  (FODefOn.of_formula φ).congr fun xs ↦ by
    rw [semGraphRel_iff]; exact iff_of_eq (congrArg (φ.Realize Empty.elim)
      (funext fun i ↦ by fin_cases i <;> rfl))

/-- **Theorem 1 (`main.tex:198-200`, $\mathrm{ZFC}^-$ part)**: if `semGraphRel hV φ` is a regular
bisimulation, then the Scott quotient class models `zfcMinusTheory`. -/
theorem scottQuot_model_zfcMinusTheory_of_bisim {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hbisim : IsBisimGraphRel hV (semGraphRel hV φ)) :
    @Theory.Model Language.set (classDom V (scottQuotDomF.{u} φ))
      (classSetStructure V (scottQuotDomF.{u} φ) (scottQuotMemF φ)) zfcMinusTheory :=
  scottQuot_model_zfcMinusTheory hV φ hreg
    (hasSetProperty_of_isBisimGraphRel hV (foDefOn_semGraphRel hV φ) hreg hbisim)

/-- **Theorem 1 (`main.tex:198-200`, $\mathrm{AFA}^\sim$ part)**: if `semGraphRel hV φ` is a
regular bisimulation and `φ` is absolute for the Scott quotient class, then the Scott quotient
class models `afaSimSentence φ`. -/
theorem scottQuot_model_afaSim_of_bisim {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hbisim : IsBisimGraphRel hV (semGraphRel hV φ))
    (habs : IsAbsGraphRel hV (scottQuot_isRiegerClass hV φ hreg
      (hasSetProperty_of_isBisimGraphRel hV ((FODefOn.of_formula φ).congr fun xs ↦ by
        rw [semGraphRel_iff]
        exact iff_of_eq (congrArg (φ.Realize Empty.elim)
          (funext fun i ↦ by fin_cases i <;> rfl))) hreg hbisim)) φ) :
    @Sentence.Realize Language.set (classDom V (scottQuotDomF.{u} φ))
      (classSetStructure V (scottQuotDomF.{u} φ) (scottQuotMemF φ)) (afaSimSentence φ) :=
  scottQuot_model_afaSim_of_hasSetProperty hV φ hreg
    (hasSetProperty_of_isBisimGraphRel hV (foDefOn_semGraphRel hV φ) hreg hbisim) habs

end ScottQuotientModel

/-! ### 4. Finitary arithmetic corollaries (Corollary 1 and Corollary 3(1)–(2)) -/

section Corollaries

private lemma hilbertProves_of_forall_proves {T S : Language.set.Theory}
    (hS : ∀ σ ∈ S, T.HilbertProves σ) {k : ℕ} {ψ : Language.set.BoundedFormula Empty k}
    (hp : (T ∪ S).HilbertProves ψ) : T.HilbertProves ψ := by
  induction hp with
  | ax hσ => exact hσ.elim PaperLib.FirstOrder.Language.Theory.HilbertProves.ax (hS _)
  | logicAx hlog => exact .logicAx hlog
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | gen _ ih => exact .gen ih
  | weaken _ ih => exact .weaken ih

private lemma model_zfcMinus_of_union {V : Type} [Language.set.Structure V]
    {S : Language.set.Theory} (hV : V ⊨ (zfcMinusTheory ∪ S)) : V ⊨ zfcMinusTheory :=
  (Theory.model_iff zfcMinusTheory).mpr fun _ hσ ↦
    Theory.realize_sentence_of_mem (zfcMinusTheory ∪ S) (Set.mem_union_left S hσ)

private lemma realize_of_hilbertProves {V : Type} [Language.set.Structure V] [Nonempty V]
    (hV : V ⊨ zfcMinusTheory) {σ : Language.set.Sentence}
    (h : zfcMinusTheory.HilbertProves σ) : V ⊨ σ := by
  let _ := hV
  simpa only [Sentence.Realize, Formula.Realize,
    Subsingleton.elim (default : Empty → V) Empty.elim] using h.sound V default

private lemma consistent_afa_of_model {V : Type} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (φ : Language.set.BoundedFormula Empty 2)
    (hreg : IsRegularGraphRel hV (semGraphRel hV φ))
    (hsp : HasSetProperty hV (semGraphRel hV φ))
    (habs : IsAbsGraphRel hV (scottQuot_isRiegerClass hV φ hreg hsp) φ) :
    Theory.IsSyntacticallyConsistent (insert (afaSimSentence φ) zfcMinusTheory) := by
  let hR := scottQuot_isRiegerClass hV φ hreg hsp
  let _ := classSetStructure V (scottQuotDomF.{0} φ) (scottQuotMemF φ)
  let _ : Nonempty (classDom V (scottQuotDomF.{0} φ)) := hR.nonempty hV
  let _ : classDom V (scottQuotDomF.{0} φ) ⊨ zfcMinusTheory :=
    scottQuot_model_zfcMinusTheory hV φ hreg hsp
  have hM : classDom V (scottQuotDomF.{0} φ) ⊨ insert (afaSimSentence φ) zfcMinusTheory := by
    rw [Theory.model_iff]
    rintro σ (rfl | hσ)
    · exact scottQuot_model_afaSim_of_hasSetProperty hV φ hreg hsp habs
    · exact Theory.realize_sentence_of_mem zfcMinusTheory hσ
  exact PaperLib.FirstOrder.Language.Theory.IsSatisfiable.isSyntacticallyConsistent
    (@Theory.Model.isSatisfiable _ _ (classDom V (scottQuotDomF.{0} φ)) _ _ hM)

/-- **Corollary 3(2) (`main.tex:299-300`, hypothesis consistency form)**: if
$\mathrm{ZFC}^-$ together with "`φ` is regular, has the set property, and is absolute for the
Scott quotient class" is syntactically consistent, then $\mathrm{ZFC}^- + \mathrm{AFA}^\varphi$ is
syntactically consistent. -/
theorem cor3_consistent_of_consistent (φ : Language.set.BoundedFormula Empty 2)
    (hcons : Theory.IsSyntacticallyConsistent (zfcMinusTheory ∪
      {isRegularGraphRelSentence φ, hasSetPropertySentence φ, isAbsScottQuotSentence φ})) :
    Theory.IsSyntacticallyConsistent (insert (afaSimSentence φ) zfcMinusTheory) := by
  obtain ⟨V⟩ :=
    PaperLib.FirstOrder.Language.Theory.isSyntacticallyConsistent_iff_isSatisfiable.mp hcons
  have hV : (V : Type) ⊨ zfcMinusTheory := model_zfcMinus_of_union V.is_model
  have hm : ∀ {σ}, σ ∈ ({isRegularGraphRelSentence φ, hasSetPropertySentence φ,
      isAbsScottQuotSentence φ} : Language.set.Theory) → (V : Type) ⊨ σ :=
    fun hσ ↦ Theory.realize_sentence_of_mem _ (Set.mem_union_right zfcMinusTheory hσ)
  have hreg := (realize_isRegularGraphRelSentence hV φ).mp (hm (by simp))
  have hsp := (realize_hasSetPropertySentence hV φ).mp (hm (by simp))
  have habs := (realize_isAbsScottQuotSentence hV (scottQuot_isRiegerClass hV φ hreg hsp)).mp
    (hm (by simp))
  exact consistent_afa_of_model hV φ hreg hsp habs

/-- **Corollary 3(2) (`main.tex:299-300`, relative consistency form)**: if $\mathrm{ZFC}^-$
proves that `φ` is regular, has the set property, and is absolute for the Scott quotient class,
then $\mathrm{ZFC}^- + \mathrm{AFA}^\varphi$ is syntactically consistent relative to
$\mathrm{ZFC}^-$. -/
theorem cor3_rel_consistent (φ : Language.set.BoundedFormula Empty 2)
    (hreg : zfcMinusTheory.HilbertProves (isRegularGraphRelSentence φ))
    (hsp : zfcMinusTheory.HilbertProves (hasSetPropertySentence φ))
    (habs : zfcMinusTheory.HilbertProves (isAbsScottQuotSentence φ))
    (hcons : zfcMinusTheory.IsSyntacticallyConsistent) :
    Theory.IsSyntacticallyConsistent (insert (afaSimSentence φ) zfcMinusTheory) := by
  refine cor3_consistent_of_consistent φ fun hbot ↦ hcons (hilbertProves_of_forall_proves ?_ hbot)
  rintro σ (rfl | rfl | rfl)
  exacts [hreg, hsp, habs]

/-- **Corollary 3(1) (`main.tex:298`)**: if $\mathrm{ZFC}^-$ proves that `φ` is regular and does
not have the set property, then $\mathrm{ZFC}^- + \mathrm{AFA}^\varphi$ is inconsistent. -/
theorem cor3_inconsistent_of_not_hasSetProperty (φ : Language.set.BoundedFormula Empty 2)
    (hreg : zfcMinusTheory.HilbertProves (isRegularGraphRelSentence φ))
    (hnsp : zfcMinusTheory.HilbertProves (∼(hasSetPropertySentence φ))) :
    ¬ Theory.IsSyntacticallyConsistent (insert (afaSimSentence φ) zfcMinusTheory) := by
  intro hcons
  obtain ⟨V⟩ :=
    PaperLib.FirstOrder.Language.Theory.isSyntacticallyConsistent_iff_isSatisfiable.mp hcons
  have hV : (V : Type) ⊨ zfcMinusTheory := (Theory.model_iff zfcMinusTheory).mpr fun σ hσ ↦
    Theory.realize_sentence_of_mem (insert (afaSimSentence φ) zfcMinusTheory)
      (Set.mem_insert_of_mem _ hσ)
  have hafa := (realize_afaSimSentence hV φ).mp
    (Theory.realize_sentence_of_mem (insert (afaSimSentence φ) zfcMinusTheory) (Set.mem_insert _ _))
  have hregV := (realize_isRegularGraphRelSentence hV φ).mp (realize_of_hilbertProves hV hreg)
  have hspV := hasSetProperty_of_isAFASim hV hregV hafa
  have hnspV := realize_of_hilbertProves hV hnsp
  rw [Sentence.Realize, Formula.realize_not] at hnspV
  exact hnspV ((realize_hasSetPropertySentence hV φ).mpr hspV)

/-- **Corollary 1 (`main.tex:223-225`, hypothesis consistency form)**: if $\mathrm{ZFC}^-$
together with "`φ` is a regular bisimulation and is absolute for the Scott quotient class" is
syntactically consistent, then $\mathrm{ZFC}^- + \mathrm{AFA}^\varphi$ is syntactically
consistent. -/
theorem cor1_consistent_of_consistent (φ : Language.set.BoundedFormula Empty 2)
    (hcons : Theory.IsSyntacticallyConsistent (zfcMinusTheory ∪
      {isRegularGraphRelSentence φ, isBisimGraphRelSentence φ, isAbsScottQuotSentence φ})) :
    Theory.IsSyntacticallyConsistent (insert (afaSimSentence φ) zfcMinusTheory) := by
  obtain ⟨V⟩ :=
    PaperLib.FirstOrder.Language.Theory.isSyntacticallyConsistent_iff_isSatisfiable.mp hcons
  have hV : (V : Type) ⊨ zfcMinusTheory := model_zfcMinus_of_union V.is_model
  have hm : ∀ {σ}, σ ∈ ({isRegularGraphRelSentence φ, isBisimGraphRelSentence φ,
      isAbsScottQuotSentence φ} : Language.set.Theory) → (V : Type) ⊨ σ :=
    fun hσ ↦ Theory.realize_sentence_of_mem _ (Set.mem_union_right zfcMinusTheory hσ)
  have hreg := (realize_isRegularGraphRelSentence hV φ).mp (hm (by simp))
  have hbisim := (realize_isBisimGraphRelSentence hV φ).mp (hm (by simp))
  have hsp := hasSetProperty_of_isBisimGraphRel hV (foDefOn_semGraphRel hV φ) hreg hbisim
  have habs := (realize_isAbsScottQuotSentence hV (scottQuot_isRiegerClass hV φ hreg hsp)).mp
    (hm (by simp))
  exact consistent_afa_of_model hV φ hreg hsp habs

/-- **Corollary 1 (`main.tex:223-225`, relative consistency form)**: if $\mathrm{ZFC}^-$ proves
that `φ` is a regular bisimulation and is absolute for the Scott quotient class, then
$\mathrm{ZFC}^- + \mathrm{AFA}^\varphi$ is syntactically consistent relative to
$\mathrm{ZFC}^-$. -/
theorem cor1_rel_consistent (φ : Language.set.BoundedFormula Empty 2)
    (hreg : zfcMinusTheory.HilbertProves (isRegularGraphRelSentence φ))
    (hbisim : zfcMinusTheory.HilbertProves (isBisimGraphRelSentence φ))
    (habs : zfcMinusTheory.HilbertProves (isAbsScottQuotSentence φ))
    (hcons : zfcMinusTheory.IsSyntacticallyConsistent) :
    Theory.IsSyntacticallyConsistent (insert (afaSimSentence φ) zfcMinusTheory) := by
  refine cor1_consistent_of_consistent φ fun hbot ↦ hcons (hilbertProves_of_forall_proves ?_ hbot)
  rintro σ (rfl | rfl | rfl)
  exacts [hreg, hbisim, habs]

end Corollaries

end Papers.arxiv_2608_21682
