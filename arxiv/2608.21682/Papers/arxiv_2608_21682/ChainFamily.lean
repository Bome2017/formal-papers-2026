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
public import Papers.arxiv_2608_21682.ScottQuotient

/-!
# The Chain Family $\cong_{Q_n}^*$, Theorem 5, Corollary 4, and Negative Answer to Question 1

This module formalizes Section 4 (and the negative answer to Question 1 from Section 1) of
Daheng Ju, *A new kind of anti-foundation axioms* (`arXiv:2608.21682`), all under standard Lean
axioms:

1. **Definition and uniform definability of $\cong_{Q_n}^*$** (`main.tex:373`):
   `starIsoQ`, `starIsoQB`, `realize_starIsoQB`, `UniformFODef.starIsoQ`,
   `semGraphRel_starIsoQB`.
2. **Regularity and $n = 2$ bisimulation** (`main.tex:375`):
   `starIso_qNat_mem_iff`, `isRegularGraphRel_starIsoQ`, `isBisimGraphRel_starIsoQ_two`.
3. **Set property and non-bisimulation for $n \ge 3$** (`main.tex:379-388`):
   `hasSetProperty_starIsoQ`, `not_isBisimGraphRel_starIsoQ`.
4. **Absoluteness for $\mathbf{V}_c^{\cong_{Q_n}^*}$ and relative consistency**
   (`main.tex:379-380`): `isGraphIso_extGraph_qNat`, `isGraphIso_extGraph_rootExt_qNat`,
   `isAbsGraphRel_starIsoQ`, `hilbertProves_isRegularGraphRel_starIsoQ`,
   `hilbertProves_hasSetProperty_starIsoQ`, `hilbertProves_isAbsScottQuot_starIsoQ`,
   `relConsistent_afa_starIsoQ`.
5. **Theorem 5, $\neg \text{Question 1}$, Corollary 4, and $\cong_{Q_n}^*$-extensionality**
   (`main.tex:350-405`, `101-105`): `afa_starIsoQ_imp_not_afa_bisim`, `thm5_starIsoQ_of_le`,
   `thm5_starIsoQ`, `zfcMinusTheory_isSyntacticallyConsistent`, `not_question1`,
   `cor4_not_converse_cor2`, `cor4_not_converse_cor2_syntactic`,
   `isGraphSimExt_starIsoQ_iff`, `afa_starIsoQ_iff`.

## Main declarations

* `Papers.arxiv_2608_21682.starIsoQ`, `starIsoQB`, `realize_starIsoQB`
* `Papers.arxiv_2608_21682.starIso_qNat_mem_iff`, `isRegularGraphRel_starIsoQ`,
  `isBisimGraphRel_starIsoQ_two`
* `Papers.arxiv_2608_21682.hasSetProperty_starIsoQ`, `not_isBisimGraphRel_starIsoQ`
* `Papers.arxiv_2608_21682.isGraphIso_extGraph_qNat`, `isGraphIso_extGraph_rootExt_qNat`,
  `isAbsGraphRel_starIsoQ`, `relConsistent_afa_starIsoQ`
* `Papers.arxiv_2608_21682.afa_starIsoQ_imp_not_afa_bisim`, `thm5_starIsoQ_of_le`,
  `thm5_starIsoQ`, `not_question1`, `cor4_not_converse_cor2`,
  `cor4_not_converse_cor2_syntactic`, `isGraphSimExt_starIsoQ_iff`, `afa_starIsoQ_iff`

## Source correspondence

* `main.tex` (`arXiv:2608.21682`):
  * Definition of $\cong_{Q_n}^*$ (`main.tex:373`): `starIsoQ`, `starIsoQB`.
  * Regularity and $n = 2$ bisimulation (`main.tex:375`): `isRegularGraphRel_starIsoQ`,
    `isBisimGraphRel_starIsoQ_two`.
  * Set property `(III)(i)–(ii)` and absoluteness (`main.tex:379-388`):
    `hasSetProperty_starIsoQ`, `not_isBisimGraphRel_starIsoQ`, `isAbsGraphRel_starIsoQ`,
    `relConsistent_afa_starIsoQ`.
  * Theorem 5 (`main.tex:350-396`): `afa_starIsoQ_imp_not_afa_bisim`, `thm5_starIsoQ_of_le`,
    `thm5_starIsoQ`.
  * Negative answer to Question 1 (`main.tex:101-105`, `404`): `not_question1`.
  * Corollary 4 (`main.tex:398-400`): `cor4_not_converse_cor2`,
    `cor4_not_converse_cor2_syntactic`.
  * Remark on $\cong_{Q_n}^*$-extensionality (`main.tex:402`): `isGraphSimExt_starIsoQ_iff`,
    `afa_starIsoQ_iff`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2608_21682

open FirstOrder FirstOrder.Language

/-! ### 1. Definition and Uniform Definability of $\cong_{Q_n}^*$ (`main.tex:373`) -/

section ChainDef

/-- Graph relation $\cong_{Q_n}^*$ (`main.tex:373`): `g ≅* g'` or both `g, g'` lie in
`{Q_1, Q_1^*, Q_n, Q_n^*}` up to graph isomorphism. -/
def starIsoQ {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (n : ℕ) (g g' : V) : Prop :=
  IsAPG hV g ∧ IsAPG hV g' ∧
    (starIso hV g g' ∨
      ((IsGraphIso hV g (qNat hV 1) ∨ IsGraphIso hV g (rootExt hV (qNat hV 1)) ∨
          IsGraphIso hV g (qNat hV n) ∨ IsGraphIso hV g (rootExt hV (qNat hV n))) ∧
        (IsGraphIso hV g' (qNat hV 1) ∨ IsGraphIso hV g' (rootExt hV (qNat hV 1)) ∨
          IsGraphIso hV g' (qNat hV n) ∨ IsGraphIso hV g' (rootExt hV (qNat hV n)))))

@[simp]
theorem starIsoQ_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} {g g' : V} :
    starIsoQ hV n g g' ↔
      IsAPG hV g ∧ IsAPG hV g' ∧
        (starIso hV g g' ∨
          ((IsGraphIso hV g (qNat hV 1) ∨ IsGraphIso hV g (rootExt hV (qNat hV 1)) ∨
              IsGraphIso hV g (qNat hV n) ∨ IsGraphIso hV g (rootExt hV (qNat hV n))) ∧
            (IsGraphIso hV g' (qNat hV 1) ∨ IsGraphIso hV g' (rootExt hV (qNat hV 1)) ∨
              IsGraphIso hV g' (qNat hV n) ∨ IsGraphIso hV g' (rootExt hV (qNat hV n))))) :=
  Iff.rfl

private def inQSetB (n : ℕ) (g : Fin 2) : Language.set.BoundedFormula Empty 2 :=
  let isoQ1 := BoundedFormula.letExistsB (eqQNatB 1 (Fin.last 2))
    (BoundedFormula.isGraphIsoB g.castSucc (Fin.last 2))
  let isoQ1Star := BoundedFormula.letExistsB (eqQNatB 1 (Fin.last 2))
    (BoundedFormula.letExistsB (BoundedFormula.eqRootExtB (Fin.last 3) (Fin.last 2).castSucc)
      (BoundedFormula.isGraphIsoB g.castSucc.castSucc (Fin.last 3)))
  let isoQn := BoundedFormula.letExistsB (eqQNatB n (Fin.last 2))
    (BoundedFormula.isGraphIsoB g.castSucc (Fin.last 2))
  let isoQnStar := BoundedFormula.letExistsB (eqQNatB n (Fin.last 2))
    (BoundedFormula.letExistsB (BoundedFormula.eqRootExtB (Fin.last 3) (Fin.last 2).castSucc)
      (BoundedFormula.isGraphIsoB g.castSucc.castSucc (Fin.last 3)))
  isoQ1 ⊔ (isoQ1Star ⊔ (isoQn ⊔ isoQnStar))

private lemma realize_inQSetB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (n : ℕ) (g : Fin 2) (v : Empty → V) (xs : Fin 2 → V) :
    (inQSetB n g).Realize v xs ↔
      IsGraphIso hV (xs g) (qNat hV 1) ∨ IsGraphIso hV (xs g) (rootExt hV (qNat hV 1)) ∨
        IsGraphIso hV (xs g) (qNat hV n) ∨ IsGraphIso hV (xs g) (rootExt hV (qNat hV n)) := by
  simp only [inQSetB, BoundedFormula.realize_sup, BoundedFormula.realize_letExistsB,
    realize_eqQNatB hV, BoundedFormula.realize_eqRootExtB hV, BoundedFormula.realize_isGraphIsoB hV,
    Fin.snoc_last, Fin.snoc_castSucc]
  refine or_congr ⟨fun ⟨_, rfl, h⟩ ↦ h, fun h ↦ ⟨_, rfl, h⟩⟩
    (or_congr ⟨fun ⟨_, rfl, _, rfl, h⟩ ↦ h, fun h ↦ ⟨_, rfl, _, rfl, h⟩⟩
      (or_congr ⟨fun ⟨_, rfl, h⟩ ↦ h, fun h ↦ ⟨_, rfl, h⟩⟩
        ⟨fun ⟨_, rfl, _, rfl, h⟩ ↦ h, fun h ↦ ⟨_, rfl, _, rfl, h⟩⟩))

/-- Universe-free bounded formula asserting `starIsoQ hV n (xs g) (xs g')`. -/
def starIsoQB (n : ℕ) {k : ℕ} (g g' : Fin k) : Language.set.BoundedFormula Empty k :=
  BoundedFormula.plug2
    (BoundedFormula.isAPGB 0 ⊓ BoundedFormula.isAPGB 1 ⊓
      (BoundedFormula.starIsoB 0 1 ⊔ (inQSetB n 0 ⊓ inQSetB n 1)))
    g g'

@[simp]
theorem realize_starIsoQB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (n : ℕ) {k : ℕ} (g g' : Fin k) (v : Empty → V) (xs : Fin k → V) :
    (starIsoQB n g g').Realize v xs ↔ starIsoQ hV n (xs g) (xs g') := by
  simp only [starIsoQB, BoundedFormula.realize_plug2, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_isAPGB hV,
    BoundedFormula.realize_starIsoB hV, realize_inQSetB hV, Matrix.cons_val_zero,
    Matrix.cons_val_one, starIsoQ_iff, and_assoc]

theorem UniformFODef.starIsoQ (n : ℕ) {k : ℕ} (g g' : Fin k) :
    UniformFODef (fun V _ hV (xs : Fin k → V) ↦ starIsoQ hV n (xs g) (xs g')) :=
  (UniformFODef.of_formula (starIsoQB n g g')).congr
    fun _ _ hV _ ↦ realize_starIsoQB hV n g g' _ _

theorem semGraphRel_starIsoQB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (n : ℕ) : semGraphRel hV (starIsoQB n 0 1) = starIsoQ hV n := by
  funext x y
  exact propext ((semGraphRel_iff hV _).trans (realize_starIsoQB hV n 0 1 Empty.elim ![x, y]))

end ChainDef

/-! ### 2. `starIso` on $Q_m$, Regularity, and $n = 2$ Bisimulation (`main.tex:375`) -/

section RegularityAndTwo

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private lemma not_isAPG_qNat_zero : ¬ IsAPG hV (qNat hV 0) := fun hg ↦ by
  have hpt := hg.point_mem
  rw [graphVert_qNat, natEmbed_zero] at hpt
  exact not_setMem_emptySet hV _ hpt

private lemma not_isAPG_rootExt_qNat_zero : ¬ IsAPG hV (rootExt hV (qNat hV 0)) := fun hg ↦ by
  have hnp : ¬ HasParent hV (qNat hV 0) (graphPoint hV (qNat hV 0)) := by
    rw [hasParent_iff]; rintro ⟨u, hu, -⟩
    rw [graphVert_qNat, natEmbed_zero] at hu
    exact not_setMem_emptySet hV u hu
  rw [rootExt_of_not_hasParent hV hnp] at hg
  exact not_isAPG_qNat_zero hV hg

private lemma rootExt_edge_iff_of_hasParent {g a b : V}
    (hp : HasParent hV g (graphPoint hV g)) (ha : a ∈ₛ graphVert hV g) :
    kuratowskiPair hV a b ∈ₛ graphEdge hV (rootExt hV g) ↔
      kuratowskiPair hV a b ∈ₛ graphEdge hV g := by
  rw [rootExt_of_hasParent hV hp, graphEdge_mkGraph, setMem_unionSet_iff, setMem_cartProd_iff]
  refine ⟨fun h ↦ h.elim id fun ⟨x, _, hx, _, heq⟩ ↦ ?_, Or.inl⟩
  have h1 : a = freshElem hV (graphVert hV g) :=
    ((kuratowskiPair_inj hV).mp heq).1.trans ((setMem_singletonSet_iff hV).mp hx)
  exact (freshElem_not_setMem hV (graphVert hV g) (h1 ▸ ha)).elim

private lemma graphChildren_rootExt_of_mem {g a : V} (hg : IsAPG hV g)
    (hp : HasParent hV g (graphPoint hV g)) (ha : a ∈ₛ graphVert hV g) :
    graphChildren hV (rootExt hV g) a = graphChildren hV g a := by
  refine ext_of_model hV fun b ↦ ?_
  rw [setMem_graphChildren_iff, setMem_graphChildren_iff]
  constructor
  · rintro ⟨hb, hed⟩
    rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff,
      setMem_singletonSet_iff] at hb
    rcases hb with hb_g | rfl
    · exact ⟨hb_g, (rootExt_edge_iff_of_hasParent hV hp ha).mp hed⟩
    · rw [rootExt_of_hasParent hV hp, graphEdge_mkGraph, setMem_unionSet_iff,
        setMem_cartProd_iff] at hed
      rcases hed with hed | ⟨_, _, _, hy, heq⟩
      · exact (freshElem_not_setMem hV (graphVert hV g) (hg.edge_mem hed).2).elim
      · have he : freshElem hV (graphVert hV g) ∈ₛ graphVert hV g :=
          ((kuratowskiPair_inj hV).mp heq).2 ▸ ((setMem_graphChildren_iff hV).mp hy).1
        exact (freshElem_not_setMem hV (graphVert hV g) he).elim
  · rintro ⟨hb, hed⟩
    refine ⟨?_, (rootExt_edge_iff_of_hasParent hV hp ha).mpr hed⟩
    rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff]
    exact Or.inl hb

private lemma graphChildren_rootExt_point {g : V} (hg : IsAPG hV g)
    (hp : HasParent hV g (graphPoint hV g)) :
    graphChildren hV (rootExt hV g) (graphPoint hV (rootExt hV g)) =
      graphChildren hV g (graphPoint hV g) := by
  refine ext_of_model hV fun b ↦ ?_
  have hpt : graphPoint hV (rootExt hV g) = freshElem hV (graphVert hV g) := by
    rw [rootExt_of_hasParent hV hp, graphPoint_mkGraph]
  rw [hpt, setMem_graphChildren_iff, setMem_graphChildren_iff, rootExt_of_hasParent hV hp,
    graphVert_mkGraph, graphEdge_mkGraph, setMem_unionSet_iff, setMem_unionSet_iff,
    setMem_singletonSet_iff, setMem_cartProd_iff]
  constructor
  · rintro ⟨_, hed | ⟨_, _, _, hy, heq⟩⟩
    · exact (freshElem_not_setMem hV (graphVert hV g) (hg.edge_mem hed).1).elim
    · obtain ⟨_, rfl⟩ := (kuratowskiPair_inj hV).mp heq
      exact (setMem_graphChildren_iff hV).mp hy
  · intro hch
    exact ⟨Or.inl hch.1, Or.inr ⟨_, b, (setMem_singletonSet_iff hV).mpr rfl,
      (setMem_graphChildren_iff hV).mpr hch, rfl⟩⟩

private lemma not_isGraphExt_rootExt_qNat {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsGraphExt hV (rootExt hV (qNat hV m)) := fun hext ↦ by
  have hg := isAPG_qNat hV hm
  have hp := hasParent_qNat_point hV hm
  have hpt : graphPoint hV (rootExt hV (qNat hV m)) = freshElem hV (graphVert hV (qNat hV m)) := by
    rw [rootExt_of_hasParent hV hp, graphPoint_mkGraph]
  have hpS_v : freshElem hV (graphVert hV (qNat hV m)) ∈ₛ
      graphVert hV (rootExt hV (qNat hV m)) := by
    rw [← hpt]; exact (isAPG_rootExt hV hg).point_mem
  have h0_v : graphPoint hV (qNat hV m) ∈ₛ graphVert hV (rootExt hV (qNat hV m)) := by
    rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff]
    exact Or.inl hg.point_mem
  have hch_eq :
      graphChildren hV (rootExt hV (qNat hV m)) (freshElem hV (graphVert hV (qNat hV m))) =
        graphChildren hV (rootExt hV (qNat hV m)) (graphPoint hV (qNat hV m)) := by
    rw [← hpt, graphChildren_rootExt_point hV hg hp,
      graphChildren_rootExt_of_mem hV hg hp hg.point_mem]
  have heq := hext.2 _ _ hpS_v h0_v hch_eq
  exact freshElem_not_setMem hV (graphVert hV (qNat hV m)) (heq ▸ hg.point_mem)

/-- Characterization of the $\cong^*$-equivalence class of $Q_m$ (`m ≥ 1`): an APG `g` satisfies
`g ≅* Q_m` iff `g ≅ Q_m` or `g ≅ Q_m^*`. -/
theorem starIso_qNat_mem_iff {g : V} {m : ℕ} (hm : 1 ≤ m) :
    starIso hV g (qNat hV m) ↔
      IsGraphIso hV g (qNat hV m) ∨ IsGraphIso hV g (rootExt hV (qNat hV m)) := by
  constructor
  · rintro ⟨hg, hq, hiso⟩
    by_cases hp : HasParent hV g (graphPoint hV g)
    · left
      obtain ⟨_, _, f, hf⟩ := hiso
      have hpq := hasParent_qNat_point hV hm
      let pS := freshElem hV (graphVert hV g)
      let qS := freshElem hV (graphVert hV (qNat hV m))
      have hpt_g : graphPoint hV (rootExt hV g) = pS := by
        rw [rootExt_of_hasParent hV hp, graphPoint_mkGraph]
      have hpt_q : graphPoint hV (rootExt hV (qNat hV m)) = qS := by
        rw [rootExt_of_hasParent hV hpq, graphPoint_mkGraph]
      have hv_g : ∀ z : V, z ∈ₛ graphVert hV (rootExt hV g) ↔ z ∈ₛ graphVert hV g ∨ z = pS :=
        fun z ↦ by rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff,
          setMem_singletonSet_iff]
      have hv_q : ∀ z : V, z ∈ₛ graphVert hV (rootExt hV (qNat hV m)) ↔
          z ∈ₛ graphVert hV (qNat hV m) ∨ z = qS := fun z ↦ by
        rw [rootExt_of_hasParent hV hpq, graphVert_mkGraph, setMem_unionSet_iff,
          setMem_singletonSet_iff]
      have hfx_ne : ∀ x : V, x ∈ₛ graphVert hV g → fnApp hV f x ≠ qS := fun x hx heq ↦ by
        have hinj := (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn x
          (graphPoint hV (rootExt hV g)) ((hv_g x).mpr (Or.inl hx))
          (isAPG_rootExt hV hg).point_mem (heq.trans (hpt_q.symm.trans hf.2.1.symm))
        rw [hpt_g] at hinj
        rw [hinj] at hx
        exact freshElem_not_setMem hV (graphVert hV g) hx
      have hfx_in : ∀ x : V, x ∈ₛ graphVert hV g → fnApp hV f x ∈ₛ graphVert hV (qNat hV m) :=
        fun x hx ↦ ((hv_q _).mp (fnApp_mem_of_isMapInto hV hf.1.isMapInto
          ((hv_g x).mpr (Or.inl hx))).2).resolve_right (hfx_ne x hx)
      let fr := restrictFn hV f (graphVert hV g)
      have hfr_map : IsMapInto hV fr (graphVert hV g) (graphVert hV (qNat hV m)) :=
        (isMapInto_iff hV).mpr ⟨fun p hpf ↦ by
            obtain ⟨hpf_mem, x', _, hx', heq⟩ := (setMem_restrictFn_iff hV).mp hpf
            obtain ⟨x'', y'', _, _, heq'⟩ := ((isMapInto_iff hV).mp hf.1.isMapInto).1 _ hpf_mem
            have hx'' : x'' = x' := ((kuratowskiPair_inj hV).mp (heq'.symm.trans heq)).1
            have hfx'' := (fnApp_eq_of_mem hV (isMapInto_isFn hV hf.1.isMapInto)
              (heq' ▸ hpf_mem)).symm
            exact ⟨x'', y'', hx'' ▸ hx', hfx'' ▸ hfx_in x'' (hx'' ▸ hx'), heq'⟩,
          fun x hx ↦ let hfx := fnApp_mem_of_isMapInto hV hf.1.isMapInto ((hv_g x).mpr (Or.inl hx))
            ⟨fnApp hV f x, (setMem_restrictFn_iff hV).mpr ⟨hfx.1, x, _, hx, rfl⟩, fun y hy ↦
              (isMapInto_isFn hV hf.1.isMapInto).2 x y _
                ((setMem_restrictFn_iff hV).mp hy).1 hfx.1⟩⟩
      have hfr_app : ∀ x : V, x ∈ₛ graphVert hV g → fnApp hV fr x = fnApp hV f x := fun x hx ↦
        fnApp_eq_of_mem hV (isMapInto_isFn hV hfr_map) ((setMem_restrictFn_iff hV).mpr
          ⟨(fnApp_mem_of_isMapInto hV hf.1.isMapInto ((hv_g x).mpr (Or.inl hx))).1, x, _, hx, rfl⟩)
      have hfr_bij : IsBijInto hV fr (graphVert hV g) (graphVert hV (qNat hV m)) :=
        (isBijInto_iff_fnApp hV).mpr ⟨hfr_map, fun x₁ x₂ hx₁ hx₂ heq ↦ by
            rw [hfr_app x₁ hx₁, hfr_app x₂ hx₂] at heq
            exact (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn x₁ x₂
              ((hv_g x₁).mpr (Or.inl hx₁)) ((hv_g x₂).mpr (Or.inl hx₂)) heq,
          fun y hy ↦ by
            obtain ⟨x, hx_ext, hfx⟩ := (isSurjOnto_iff_fnApp hV hf.1.isMapInto).mp
              hf.1.isSurjOnto y ((hv_q y).mpr (Or.inl hy))
            have hx_g := ((hv_g x).mp hx_ext).resolve_right fun hxp ↦
              freshElem_not_setMem hV (graphVert hV (qNat hV m))
                (by rw [← hfx, hxp, ← hpt_g, hf.2.1, hpt_q] at hy; exact hy)
            exact ⟨x, hx_g, (hfr_app x hx_g).trans hfx⟩⟩
      have hfr_pt : fnApp hV fr (graphPoint hV g) = graphPoint hV (qNat hV m) := by
        rw [hfr_app _ hg.point_mem]
        have h0_mem : emptySet hV ∈ₛ graphVert hV (qNat hV m) := by
          rw [graphVert_qNat, ← natEmbed_zero hV]; exact (natEmbed_mem_iff_lt hV).mpr hm
        obtain ⟨b₀, hb₀_g, hb₀_fn⟩ := (isSurjOnto_iff_fnApp hV hfr_map).mp hfr_bij.isSurjOnto
          (emptySet hV) h0_mem
        rw [hfr_app b₀ hb₀_g] at hb₀_fn
        obtain ⟨k, v, hk, hvMap, hv0, hvk, hvEdge⟩ := hg.reachable hb₀_g
        have hpath_ext : IsGraphPath hV (rootExt hV g) k (graphPoint hV g) b₀ v := by
          refine (isGraphPath_iff hV).mpr ⟨hk, (isMapInto_iff hV).mpr ⟨fun p hpv ↦ ?_,
              ((isMapInto_iff hV).mp hvMap).2⟩, hv0, hvk, fun j hj ↦ ?_⟩
          · obtain ⟨a, b, ha, hb, rfl⟩ := ((isMapInto_iff hV).mp hvMap).1 p hpv
            exact ⟨a, b, ha, (hv_g b).mpr (Or.inl hb), rfl⟩
          · have hj_s : j ∈ₛ succSet hV k := (setMem_succSet_iff hV).mpr (Or.inl hj)
            exact (rootExt_edge_iff_of_hasParent hV hp
              (fnApp_mem_of_isMapInto hV hvMap hj_s).2).mpr (hvEdge j hj)
        have hreach_q := (isGraphIsoFun_reachable_iff hV (isAPG_rootExt hV hg).point_mem hf
          ((hv_g _).mpr (Or.inl hg.point_mem)) ((hv_g _).mpr (Or.inl hb₀_g))).mp
          ⟨k, v, hpath_ext⟩
        rw [hb₀_fn] at hreach_q
        have hpt_v : fnApp hV f (graphPoint hV g) ∈ₛ graphVert hV (qNat hV m) :=
          hfx_in _ hg.point_mem
        have h0_sub : emptySet hV ∈ₛ graphVert hV
            (descSubgraph hV (rootExt hV (qNat hV m)) (fnApp hV f (graphPoint hV g))) :=
          (setMem_graphVert_descSubgraph_iff hV).mpr ⟨(hv_q _).mpr (Or.inl h0_mem), hreach_q⟩
        rw [descSubgraph_rootExt_of_mem hV hq hpt_v hpq] at h0_sub
        have hpt_v' := hpt_v; rw [graphVert_qNat] at hpt_v'
        obtain ⟨i, hi, heq_i⟩ := (mem_natEmbed_iff hV).mp hpt_v'
        rw [heq_i] at h0_sub
        obtain ⟨t, _, ht0⟩ := (graphVert_descSubgraph_qNat_iff hV hi).mp h0_sub
        rw [← natEmbed_zero hV] at ht0
        have hi0 : i = 0 := by have := natEmbed_injective hV ht0; omega
        rw [heq_i, hi0, natEmbed_zero hV, graphPoint_qNat]
      refine ⟨hg, hq, fr, hfr_bij, hfr_pt, fun a b ha hb ↦ ?_⟩
      rw [hfr_app a ha, hfr_app b hb, ← rootExt_edge_iff_of_hasParent hV hp ha,
        ← rootExt_edge_iff_of_hasParent hV hpq (hfx_in a ha)]
      exact hf.2.2 a b ((hv_g a).mpr (Or.inl ha)) ((hv_g b).mpr (Or.inl hb))
    · right
      rw [rootExt_of_not_hasParent hV hp] at hiso
      exact hiso
  · intro h
    have hreg := isRegularGraphRel_starIso hV
    rcases h with hiso | hiso
    · exact hreg.of_isGraphIso hiso
    · exact hreg.trans (hreg.of_isGraphIso hiso)
        (hreg.symm (hreg.of_approxRel (approxRel_rootExt hV (isAPG_qNat hV hm))))

/-- $\cong_{Q_n}^*$ (`starIsoQ hV n`) is a regular graph relation for every `n : ℕ`. -/
theorem isRegularGraphRel_starIsoQ (n : ℕ) : IsRegularGraphRel hV (starIsoQ hV n) := by
  have hinQ_star : ∀ {g g' : V}, starIso hV g g' →
      (IsGraphIso hV g' (qNat hV 1) ∨ IsGraphIso hV g' (rootExt hV (qNat hV 1)) ∨
        IsGraphIso hV g' (qNat hV n) ∨ IsGraphIso hV g' (rootExt hV (qNat hV n))) →
      (IsGraphIso hV g (qNat hV 1) ∨ IsGraphIso hV g (rootExt hV (qNat hV 1)) ∨
        IsGraphIso hV g (qNat hV n) ∨ IsGraphIso hV g (rootExt hV (qNat hV n))) := by
    intro g g' hstar hg'
    have hreg := isRegularGraphRel_starIso hV
    have hq_iso : ∀ {m : ℕ} {x : V}, 1 ≤ m →
        (IsGraphIso hV x (qNat hV m) ∨ IsGraphIso hV x (rootExt hV (qNat hV m))) →
        starIso hV x (qNat hV m) := fun hm h ↦ (starIso_qNat_mem_iff hV hm).mpr h
    rcases hg' with h1 | h1s | hn | hns
    · exact (starIso_qNat_mem_iff hV (le_refl 1)).mp
        (hreg.trans hstar (hq_iso (le_refl 1) (Or.inl h1))) |>.imp id Or.inl
    · exact (starIso_qNat_mem_iff hV (le_refl 1)).mp
        (hreg.trans hstar (hq_iso (le_refl 1) (Or.inr h1s))) |>.imp id Or.inl
    · rcases n with _ | n'
      · exact (not_isAPG_qNat_zero hV hn.isAPG_right).elim
      · rcases (starIso_qNat_mem_iff hV (Nat.succ_pos n')).mp
            (hreg.trans hstar (hq_iso (Nat.succ_pos n') (Or.inl hn))) with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    · rcases n with _ | n'
      · exact (not_isAPG_rootExt_qNat_zero hV hns.isAPG_right).elim
      · rcases (starIso_qNat_mem_iff hV (Nat.succ_pos n')).mp
            (hreg.trans hstar (hq_iso (Nat.succ_pos n') (Or.inr hns))) with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
  refine (isRegularGraphRel_iff hV).mpr ⟨fun _ _ h ↦ ⟨h.1, h.2.1⟩,
    fun g hg ↦ ⟨hg, hg, Or.inl ((isRegularGraphRel_starIso hV).refl hg)⟩,
    fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.elim (fun hs ↦ Or.inl ((isRegularGraphRel_starIso hV).symm hs))
      (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)⟩,
    fun g₁ g₂ g₃ h₁₂ h₂₃ ↦ ⟨h₁₂.1, h₂₃.2.1, ?_⟩,
    fun g g' hap ↦ ⟨hap.1, hap.2.1, Or.inl ((isRegularGraphRel_starIso hV).of_approxRel hap)⟩,
    fun g g' hiso ↦ ⟨hiso.isAPG_left, hiso.isAPG_right,
      Or.inl ((isRegularGraphRel_starIso hV).of_isGraphIso hiso)⟩⟩
  rcases h₁₂.2.2 with hs₁₂ | ⟨h1, h2⟩ <;> rcases h₂₃.2.2 with hs₂₃ | ⟨h2', h3⟩
  · exact Or.inl ((isRegularGraphRel_starIso hV).trans hs₁₂ hs₂₃)
  · exact Or.inr ⟨hinQ_star hs₁₂ h2', h3⟩
  · exact Or.inr ⟨h1, hinQ_star ((isRegularGraphRel_starIso hV).symm hs₂₃) h2⟩
  · exact Or.inr ⟨h1, h3⟩

private lemma qNat_child_mem_one_or_two {m : ℕ} (hm : m = 1 ∨ m = 2) {c : V}
    (hc : c ∈ₛ graphChildren hV (qNat hV m) (graphPoint hV (qNat hV m))) :
    IsGraphIso hV (descSubgraph hV (qNat hV m) c) (qNat hV 1) ∨
      IsGraphIso hV (descSubgraph hV (qNat hV m) c) (qNat hV 2) := by
  rw [graphPoint_qNat, qNat_def, ← natEmbed_zero hV, setMem_graphChildren_qGraph_iff] at hc
  rcases hc.2.2 with rfl | rfl
  · rw [natEmbed_zero hV, ← graphPoint_qNat hV m, descSubgraph_point hV (isAPG_qNat hV (by omega))]
    rcases hm with rfl | rfl
    · exact Or.inl (isGraphIso_refl hV (isAPG_qNat hV (le_refl 1)))
    · exact Or.inr (isGraphIso_refl hV (isAPG_qNat hV (by decide)))
  · have hm_lt : 1 < m := by
      rw [← natEmbed_mem_iff_lt hV (V := V) (i := 1) (j := m), natEmbed_succ]
      exact hc.2.1
    obtain rfl : m = 2 := by omega
    rw [← natEmbed_succ hV]
    exact Or.inl (isGraphIso_descSubgraph_qNat hV (m := 2) (i := 1) (by decide))

private lemma qNat_has_child_iso_one {m : ℕ} (hm : m = 1 ∨ m = 2) :
    ∃ c : V, c ∈ₛ graphChildren hV (qNat hV m) (graphPoint hV (qNat hV m)) ∧
      IsGraphIso hV (descSubgraph hV (qNat hV m) c) (qNat hV 1) := by
  rcases hm with rfl | rfl
  · refine ⟨emptySet hV, ?_, ?_⟩
    · rw [graphPoint_qNat, graphChildren_qNat_one, setMem_singletonSet_iff]
    · rw [← graphPoint_qNat hV 1, descSubgraph_point hV (isAPG_qNat hV (le_refl 1))]
      exact isGraphIso_refl hV (isAPG_qNat hV (le_refl 1))
  · refine ⟨natEmbed hV 1, ?_, isGraphIso_descSubgraph_qNat hV (m := 2) (i := 1) (by decide)⟩
    rw [graphPoint_qNat, qNat_def, ← natEmbed_zero hV, setMem_graphChildren_qGraph_iff,
      natEmbed_mem_iff_lt, natEmbed_mem_iff_lt, natEmbed_succ, natEmbed_zero]
    exact ⟨by decide, by decide, Or.inr rfl⟩

/-- $\cong_{Q_2}^*$ (`starIsoQ hV 2`) is a regular bisimulation (`main.tex:375`). -/
theorem isBisimGraphRel_starIsoQ_two : IsBisimGraphRel hV (starIsoQ hV 2) := by
  have hQ_desc : ∀ {g a : V},
      (IsGraphIso hV g (qNat hV 1) ∨ IsGraphIso hV g (rootExt hV (qNat hV 1)) ∨
        IsGraphIso hV g (qNat hV 2) ∨ IsGraphIso hV g (rootExt hV (qNat hV 2))) →
      a ∈ₛ graphChildren hV g (graphPoint hV g) →
      IsGraphIso hV (descSubgraph hV g a) (qNat hV 1) ∨
        IsGraphIso hV (descSubgraph hV g a) (qNat hV 2) := by
    intro g a hg ha
    have bis_iso : ∀ {m : ℕ}, m = 1 ∨ m = 2 → IsGraphIso hV g (qNat hV m) →
        IsGraphIso hV (descSubgraph hV g a) (qNat hV 1) ∨
          IsGraphIso hV (descSubgraph hV g a) (qNat hV 2) := fun hm hiso ↦ by
      obtain ⟨c, hc, hiso_c⟩ := ((isBisimGraphRel_isGraphIso hV).2 _ _ hiso).1 a ha
      exact (qNat_child_mem_one_or_two hV hm hc).imp
        (fun h ↦ isGraphIso_trans hV hiso_c h) (fun h ↦ isGraphIso_trans hV hiso_c h)
    have bis_ext : ∀ {m : ℕ}, m = 1 ∨ m = 2 → IsGraphIso hV g (rootExt hV (qNat hV m)) →
        IsGraphIso hV (descSubgraph hV g a) (qNat hV 1) ∨
          IsGraphIso hV (descSubgraph hV g a) (qNat hV 2) := fun hm hiso ↦ by
      obtain ⟨c, hc, hiso_c⟩ := ((isBisimGraphRel_isGraphIso hV).2 _ _ hiso).1 a ha
      obtain ⟨c₀, hc₀, heq⟩ := (approxRel_rootExt hV (isAPG_qNat hV (by omega))).2.2.2 c hc
      rw [← heq] at hiso_c
      exact (qNat_child_mem_one_or_two hV hm hc₀).imp
        (fun h ↦ isGraphIso_trans hV hiso_c h) (fun h ↦ isGraphIso_trans hV hiso_c h)
    rcases hg with h1 | h1s | h2 | h2s
    · exact bis_iso (Or.inl rfl) h1
    · exact bis_ext (Or.inl rfl) h1s
    · exact bis_iso (Or.inr rfl) h2
    · exact bis_ext (Or.inr rfl) h2s
  have hQ_has1 : ∀ {g : V},
      (IsGraphIso hV g (qNat hV 1) ∨ IsGraphIso hV g (rootExt hV (qNat hV 1)) ∨
        IsGraphIso hV g (qNat hV 2) ∨ IsGraphIso hV g (rootExt hV (qNat hV 2))) →
      ∃ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) ∧
        IsGraphIso hV (descSubgraph hV g a) (qNat hV 1) := by
    intro g hg
    have ex_iso : ∀ {m : ℕ}, m = 1 ∨ m = 2 → IsGraphIso hV g (qNat hV m) →
        ∃ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) ∧
          IsGraphIso hV (descSubgraph hV g a) (qNat hV 1) := fun hm hiso ↦ by
      obtain ⟨c, hc, hiso_c⟩ := qNat_has_child_iso_one hV hm
      obtain ⟨a, ha, hiso_ac⟩ := ((isBisimGraphRel_isGraphIso hV).2 _ _ hiso).2 c hc
      exact ⟨a, ha, isGraphIso_trans hV hiso_ac hiso_c⟩
    have ex_ext : ∀ {m : ℕ}, m = 1 ∨ m = 2 → IsGraphIso hV g (rootExt hV (qNat hV m)) →
        ∃ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) ∧
          IsGraphIso hV (descSubgraph hV g a) (qNat hV 1) := fun hm hiso ↦ by
      obtain ⟨c₀, hc₀, hiso_c⟩ := qNat_has_child_iso_one hV hm
      obtain ⟨c, hc, heq⟩ := (approxRel_rootExt hV (isAPG_qNat hV (by omega))).2.2.1 c₀ hc₀
      obtain ⟨a, ha, hiso_ac⟩ := ((isBisimGraphRel_isGraphIso hV).2 _ _ hiso).2 c hc
      exact ⟨a, ha, isGraphIso_trans hV hiso_ac (heq ▸ hiso_c)⟩
    rcases hg with h1 | h1s | h2 | h2s
    · exact ex_iso (Or.inl rfl) h1
    · exact ex_ext (Or.inl rfl) h1s
    · exact ex_iso (Or.inr rfl) h2
    · exact ex_ext (Or.inr rfl) h2s
  have hdir : ∀ {g g' : V},
      (IsGraphIso hV g (qNat hV 1) ∨ IsGraphIso hV g (rootExt hV (qNat hV 1)) ∨
        IsGraphIso hV g (qNat hV 2) ∨ IsGraphIso hV g (rootExt hV (qNat hV 2))) →
      (IsGraphIso hV g' (qNat hV 1) ∨ IsGraphIso hV g' (rootExt hV (qNat hV 1)) ∨
        IsGraphIso hV g' (qNat hV 2) ∨ IsGraphIso hV g' (rootExt hV (qNat hV 2))) →
      ∀ a : V, a ∈ₛ graphChildren hV g (graphPoint hV g) →
        ∃ a' : V, a' ∈ₛ graphChildren hV g' (graphPoint hV g') ∧
          starIsoQ hV 2 (descSubgraph hV g a) (descSubgraph hV g' a') := by
    intro g g' hg hg' a ha
    obtain ⟨a', ha', hiso_a'⟩ := hQ_has1 hg'
    have hga := hQ_desc hg ha
    refine ⟨a', ha', hga.elim (·.isAPG_left) (·.isAPG_left), hiso_a'.isAPG_left, Or.inr ⟨?_, ?_⟩⟩
    · rcases hga with h1 | h2
      exacts [Or.inl h1, Or.inr (Or.inr (Or.inl h2))]
    · exact Or.inl hiso_a'
  refine ⟨(isRegularGraphRel_starIsoQ hV 2).isGraphRel, fun g g' ⟨_, _, hrel⟩ ↦ ?_⟩
  rcases hrel with hstar | ⟨hg, hg'⟩
  · obtain ⟨hfwd, hbwd⟩ := (isBisimGraphRel_starIso hV).2 _ _ hstar
    exact ⟨fun a ha ↦ let ⟨a', ha', hs⟩ := hfwd a ha; ⟨a', ha', hs.1, hs.2.1, Or.inl hs⟩,
      fun b' hb' ↦ let ⟨b, hb, hs⟩ := hbwd b' hb'; ⟨b, hb, hs.1, hs.2.1, Or.inl hs⟩⟩
  · exact ⟨hdir hg hg', fun b' hb' ↦
      let ⟨b, hb, hs⟩ := hdir hg' hg b' hb'
      ⟨b, hb, (isRegularGraphRel_starIsoQ hV 2).symm hs⟩⟩

end RegularityAndTwo

/-! ### 3. Set Property and Non-Bisimulation for $n \ge 3$ (`main.tex:379-388`) -/

section SetPropertyAndNonBisim

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private lemma not_isGraphSimExt_starIsoQ_qNat {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsGraphSimExt hV (starIsoQ hV n) (qNat hV n) := fun hext ↦ by
  have hn1 : 1 ≤ n := by omega
  have hqn := isAPG_qNat hV hn1
  have h0_v : natEmbed hV 0 ∈ₛ graphVert hV (qNat hV n) := by
    rw [graphVert_qNat]; exact (natEmbed_mem_iff_lt hV).mpr (by omega)
  have hn_v : natEmbed hV (n - 1) ∈ₛ graphVert hV (qNat hV n) := by
    rw [graphVert_qNat]; exact (natEmbed_mem_iff_lt hV).mpr (by omega)
  have hiso0 : IsGraphIso hV (descSubgraph hV (qNat hV n) (natEmbed hV 0)) (qNat hV n) := by
    rw [natEmbed_zero hV, ← graphPoint_qNat hV n, descSubgraph_point hV hqn]
    exact isGraphIso_refl hV hqn
  have hiso1 : IsGraphIso hV (descSubgraph hV (qNat hV n) (natEmbed hV (n - 1))) (qNat hV 1) := by
    simpa only [show n - (n - 1) = 1 by omega] using
      isGraphIso_descSubgraph_qNat hV (m := n) (i := n - 1) (by omega)
  have hsim : starIsoQ hV n (descSubgraph hV (qNat hV n) (natEmbed hV 0))
      (descSubgraph hV (qNat hV n) (natEmbed hV (n - 1))) :=
    ⟨hiso0.isAPG_left, hiso1.isAPG_left,
      Or.inr ⟨Or.inr (Or.inr (Or.inl hiso0)), Or.inl hiso1⟩⟩
  have h01 : 0 = n - 1 := natEmbed_injective hV (hext.2 _ _ h0_v hn_v hsim)
  omega

private lemma not_isQuasiSimExt_starIsoQ_rootExt_qNat {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsQuasiSimExt hV (starIsoQ hV n) (rootExt hV (qNat hV n)) := fun hq ↦ by
  have hn1 : 1 ≤ n := by omega
  have hqn := isAPG_qNat hV hn1
  have hp := hasParent_qNat_point hV hn1
  have hpt : graphPoint hV (rootExt hV (qNat hV n)) = freshElem hV (graphVert hV (qNat hV n)) := by
    rw [rootExt_of_hasParent hV hp, graphPoint_mkGraph]
  have hv_mem : ∀ i < n, natEmbed hV i ∈ₛ graphVert hV (rootExt hV (qNat hV n)) ∧
      natEmbed hV i ≠ graphPoint hV (rootExt hV (qNat hV n)) := fun i hi ↦ by
    have hin : natEmbed hV i ∈ₛ graphVert hV (qNat hV n) := by
      rw [graphVert_qNat]; exact (natEmbed_mem_iff_lt hV).mpr hi
    refine ⟨?_, fun heq ↦ freshElem_not_setMem hV (graphVert hV (qNat hV n)) (hpt ▸ heq ▸ hin)⟩
    rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff]
    exact Or.inl hin
  have h0 := hv_mem 0 (by omega)
  have hn' := hv_mem (n - 1) (by omega)
  have h0_qn : natEmbed hV 0 ∈ₛ graphVert hV (qNat hV n) := by
    rw [graphVert_qNat]; exact (natEmbed_mem_iff_lt hV).mpr (by omega)
  have hn_qn : natEmbed hV (n - 1) ∈ₛ graphVert hV (qNat hV n) := by
    rw [graphVert_qNat]; exact (natEmbed_mem_iff_lt hV).mpr (by omega)
  have hiso0 : IsGraphIso hV (descSubgraph hV (rootExt hV (qNat hV n)) (natEmbed hV 0))
      (qNat hV n) := by
    rw [descSubgraph_rootExt_of_mem hV hqn h0_qn hp, natEmbed_zero hV, ← graphPoint_qNat hV n,
      descSubgraph_point hV hqn]
    exact isGraphIso_refl hV hqn
  have hiso1 : IsGraphIso hV (descSubgraph hV (rootExt hV (qNat hV n)) (natEmbed hV (n - 1)))
      (qNat hV 1) := by
    rw [descSubgraph_rootExt_of_mem hV hqn hn_qn hp]
    simpa only [show n - (n - 1) = 1 by omega] using
      isGraphIso_descSubgraph_qNat hV (m := n) (i := n - 1) (by omega)
  have hsim : starIsoQ hV n (descSubgraph hV (rootExt hV (qNat hV n)) (natEmbed hV 0))
      (descSubgraph hV (rootExt hV (qNat hV n)) (natEmbed hV (n - 1))) :=
    ⟨hiso0.isAPG_left, hiso1.isAPG_left,
      Or.inr ⟨Or.inr (Or.inr (Or.inl hiso0)), Or.inl hiso1⟩⟩
  have h01 : 0 = n - 1 := natEmbed_injective hV (hq.2 _ _ h0.1 h0.2 hn'.1 hn'.2 hsim)
  omega

private lemma isQuasiSimExt_of_isGraphIso {sim : V → V → Prop}
    (hreg : IsRegularGraphRel hV sim) {g g' : V} (hiso : IsGraphIso hV g g')
    (hq : IsQuasiSimExt hV sim g) : IsQuasiSimExt hV sim g' := by
  obtain ⟨hg, hg', f, hf⟩ := hiso
  refine ⟨hg', fun b₁ b₂ hb₁ hne₁ hb₂ hne₂ hsim ↦ ?_⟩
  obtain ⟨a₁, ha₁, rfl⟩ := (isSurjOnto_iff_fnApp hV hf.1.isMapInto).mp hf.1.isSurjOnto b₁ hb₁
  obtain ⟨a₂, ha₂, rfl⟩ := (isSurjOnto_iff_fnApp hV hf.1.isMapInto).mp hf.1.isSurjOnto b₂ hb₂
  have ha₁_ne : a₁ ≠ graphPoint hV g := fun h ↦ hne₁ (h ▸ hf.2.1)
  have ha₂_ne : a₂ ≠ graphPoint hV g := fun h ↦ hne₂ (h ▸ hf.2.1)
  have hiso1 := isGraphIso_descSubgraph hV hg hg' hf ha₁
  have hiso2 := isGraphIso_descSubgraph hV hg hg' hf ha₂
  have hsim_a := hreg.trans (hreg.of_isGraphIso hiso1)
    (hreg.trans hsim (hreg.symm (hreg.of_isGraphIso hiso2)))
  rw [hq.2 a₁ a₂ ha₁ ha₁_ne ha₂ ha₂_ne hsim_a]

private lemma approxRel_descSubgraph_of_iso_rootExt_qNat_one {g a : V}
    (hiso : IsGraphIso hV g (rootExt hV (qNat hV 1)))
    (ha : a ∈ₛ graphVert hV g) (hane : a ≠ graphPoint hV g) :
    approxRel hV g (descSubgraph hV g a) := by
  obtain ⟨hg, _, f, hf⟩ := hiso
  have hq1 := isAPG_qNat hV (le_refl 1)
  have hp1 := hasParent_qNat_point hV (le_refl 1)
  have hpt : graphPoint hV (rootExt hV (qNat hV 1)) =
      freshElem hV (graphVert hV (qNat hV 1)) := by
    rw [rootExt_of_hasParent hV hp1, graphPoint_mkGraph]
  have hfa_v := (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha).2
  have hfa_ne : fnApp hV f a ≠ freshElem hV (graphVert hV (qNat hV 1)) := fun heq ↦ by
    have hinj := (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn a (graphPoint hV g)
      ha hg.point_mem (heq.trans (hpt.symm.trans hf.2.1.symm))
    exact hane hinj
  have hfa_0 : fnApp hV f a = emptySet hV := by
    rw [rootExt_of_hasParent hV hp1, graphVert_mkGraph, setMem_unionSet_iff,
      setMem_singletonSet_iff] at hfa_v
    have hfa_q1 := hfa_v.resolve_right hfa_ne
    rwa [graphVert_qNat_one, setMem_singletonSet_iff] at hfa_q1
  have hch_eq_q : graphChildren hV (rootExt hV (qNat hV 1)) (fnApp hV f (graphPoint hV g)) =
      graphChildren hV (rootExt hV (qNat hV 1)) (fnApp hV f a) := by
    rw [hf.2.1, hfa_0, ← graphPoint_qNat hV 1, graphChildren_rootExt_point hV hq1 hp1,
      graphChildren_rootExt_of_mem hV hq1 hp1 hq1.point_mem]
  have hch_eq_g : graphChildren hV g (graphPoint hV g) = graphChildren hV g a := by
    refine ext_of_model hV fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · have hb_v := ((setMem_graphChildren_iff hV).mp hb).1
      have hfb := (isGraphIsoFun_graphChildren hV hf hg.point_mem).mpr ⟨b, hb, rfl⟩
      rw [hch_eq_q, isGraphIsoFun_graphChildren hV hf ha] at hfb
      obtain ⟨b', hb', hbb'⟩ := hfb
      have hb'_v := ((setMem_graphChildren_iff hV).mp hb').1
      rwa [← (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn b' b hb'_v hb_v hbb']
    · have hb_v := ((setMem_graphChildren_iff hV).mp hb).1
      have hfb := (isGraphIsoFun_graphChildren hV hf ha).mpr ⟨b, hb, rfl⟩
      rw [← hch_eq_q, isGraphIsoFun_graphChildren hV hf hg.point_mem] at hfb
      obtain ⟨b', hb', hbb'⟩ := hfb
      have hb'_v := ((setMem_graphChildren_iff hV).mp hb').1
      rwa [← (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn b' b hb'_v hb_v hbb']
  have hres := (approxRel_descSubgraph_iff hV hg hg.point_mem ha).mpr hch_eq_g
  rwa [descSubgraph_point hV hg] at hres

private lemma iso_qNat_one_of_ext {n : ℕ} (hn : 2 ≤ n) {g : V}
    (hext : IsGraphSimExt hV (starIsoQ hV n) g)
    (hin : IsGraphIso hV g (qNat hV 1) ∨ IsGraphIso hV g (rootExt hV (qNat hV 1)) ∨
      IsGraphIso hV g (qNat hV n) ∨ IsGraphIso hV g (rootExt hV (qNat hV n))) :
    IsGraphIso hV g (qNat hV 1) := by
  have hreg := isRegularGraphRel_starIsoQ hV n
  rcases hin with h1 | h1s | hqn | hqns
  · exact h1
  · exact (not_isGraphExt_rootExt_qNat hV (le_refl 1)
      (isGraphExt_of_isGraphIso hV (isGraphIso_symm hV h1s)
        (isGraphExt_of_isGraphSimExt hV hreg hext))).elim
  · exact (not_isGraphSimExt_starIsoQ_qNat hV hn
      (isGraphSimExt_of_isGraphIso hV hreg (isGraphIso_symm hV hqn) hext)).elim
  · exact (not_isGraphExt_rootExt_qNat hV (by omega : 1 ≤ n)
      (isGraphExt_of_isGraphIso hV (isGraphIso_symm hV hqns)
        (isGraphExt_of_isGraphSimExt hV hreg hext))).elim

/-- $\cong_{Q_n}^*$ has the set property for every `n ≥ 3` (`main.tex:379-388`, via
Theorem 3 `(I ↔ III)`). -/
theorem hasSetProperty_starIsoQ {n : ℕ} (hn : 3 ≤ n) : HasSetProperty hV (starIsoQ hV n) := by
  have hreg := isRegularGraphRel_starIsoQ hV n
  refine (hasSetProperty_iff_condIII hV hreg).mpr ⟨?_, ?_⟩
  · rw [setPropCond1_iff]
    intro g g' hext hext' hniso hsim
    have hstar_ext : ∀ {x : V}, IsGraphSimExt hV (starIsoQ hV n) x →
        IsGraphSimExt hV (starIso hV) x := fun hx ↦
      ⟨hx.isAPG, fun a₁ a₂ ha₁ ha₂ hs ↦ hx.2 a₁ a₂ ha₁ ha₂ ⟨hs.1, hs.2.1, Or.inl hs⟩⟩
    rcases hsim.2.2 with hstar | ⟨hg, hg'⟩
    · exact hniso (isGraphIso_of_isBisimGraphRel hV ((UniformFODef.starIso 0 1).foDefOn V hV)
        (isRegularGraphRel_starIso hV) (isBisimGraphRel_starIso hV)
        (hstar_ext hext) (hstar_ext hext') hstar)
    · exact hniso (isGraphIso_trans hV (iso_qNat_one_of_ext hV (by omega) hext hg)
        (isGraphIso_symm hV (iso_qNat_one_of_ext hV (by omega) hext' hg')))
  · rw [setPropCond2_iff]
    intro g a hp hq ha hane hsim
    have hq_star : IsQuasiSimExt hV (starIso hV) g :=
      ⟨hq.1, fun a₁ a₂ ha₁ h1 ha₂ h2 hs ↦ hq.2 a₁ a₂ ha₁ h1 ha₂ h2 ⟨hs.1, hs.2.1, Or.inl hs⟩⟩
    rcases hsim.2.2 with hstar | ⟨hg, _⟩
    · exact approxRel_descSubgraph_of_isBisimGraphRel hV (isRegularGraphRel_starIso hV)
        (isBisimGraphRel_starIso hV) hp hq_star ha hane hstar
    · rcases hg with h1 | h1s | hqn | hqns
      · exact (not_hasParentlessPoint_qNat hV (le_refl 1)
          ((hasParentlessPoint_iff_of_isGraphIso hV h1).mp hp)).elim
      · exact approxRel_descSubgraph_of_iso_rootExt_qNat_one hV h1s ha hane
      · exact (not_hasParentlessPoint_qNat hV (by omega : 1 ≤ n)
          ((hasParentlessPoint_iff_of_isGraphIso hV hqn).mp hp)).elim
      · exact (not_isQuasiSimExt_starIsoQ_rootExt_qNat hV (by omega)
          (isQuasiSimExt_of_isGraphIso hV hreg hqns hq)).elim

/-- For every `n ≥ 3`, $\cong_{Q_n}^*$ is NOT a bisimulation (`main.tex:375`). -/
theorem not_isBisimGraphRel_starIsoQ {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsBisimGraphRel hV (starIsoQ hV n) := fun hbisim ↦ by
  have hn1 : 1 ≤ n := by omega
  have hqn := isAPG_qNat hV hn1
  have hq1 := isAPG_qNat hV (le_refl 1)
  have hsim : starIsoQ hV n (qNat hV n) (qNat hV 1) :=
    ⟨hqn, hq1, Or.inr ⟨Or.inr (Or.inr (Or.inl (isGraphIso_refl hV hqn))),
      Or.inl (isGraphIso_refl hV hq1)⟩⟩
  have hc1 : natEmbed hV 1 ∈ₛ graphChildren hV (qNat hV n) (graphPoint hV (qNat hV n)) := by
    rw [graphPoint_qNat, qNat_def, ← natEmbed_zero hV, setMem_graphChildren_qGraph_iff,
      natEmbed_mem_iff_lt, natEmbed_mem_iff_lt, natEmbed_succ, natEmbed_zero]
    exact ⟨by omega, by omega, Or.inr rfl⟩
  obtain ⟨a', ha', hsim_sub⟩ := (hbisim.2 _ _ hsim).1 _ hc1
  rw [graphPoint_qNat, graphChildren_qNat_one, setMem_singletonSet_iff] at ha'
  subst ha'
  rw [← graphPoint_qNat hV 1, descSubgraph_point hV hq1] at hsim_sub
  have hiso_sub := isGraphIso_descSubgraph_qNat hV (m := n) (i := 1) (by omega)
  have hreg := isRegularGraphRel_starIsoQ hV n
  have hsim' := hreg.trans (hreg.of_isGraphIso (isGraphIso_symm hV hiso_sub)) hsim_sub
  rcases hsim'.2.2 with hstar | ⟨hmem, _⟩
  · exact not_starIso_qNat_of_ne hV (by omega) (le_refl 1) (by omega) hstar
  · rcases hmem with h1 | h1s | hqn' | hqns
    · exact not_isGraphIso_qNat_of_ne hV (by omega) h1
    · exact (hasParentlessPoint_iff hV).mp
        ((hasParentlessPoint_iff_of_isGraphIso hV h1s).mpr (hasParentlessPoint_rootExt_qNat hV
          (le_refl 1))) (hasParent_qNat_point hV (by omega))
    · exact not_isGraphIso_qNat_of_ne hV (by omega) hqn'
    · exact (hasParentlessPoint_iff hV).mp
        ((hasParentlessPoint_iff_of_isGraphIso hV hqns).mpr (hasParentlessPoint_rootExt_qNat hV
          hn1)) (hasParent_qNat_point hV (by omega))

end SetPropertyAndNonBisim

/-! ### 4. Absoluteness for $\mathbf{V}_c^{\cong_{Q_n}^*}$ and Consistency (`main.tex:379-380`) -/

section AbsolutenessAndConsistency

/-- For any Rieger class model `M` in `V`, `riegerOmegaEquiv` maps `natEmbed hV k` to
`natEmbed hM k`. -/
private lemma riegerOmegaEquiv_natEmbed {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hR : IsRiegerClass V dom mem) (k : ℕ) :
    let _ := classSetStructure V dom mem
    (riegerOmegaEquiv hV hR ⟨natEmbed hV k, natEmbed_mem_omegaSet hV k⟩).1 =
      @natEmbed _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) k := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  induction k with
  | zero =>
    have heq : (⟨natEmbed hV 0, natEmbed_mem_omegaSet hV 0⟩ : {n : V // n ∈ₛ omegaSet hV}) =
        ⟨emptySet hV, emptySet_mem_omegaSet hV⟩ := Subtype.ext (natEmbed_zero hV)
    rw [heq, riegerOmegaEquiv_zero, @natEmbed_zero _ _ hM]
  | succ k ih =>
    have heq : (⟨natEmbed hV (k + 1), natEmbed_mem_omegaSet hV (k + 1)⟩ :
          {n : V // n ∈ₛ omegaSet hV}) =
        ⟨succSet hV (natEmbed hV k), succSet_mem_omegaSet hV (natEmbed_mem_omegaSet hV k)⟩ :=
      Subtype.ext (natEmbed_succ hV k)
    rw [heq, riegerOmegaEquiv_succ hV hR ⟨natEmbed hV k, natEmbed_mem_omegaSet hV k⟩, ih,
      @natEmbed_succ _ _ hM k]

/-- Externalizing `Q_m` (`m ≥ 1`) built inside any Rieger class model `M` gives a graph
isomorphic to `Q_m` in `V`. -/
theorem isGraphIso_extGraph_qNat {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hR : IsRiegerClass V dom mem)
    {m : ℕ} (hm : 1 ≤ m) :
    let _ := classSetStructure V dom mem
    let hM := hR.model_zfcMinusTheory hV
    IsGraphIso hV (extGraph hV hR (@qNat _ (classSetStructure V dom mem) hM m)) (qNat hV m) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  let qM := @qNat _ (classSetStructure V dom mem) hM m
  let e : ℕ → classDom V dom := fun k ↦
    (riegerOmegaEquiv hV hR ⟨natEmbed hV k, natEmbed_mem_omegaSet hV k⟩).1
  have he_nat : ∀ k : ℕ, e k = @natEmbed _ _ hM k := riegerOmegaEquiv_natEmbed hV hR
  have he_inj : Function.Injective e := fun k₁ k₂ heq ↦
    natEmbed_injective hM ((he_nat k₁).symm.trans (heq.trans (he_nat k₂)))
  have hqm_apg : @IsAPG _ _ hM qM := @isAPG_qNat _ _ hM m hm
  have hqm_dir := hqm_apg.isDirectedGraph
  have hv_ext : ∀ w : V, w ∈ₛ graphVert hV (extGraph hV hR qM) ↔
      ∃ k < m, w = (e k).1 := fun w ↦ by
    rw [setMem_graphVert_extGraph_iff hV hR hqm_dir, @graphVert_qNat _ _ hM]
    constructor
    · rintro ⟨hw, hmem⟩
      obtain ⟨k, hk, heq⟩ := (@mem_natEmbed_iff _ _ hM m ⟨w, hw⟩).mp hmem
      exact ⟨k, hk, he_nat k ▸ congrArg Subtype.val heq⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(e k).2, ?_⟩
      rw [Subtype.eta, he_nat k]
      exact (@natEmbed_mem_iff_lt _ _ hM k m).mpr hk
  let f := finSet hV ((List.range m).map fun k ↦ kuratowskiPair hV (e k).1 (natEmbed hV k))
  have hf_mem : ∀ u w : V, kuratowskiPair hV u w ∈ₛ f ↔
      ∃ k < m, u = (e k).1 ∧ w = natEmbed hV k := fun u w ↦ by
    dsimp only [f]; rw [setMem_finSet_iff, List.mem_map]
    constructor
    · rintro ⟨k, hk, heq⟩
      obtain ⟨h1, h2⟩ := (kuratowskiPair_inj hV).mp heq
      exact ⟨k, List.mem_range.mp hk, h1.symm, h2.symm⟩
    · rintro ⟨k, hk, rfl, rfl⟩
      exact ⟨k, List.mem_range.mpr hk, rfl⟩
  have hf_map : IsMapInto hV f (graphVert hV (extGraph hV hR qM)) (graphVert hV (qNat hV m)) := by
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [f] at hp; rw [setMem_finSet_iff, List.mem_map] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      exact ⟨(e k).1, natEmbed hV k, (hv_ext _).mpr ⟨k, List.mem_range.mp hk, rfl⟩,
        (graphVert_qNat hV m).symm ▸ (natEmbed_mem_iff_lt hV).mpr (List.mem_range.mp hk), rfl⟩
    · obtain ⟨k, hk, rfl⟩ := (hv_ext x).mp hx
      refine ⟨natEmbed hV k, (hf_mem _ _).mpr ⟨k, hk, rfl, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨k', _, heq, rfl⟩ := (hf_mem _ y).mp hy
      rw [he_inj (Subtype.ext heq)]
  have hf_app : ∀ k < m, fnApp hV f (e k).1 = natEmbed hV k := fun k hk ↦
    fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) ((hf_mem _ _).mpr ⟨k, hk, rfl, rfl⟩)
  have hf_bij : IsBijInto hV f (graphVert hV (extGraph hV hR qM))
      (graphVert hV (qNat hV m)) := by
    refine (isBijInto_iff_fnApp hV).mpr ⟨hf_map, fun x₁ x₂ hx₁ hx₂ heq ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨k₁, hk₁, rfl⟩ := (hv_ext x₁).mp hx₁
      obtain ⟨k₂, hk₂, rfl⟩ := (hv_ext x₂).mp hx₂
      rw [hf_app k₁ hk₁, hf_app k₂ hk₂] at heq
      rw [natEmbed_injective hV heq]
    · rw [graphVert_qNat] at hy
      obtain ⟨k, hk, rfl⟩ := (mem_natEmbed_iff hV).mp hy
      exact ⟨(e k).1, (hv_ext _).mpr ⟨k, hk, rfl⟩, hf_app k hk⟩
  have hpt : fnApp hV f (graphPoint hV (extGraph hV hR qM)) = graphPoint hV (qNat hV m) := by
    rw [graphPoint_extGraph hV hR hqm_dir, @graphPoint_qNat _ _ hM, ← @natEmbed_zero _ _ hM,
      ← he_nat 0, hf_app 0 hm, natEmbed_zero, graphPoint_qNat]
  refine ⟨(isAPG_extGraph_iff hV hR).mpr hqm_apg, isAPG_qNat hV hm, f, hf_bij, hpt,
    fun a b ha hb ↦ ?_⟩
  obtain ⟨k₁, hk₁, rfl⟩ := (hv_ext a).mp ha
  obtain ⟨k₂, hk₂, rfl⟩ := (hv_ext b).mp hb
  rw [hf_app k₁ hk₁, hf_app k₂ hk₂, kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hqm_dir,
    @graphEdge_qNat _ _ hM, @kuratowskiPair_mem_qEdge_iff _ _ hM, graphEdge_qNat,
    kuratowskiPair_mem_qEdge_iff, he_nat k₁, he_nat k₂, ← @natEmbed_succ _ _ hM,
    ← natEmbed_succ hV]
  simp only [(@natEmbed_injective _ _ hM).eq_iff, @natEmbed_mem_iff_lt _ _ hM,
    (natEmbed_injective hV).eq_iff, natEmbed_mem_iff_lt hV]

/-- Externalizing `Q_m^*` (`m ≥ 1`) built inside any Rieger class model `M` gives a graph
isomorphic to `Q_m^*` in `V`. -/
theorem isGraphIso_extGraph_rootExt_qNat {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hR : IsRiegerClass V dom mem)
    {m : ℕ} (hm : 1 ≤ m) :
    let _ := classSetStructure V dom mem
    let hM := hR.model_zfcMinusTheory hV
    IsGraphIso hV (extGraph hV hR (@rootExt _ (classSetStructure V dom mem) hM
      (@qNat _ (classSetStructure V dom mem) hM m))) (rootExt hV (qNat hV m)) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  let qM := @qNat _ (classSetStructure V dom mem) hM m
  let rM := @rootExt _ (classSetStructure V dom mem) hM qM
  have hqm_apg : @IsAPG _ _ hM qM := @isAPG_qNat _ _ hM m hm
  have hrm_apg : @IsAPG _ _ hM rM := @isAPG_rootExt _ _ hM qM hqm_apg
  have hstar_M : @starIso _ _ hM rM qM :=
    (@isRegularGraphRel_starIso _ _ hM).symm
      ((@isRegularGraphRel_starIso _ _ hM).of_approxRel (@approxRel_rootExt _ _ hM qM hqm_apg))
  have hstar_V : starIso hV (extGraph hV hR rM) (qNat hV m) :=
    (isRegularGraphRel_starIso hV).trans ((starIso_extGraph_iff hV hR).mpr hstar_M)
      ((isRegularGraphRel_starIso hV).of_isGraphIso (isGraphIso_extGraph_qNat hV hR hm))
  rcases (starIso_qNat_mem_iff hV hm).mp hstar_V with hiso | hiso
  · have hpp_M : @HasParentlessPoint _ _ hM rM := @hasParentlessPoint_rootExt _ _ hM qM hqm_apg
    have hpp_V : HasParentlessPoint hV (extGraph hV hR rM) :=
      (hasParentlessPoint_extGraph_iff hV hR hrm_apg.isDirectedGraph).mpr hpp_M
    exact (not_hasParentlessPoint_qNat hV hm
      ((hasParentlessPoint_iff_of_isGraphIso hV hiso).mp hpp_V)).elim
  · exact hiso

/-- $\cong_{Q_n}^*$ (`starIsoQB n 0 1`) is absolute for every Rieger class model `(dom, mem)`
(including the Scott quotient class $\mathbf{V}_c^{\cong_{Q_n}^*}$, `main.tex:379-380`). -/
theorem isAbsGraphRel_starIsoQ {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hR : IsRiegerClass V dom mem) (n : ℕ) :
    IsAbsGraphRel hV hR (starIsoQB n 0 1) := by
  let _ := classSetStructure V dom mem
  let hM := hR.model_zfcMinusTheory hV
  have hinQ_iff : ∀ x : classDom V dom,
      (@IsGraphIso _ _ hM x (@qNat _ _ hM 1) ∨
          @IsGraphIso _ _ hM x (@rootExt _ _ hM (@qNat _ _ hM 1)) ∨
          @IsGraphIso _ _ hM x (@qNat _ _ hM n) ∨
          @IsGraphIso _ _ hM x (@rootExt _ _ hM (@qNat _ _ hM n))) ↔
        (IsGraphIso hV (extGraph hV hR x) (qNat hV 1) ∨
          IsGraphIso hV (extGraph hV hR x) (rootExt hV (qNat hV 1)) ∨
          IsGraphIso hV (extGraph hV hR x) (qNat hV n) ∨
          IsGraphIso hV (extGraph hV hR x) (rootExt hV (qNat hV n))) := by
    have iso_q : ∀ {m : ℕ} (hm : 1 ≤ m) (x : classDom V dom),
        @IsGraphIso _ _ hM x (@qNat _ _ hM m) ↔ IsGraphIso hV (extGraph hV hR x) (qNat hV m) :=
      fun hm x ↦ ⟨fun h ↦ isGraphIso_trans hV ((isGraphIso_extGraph_iff hV hR).mpr h)
          (isGraphIso_extGraph_qNat hV hR hm),
        fun h ↦ (isGraphIso_extGraph_iff hV hR).mp
          (isGraphIso_trans hV h (isGraphIso_symm hV (isGraphIso_extGraph_qNat hV hR hm)))⟩
    have iso_qs : ∀ {m : ℕ} (hm : 1 ≤ m) (x : classDom V dom),
        @IsGraphIso _ _ hM x (@rootExt _ _ hM (@qNat _ _ hM m)) ↔
          IsGraphIso hV (extGraph hV hR x) (rootExt hV (qNat hV m)) :=
      fun hm x ↦ ⟨fun h ↦ isGraphIso_trans hV ((isGraphIso_extGraph_iff hV hR).mpr h)
          (isGraphIso_extGraph_rootExt_qNat hV hR hm),
        fun h ↦ (isGraphIso_extGraph_iff hV hR).mp
          (isGraphIso_trans hV h
            (isGraphIso_symm hV (isGraphIso_extGraph_rootExt_qNat hV hR hm)))⟩
    intro x
    refine or_congr (iso_q (le_refl 1) x) (or_congr (iso_qs (le_refl 1) x) ?_)
    rcases n with _ | n'
    · exact or_congr
        ⟨fun h ↦ (not_isAPG_qNat_zero hM h.isAPG_right).elim,
         fun h ↦ (not_isAPG_qNat_zero hV h.isAPG_right).elim⟩
        ⟨fun h ↦ (not_isAPG_rootExt_qNat_zero hM h.isAPG_right).elim,
         fun h ↦ (not_isAPG_rootExt_qNat_zero hV h.isAPG_right).elim⟩
    · exact or_congr (iso_q (Nat.succ_pos n') x) (iso_qs (Nat.succ_pos n') x)
  refine (isAbsGraphRel_iff hV hR _).mpr fun x y _ _ ↦ ?_
  simp only [@realize_starIsoQB _ (classSetStructure V dom mem) hM, realize_starIsoQB hV,
    Matrix.cons_val_zero, Matrix.cons_val_one, starIsoQ_iff]
  refine and_congr (isAPG_extGraph_iff hV hR).symm
    (and_congr (isAPG_extGraph_iff hV hR).symm
      (or_congr (starIso_extGraph_iff hV hR).symm (and_congr (hinQ_iff x) (hinQ_iff y))))

private lemma hilbertProves_of_models {σ : Language.set.Sentence}
    (h : ∀ (V : Type) [Language.set.Structure V] [Nonempty V], V ⊨ zfcMinusTheory → V ⊨ σ) :
    zfcMinusTheory.HilbertProves σ :=
  PaperLib.FirstOrder.Language.Theory.hilbertProves_iff_models.mpr
    (Theory.models_sentence_iff.mpr fun V ↦ h V (V.is_model))

/-- $\mathrm{ZFC}^- \vdash \text{"}\cong_{Q_n}^*\text{ is regular"}$. -/
theorem hilbertProves_isRegularGraphRel_starIsoQ (n : ℕ) :
    zfcMinusTheory.HilbertProves (isRegularGraphRelSentence (starIsoQB n 0 1)) :=
  hilbertProves_of_models fun V _ _ hV ↦
    (realize_isRegularGraphRelSentence hV (starIsoQB n 0 1)).mpr <| by
      simpa only [realize_starIsoQB hV, Matrix.cons_val_zero, Matrix.cons_val_one] using
        isRegularGraphRel_starIsoQ hV n

/-- For `n ≥ 3`, $\mathrm{ZFC}^- \vdash \text{"}\cong_{Q_n}^*\text{ has the set property"}$. -/
theorem hilbertProves_hasSetProperty_starIsoQ {n : ℕ} (hn : 3 ≤ n) :
    zfcMinusTheory.HilbertProves (hasSetPropertySentence (starIsoQB n 0 1)) :=
  hilbertProves_of_models fun V _ _ hV ↦
    (realize_hasSetPropertySentence hV (starIsoQB n 0 1)).mpr <| by
      simpa only [realize_starIsoQB hV, Matrix.cons_val_zero, Matrix.cons_val_one] using
        hasSetProperty_starIsoQ hV hn

/-- For `n ≥ 3`, $\mathrm{ZFC}^- \vdash \text{"}\cong_{Q_n}^*\text{ is absolute for }
\mathbf{V}_c^{\cong_{Q_n}^*}\text{"}$. -/
theorem hilbertProves_isAbsScottQuot_starIsoQ {n : ℕ} (hn : 3 ≤ n) :
    zfcMinusTheory.HilbertProves (isAbsScottQuotSentence (starIsoQB n 0 1)) :=
  hilbertProves_of_models fun V _ _ hV ↦ by
    have hreg : IsRegularGraphRel hV (semGraphRel hV (starIsoQB n 0 1)) := by
      rw [semGraphRel_starIsoQB]; exact isRegularGraphRel_starIsoQ hV n
    have hsp : HasSetProperty hV (semGraphRel hV (starIsoQB n 0 1)) := by
      rw [semGraphRel_starIsoQB]; exact hasSetProperty_starIsoQ hV hn
    exact (realize_isAbsScottQuotSentence hV (scottQuot_isRiegerClass hV _ hreg hsp)).mpr
      (isAbsGraphRel_starIsoQ hV _ n)

/-- For `n ≥ 3`, $\mathrm{ZFC}^- + \mathrm{AFA}^{\cong_{Q_n}^*}$ is syntactically consistent
relative to $\mathrm{ZFC}^-$ (`main.tex:377-380`, via Corollary 3). -/
theorem relConsistent_afa_starIsoQ {n : ℕ} (hn : 3 ≤ n) :
    zfcMinusTheory.IsSyntacticallyConsistent →
      Theory.IsSyntacticallyConsistent
        (insert (afaSimSentence (starIsoQB n 0 1)) zfcMinusTheory) :=
  cor3_rel_consistent (starIsoQB n 0 1) (hilbertProves_isRegularGraphRel_starIsoQ n)
    (hilbertProves_hasSetProperty_starIsoQ hn) (hilbertProves_isAbsScottQuot_starIsoQ hn)

end AbsolutenessAndConsistency

/-! ### 5. Theorem 5, $\neg \text{Question 1}$, Corollary 4, and $\cong_{Q_n}^*$-Extensionality -/

section MainResults

private lemma isGraphSimExt_starIsoQ_qNat_two {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (hn : 3 ≤ n) :
    IsGraphSimExt hV (starIsoQ hV n) (qNat hV 2) := by
  refine ⟨isAPG_qNat hV (by decide), fun a₁ a₂ ha₁ ha₂ hsim ↦ ?_⟩
  rw [graphVert_qNat] at ha₁ ha₂
  obtain ⟨i₁, hi₁, rfl⟩ := (mem_natEmbed_iff hV).mp ha₁
  obtain ⟨i₂, hi₂, rfl⟩ := (mem_natEmbed_iff hV).mp ha₂
  have not_inQ2 : ¬ (IsGraphIso hV (qNat hV 2) (qNat hV 1) ∨
      IsGraphIso hV (qNat hV 2) (rootExt hV (qNat hV 1)) ∨
      IsGraphIso hV (qNat hV 2) (qNat hV n) ∨
      IsGraphIso hV (qNat hV 2) (rootExt hV (qNat hV n))) := by
    rintro (h | h | h | h)
    · exact not_isGraphIso_qNat_of_ne hV (by decide) h
    · exact (hasParentlessPoint_iff hV).mp ((hasParentlessPoint_iff_of_isGraphIso hV h).mpr
        (hasParentlessPoint_rootExt_qNat hV (le_refl 1))) (hasParent_qNat_point hV (by decide))
    · exact not_isGraphIso_qNat_of_ne hV (by omega) h
    · exact (hasParentlessPoint_iff hV).mp ((hasParentlessPoint_iff_of_isGraphIso hV h).mpr
        (hasParentlessPoint_rootExt_qNat hV (by omega : 1 ≤ n)))
        (hasParent_qNat_point hV (by decide))
  have hnot01 : ¬ starIsoQ hV n (descSubgraph hV (qNat hV 2) (natEmbed hV 0))
      (descSubgraph hV (qNat hV 2) (natEmbed hV 1)) := fun h ↦ by
    have hiso0 : IsGraphIso hV (descSubgraph hV (qNat hV 2) (natEmbed hV 0)) (qNat hV 2) := by
      rw [natEmbed_zero hV, ← graphPoint_qNat hV 2,
        descSubgraph_point hV (isAPG_qNat hV (by decide))]
      exact isGraphIso_refl hV (isAPG_qNat hV (by decide))
    have hiso1 : IsGraphIso hV (descSubgraph hV (qNat hV 2) (natEmbed hV 1)) (qNat hV 1) := by
      simpa only [show (2 : ℕ) - 1 = 1 from rfl] using
        isGraphIso_descSubgraph_qNat hV (m := 2) (i := 1) (by decide)
    have hreg := isRegularGraphRel_starIsoQ hV n
    have h21 := hreg.trans (hreg.of_isGraphIso (isGraphIso_symm hV hiso0))
      (hreg.trans h (hreg.of_isGraphIso hiso1))
    rcases h21.2.2 with hs | ⟨hmem, _⟩
    · exact not_starIso_qNat_of_ne hV (by decide) (le_refl 1) (by decide) hs
    · exact not_inQ2 hmem
  rcases (by omega : (i₁ = 0 ∧ i₂ = 0) ∨ (i₁ = 1 ∧ i₂ = 1) ∨ (i₁ = 0 ∧ i₂ = 1) ∨
      (i₁ = 1 ∧ i₂ = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rfl
  · exact (hnot01 hsim).elim
  · exact (hnot01 ((isRegularGraphRel_starIsoQ hV n).symm hsim)).elim

private lemma bisim_qNat_one_down {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim) (hbisim : IsBisimGraphRel hV sim) :
    ∀ k : ℕ, sim (qNat hV 1) (qNat hV (k + 2)) → sim (qNat hV 1) (qNat hV 2)
  | 0, h => h
  | k + 1, h => by
    have hc1 : natEmbed hV 1 ∈ₛ graphChildren hV (qNat hV (k + 3))
        (graphPoint hV (qNat hV (k + 3))) := by
      rw [graphPoint_qNat, qNat_def, ← natEmbed_zero hV, setMem_graphChildren_qGraph_iff,
        natEmbed_mem_iff_lt, natEmbed_mem_iff_lt, natEmbed_succ, natEmbed_zero]
      exact ⟨by omega, by omega, Or.inr rfl⟩
    obtain ⟨c, hc, hsim_c⟩ := (hbisim.2 _ _ h).2 _ hc1
    rw [graphPoint_qNat, graphChildren_qNat_one, setMem_singletonSet_iff] at hc
    subst hc
    rw [← graphPoint_qNat hV 1, descSubgraph_point hV (isAPG_qNat hV (le_refl 1))] at hsim_c
    have hiso_sub := isGraphIso_descSubgraph_qNat hV (m := k + 3) (i := 1) (by omega)
    rw [show k + 3 - 1 = k + 2 by omega] at hiso_sub
    exact bisim_qNat_one_down hV hreg hbisim k
      (hreg.trans hsim_c (hreg.of_isGraphIso hiso_sub))

private lemma bisim_qNat_one_two {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim) (hbisim : IsBisimGraphRel hV sim) :
    ∀ a b : ℕ, 1 ≤ a → a < b → sim (qNat hV a) (qNat hV b) → sim (qNat hV 1) (qNat hV 2)
  | 0, _, ha, _, _ => (Nat.not_succ_le_zero 0 ha).elim
  | 1, b, _, hab, hsim => by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = k + 2 := ⟨b - 2, by omega⟩
    exact bisim_qNat_one_down hV hreg hbisim k hsim
  | a + 2, b, _, hab, hsim => by
    have hc1 : natEmbed hV 1 ∈ₛ graphChildren hV (qNat hV (a + 2))
        (graphPoint hV (qNat hV (a + 2))) := by
      rw [graphPoint_qNat, qNat_def, ← natEmbed_zero hV, setMem_graphChildren_qGraph_iff,
        natEmbed_mem_iff_lt, natEmbed_mem_iff_lt, natEmbed_succ, natEmbed_zero]
      exact ⟨by omega, by omega, Or.inr rfl⟩
    obtain ⟨c, hc, hsim_c⟩ := (hbisim.2 _ _ hsim).1 _ hc1
    have hiso_a : IsGraphIso hV (descSubgraph hV (qNat hV (a + 2)) (natEmbed hV 1))
        (qNat hV (a + 1)) := by
      simpa only [show a + 2 - 1 = a + 1 by omega] using
        isGraphIso_descSubgraph_qNat hV (m := a + 2) (i := 1) (by omega)
    rw [graphPoint_qNat, qNat_def, ← natEmbed_zero hV, setMem_graphChildren_qGraph_iff] at hc
    rcases hc.2.2 with rfl | rfl
    · rw [natEmbed_zero hV, ← graphPoint_qNat hV b,
        descSubgraph_point hV (isAPG_qNat hV (by omega))] at hsim_c
      exact bisim_qNat_one_two hV hreg hbisim (a + 1) b (by omega) (by omega)
        (hreg.trans (hreg.of_isGraphIso (isGraphIso_symm hV hiso_a)) hsim_c)
    · rw [← natEmbed_succ hV] at hsim_c
      have hb_lt : 1 < b := by
        rw [← natEmbed_mem_iff_lt hV (V := V) (i := 1) (j := b), natEmbed_succ]
        exact hc.2.1
      have hiso_b := isGraphIso_descSubgraph_qNat hV (m := b) (i := 1) hb_lt
      exact bisim_qNat_one_two hV hreg hbisim (a + 1) (b - 1) (by omega) (by omega)
        (hreg.trans (hreg.of_isGraphIso (isGraphIso_symm hV hiso_a))
          (hreg.trans hsim_c (hreg.of_isGraphIso hiso_b)))

/-- Semantic separation (`main.tex:392-393`): for `n ≥ 3` and any regular bisimulation `sim`,
`IsAFASim hV (starIsoQ hV n) → ¬ IsAFASim hV sim`. -/
theorem afa_starIsoQ_imp_not_afa_bisim {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (hn : 3 ≤ n)
    {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim) (hbisim : IsBisimGraphRel hV sim) :
    IsAFASim hV (starIsoQ hV n) → ¬ IsAFASim hV sim := by
  intro hafa_Q hafa_sim
  have h2_ex : IsExactPic hV (qNat hV 2) :=
    (hafa_Q (qNat hV 2) (isAPG_qNat hV (by decide))).mpr
      (isGraphSimExt_starIsoQ_qNat_two hV hn)
  have h2_sim : IsGraphSimExt hV sim (qNat hV 2) :=
    (hafa_sim (qNat hV 2) (isAPG_qNat hV (by decide))).mp h2_ex
  have hn_not_ex : ¬ IsExactPic hV (qNat hV n) := fun hex ↦
    not_isGraphSimExt_starIsoQ_qNat hV (by omega)
      ((hafa_Q (qNat hV n) (isAPG_qNat hV (by omega))).mp hex)
  have hn_not_sim : ¬ IsGraphSimExt hV sim (qNat hV n) := fun hext ↦
    hn_not_ex ((hafa_sim (qNat hV n) (isAPG_qNat hV (by omega))).mpr hext)
  have hex_pair : ∃ i j : ℕ, i < j ∧ j < n ∧
      sim (descSubgraph hV (qNat hV n) (natEmbed hV i))
        (descSubgraph hV (qNat hV n) (natEmbed hV j)) := by
    by_contra hno
    push Not at hno
    refine hn_not_sim ⟨isAPG_qNat hV (by omega), fun a₁ a₂ ha₁ ha₂ hsim ↦ ?_⟩
    rw [graphVert_qNat] at ha₁ ha₂
    obtain ⟨i₁, hi₁, rfl⟩ := (mem_natEmbed_iff hV).mp ha₁
    obtain ⟨i₂, hi₂, rfl⟩ := (mem_natEmbed_iff hV).mp ha₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact (hno i₁ i₂ hlt hi₂ hsim).elim
    · rfl
    · exact (hno i₂ i₁ hgt hi₁ (hreg.symm hsim)).elim
  obtain ⟨i, j, hij, hjn, hsim_ij⟩ := hex_pair
  have hsim_ab : sim (qNat hV (n - j)) (qNat hV (n - i)) := hreg.trans
    (hreg.of_isGraphIso (isGraphIso_symm hV (isGraphIso_descSubgraph_qNat hV hjn)))
    (hreg.trans (hreg.symm hsim_ij)
      (hreg.of_isGraphIso (isGraphIso_descSubgraph_qNat hV (by omega : i < n))))
  have h12 := bisim_qNat_one_two hV hreg hbisim (n - j) (n - i) (by omega) (by omega) hsim_ab
  have hiso0 : IsGraphIso hV (descSubgraph hV (qNat hV 2) (natEmbed hV 0)) (qNat hV 2) := by
    rw [natEmbed_zero hV, ← graphPoint_qNat hV 2, descSubgraph_point hV (isAPG_qNat hV (by decide))]
    exact isGraphIso_refl hV (isAPG_qNat hV (by decide))
  have hiso1 : IsGraphIso hV (descSubgraph hV (qNat hV 2) (natEmbed hV 1)) (qNat hV 1) := by
    simpa only [show (2 : ℕ) - 1 = 1 from rfl] using
      isGraphIso_descSubgraph_qNat hV (m := 2) (i := 1) (by decide)
  have hsim01 : sim (descSubgraph hV (qNat hV 2) (natEmbed hV 0))
      (descSubgraph hV (qNat hV 2) (natEmbed hV 1)) :=
    hreg.trans (hreg.of_isGraphIso hiso0)
      (hreg.trans (hreg.symm h12) (hreg.of_isGraphIso (isGraphIso_symm hV hiso1)))
  have h0_v : natEmbed hV 0 ∈ₛ graphVert hV (qNat hV 2) := by
    rw [graphVert_qNat]; exact (natEmbed_mem_iff_lt hV).mpr (by decide)
  have h1_v : natEmbed hV 1 ∈ₛ graphVert hV (qNat hV 2) := by
    rw [graphVert_qNat]; exact (natEmbed_mem_iff_lt hV).mpr (by decide)
  exact (by decide : 0 ≠ 1) (natEmbed_injective hV (h2_sim.2 _ _ h0_v h1_v hsim01))

/-- Parameterized **Theorem 5** (`main.tex:350-396`) for any `n ≥ 3`: `starIsoQB n 0 1` is
provably regular in `zfcMinusTheory`, `zfcMinusTheory + afaSimSentence (starIsoQB n 0 1)` is
consistent relative to `zfcMinusTheory`, and no provably regular bisimulation `ψ` has
$\mathrm{ZFC}^- \vdash \mathrm{AFA}^{\cong_{Q_n}^*} \leftrightarrow \mathrm{AFA}^\psi$. -/
theorem thm5_starIsoQ_of_le {n : ℕ} (hn : 3 ≤ n) :
    zfcMinusTheory.HilbertProves (isRegularGraphRelSentence (starIsoQB n 0 1)) ∧
      (zfcMinusTheory.IsSyntacticallyConsistent →
        Theory.IsSyntacticallyConsistent
          (insert (afaSimSentence (starIsoQB n 0 1)) zfcMinusTheory)) ∧
      ∀ ψ : Language.set.BoundedFormula Empty 2,
        zfcMinusTheory.HilbertProves (isRegularGraphRelSentence ψ ⊓ isBisimGraphRelSentence ψ) →
        zfcMinusTheory.IsSyntacticallyConsistent →
        ¬ zfcMinusTheory.HilbertProves
          ((afaSimSentence (starIsoQB n 0 1)).iff (afaSimSentence ψ)) := by
  refine ⟨hilbertProves_isRegularGraphRel_starIsoQ n, relConsistent_afa_starIsoQ hn, ?_⟩
  intro ψ hψ hcons hequiv
  obtain ⟨V⟩ :=
    PaperLib.FirstOrder.Language.Theory.isSyntacticallyConsistent_iff_isSatisfiable.mp
      (relConsistent_afa_starIsoQ hn hcons)
  have hV : (V : Type) ⊨ zfcMinusTheory := (Theory.model_iff zfcMinusTheory).mpr fun σ hσ ↦
    Theory.realize_sentence_of_mem (insert (afaSimSentence (starIsoQB n 0 1)) zfcMinusTheory)
      (Set.mem_insert_of_mem _ hσ)
  have hafa_Q : IsAFASim hV (starIsoQ hV n) := by
    have hsat := (realize_afaSimSentence hV (starIsoQB n 0 1)).mp
      (Theory.realize_sentence_of_mem (insert (afaSimSentence (starIsoQB n 0 1)) zfcMinusTheory)
        (Set.mem_insert _ _))
    simpa only [realize_starIsoQB hV, Matrix.cons_val_zero, Matrix.cons_val_one] using hsat
  have hreg_ψ : IsRegularGraphRel hV (semGraphRel hV ψ) :=
    (realize_isRegularGraphRelSentence hV ψ).mp
      (by simpa only [Sentence.Realize, Formula.Realize,
            Subsingleton.elim (default : Empty → (V : Type)) Empty.elim] using
          hψ.and_left.sound (V : Type) default)
  have hbisim_ψ : IsBisimGraphRel hV (semGraphRel hV ψ) :=
    (realize_isBisimGraphRelSentence hV ψ).mp
      (by simpa only [Sentence.Realize, Formula.Realize,
            Subsingleton.elim (default : Empty → (V : Type)) Empty.elim] using
          hψ.and_right.sound (V : Type) default)
  have heqV : V ⊨ ((afaSimSentence (starIsoQB n 0 1)).iff (afaSimSentence ψ)) := by
    simpa only [Sentence.Realize, Formula.Realize,
      Subsingleton.elim (default : Empty → (V : Type)) Empty.elim] using
      hequiv.sound (V : Type) default
  have heqV' : ((V : Type) ⊨ afaSimSentence (starIsoQB n 0 1)) ↔
      ((V : Type) ⊨ afaSimSentence ψ) := Formula.realize_iff.mp heqV
  rw [realize_afaSimSentence hV, realize_afaSimSentence hV] at heqV'
  have hafa_ψ : IsAFASim hV (semGraphRel hV ψ) :=
    heqV'.mp (by
      simpa only [realize_starIsoQB hV, Matrix.cons_val_zero, Matrix.cons_val_one] using hafa_Q)
  exact afa_starIsoQ_imp_not_afa_bisim hV hn hreg_ψ hbisim_ψ hafa_Q hafa_ψ

/-- **Theorem 5** (`main.tex:350-352`, existential statement): there exists a graph relation
formula `φ` such that $\mathrm{ZFC}^- \vdash \text{"}\varphi\text{ is regular"}$,
$\mathrm{ZFC}^- + \mathrm{AFA}^\varphi$ is consistent relative to $\mathrm{ZFC}^-$, and for
every formula `ψ` such that $\mathrm{ZFC}^- \vdash \text{"}\psi\text{ is a regular
bisimulation"}$, if $\mathrm{ZFC}^-$ is consistent then
$\mathrm{ZFC}^- \nvdash \mathrm{AFA}^\varphi \leftrightarrow \mathrm{AFA}^\psi$. -/
theorem thm5_starIsoQ :
    ∃ φ : Language.set.BoundedFormula Empty 2,
      zfcMinusTheory.HilbertProves (isRegularGraphRelSentence φ) ∧
        (zfcMinusTheory.IsSyntacticallyConsistent →
          Theory.IsSyntacticallyConsistent (insert (afaSimSentence φ) zfcMinusTheory)) ∧
        ∀ ψ : Language.set.BoundedFormula Empty 2,
          zfcMinusTheory.HilbertProves
            (isRegularGraphRelSentence ψ ⊓ isBisimGraphRelSentence ψ) →
          zfcMinusTheory.IsSyntacticallyConsistent →
          ¬ zfcMinusTheory.HilbertProves ((afaSimSentence φ).iff (afaSimSentence ψ)) :=
  ⟨starIsoQB 3 0 1, thm5_starIsoQ_of_le (le_refl 3)⟩

/-- `zfcMinusTheory` is syntactically consistent in Lean (witnessed by `ZFSet.{0}`). -/
theorem zfcMinusTheory_isSyntacticallyConsistent : zfcMinusTheory.IsSyntacticallyConsistent :=
  PaperLib.FirstOrder.Language.Theory.IsSatisfiable.isSyntacticallyConsistent
    (@Theory.Model.isSatisfiable _ zfcMinusTheory ZFSet.{0} _ _
      ZFSet.model_zfcMinusTheory)

/-- Negative answer to **Question 1** (`main.tex:101-105`, `404`). -/
theorem not_question1 : ¬ Question1 := by
  intro hQ1
  rw [question1_iff] at hQ1
  obtain ⟨hreg, hrel, hnot⟩ := thm5_starIsoQ_of_le (le_refl 3)
  obtain ⟨ψ, hψ⟩ := hQ1 (starIsoQB 3 0 1) hreg hrel
  have hrb := hψ.and_left.and_intro hψ.and_right.and_left
  have heq := hψ.and_right.and_right
  exact hnot ψ hrb zfcMinusTheory_isSyntacticallyConsistent heq

/-- **Corollary 4** (`main.tex:398-400`, semantic form): the converse of Corollary 2 fails —
there exists a regular graph relation having the set property that is not a bisimulation. -/
theorem cor4_not_converse_cor2 {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) :
    ¬ ∀ sim : V → V → Prop,
      IsRegularGraphRel hV sim → HasSetProperty hV sim → IsBisimGraphRel hV sim :=
  fun h ↦ not_isBisimGraphRel_starIsoQ hV (le_refl 3)
    (h (starIsoQ hV 3) (isRegularGraphRel_starIsoQ hV 3) (hasSetProperty_starIsoQ hV (le_refl 3)))

/-- **Corollary 4** (`main.tex:398-400`, syntactic form): there exists a graph relation formula `φ`
such that $\mathrm{ZFC}^-$ proves `φ` is regular and has the set property, yet (assuming
consistency of $\mathrm{ZFC}^-$) $\mathrm{ZFC}^-$ does not prove `φ` is a bisimulation. -/
theorem cor4_not_converse_cor2_syntactic :
    ∃ φ : Language.set.BoundedFormula Empty 2,
      zfcMinusTheory.HilbertProves (isRegularGraphRelSentence φ ⊓ hasSetPropertySentence φ) ∧
        (zfcMinusTheory.IsSyntacticallyConsistent →
          ¬ zfcMinusTheory.HilbertProves (isBisimGraphRelSentence φ)) := by
  refine ⟨starIsoQB 3 0 1,
    (hilbertProves_isRegularGraphRel_starIsoQ 3).and_intro
      (hilbertProves_hasSetProperty_starIsoQ (le_refl 3)),
    fun hcons hbis ↦ ?_⟩
  obtain ⟨V⟩ :=
    PaperLib.FirstOrder.Language.Theory.isSyntacticallyConsistent_iff_isSatisfiable.mp hcons
  have hV : (V : Type) ⊨ zfcMinusTheory := V.is_model
  have hbisV : IsBisimGraphRel hV (semGraphRel hV (starIsoQB 3 0 1)) :=
    (realize_isBisimGraphRelSentence hV (starIsoQB 3 0 1)).mp
      (by simpa only [Sentence.Realize, Formula.Realize,
            Subsingleton.elim (default : Empty → (V : Type)) Empty.elim] using
          hbis.sound (V : Type) default)
  rw [semGraphRel_starIsoQB] at hbisV
  exact not_isBisimGraphRel_starIsoQ hV (le_refl 3) hbisV

/-- Remark (`main.tex:402`): for `n ≥ 3`, an APG `g` is $\cong_{Q_n}^*$-extensional if and only
if `g` is $\cong^*$-extensional and has no descendant subgraph isomorphic to `Q_n`. -/
theorem isGraphSimExt_starIsoQ_iff {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (hn : 3 ≤ n) {g : V} :
    IsGraphSimExt hV (starIsoQ hV n) g ↔
      IsGraphSimExt hV (starIso hV) g ∧
        ∀ a : V, a ∈ₛ graphVert hV g → ¬ IsGraphIso hV (descSubgraph hV g a) (qNat hV n) := by
  have hregQ := isRegularGraphRel_starIsoQ hV n
  have hregS := isRegularGraphRel_starIso hV
  constructor
  · intro hext
    refine ⟨⟨hext.isAPG, fun a₁ a₂ ha₁ ha₂ hs ↦
        hext.2 a₁ a₂ ha₁ ha₂ ⟨hs.1, hs.2.1, Or.inl hs⟩⟩, fun a ha hiso ↦ ?_⟩
    exact not_isGraphSimExt_starIsoQ_qNat hV (by omega)
      (isGraphSimExt_of_isGraphIso hV hregQ (isGraphIso_symm hV hiso)
        (isGraphSimExt_descSubgraph hV hext ha))
  · rintro ⟨hext, hno⟩
    refine ⟨hext.isAPG, fun a₁ a₂ ha₁ ha₂ hsim ↦ ?_⟩
    rcases hsim.2.2 with hs | ⟨h1, h2⟩
    · exact hext.2 a₁ a₂ ha₁ ha₂ hs
    · have iso_q1 : ∀ {a : V}, a ∈ₛ graphVert hV g →
          (IsGraphIso hV (descSubgraph hV g a) (qNat hV 1) ∨
            IsGraphIso hV (descSubgraph hV g a) (rootExt hV (qNat hV 1)) ∨
            IsGraphIso hV (descSubgraph hV g a) (qNat hV n) ∨
            IsGraphIso hV (descSubgraph hV g a) (rootExt hV (qNat hV n))) →
          IsGraphIso hV (descSubgraph hV g a) (qNat hV 1) := by
        intro a ha hmem
        have hga_ext : IsGraphExt hV (descSubgraph hV g a) :=
          isGraphExt_of_isGraphSimExt hV hregS (isGraphSimExt_descSubgraph hV hext ha)
        rcases hmem with h | h | h | h
        · exact h
        · exact (not_isGraphExt_rootExt_qNat hV (le_refl 1)
            (isGraphExt_of_isGraphIso hV (isGraphIso_symm hV h) hga_ext)).elim
        · exact (hno a ha h).elim
        · exact (not_isGraphExt_rootExt_qNat hV (by omega : 1 ≤ n)
            (isGraphExt_of_isGraphIso hV (isGraphIso_symm hV h) hga_ext)).elim
      exact hext.2 a₁ a₂ ha₁ ha₂ (hregS.of_isGraphIso
        (isGraphIso_trans hV (iso_q1 ha₁ h1) (isGraphIso_symm hV (iso_q1 ha₂ h2))))

/-- Remark (`main.tex:402`): for `n ≥ 3`, $\mathrm{AFA}^{\cong_{Q_n}^*}$ holds if and only if
every APG `g` is an exact picture iff `g` is $\cong^*$-extensional and has no descendant subgraph
isomorphic to `Q_n`. -/
theorem afa_starIsoQ_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (hn : 3 ≤ n) :
    IsAFASim hV (starIsoQ hV n) ↔
      ∀ g : V, IsAPG hV g → (IsExactPic hV g ↔
        IsGraphSimExt hV (starIso hV) g ∧
          ∀ a : V, a ∈ₛ graphVert hV g → ¬ IsGraphIso hV (descSubgraph hV g a) (qNat hV n)) :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    iff_congr Iff.rfl (isGraphSimExt_starIsoQ_iff hV hn)

end MainResults

end Papers.arxiv_2608_21682
