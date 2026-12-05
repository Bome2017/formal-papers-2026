module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daheng Ju, "A new kind of anti-foundation
   axioms", arXiv:2608.21682 (v1), https://arxiv.org/abs/2608.21682v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21682.StarGraphs

/-!
# Conditions `(i)`, `(i^+)`, `(i_Q^+)`, `(ii)`, and Corollary 5

This module formalizes the internal and global set-property regularity conditions and Corollary 5
from Section 5 of Daheng Ju, *A new kind of anti-foundation axioms* (`arXiv:2608.21682`):

1. **Descendant-closed APG sets**: `IsDescClosedAPGSet` and closure under `descSubgraphSet` and
   `unionSet`.
2. **Internal and global conditions**: `RelSetPropCond1On`, `RelCondIPlusOn`, `RelCondIQPlusOn`,
   `RelSetPropCond2On`, `CondIPlus`, `CondIQPlus`, and their mutual implications.
3. **Syntactic formulas**: `relSetPropCond1OnB`, `relCondIPlusOnB`, `relCondIQPlusOnB`,
   `relSetPropCond2OnB`, and `relExistB`.
4. **Corollary 5 and $\cong^*$ properties**: `relSetPropCond2On_of_relCondIPlusOn`,
   `condII_of_condIPlus`, `not_isGraphExt_of_starIso_nonStar`, and `condIPlus_starIso`.

## Main declarations

* `Papers.arxiv_2608_21682.IsDescClosedAPGSet`
* `Papers.arxiv_2608_21682.RelSetPropCond1On`, `RelCondIPlusOn`, `RelCondIQPlusOn`,
  `RelSetPropCond2On`, `CondIPlus`, `CondIQPlus`
* `Papers.arxiv_2608_21682.relSetPropCond1OnB`, `relCondIPlusOnB`, `relCondIQPlusOnB`,
  `relSetPropCond2OnB`, `relExistB`
* `Papers.arxiv_2608_21682.condII_of_condIPlus`,
  `Papers.arxiv_2608_21682.relSetPropCond2On_of_relCondIPlusOn`,
  `Papers.arxiv_2608_21682.condIPlus_starIso`

## Source correspondence

* `main.tex` (`arXiv:2608.21682`): Section 5 (`420–423`, `459`,
  `495–497`, `502`, `505`).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2608_21682

open FirstOrder FirstOrder.Language

/-! ### 1. Internal and Global Conditions `(i)`, `(i^+)`, `(i_Q^+)`, and `(ii)` -/

section ConditionsSection

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- A set `s` in `V` is a descendant-closed set of APGs. -/
def IsDescClosedAPGSet (s : V) : Prop :=
  ∀ g : V, g ∈ₛ s → IsAPG hV g ∧ ∀ a : V, a ∈ₛ graphVert hV g → descSubgraph hV g a ∈ₛ s

theorem isDescClosedAPGSet_def (s : V) : IsDescClosedAPGSet hV s =
    (∀ g : V, g ∈ₛ s → IsAPG hV g ∧ ∀ a : V, a ∈ₛ graphVert hV g → descSubgraph hV g a ∈ₛ s) :=
  by rw [IsDescClosedAPGSet]

@[simp] theorem isDescClosedAPGSet_iff {s : V} : IsDescClosedAPGSet hV s ↔
    ∀ g : V, g ∈ₛ s → IsAPG hV g ∧ ∀ a : V, a ∈ₛ graphVert hV g → descSubgraph hV g a ∈ₛ s :=
  Iff.rfl

/-- `descSubgraphSet hV g` is descendant-closed whenever `g` is an APG. -/
theorem isDescClosedAPGSet_descSubgraphSet {g : V} (hg : IsAPG hV g) :
    IsDescClosedAPGSet hV (descSubgraphSet hV g) := fun _ hx ↦ by
  obtain ⟨a, ha, rfl⟩ := (setMem_descSubgraphSet_iff hV).mp hx
  refine ⟨isAPG_descSubgraph hV hg.isDirectedGraph ha, fun c hc ↦ ?_⟩
  rw [descSubgraph_descSubgraph hV hg.isDirectedGraph ha hc]
  exact (setMem_descSubgraphSet_iff hV).mpr
    ⟨c, ((setMem_graphVert_descSubgraph_iff hV).mp hc).1, rfl⟩

/-- Union of two descendant-closed APG sets is descendant-closed. -/
theorem isDescClosedAPGSet_union {s₁ s₂ : V} (hs₁ : IsDescClosedAPGSet hV s₁)
    (hs₂ : IsDescClosedAPGSet hV s₂) : IsDescClosedAPGSet hV (unionSet hV s₁ s₂) := fun x hx ↦
  ((setMem_unionSet_iff hV).mp hx).elim
    (fun h ↦ ⟨(hs₁ x h).1, fun a ha ↦ (setMem_unionSet_iff hV).mpr (Or.inl ((hs₁ x h).2 a ha))⟩)
    (fun h ↦ ⟨(hs₂ x h).1, fun a ha ↦ (setMem_unionSet_iff hV).mpr (Or.inr ((hs₂ x h).2 a ha))⟩)

/-- `descSubgraphSet hV g ∪ descSubgraphSet hV g'` is descendant-closed for APGs `g, g'`. -/
theorem isDescClosedAPGSet_union_descSubgraphSet {g g' : V} (hg : IsAPG hV g)
    (hg' : IsAPG hV g') :
    IsDescClosedAPGSet hV (unionSet hV (descSubgraphSet hV g) (descSubgraphSet hV g')) :=
  isDescClosedAPGSet_union hV (isDescClosedAPGSet_descSubgraphSet hV hg)
    (isDescClosedAPGSet_descSubgraphSet hV hg')

/-- Elements of `descSubgraphSet hV u` remain in a descendant-closed set `s` containing `u`. -/
theorem descSubgraphSet_subset_of_mem {s u z : V} (hs : IsDescClosedAPGSet hV s)
    (hu : u ∈ₛ s) (hz : z ∈ₛ descSubgraphSet hV u) : z ∈ₛ s :=
  let ⟨_, ha, heq⟩ := (setMem_descSubgraphSet_iff hV).mp hz; heq ▸ (hs u hu).2 _ ha

/-- Any APG `g` belongs to its own descendant subgraph set `descSubgraphSet hV g`. -/
theorem mem_descSubgraphSet_self {g : V} (hg : IsAPG hV g) : g ∈ₛ descSubgraphSet hV g :=
  (setMem_descSubgraphSet_iff hV).mpr
    ⟨graphPoint hV g, hg.point_mem, (descSubgraph_point hV hg).symm⟩

/-- Commutativity of `unionSet` inside `V`. -/
theorem unionSet_comm {a b : V} : unionSet hV a b = unionSet hV b a :=
  ext_of_model hV fun _ ↦ by simp only [setMem_unionSet_iff, or_comm]

/-- Internal condition `(i)` (`main.tex:420,428`) for a binary relation set `b` on `s`. -/
def RelSetPropCond1On (b s : V) : Prop :=
  ∀ g g' : V, g ∈ₛ s → g' ∈ₛ s → ¬ IsGraphIso hV g g' → kuratowskiPair hV g g' ∈ₛ b →
    ¬ IsRelSimExtOn hV b g ∨ ¬ IsRelSimExtOn hV b g'

@[simp] theorem relSetPropCond1On_iff {b s : V} : RelSetPropCond1On hV b s ↔
    ∀ g g' : V, g ∈ₛ s → g' ∈ₛ s → ¬ IsGraphIso hV g g' → kuratowskiPair hV g g' ∈ₛ b →
      ¬ IsRelSimExtOn hV b g ∨ ¬ IsRelSimExtOn hV b g' := Iff.rfl

/-- Internal condition `(i^+)` (`main.tex:459`) for a binary relation set `b` on `s`. -/
def RelCondIPlusOn (b s : V) : Prop :=
  ∀ g g' : V, g ∈ₛ s → g' ∈ₛ s → ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' →
    ¬ IsGraphIso hV g g' → kuratowskiPair hV g g' ∈ₛ b →
    ¬ IsRelSimExtOn hV b g ∧ ¬ IsRelSimExtOn hV b g'

@[simp] theorem relCondIPlusOn_iff {b s : V} : RelCondIPlusOn hV b s ↔
    ∀ g g' : V, g ∈ₛ s → g' ∈ₛ s → ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' →
      ¬ IsGraphIso hV g g' → kuratowskiPair hV g g' ∈ₛ b →
      ¬ IsRelSimExtOn hV b g ∧ ¬ IsRelSimExtOn hV b g' := Iff.rfl

/-- Internal condition `(i_Q^+)` (`main.tex:502`) for a binary relation set `b` on `s`. -/
def RelCondIQPlusOn (q b s : V) : Prop :=
  ∀ g g' : V, g ∈ₛ s → g' ∈ₛ s → ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' →
    ¬ IsGraphIso hV g g' → kuratowskiPair hV g g' ∈ₛ b →
    (IsGraphIso hV g q ∨ ¬ IsRelSimExtOn hV b g) ∧ (IsGraphIso hV g' q ∨ ¬ IsRelSimExtOn hV b g')

@[simp] theorem relCondIQPlusOn_iff {q b s : V} : RelCondIQPlusOn hV q b s ↔
    ∀ g g' : V, g ∈ₛ s → g' ∈ₛ s → ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' →
      ¬ IsGraphIso hV g g' → kuratowskiPair hV g g' ∈ₛ b →
      (IsGraphIso hV g q ∨ ¬ IsRelSimExtOn hV b g) ∧
        (IsGraphIso hV g' q ∨ ¬ IsRelSimExtOn hV b g') := Iff.rfl

/-- Internal condition `(ii)` (`main.tex:422,428`) for a binary relation set `b` on `s`. -/
def RelSetPropCond2On (b s : V) : Prop :=
  ∀ g a : V, g ∈ₛ s → HasParentlessPoint hV g → a ∈ₛ graphVert hV g → a ≠ graphPoint hV g →
    ¬ approxRel hV g (descSubgraph hV g a) → kuratowskiPair hV g (descSubgraph hV g a) ∈ₛ b →
    ∃ b₁ c₁ : V, b₁ ∈ₛ graphVert hV g ∧ b₁ ≠ graphPoint hV g ∧ c₁ ∈ₛ graphVert hV g ∧
      c₁ ≠ graphPoint hV g ∧ b₁ ≠ c₁ ∧ kuratowskiPair hV (descSubgraph hV g b₁)
      (descSubgraph hV g c₁) ∈ₛ b

@[simp] theorem relSetPropCond2On_iff {b s : V} : RelSetPropCond2On hV b s ↔
    ∀ g a : V, g ∈ₛ s → HasParentlessPoint hV g → a ∈ₛ graphVert hV g → a ≠ graphPoint hV g →
      ¬ approxRel hV g (descSubgraph hV g a) → kuratowskiPair hV g (descSubgraph hV g a) ∈ₛ b →
      ∃ b₁ c₁ : V, b₁ ∈ₛ graphVert hV g ∧ b₁ ≠ graphPoint hV g ∧ c₁ ∈ₛ graphVert hV g ∧
        c₁ ≠ graphPoint hV g ∧ b₁ ≠ c₁ ∧ kuratowskiPair hV (descSubgraph hV g b₁)
        (descSubgraph hV g c₁) ∈ₛ b := Iff.rfl

/-- Global condition `(i^+)` (`main.tex:459`). -/
def CondIPlus (sim : V → V → Prop) : Prop :=
  ∀ g g' : V, ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' → ¬ IsGraphIso hV g g' → sim g g' →
    ¬ IsGraphSimExt hV sim g ∧ ¬ IsGraphSimExt hV sim g'

@[simp] theorem condIPlus_iff {sim : V → V → Prop} : CondIPlus hV sim ↔
    ∀ g g' : V, ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' → ¬ IsGraphIso hV g g' → sim g g' →
      ¬ IsGraphSimExt hV sim g ∧ ¬ IsGraphSimExt hV sim g' := Iff.rfl

/-- Global condition `(i_Q^+)` (`main.tex:502`). -/
def CondIQPlus (q : V) (sim : V → V → Prop) : Prop :=
  ∀ g g' : V, ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' → ¬ IsGraphIso hV g g' → sim g g' →
    (IsGraphIso hV g q ∨ ¬ IsGraphSimExt hV sim g) ∧
      (IsGraphIso hV g' q ∨ ¬ IsGraphSimExt hV sim g')

@[simp] theorem condIQPlus_iff {q : V} {sim : V → V → Prop} : CondIQPlus hV q sim ↔
    ∀ g g' : V, ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' → ¬ IsGraphIso hV g g' → sim g g' →
      (IsGraphIso hV g q ∨ ¬ IsGraphSimExt hV sim g) ∧
        (IsGraphIso hV g' q ∨ ¬ IsGraphSimExt hV sim g') := Iff.rfl

private lemma not_isRelSimExtOn_of_isStarGraph {b s g : V} (hs : IsDescClosedAPGSet hV s)
    (hreg : IsRegularRelOn hV b s) (hg_s : g ∈ₛ s) (hstar : IsStarGraph hV g) :
    ¬ IsRelSimExtOn hV b g := fun hext ↦ by
  obtain ⟨_, a, ha, hane, hap⟩ := (isStarGraph_iff_hasParentlessPoint_exists_approxRel hV).mp hstar
  have hg := (hs g hg_s).1
  exact hane (hext.2 _ a hg.point_mem ha (by
    rw [descSubgraph_point hV hg]; exact hreg.2.2.1 _ _ hg_s ((hs g hg_s).2 a ha) hap)).symm

theorem condI_of_condIPlus {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim)
    (h : CondIPlus hV sim) : SetPropCond1 hV sim :=
  (setPropCond1_iff_nonStar hV hreg).mpr fun g g' hg hg' hniso hsim ↦
    Or.inl (h g g' hg hg' hniso hsim).1

theorem condIQPlus_of_condIPlus {q : V} {sim : V → V → Prop} (h : CondIPlus hV sim) :
    CondIQPlus hV q sim := fun g g' hg hg' hniso hsim ↦
  let ⟨h1, h2⟩ := h g g' hg hg' hniso hsim; ⟨Or.inr h1, Or.inr h2⟩

theorem condI_of_condIQPlus {q : V} {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim)
    (h : CondIQPlus hV q sim) : SetPropCond1 hV sim :=
  (setPropCond1_iff_nonStar hV hreg).mpr fun g g' hg hg' hniso hsim ↦
    let ⟨h1, h2⟩ := h g g' hg hg' hniso hsim
    h1.elim (fun hgq ↦ Or.inr (h2.resolve_left fun hg'q ↦
      hniso (isGraphIso_trans hV hgq (isGraphIso_symm hV hg'q)))) Or.inl

theorem relCondIQPlusOn_of_relCondIPlusOn {q b s : V} (h : RelCondIPlusOn hV b s) :
    RelCondIQPlusOn hV q b s := fun g g' hg_s hg'_s hg hg' hniso hmem ↦
  let ⟨h1, h2⟩ := h g g' hg_s hg'_s hg hg' hniso hmem; ⟨Or.inr h1, Or.inr h2⟩

theorem relSetPropCond1On_of_relCondIQPlusOn {q b s : V} (hs : IsDescClosedAPGSet hV s)
    (hreg : IsRegularRelOn hV b s) (h : RelCondIQPlusOn hV q b s) :
    RelSetPropCond1On hV b s := fun g g' hg_s hg'_s hniso hmem ↦ by
  by_cases hg : IsStarGraph hV g
  · exact Or.inl (not_isRelSimExtOn_of_isStarGraph hV hs hreg hg_s hg)
  · by_cases hg' : IsStarGraph hV g'
    · exact Or.inr (not_isRelSimExtOn_of_isStarGraph hV hs hreg hg'_s hg')
    · obtain ⟨h1, h2⟩ := h g g' hg_s hg'_s hg hg' hniso hmem
      exact h1.elim (fun hgq ↦ Or.inr (h2.resolve_left fun hg'q ↦
        hniso (isGraphIso_trans hV hgq (isGraphIso_symm hV hg'q)))) Or.inl

theorem relSetPropCond1On_of_relCondIPlusOn {b s : V} (hs : IsDescClosedAPGSet hV s)
    (hreg : IsRegularRelOn hV b s) (h : RelCondIPlusOn hV b s) : RelSetPropCond1On hV b s :=
  relSetPropCond1On_of_relCondIQPlusOn hV hs hreg (relCondIQPlusOn_of_relCondIPlusOn (q := b) hV h)

end ConditionsSection

/-! ### 2. Syntactic Bounded Formulas for Internal Conditions -/

section ConditionsFormulas

private def relSetPropCond1OnB2 : Language.set.BoundedFormula Empty 2 :=
  let b4 : Fin 4 := (0 : Fin 2).castSucc.castSucc
  let g4 : Fin 4 := (Fin.last 2).castSucc; let g'4 : Fin 4 := Fin.last 3
  BoundedFormula.bdAllB 1 (BoundedFormula.bdAllB (1 : Fin 2).castSucc
    ((BoundedFormula.isGraphIsoB g4 g'4).not ⟹ BoundedFormula.isAppliedB b4 g4 g'4 ⟹
      ((BoundedFormula.isRelSimExtOnB b4 g4).not ⊔ (BoundedFormula.isRelSimExtOnB b4 g'4).not)))

/-- Syntactic `Language.set.BoundedFormula` asserting `RelSetPropCond1On hV (xs b) (xs s)`. -/
def relSetPropCond1OnB {n : ℕ} (b s : Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.plug2 relSetPropCond1OnB2 b s

@[simp] theorem realize_relSetPropCond1OnB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (b s : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (relSetPropCond1OnB b s).Realize v xs ↔ RelSetPropCond1On hV (xs b) (xs s) := by
  simp only [relSetPropCond1OnB, relSetPropCond1OnB2, BoundedFormula.realize_plug2,
    BoundedFormula.realize_bdAllB, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_isGraphIsoB hV, BoundedFormula.realize_isAppliedB,
    BoundedFormula.realize_sup, BoundedFormula.realize_isRelSimExtOnB hV,
    isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, relSetPropCond1On_iff]
  exact ⟨fun h g g' hgs hg's hniso hmem ↦ h g hgs g' hg's hniso ⟨_, hmem, rfl⟩,
    fun h g hgs g' hg's hniso ⟨_, hmem, heq⟩ ↦ h g g' hgs hg's hniso (heq ▸ hmem)⟩

private def relCondExB3 (exG exG' : Language.set.BoundedFormula Empty 5) :
    Language.set.BoundedFormula Empty 3 :=
  let b5 : Fin 5 := (1 : Fin 3).castSucc.castSucc
  let g5 : Fin 5 := (Fin.last 3).castSucc; let g'5 : Fin 5 := Fin.last 4
  BoundedFormula.bdAllB 2 (BoundedFormula.bdAllB (2 : Fin 3).castSucc
    ((isStarGraphB g5).not ⟹ (isStarGraphB g'5).not ⟹
      (BoundedFormula.isGraphIsoB g5 g'5).not ⟹ BoundedFormula.isAppliedB b5 g5 g'5 ⟹
      ((exG ⊔ (BoundedFormula.isRelSimExtOnB b5 g5).not) ⊓
        (exG' ⊔ (BoundedFormula.isRelSimExtOnB b5 g'5).not))))

private lemma realize_relCondExB3 {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (exG exG' : Language.set.BoundedFormula Empty 5)
    (Ex : V → V → Prop)
    (hEx : ∀ (q b s g g' : V),
      (exG.Realize Empty.elim (Fin.snoc (Fin.snoc ![q, b, s] g) g') ↔ Ex q g) ∧
      (exG'.Realize Empty.elim (Fin.snoc (Fin.snoc ![q, b, s] g) g') ↔ Ex q g'))
    {n : ℕ} (q b s : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (BoundedFormula.plug3 (relCondExB3 exG exG') q b s).Realize v xs ↔
      ∀ g g' : V, g ∈ₛ xs s → g' ∈ₛ xs s → ¬ IsStarGraph hV g → ¬ IsStarGraph hV g' →
        ¬ IsGraphIso hV g g' → kuratowskiPair hV g g' ∈ₛ xs b →
        (Ex (xs q) g ∨ ¬ IsRelSimExtOn hV (xs b) g) ∧
          (Ex (xs q) g' ∨ ¬ IsRelSimExtOn hV (xs b) g') := by
  have hv : v = Empty.elim := Subsingleton.elim _ _; subst hv
  simp only [relCondExB3, BoundedFormula.realize_plug3, BoundedFormula.realize_bdAllB,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_isStarGraphB hV,
    BoundedFormula.realize_isGraphIsoB hV, BoundedFormula.realize_isAppliedB,
    BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_isRelSimExtOnB hV, isKuratowskiPair_iff_eq hV, Fin.snoc_last,
    Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine ⟨fun h g g' hgs hg's hsg hsg' hniso hmem ↦ ?_,
    fun h g hgs g' hg's hsg hsg' hniso ⟨_, hmem, heq⟩ ↦ ?_⟩
  · have := h g hgs g' hg's hsg hsg' hniso ⟨_, hmem, rfl⟩
    rwa [(hEx (xs q) (xs b) (xs s) g g').1, (hEx (xs q) (xs b) (xs s) g g').2] at this
  · have := h g g' hgs hg's hsg hsg' hniso (heq ▸ hmem)
    rwa [(hEx (xs q) (xs b) (xs s) g g').1, (hEx (xs q) (xs b) (xs s) g g').2]

/-- Syntactic `Language.set.BoundedFormula` asserting `RelCondIPlusOn hV (xs b) (xs s)`. -/
def relCondIPlusOnB {n : ℕ} (b s : Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.plug3 (relCondExB3 ⊥ ⊥) b b s

@[simp] theorem realize_relCondIPlusOnB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (b s : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (relCondIPlusOnB b s).Realize v xs ↔ RelCondIPlusOn hV (xs b) (xs s) := by
  simpa [relCondIPlusOnB, relCondIPlusOn_iff] using
    realize_relCondExB3 hV ⊥ ⊥ (fun _ _ ↦ False) (fun _ _ _ _ _ ↦ by simp) b b s v xs

/-- Syntactic `Language.set.BoundedFormula` asserting `RelCondIQPlusOn hV (xs q) (xs b) (xs s)`. -/
def relCondIQPlusOnB {n : ℕ} (q b s : Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.plug3 (relCondExB3
    (BoundedFormula.isGraphIsoB (Fin.last 3).castSucc (0 : Fin 3).castSucc.castSucc)
    (BoundedFormula.isGraphIsoB (Fin.last 4) (0 : Fin 3).castSucc.castSucc)) q b s

@[simp] theorem realize_relCondIQPlusOnB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (q b s : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (relCondIQPlusOnB q b s).Realize v xs ↔ RelCondIQPlusOn hV (xs q) (xs b) (xs s) := by
  simpa [relCondIQPlusOnB, relCondIQPlusOn_iff] using realize_relCondExB3 hV _ _
    (fun q g ↦ IsGraphIso hV g q) (fun _ _ _ _ _ ↦ by simp) q b s v xs

private def relSetPropCond2OnB2 : Language.set.BoundedFormula Empty 2 :=
  let b2 : Fin 2 := 0; let s2 : Fin 2 := 1; let b3 := b2.castSucc; let g3 : Fin 3 := Fin.last 2
  let b4 := b3.castSucc; let g4 := g3.castSucc; let vg4 : Fin 4 := Fin.last 3
  let b5 := b4.castSucc; let g5 := g4.castSucc; let vg5 := vg4.castSucc; let pg5 : Fin 5 := 4
  let b6 := b5.castSucc; let g6 := g5.castSucc; let vg6 := vg5.castSucc
  let pg6 := pg5.castSucc; let a6 : Fin 6 := Fin.last 5; let b7 := b6.castSucc
  let g7 := g6.castSucc; let vg7 := vg6.castSucc; let pg7 := pg6.castSucc
  let ga7 : Fin 7 := Fin.last 6; let b8 := b7.castSucc; let g8 := g7.castSucc
  let vg8 := vg7.castSucc; let pg8 := pg7.castSucc; let b18 : Fin 8 := Fin.last 7
  let b9 := b8.castSucc; let g9 := g8.castSucc; let pg9 := pg8.castSucc; let b19 := b18.castSucc
  let c19 : Fin 9 := Fin.last 8; let b10 := b9.castSucc; let g10 := g9.castSucc
  let b110 := b19.castSucc; let c110 := c19.castSucc; let db10 : Fin 10 := Fin.last 9
  let b11 := b10.castSucc; let g11 := g10.castSucc; let c111 := c110.castSucc
  let db11 := db10.castSucc; let dc11 : Fin 11 := Fin.last 10
  BoundedFormula.bdAllB s2 (BoundedFormula.letExistsB (BoundedFormula.eqGraphVertB vg4 g3.castSucc)
    (BoundedFormula.letExistsB (BoundedFormula.eqGraphPointB pg5 g4.castSucc)
      (hasParentlessPointB g5 ⟹ BoundedFormula.bdAllB vg5 ((beq a6 pg6).not ⟹
        BoundedFormula.letExistsB (BoundedFormula.eqDescSubgraphB ga7 g6.castSucc a6.castSucc)
          ((BoundedFormula.approxRelB g7 ga7).not ⟹ BoundedFormula.isAppliedB b7 g7 ga7 ⟹
            BoundedFormula.bdExB vg7 ((beq b18 pg8).not ⊓ BoundedFormula.bdExB vg8
              ((beq c19 pg9).not ⊓ (beq b19 c19).not ⊓
                BoundedFormula.letExistsB (BoundedFormula.eqDescSubgraphB db10 g10 b110)
                  (BoundedFormula.letExistsB (BoundedFormula.eqDescSubgraphB dc11 g11 c111)
                    (BoundedFormula.isAppliedB b11 db11 dc11)))))))))

/-- Syntactic `Language.set.BoundedFormula` asserting `RelSetPropCond2On hV (xs b) (xs s)`. -/
def relSetPropCond2OnB {n : ℕ} (b s : Fin n) : Language.set.BoundedFormula Empty n :=
  BoundedFormula.plug2 relSetPropCond2OnB2 b s

@[simp] theorem realize_relSetPropCond2OnB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (b s : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (relSetPropCond2OnB b s).Realize v xs ↔ RelSetPropCond2On hV (xs b) (xs s) := by
  simp only [relSetPropCond2OnB, relSetPropCond2OnB2, BoundedFormula.realize_plug2,
    BoundedFormula.realize_bdAllB, BoundedFormula.realize_letExistsB,
    BoundedFormula.realize_eqGraphVertB hV, BoundedFormula.realize_eqGraphPointB hV,
    BoundedFormula.realize_imp, realize_hasParentlessPointB hV, BoundedFormula.realize_not,
    realize_beq, BoundedFormula.realize_eqDescSubgraphB hV, BoundedFormula.realize_approxRelB hV,
    BoundedFormula.realize_isAppliedB, BoundedFormula.realize_bdExB, BoundedFormula.realize_inf,
    isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, relSetPropCond2On_iff]
  refine ⟨fun h g a hgs hpp ha hane hnap hmem ↦ ?_, fun h g hgs ↦
    ⟨_, rfl, _, rfl, fun hpp a ha hane ↦ ⟨_, rfl, fun hnap ⟨_, hmem, heq⟩ ↦
      let ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, hmem'⟩ := h g a hgs hpp ha hane hnap (heq ▸ hmem)
      ⟨b₁, hb₁, hb₁ne, c₁, hc₁, ⟨hc₁ne, hbc⟩, _, rfl, _, rfl, _, hmem', rfl⟩⟩⟩⟩
  obtain ⟨_, rfl, _, rfl, h1⟩ := h g hgs; obtain ⟨_, rfl, h2⟩ := h1 hpp a ha hane
  obtain ⟨b₁, hb₁, hb₁ne, c₁, hc₁, ⟨hc₁ne, hbc⟩, _, rfl, _, rfl, _, hmem', heq'⟩ :=
    h2 hnap ⟨_, hmem, rfl⟩
  exact ⟨b₁, c₁, hb₁, hb₁ne, hc₁, hc₁ne, hbc, heq' ▸ hmem'⟩

/-- Generic existential witness formula over `G[G] ∪ G'[G']` parameterized by an internal
condition `cond`. -/
def relExistB {m : ℕ} (g g' : Fin m)
    (cond : Language.set.BoundedFormula Empty (m + 4)) : Language.set.BoundedFormula Empty m :=
  let sg : Fin (m + 1) := Fin.last m; let sg' : Fin (m + 2) := Fin.last (m + 1)
  let s : Fin (m + 3) := Fin.last (m + 2); let b : Fin (m + 4) := Fin.last (m + 3)
  BoundedFormula.isAPGB g ⊓ (BoundedFormula.isAPGB g' ⊓
    BoundedFormula.letExistsB (BoundedFormula.eqDescSubgraphSetB sg g.castSucc)
      (BoundedFormula.letExistsB (BoundedFormula.eqDescSubgraphSetB sg' g'.castSucc.castSucc)
        (BoundedFormula.letExistsB (BoundedFormula.isUnionB s sg.castSucc.castSucc sg'.castSucc)
          ((BoundedFormula.isRegularRelOnB b s.castSucc ⊓ cond ⊓
            relSetPropCond2OnB b s.castSucc ⊓
            BoundedFormula.isAppliedB b g.castSucc.castSucc.castSucc.castSucc
              g'.castSucc.castSucc.castSucc.castSucc).ex))))

/-- Realization equivalence for `relExistB`. -/
theorem realize_relExistB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {m : ℕ} (g g' : Fin m) (cond : Language.set.BoundedFormula Empty (m + 4))
    (Cond : (Fin m → V) → V → V → Prop)
    (hCond : ∀ (xs : Fin m → V) (sg sg' s b : V),
      s = unionSet hV (descSubgraphSet hV (xs g)) (descSubgraphSet hV (xs g')) →
      (cond.Realize Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs sg) sg') s) b) ↔
        Cond xs b s))
    (v : Empty → V) (xs : Fin m → V) :
    (relExistB g g' cond).Realize v xs ↔ IsAPG hV (xs g) ∧ IsAPG hV (xs g') ∧
      ∃ b : V, IsRegularRelOn hV b
          (unionSet hV (descSubgraphSet hV (xs g)) (descSubgraphSet hV (xs g'))) ∧
        Cond xs b (unionSet hV (descSubgraphSet hV (xs g)) (descSubgraphSet hV (xs g'))) ∧
        RelSetPropCond2On hV b
          (unionSet hV (descSubgraphSet hV (xs g)) (descSubgraphSet hV (xs g'))) ∧
        kuratowskiPair hV (xs g) (xs g') ∈ₛ b := by
  have hv : v = Empty.elim := Subsingleton.elim _ _; subst hv
  simp only [relExistB, BoundedFormula.realize_inf, BoundedFormula.realize_isAPGB hV,
    BoundedFormula.realize_letExistsB, BoundedFormula.realize_eqDescSubgraphSetB hV,
    BoundedFormula.realize_isUnionB, BoundedFormula.realize_ex,
    BoundedFormula.realize_isRegularRelOnB hV, realize_relSetPropCond2OnB hV,
    BoundedFormula.realize_isAppliedB, isKuratowskiPair_iff_eq hV, Fin.snoc_last,
    Fin.snoc_castSucc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, fun ⟨b, hr, hc, h2, hm⟩ ↦
    ⟨_, rfl, _, rfl, _, fun _ ↦ setMem_unionSet_iff hV, b,
      ⟨⟨hr, (hCond xs _ _ _ b rfl).mpr hc⟩, h2⟩, _, hm, rfl⟩⟩
  rintro ⟨_, rfl, _, rfl, u, hu, b, ⟨⟨hr, hc⟩, h2⟩, _, hm, rfl⟩
  have hu_eq : u = unionSet hV (descSubgraphSet hV (xs g)) (descSubgraphSet hV (xs g')) :=
    ext_of_model hV fun z ↦ (hu z).trans (setMem_unionSet_iff hV).symm
  exact ⟨b, hu_eq ▸ hr, by simpa [hu_eq] using (hCond xs _ _ _ b hu_eq).mp hc, hu_eq ▸ h2, hm⟩

end ConditionsFormulas

/-! ### 3. Corollary 5 (`(i^+) → (ii)`) and Properties of $\cong^*$ -/

section Corollary5Section

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Non-root vertex membership and `descSubgraph` collapse under `g[a]`. -/
theorem descSubgraph_nonroot_witness {g a b₁ c₁ : V} (hg : IsAPG hV g)
    (hpp : HasParentlessPoint hV g) (ha : a ∈ₛ graphVert hV g) (hane : a ≠ graphPoint hV g)
    (hb₁ : b₁ ∈ₛ graphVert hV (descSubgraph hV g a))
    (hc₁ : c₁ ∈ₛ graphVert hV (descSubgraph hV g a)) :
    b₁ ∈ₛ graphVert hV g ∧ b₁ ≠ graphPoint hV g ∧ c₁ ∈ₛ graphVert hV g ∧
      c₁ ≠ graphPoint hV g ∧ descSubgraph hV (descSubgraph hV g a) b₁ = descSubgraph hV g b₁ ∧
      descSubgraph hV (descSubgraph hV g a) c₁ = descSubgraph hV g c₁ :=
  ⟨((setMem_graphVert_descSubgraph_iff hV).mp hb₁).1,
    fun h ↦ not_point_mem_descSubgraph hV hpp hane (h ▸ hb₁),
    ((setMem_graphVert_descSubgraph_iff hV).mp hc₁).1,
    fun h ↦ not_point_mem_descSubgraph hV hpp hane (h ▸ hc₁),
    descSubgraph_descSubgraph hV hg.isDirectedGraph ha hb₁,
    descSubgraph_descSubgraph hV hg.isDirectedGraph ha hc₁⟩

/-- Reduction of condition `(ii)` to the non-\*-graph, non-isomorphic branch `g ≇ g[a]`. -/
theorem condII_nonStar_step {R : V → V → Prop} {g a : V} (hg : IsAPG hV g)
    (hR_symm : ∀ {x y : V}, R x y → R y x) (hR_trans : ∀ {x y z : V}, R x y → R y z → R x z)
    (hR_approx : ∀ {x y : V}, x ∈ₛ descSubgraphSet hV g → y ∈ₛ descSubgraphSet hV g →
      approxRel hV x y → R x y)
    (hR_iso : ∀ {x y : V}, x ∈ₛ descSubgraphSet hV g → y ∈ₛ descSubgraphSet hV g →
      IsGraphIso hV x y → R x y)
    (hpp : HasParentlessPoint hV g) (ha : a ∈ₛ graphVert hV g) (hane : a ≠ graphPoint hV g)
    (hnap : ¬ approxRel hV g (descSubgraph hV g a)) (hR_ga : R g (descSubgraph hV g a))
    (hnonext : ¬ IsStarGraph hV g → ¬ IsStarGraph hV (descSubgraph hV g a) →
      ¬ IsGraphIso hV g (descSubgraph hV g a) →
      ∃ b₁ c₁ : V, b₁ ∈ₛ graphVert hV g ∧ b₁ ≠ graphPoint hV g ∧ c₁ ∈ₛ graphVert hV g ∧
        c₁ ≠ graphPoint hV g ∧ b₁ ≠ c₁ ∧ R (descSubgraph hV g b₁) (descSubgraph hV g c₁)) :
    ∃ b₁ c₁ : V, b₁ ∈ₛ graphVert hV g ∧ b₁ ≠ graphPoint hV g ∧ c₁ ∈ₛ graphVert hV g ∧
      c₁ ≠ graphPoint hV g ∧ b₁ ≠ c₁ ∧ R (descSubgraph hV g b₁) (descSubgraph hV g c₁) := by
  have hga_s : descSubgraph hV g a ∈ₛ descSubgraphSet hV g :=
    (setMem_descSubgraphSet_iff hV).mpr ⟨a, ha, rfl⟩
  by_cases hstar : IsStarGraph hV g
  · obtain ⟨_, d, hd, hdne, hap_d⟩ :=
      (isStarGraph_iff_hasParentlessPoint_exists_approxRel hV).mp hstar
    exact ⟨d, a, hd, hdne, ha, hane, fun heq ↦ hnap (heq ▸ hap_d),
      hR_trans (hR_symm (hR_approx (mem_descSubgraphSet_self hV hg)
        ((setMem_descSubgraphSet_iff hV).mpr ⟨d, hd, rfl⟩) hap_d)) hR_ga⟩
  · by_cases hstar_a : IsStarGraph hV (descSubgraph hV g a)
    · obtain ⟨_, e, he, hene, hap_e⟩ :=
        (isStarGraph_iff_hasParentlessPoint_exists_approxRel hV).mp hstar_a
      have he_g : e ∈ₛ graphVert hV g := ((setMem_graphVert_descSubgraph_iff hV).mp he).1
      rw [descSubgraph_descSubgraph hV hg.isDirectedGraph ha he] at hap_e
      exact ⟨a, e, ha, hane, he_g, fun h ↦ not_point_mem_descSubgraph hV hpp hane (h ▸ he),
        fun h ↦ hene (h ▸ (graphPoint_descSubgraph hV g a).symm),
        hR_approx hga_s ((setMem_descSubgraphSet_iff hV).mpr ⟨e, he_g, rfl⟩) hap_e⟩
    · by_cases hiso : IsGraphIso hV g (descSubgraph hV g a)
      · obtain ⟨_, _, f, hf⟩ := hiso; let u := fnApp hV f a
        have hu_sub := (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha).2
        have hu_g : u ∈ₛ graphVert hV g := ((setMem_graphVert_descSubgraph_iff hV).mp hu_sub).1
        have hau : a ≠ u := fun h ↦ hane <| by
          have hinj := (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn
            (graphPoint hV g) a hg.point_mem ha
          rw [hf.2.1, graphPoint_descSubgraph] at hinj; exact (hinj h).symm
        have hiso_au := isGraphIso_descSubgraph hV hg
          (isAPG_descSubgraph hV hg.isDirectedGraph ha) hf ha
        rw [descSubgraph_descSubgraph hV hg.isDirectedGraph ha hu_sub] at hiso_au
        exact ⟨a, u, ha, hane, hu_g, fun h ↦ not_point_mem_descSubgraph hV hpp hane (h ▸ hu_sub),
          hau, hR_iso hga_s ((setMem_descSubgraphSet_iff hV).mpr ⟨u, hu_g, rfl⟩) hiso_au⟩
      · exact hnonext hstar hstar_a hiso

/-- Internal form of **Corollary 5**: on any descendant-closed APG set `s`, any regular relation `b`
satisfying `(i^+)` satisfies `(ii)`. -/
theorem relSetPropCond2On_of_relCondIPlusOn {b s : V} (hs : IsDescClosedAPGSet hV s)
    (hreg : IsRegularRelOn hV b s) (h : RelCondIPlusOn hV b s) :
    RelSetPropCond2On hV b s := fun g a hg_s hpp ha hane hnap hmem ↦ by
  have hg := (hs g hg_s).1; have hga_s : descSubgraph hV g a ∈ₛ s := (hs g hg_s).2 a ha
  have hsub_s : ∀ {x : V}, x ∈ₛ descSubgraphSet hV g → x ∈ₛ s := fun hx ↦
    let ⟨c, hc, heq⟩ := (setMem_descSubgraphSet_iff hV).mp hx; heq ▸ (hs g hg_s).2 c hc
  refine condII_nonStar_step hV (R := fun x y ↦ kuratowskiPair hV x y ∈ₛ b) hg
    (fun h1 ↦ hreg.2.1.symm h1) (fun h1 h2 ↦ hreg.2.1.trans h1 h2)
    (fun hx hy hap ↦ hreg.2.2.1 _ _ (hsub_s hx) (hsub_s hy) hap)
    (fun hx hy hiso ↦ hreg.2.2.2 _ _ (hsub_s hx) (hsub_s hy) hiso)
    hpp ha hane hnap hmem fun hstar hstar_a hiso ↦ by_contra fun hno ↦ by
      push Not at hno
      refine (h g (descSubgraph hV g a) hg_s hga_s hstar hstar_a hiso hmem).2
        ⟨(hs _ hga_s).1, fun d₁ d₂ hd₁ hd₂ hd_mem ↦ by_contra fun hdne ↦ ?_⟩
      have hd := descSubgraph_nonroot_witness hV hg hpp ha hane hd₁ hd₂
      rw [hd.2.2.2.2.1, hd.2.2.2.2.2] at hd_mem
      exact hno d₁ d₂ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hdne hd_mem

/-- **Corollary 5** (`main.tex:495-497`): `(i^+)` implies `(ii)` for any regular graph relation. -/
theorem condII_of_condIPlus {sim : V → V → Prop} (hreg : IsRegularGraphRel hV sim)
    (h : CondIPlus hV sim) : SetPropCond2 hV sim := by
  rw [setPropCond2_iff_exists_nonroot_sim hV hreg.isGraphRel]
  intro g a hpp ha hane hnap hsim; have hg := hreg.isGraphRel.isAPG_left hsim
  refine condII_nonStar_step hV (R := sim) hg hreg.symm hreg.trans (fun _ _ ↦ hreg.of_approxRel)
    (fun _ _ ↦ hreg.of_isGraphIso) hpp ha hane hnap hsim fun hstar hstar_a hiso ↦
      by_contra fun hno ↦ by
        push Not at hno
        refine (h g (descSubgraph hV g a) hstar hstar_a hiso hsim).2
          ⟨hreg.isGraphRel.isAPG_right hsim, fun d₁ d₂ hd₁ hd₂ hd_sim ↦ by_contra fun hdne ↦ ?_⟩
        have hd := descSubgraph_nonroot_witness hV hg hpp ha hane hd₁ hd₂
        rw [hd.2.2.2.2.1, hd.2.2.2.2.2] at hd_sim
        exact hno d₁ d₂ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hdne hd_sim

private lemma not_isGraphExt_of_starIso_nonStar_left {g g' : V}
    (hg_ns : ¬ IsStarGraph hV g) (hg'_ns : ¬ IsStarGraph hV g')
    (hniso : ¬ IsGraphIso hV g g') (hstar : starIso hV g g') : ¬ IsGraphExt hV g := by
  obtain ⟨hg, hg', hiso⟩ := hstar
  have hp : HasParent hV g (graphPoint hV g) := by_contra fun hnp ↦ by
    by_cases hp' : HasParent hV g' (graphPoint hV g')
    · rw [rootExt_of_not_hasParent hV hnp] at hiso
      exact hg_ns ((isStarGraph_iff hV).mpr ⟨g', hg', hp', hiso⟩)
    · rw [rootExt_of_not_hasParent hV hnp, rootExt_of_not_hasParent hV hp'] at hiso
      exact hniso hiso
  have hp' : HasParent hV g' (graphPoint hV g') := by_contra fun hnp' ↦ by
    rw [rootExt_of_not_hasParent hV hnp'] at hiso
    exact hg'_ns ((isStarGraph_iff hV).mpr ⟨g, hg, hp, isGraphIso_symm hV hiso⟩)
  obtain ⟨_, _, f, hf⟩ := hiso
  let pS := freshElem hV (graphVert hV g); let pS' := freshElem hV (graphVert hV g')
  have hpS_not : ¬ (pS ∈ₛ graphVert hV g) := freshElem_not_setMem hV _
  have hpS'_not : ¬ (pS' ∈ₛ graphVert hV g') := freshElem_not_setMem hV _
  have hpt_ext : graphPoint hV (rootExt hV g) = pS := by
    rw [rootExt_of_hasParent hV hp, graphPoint_mkGraph]
  have hpt_ext' : graphPoint hV (rootExt hV g') = pS' := by
    rw [rootExt_of_hasParent hV hp', graphPoint_mkGraph]
  have hv_ext : ∀ z : V, z ∈ₛ graphVert hV (rootExt hV g) ↔ z ∈ₛ graphVert hV g ∨ z = pS := fun z ↦
    by rw [rootExt_of_hasParent hV hp, graphVert_mkGraph, setMem_unionSet_iff,
      setMem_singletonSet_iff]
  have hv_ext' : ∀ z : V, z ∈ₛ graphVert hV (rootExt hV g') ↔ z ∈ₛ graphVert hV g' ∨ z = pS' :=
    fun z ↦ by rw [rootExt_of_hasParent hV hp', graphVert_mkGraph, setMem_unionSet_iff,
      setMem_singletonSet_iff]
  let finv := invFn hV f (graphVert hV (rootExt hV g)) (graphVert hV (rootExt hV g'))
  have hfinv := isGraphIsoFun_inv hV (isAPG_rootExt hV hg).point_mem hf
  have hpt'_in : graphPoint hV g' ∈ₛ graphVert hV (rootExt hV g') :=
    (hv_ext' _).mpr (Or.inl hg'.point_mem)
  let u := fnApp hV finv (graphPoint hV g')
  have hu_ne_pS : u ≠ pS := fun heq ↦ hpS'_not <|
    (hpt_ext' ▸ (isInjOn_iff_fnApp hV hfinv.1.isMapInto).mp hfinv.1.isInjOn _ _ hpt'_in
      (isAPG_rootExt hV hg').point_mem (heq.trans (hpt_ext.symm.trans hfinv.2.1.symm))) ▸
      hg'.point_mem
  have hu_g : u ∈ₛ graphVert hV g :=
    ((hv_ext u).mp (fnApp_mem_of_isMapInto hV hfinv.1.isMapInto hpt'_in).2).resolve_right hu_ne_pS
  have hu_ne_pt : u ≠ graphPoint hV g := fun hup ↦ by
    have hfx_ne : ∀ x : V, x ∈ₛ graphVert hV g → fnApp hV f x ≠ pS' := fun x hx heq ↦
      hpS_not ((hpt_ext ▸ (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn _ _
        ((hv_ext x).mpr (Or.inl hx)) (isAPG_rootExt hV hg).point_mem
        (heq.trans (hpt_ext'.symm.trans hf.2.1.symm))) ▸ hx)
    have hfx_g' : ∀ x : V, x ∈ₛ graphVert hV g → fnApp hV f x ∈ₛ graphVert hV g' := fun x hx ↦
      ((hv_ext' _).mp (fnApp_mem_of_isMapInto hV hf.1.isMapInto
        ((hv_ext x).mpr (Or.inl hx))).2).resolve_right (hfx_ne x hx)
    let fr := restrictFn hV f (graphVert hV g)
    have hfr_map : IsMapInto hV fr (graphVert hV g) (graphVert hV g') :=
      (isMapInto_iff hV).mpr ⟨fun p hpf ↦ by
          obtain ⟨hpf_mem, x', _, hx', heq⟩ := (setMem_restrictFn_iff hV).mp hpf
          have hfx := fnApp_eq_of_mem hV (isMapInto_isFn hV hf.1.isMapInto) (heq ▸ hpf_mem)
          exact ⟨x', fnApp hV f x', hx', hfx_g' x' hx', heq ▸ hfx ▸ rfl⟩,
        fun x hx ↦ let hfx := fnApp_mem_of_isMapInto hV hf.1.isMapInto ((hv_ext x).mpr (Or.inl hx))
          ⟨fnApp hV f x, (setMem_restrictFn_iff hV).mpr ⟨hfx.1, x, _, hx, rfl⟩, fun y hy ↦
            (isMapInto_isFn hV hf.1.isMapInto).2 x y _ ((setMem_restrictFn_iff hV).mp hy).1 hfx.1⟩⟩
    have hfr_app : ∀ x : V, x ∈ₛ graphVert hV g → fnApp hV fr x = fnApp hV f x := fun x hx ↦
      fnApp_eq_of_mem hV (isMapInto_isFn hV hfr_map) ((setMem_restrictFn_iff hV).mpr
        ⟨(fnApp_mem_of_isMapInto hV hf.1.isMapInto ((hv_ext x).mpr (Or.inl hx))).1, x, _, hx, rfl⟩)
    have hfr_bij : IsBijInto hV fr (graphVert hV g) (graphVert hV g') :=
      (isBijInto_iff_fnApp hV).mpr ⟨hfr_map, fun x₁ x₂ hx₁ hx₂ heq ↦ by
          rw [hfr_app x₁ hx₁, hfr_app x₂ hx₂] at heq
          exact (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn _ _
            ((hv_ext x₁).mpr (Or.inl hx₁)) ((hv_ext x₂).mpr (Or.inl hx₂)) heq,
        fun y hy ↦ by
          obtain ⟨x, hx_ext, hfx⟩ := (isSurjOnto_iff_fnApp hV hf.1.isMapInto).mp
            hf.1.isSurjOnto y ((hv_ext' y).mpr (Or.inl hy))
          have hx_g := ((hv_ext x).mp hx_ext).resolve_right fun hxp ↦
            hpS'_not (by rw [← hfx, hxp, ← hpt_ext, hf.2.1, hpt_ext'] at hy; exact hy)
          exact ⟨x, hx_g, (hfr_app x hx_g).trans hfx⟩⟩
    refine hniso ⟨hg, hg', fr, hfr_bij,
      by rw [hfr_app _ hg.point_mem, ← hup]; exact fnApp_invFn_right hV hf.1 hpt'_in,
      fun x y hx hy ↦ ?_⟩
    rw [hfr_app x hx, hfr_app y hy, ← rootExt_edge_iff_of_hasParent hV hp hx,
      ← rootExt_edge_iff_of_hasParent hV hp' (hfx_g' x hx)]
    exact hf.2.2 x y ((hv_ext x).mpr (Or.inl hx)) ((hv_ext y).mpr (Or.inl hy))
  have hch_ext : graphChildren hV (rootExt hV g) (graphPoint hV (rootExt hV g)) =
      graphChildren hV (rootExt hV g) u := ext_of_model hV fun _ ↦ by
    rw [← hfinv.2.1, isGraphIsoFun_graphChildren hV hfinv (isAPG_rootExt hV hg').point_mem,
      isGraphIsoFun_graphChildren hV hfinv hpt'_in, graphChildren_rootExt_point hV hg' hp',
      graphChildren_rootExt_vert hV hg' hp' hg'.point_mem]
  intro hext
  exact hu_ne_pt (hext.2 u (graphPoint hV g) hu_g hg.point_mem
    ((graphChildren_rootExt_point hV hg hp).symm.trans
      (hch_ext.trans (graphChildren_rootExt_vert hV hg hp hu_g))).symm)

theorem not_isGraphExt_of_starIso_nonStar {g g' : V}
    (hg_ns : ¬ IsStarGraph hV g) (hg'_ns : ¬ IsStarGraph hV g')
    (hniso : ¬ IsGraphIso hV g g') (hstar : starIso hV g g') :
    ¬ IsGraphExt hV g ∧ ¬ IsGraphExt hV g' :=
  ⟨not_isGraphExt_of_starIso_nonStar_left hV hg_ns hg'_ns hniso hstar,
    not_isGraphExt_of_starIso_nonStar_left hV hg'_ns hg_ns (fun h ↦ hniso (isGraphIso_symm hV h))
      ((isRegularGraphRel_starIso hV).symm hstar)⟩

/-- $\cong^*$ satisfies `(i^+)` (`main.tex:421,459`). -/
theorem condIPlus_starIso : CondIPlus hV (starIso hV) := fun _ _ hg hg' hniso hstar ↦
  let ⟨h1, h2⟩ := not_isGraphExt_of_starIso_nonStar hV hg hg' hniso hstar
  ⟨fun he ↦ h1 (isGraphExt_of_isGraphSimExt hV (isRegularGraphRel_starIso hV) he),
    fun he' ↦ h2 (isGraphExt_of_isGraphSimExt hV (isRegularGraphRel_starIso hV) he')⟩

end Corollary5Section

end Papers.arxiv_2608_21682
