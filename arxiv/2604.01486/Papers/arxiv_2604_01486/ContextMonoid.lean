module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volkan Yildiz, "Translation Monoids and
   Recursive Evaluation in Finite Binary Algebras", arXiv:2604.01486,
   https://arxiv.org/abs/2604.01486v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import Papers.arxiv_2604_01486.Defs

/-!
# Context Maps, Recursive Blocks, and the Translation Monoid

This module proves the structural correspondence between subterm context maps in full binary
bracketings and the translation monoid `translationMonoid A` of a magma `A`, following Volkan
Yildiz, *Translation Monoids and Recursive Evaluation in Finite Binary Algebras*
(`arXiv:2604.01486v1`):

1. Every subterm context map `contextMap p a` factors as a product of `p.depth` left and right
   translations, and therefore lies in `translationMonoid A`.
2. Every recursive block `evalBlock A p a` of a bracketing evaluation word equals the
   coordinatewise action of an element of `translationMonoid A` on `subtermEvalWord A p`, matching
   the sorted fiber of `lexTuples n A` inside `bracketingEvalArray A t`.
3. Conversely, every element of `translationMonoid A` is realised by a one-hole context
   `OneHoleContext`, yielding
   `realisedContextMaps A = (translationMonoid A : Set (Function.End A))`.
4. Every element of `translationMonoid A`, every nonempty left/right/two-sided ideal, and every
   Green `J`-class contains an element occurring as a recursive block map.
5. Explicit non-degenerate verification on the two-element `Bool` NAND magma and on `Fin 3`.

## Main declarations

- `contextMap_eq_list_prod`, `contextMap_mem_translationMonoid`,
  `bracketing_contextMap_mem_translationMonoid`.
- `recursive_block_eq_map_translationMonoid`, `evalBlock_eq_bracketing_fiber_sort`,
  `evalBlock_eq_lexTuples_filter_map`, `bracketingEvalArray_block_eq_map_translationMonoid`.
- `exists_oneHoleContext_contextMap_eq_list_prod`, `mem_translationMonoid_iff_exists_list_prod`,
  `realisedContextMaps_subset_translationMonoid`, `translationMonoid_subset_realisedContextMaps`,
  `realisedContextMaps_eq_translationMonoid`.
- `every_translation_realized_as_block`, `exists_realized_in_nonempty_subset`,
  `exists_realized_in_twoSidedIdeal`, `exists_realized_in_leftIdeal`,
  `exists_realized_in_rightIdeal`, `exists_realized_in_greenJClass`.
- `bool_nand_example_witness`, `fin3_contextMonoid_witness`.

## Source correspondence

- `MonoidCatalan.tex` (`arXiv:2604.01486v1`):
  - Example (Section 2): `bool_nand_example_witness`.
  - `\label{thm:context-in-translation-monoid}`: `contextMap_eq_list_prod`,
    `contextMap_mem_translationMonoid`, `bracketing_contextMap_mem_translationMonoid`.
  - `\label{cor:recursive-blocks}`: `recursive_block_eq_map_translationMonoid`,
    `evalBlock_eq_bracketing_fiber_sort`, `evalBlock_eq_lexTuples_filter_map`,
    `bracketingEvalArray_block_eq_map_translationMonoid`.
  - `\label{prop:C-equals-T}`: `exists_oneHoleContext_contextMap_eq_list_prod`,
    `realisedContextMaps_subset_translationMonoid`,
    `translationMonoid_subset_realisedContextMaps`, `realisedContextMaps_eq_translationMonoid`.
  - `\label{cor:every-element-realized}`: `every_translation_realized_as_block`.
  - `\label{cor:all-ideals-and-Jclasses-realized}`: `exists_realized_in_nonempty_subset`,
    `exists_realized_in_twoSidedIdeal`, `exists_realized_in_leftIdeal`,
    `exists_realized_in_rightIdeal`, `exists_realized_in_greenJClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_01486

open scoped BinaryTree List

/-! ### 1. Context Maps in the Translation Monoid and Recursive Blocks -/

private lemma end_eq_of_forall {A : Type*} {f g : Function.End A}
    (h : ∀ x : A, (f : A → A) x = (g : A → A) x) : f = g := by
  change endToFun f = endToFun g
  funext x
  exact h x

/-- Every subterm context map `contextMap p a` on a magma `A` equals a product of `p.depth`
left and right translations. -/
theorem contextMap_eq_list_prod {A : Type*} [Mul A] :
    {t : BinaryTree Unit} → (p : SubtermPos t) → (a : SubtermPos.ExtVar p → A) →
      ∃ factors : List (Function.End A),
        factors.length = p.depth ∧
        (∀ φ ∈ factors, (∃ c : A, φ = leftTranslation c) ∨
          (∃ c : A, φ = rightTranslation c)) ∧
        (contextMap p a : Function.End A) = factors.prod
  | t, .here _, a => by
    refine ⟨[], rfl, fun _ hmem ↦ (List.not_mem_nil hmem).elim, ?_⟩
    rw [List.prod_nil]
    apply end_eq_of_forall
    intro x
    rw [contextMap_here, ← endToFun_apply (1 : Function.End A), endToFun_one, id_eq]
  | .node _ l r, .left p, a => by
    obtain ⟨factors, hlen, hmem, hprod⟩ :=
      contextMap_eq_list_prod p (fun i ↦ a (SubtermPos.leftExt p i))
    let c : A := evalTree r (fun j ↦ a (SubtermPos.rightSiblingExt p j))
    refine ⟨rightTranslation c :: factors, ?_, ?_, ?_⟩
    · simp [hlen]
    · intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact Or.inr ⟨c, rfl⟩
      · exact hmem φ hφ'
    · rw [List.prod_cons]
      apply end_eq_of_forall
      intro x
      rw [contextMap_left, ← endToFun_apply (rightTranslation c * factors.prod), endToFun_mul,
        Function.comp_apply, endToFun_apply, endToFun_apply, rightTranslation_apply, ← hprod]
  | .node _ l r, .right p, a => by
    obtain ⟨factors, hlen, hmem, hprod⟩ :=
      contextMap_eq_list_prod p (fun i ↦ a (SubtermPos.rightExt p i))
    let c : A := evalTree l (fun j ↦ a (SubtermPos.leftSiblingExt p j))
    refine ⟨leftTranslation c :: factors, ?_, ?_, ?_⟩
    · simp [hlen]
    · intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact Or.inl ⟨c, rfl⟩
      · exact hmem φ hφ'
    · rw [List.prod_cons]
      apply end_eq_of_forall
      intro x
      rw [contextMap_right, ← endToFun_apply (leftTranslation c * factors.prod), endToFun_mul,
        Function.comp_apply, endToFun_apply, endToFun_apply, leftTranslation_apply, ← hprod]

/-- Every subterm context map `contextMap p a` belongs to the translation monoid
`translationMonoid A`. -/
theorem contextMap_mem_translationMonoid {A : Type*} [Mul A] {t : BinaryTree Unit}
    (p : SubtermPos t) (a : SubtermPos.ExtVar p → A) :
    (contextMap p a : Function.End A) ∈ translationMonoid A := by
  obtain ⟨factors, _, hmem, hprod⟩ := contextMap_eq_list_prod p a
  have hprod_mem : factors.prod ∈ translationMonoid A := by
    apply Submonoid.list_prod_mem (translationMonoid A)
    intro φ hφ
    rcases hmem φ hφ with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact leftTranslation_mem_translationMonoid c
    · exact rightTranslation_mem_translationMonoid c
  exact hprod.symm ▸ hprod_mem

/-- For any bracketing `t : Bracketing n`, subterm occurrence `p : SubtermPos t.1`, and external
variable assignment `a`, the context map `contextMap p a` lies in `translationMonoid A` and
factors as a product of `p.depth` left and right translations. -/
theorem bracketing_contextMap_mem_translationMonoid {A : Type*} [Mul A] {n : ℕ}
    (t : Bracketing n) (p : SubtermPos t.1) (a : SubtermPos.ExtVar p → A) :
    (contextMap p a : Function.End A) ∈ translationMonoid A ∧
      ∃ factors : List (Function.End A),
        factors.length = p.depth ∧
        (∀ φ ∈ factors, (∃ c : A, φ = leftTranslation c) ∨
          (∃ c : A, φ = rightTranslation c)) ∧
        (contextMap p a : Function.End A) = factors.prod :=
  ⟨contextMap_mem_translationMonoid p a, contextMap_eq_list_prod p a⟩

/-- Every recursive block `evalBlock A p a` equals the coordinatewise image of
`subtermEvalWord A p` under an element of the translation monoid `translationMonoid A`. -/
theorem recursive_block_eq_map_translationMonoid
    {A : Type*} [Fintype A] [LinearOrder A] [Mul A] {n : ℕ}
    (t : Bracketing n) (p : SubtermPos t.1) (a : SubtermPos.ExtVar p → A) :
    ∃ f : translationMonoid A,
      f.1 = (contextMap p a : Function.End A) ∧
        evalBlock A p a = (subtermEvalWord A p).map (endToFun f.1) := by
  refine ⟨⟨(contextMap p a : Function.End A), contextMap_mem_translationMonoid p a⟩, rfl, ?_⟩
  rw [evalBlock_eq_map_subtermEvalWord]
  apply List.map_congr_left
  intro y _
  rfl

/-- `evalBlock A p a` equals the map of `fun x ↦ evalTree t.1 (ofLex x ∘ Fin.cast t.2)` over the
sorted fiber of `Lex (Fin n → A)` fixing external variables of `p` to `a`. -/
theorem evalBlock_eq_bracketing_fiber_sort
    {A : Type*} [Fintype A] [LinearOrder A] [Mul A] {n : ℕ}
    (t : Bracketing n) (p : SubtermPos t.1) (a : SubtermPos.ExtVar p → A) :
    evalBlock A p a =
      (((Finset.univ : Finset (Lex (Fin n → A))).filter
          (fun x : Lex (Fin n → A) ↦
            ∀ i : SubtermPos.ExtVar p, ofLex x (Fin.cast t.2 i.1) = a i)).sort
          (· ≤ ·)).map
        (fun x ↦ evalTree t.1 (ofLex x ∘ Fin.cast t.2)) := by
  classical
  rcases t with ⟨t, rfl⟩
  rw [evalBlock_eq_fiber_sort p a]
  simp only [Fin.cast_refl, Function.comp_id]
  rfl

private lemma finset_sort_filter_eq {α : Type*} [LinearOrder α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (s.sort (· ≤ ·)).filter (fun x ↦ decide (P x)) = (s.filter P).sort (· ≤ ·) := by
  have hlt₁ : ((s.sort (· ≤ ·)).filter (fun x ↦ decide (P x))).SortedLT :=
    ((s.pairwise_sort (· ≤ ·)).filter _).sortedLE.sortedLT_of_nodup
      ((s.sort_nodup (· ≤ ·)).filter _)
  have hlt₂ : ((s.filter P).sort).SortedLT := (s.filter P).sortedLT_sort
  exact hlt₁.eq_of_mem_iff hlt₂ (by simp [Finset.mem_sort])

/-- `evalBlock A p a` equals the map of `evalBracketing t ∘ ofLex` over the filtered slice of
`lexTuples n A` matching the external assignment `a`. -/
theorem evalBlock_eq_lexTuples_filter_map
    {A : Type*} [Fintype A] [LinearOrder A] [Mul A] {n : ℕ}
    (t : Bracketing n) (p : SubtermPos t.1) (a : SubtermPos.ExtVar p → A) :
    evalBlock A p a =
      ((lexTuples n A).filter (fun x : Lex (Fin n → A) ↦
          decide (∀ i : SubtermPos.ExtVar p, ofLex x (Fin.cast t.2 i.1) = a i))).map
        (fun x ↦ evalBracketing t (ofLex x)) := by
  classical
  rw [evalBlock_eq_bracketing_fiber_sort t p a, lexTuples_def, finset_sort_filter_eq]
  apply List.map_congr_left
  intro x _
  exact (evalBracketing_def t (ofLex x)).symm

/-- Every recursive block extracted from the bracketing-evaluation entry `bracketingEvalArray A t`
(which equals `evalWord A t.1`) is the coordinatewise image of `subtermEvalWord A p` under some
element of `translationMonoid A`. -/
theorem bracketingEvalArray_block_eq_map_translationMonoid
    {A : Type*} [Fintype A] [LinearOrder A] [Mul A] {n : ℕ}
    (t : Bracketing n) (p : SubtermPos t.1) (a : SubtermPos.ExtVar p → A) :
    bracketingEvalArray A t = evalWord A t.1 ∧
      ∃ f : translationMonoid A,
        f.1 = (contextMap p a : Function.End A) ∧
          ((lexTuples n A).filter (fun x : Lex (Fin n → A) ↦
              decide (∀ i : SubtermPos.ExtVar p,
                ofLex x (Fin.cast t.2 i.1) = a i))).map
            (fun x ↦ evalBracketing t (ofLex x)) =
          (subtermEvalWord A p).map (endToFun f.1) := by
  obtain ⟨f, hf, hblock⟩ := recursive_block_eq_map_translationMonoid t p a
  refine ⟨bracketingEvalArray_eq_evalWord A t, f, hf, ?_⟩
  rw [← evalBlock_eq_lexTuples_filter_map t p a, hblock]

/-! ### 2. Realised Context Maps Equal the Translation Monoid -/

private lemma isInternal_hole_nil (i : Fin (OneHoleContext.hole.fill .nil).numLeaves) :
    (OneHoleContext.hole.toSubtermPos .nil).isInternal i := by
  rw [SubtermPos.isInternal_iff]
  exact ⟨Nat.zero_le _, i.isLt⟩

private lemma contextMap_hole_nil {A : Type*} [Mul A]
    (a : SubtermPos.ExtVar (OneHoleContext.hole.toSubtermPos .nil) → A) (x : A) :
    contextMap (OneHoleContext.hole.toSubtermPos .nil) a x = x :=
  contextMap_here .nil a x

private lemma contextMap_leftMul_nil {A : Type*} [Mul A] (ctx : OneHoleContext)
    (a : SubtermPos.ExtVar (ctx.toSubtermPos .nil) → A)
    (b : Fin BinaryTree.nil.numLeaves → A) (x : A) :
    contextMap ((OneHoleContext.leftMul .nil ctx).toSubtermPos .nil)
        (SubtermPos.assignRight (ctx.toSubtermPos .nil) a b) x =
      b ⟨0, by decide⟩ * contextMap (ctx.toSubtermPos .nil) a x := by
  have h :
      contextMap ((OneHoleContext.leftMul .nil ctx).toSubtermPos .nil)
          (SubtermPos.assignRight (ctx.toSubtermPos .nil) a b) x =
        evalTree .nil (fun j ↦ SubtermPos.assignRight (ctx.toSubtermPos .nil) a b
            (SubtermPos.leftSiblingExt (ctx.toSubtermPos .nil) j)) *
          contextMap (ctx.toSubtermPos .nil)
            (fun i ↦ SubtermPos.assignRight (ctx.toSubtermPos .nil) a b
              (SubtermPos.rightExt (ctx.toSubtermPos .nil) i)) x :=
    contextMap_right .nil (ctx.fill .nil) (ctx.toSubtermPos .nil) _ x
  rw [h]
  simp only [SubtermPos.assignRight_leftSiblingExt, SubtermPos.assignRight_rightExt,
    evalTree_nil]

private lemma contextMap_rightMul_nil {A : Type*} [Mul A] (ctx : OneHoleContext)
    (a : SubtermPos.ExtVar (ctx.toSubtermPos .nil) → A)
    (b : Fin BinaryTree.nil.numLeaves → A) (x : A) :
    contextMap ((OneHoleContext.rightMul ctx .nil).toSubtermPos .nil)
        (SubtermPos.assignLeft (ctx.toSubtermPos .nil) a b) x =
      contextMap (ctx.toSubtermPos .nil) a x * b ⟨0, by decide⟩ := by
  have h :
      contextMap ((OneHoleContext.rightMul ctx .nil).toSubtermPos .nil)
          (SubtermPos.assignLeft (ctx.toSubtermPos .nil) a b) x =
        contextMap (ctx.toSubtermPos .nil)
            (fun i ↦ SubtermPos.assignLeft (ctx.toSubtermPos .nil) a b
              (SubtermPos.leftExt (ctx.toSubtermPos .nil) i)) x *
          evalTree .nil (fun j ↦ SubtermPos.assignLeft (ctx.toSubtermPos .nil) a b
            (SubtermPos.rightSiblingExt (ctx.toSubtermPos .nil) j)) :=
    contextMap_left (ctx.fill .nil) .nil (ctx.toSubtermPos .nil) _ x
  rw [h]
  simp only [SubtermPos.assignLeft_leftExt, SubtermPos.assignLeft_rightSiblingExt,
    evalTree_nil]

/-- For any finite sequence `factors` of left and right translations on a magma `A`, there exists
a one-hole context `ctx` of depth `factors.length` and an external assignment `a` realizing
`factors.prod` as the context map of the hole `.nil` inside `ctx.fill .nil`. -/
theorem exists_oneHoleContext_contextMap_eq_list_prod {A : Type*} [Mul A] :
    (factors : List (Function.End A)) →
      (∀ φ ∈ factors, (∃ c : A, φ = leftTranslation c) ∨
        (∃ c : A, φ = rightTranslation c)) →
      ∃ (ctx : OneHoleContext) (a : SubtermPos.ExtVar (ctx.toSubtermPos .nil) → A),
        ctx.depth = factors.length ∧
          (contextMap (ctx.toSubtermPos .nil) a : Function.End A) = factors.prod
  | [], _ => by
    refine ⟨OneHoleContext.hole, fun i ↦ False.elim (i.2 (isInternal_hole_nil i.1)), rfl, ?_⟩
    rw [List.prod_nil]
    apply end_eq_of_forall
    intro x
    rw [contextMap_hole_nil, ← endToFun_apply (1 : Function.End A), endToFun_one, id_eq]
  | φ :: factors, hfactors => by
    have htail : ∀ ψ ∈ factors, (∃ c : A, ψ = leftTranslation c) ∨
        (∃ c : A, ψ = rightTranslation c) :=
      fun ψ hψ ↦ hfactors ψ (List.mem_cons_of_mem φ hψ)
    obtain ⟨ctx, a, hdepth, hmap⟩ := exists_oneHoleContext_contextMap_eq_list_prod factors htail
    rcases hfactors φ List.mem_cons_self with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · refine ⟨OneHoleContext.leftMul .nil ctx,
        SubtermPos.assignRight (ctx.toSubtermPos .nil) a (fun _ ↦ c), ?_, ?_⟩
      · simp [hdepth]
      · rw [List.prod_cons]
        apply end_eq_of_forall
        intro x
        rw [contextMap_leftMul_nil]
        rw [← endToFun_apply (leftTranslation c * factors.prod), endToFun_mul,
          Function.comp_apply, endToFun_apply, endToFun_apply, leftTranslation_apply, ← hmap]
    · refine ⟨OneHoleContext.rightMul ctx .nil,
        SubtermPos.assignLeft (ctx.toSubtermPos .nil) a (fun _ ↦ c), ?_, ?_⟩
      · simp [hdepth]
      · rw [List.prod_cons]
        apply end_eq_of_forall
        intro x
        rw [contextMap_rightMul_nil]
        rw [← endToFun_apply (rightTranslation c * factors.prod), endToFun_mul,
          Function.comp_apply, endToFun_apply, endToFun_apply, rightTranslation_apply, ← hmap]

/-- An endomorphism `f : Function.End A` belongs to `translationMonoid A` if and only if it is a
finite product of left and right translations. -/
theorem mem_translationMonoid_iff_exists_list_prod {A : Type*} [Mul A] {f : Function.End A} :
    f ∈ translationMonoid A ↔
      ∃ factors : List (Function.End A),
        (∀ φ ∈ factors, (∃ c : A, φ = leftTranslation c) ∨
          (∃ c : A, φ = rightTranslation c)) ∧
        f = factors.prod := by
  constructor
  · intro hf
    rw [translationMonoid_def] at hf
    induction hf using Submonoid.closure_induction with
    | mem x hx =>
      refine ⟨[x], ?_, by simp⟩
      intro φ hφ
      rw [List.mem_singleton.mp hφ]
      rcases hx with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact Or.inl ⟨c, rfl⟩
      · exact Or.inr ⟨c, rfl⟩
    | one =>
      exact ⟨[], fun _ hmem ↦ (List.not_mem_nil hmem).elim, rfl⟩
    | mul _ _ _ _ ihf ihg =>
      obtain ⟨l₁, hl₁, rfl⟩ := ihf
      obtain ⟨l₂, hl₂, rfl⟩ := ihg
      refine ⟨l₁ ++ l₂, fun φ hφ ↦ ?_, (List.prod_append).symm⟩
      rcases List.mem_append.mp hφ with h₁ | h₂
      · exact hl₁ φ h₁
      · exact hl₂ φ h₂
  · rintro ⟨factors, hmem, rfl⟩
    apply Submonoid.list_prod_mem (translationMonoid A)
    intro φ hφ
    rcases hmem φ hφ with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact leftTranslation_mem_translationMonoid c
    · exact rightTranslation_mem_translationMonoid c

/-- Every realised context map lies in `translationMonoid A`. -/
theorem realisedContextMaps_subset_translationMonoid (A : Type*) [Mul A] :
    realisedContextMaps A ⊆ (translationMonoid A : Set (Function.End A)) := by
  intro f hf
  rw [mem_realisedContextMaps_iff] at hf
  obtain ⟨_, _, _, p, a, rfl⟩ := hf
  exact contextMap_mem_translationMonoid p a

/-- Every element of `translationMonoid A` is realised as a context map. -/
theorem translationMonoid_subset_realisedContextMaps (A : Type*) [Mul A] :
    (translationMonoid A : Set (Function.End A)) ⊆ realisedContextMaps A := by
  intro f hf
  obtain ⟨factors, hfactors, rfl⟩ := mem_translationMonoid_iff_exists_list_prod.mp hf
  obtain ⟨ctx, a, _, hmap⟩ := exists_oneHoleContext_contextMap_eq_list_prod factors hfactors
  rw [mem_realisedContextMaps_iff]
  exact ⟨(ctx.fill .nil).numLeaves, BinaryTree.numLeaves_pos (ctx.fill .nil),
    ⟨ctx.fill .nil, rfl⟩, ctx.toSubtermPos .nil, a, hmap.symm⟩

/-- The set of realised context maps equals the underlying set of the translation monoid. -/
theorem realisedContextMaps_eq_translationMonoid (A : Type*) [Mul A] :
    realisedContextMaps A = (translationMonoid A : Set (Function.End A)) :=
  Set.Subset.antisymm (realisedContextMaps_subset_translationMonoid A)
    (translationMonoid_subset_realisedContextMaps A)

/-! ### 3. Realisation of All Elements, Ideals, and Green `J`-Classes -/

/-- Every element `f : translationMonoid A` occurs as a recursive block map in some bracketing
evaluation word. -/
theorem every_translation_realized_as_block
    {A : Type*} [Fintype A] [LinearOrder A] [Mul A] (f : translationMonoid A) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (t : Bracketing n) (p : SubtermPos t.1)
      (a : SubtermPos.ExtVar p → A),
      (contextMap p a : Function.End A) = f.1 ∧
        evalBlock A p a = (subtermEvalWord A p).map (endToFun f.1) := by
  have hf : f.1 ∈ realisedContextMaps A := translationMonoid_subset_realisedContextMaps A f.2
  rw [mem_realisedContextMaps_iff] at hf
  obtain ⟨n, hn, t, p, a, hfa⟩ := hf
  refine ⟨n, hn, t, p, a, hfa.symm, ?_⟩
  rw [evalBlock_eq_map_subtermEvalWord]
  apply List.map_congr_left
  intro y _
  rw [← hfa]
  rfl

/-- Every nonempty subset `X` of `translationMonoid A` contains an element occurring as a
recursive block map. -/
theorem exists_realized_in_nonempty_subset
    {A : Type*} [Fintype A] [LinearOrder A] [Mul A]
    (X : Set (translationMonoid A)) (hX : X.Nonempty) :
    ∃ f ∈ X, ∃ (n : ℕ) (_ : 1 ≤ n) (t : Bracketing n) (p : SubtermPos t.1)
      (a : SubtermPos.ExtVar p → A),
      (contextMap p a : Function.End A) = f.1 ∧
        evalBlock A p a = (subtermEvalWord A p).map (endToFun f.1) := by
  obtain ⟨f, hfX⟩ := hX
  exact ⟨f, hfX, every_translation_realized_as_block f⟩

/-- Every nonempty two-sided ideal of `translationMonoid A` contains an element occurring as a
recursive block map. -/
theorem exists_realized_in_twoSidedIdeal
    {A : Type*} [Fintype A] [LinearOrder A] [Mul A]
    (I : Semigroup.TwoSidedIdeal (translationMonoid A))
    (hne : (I : Set (translationMonoid A)).Nonempty) :
    ∃ f ∈ I, ∃ (n : ℕ) (_ : 1 ≤ n) (t : Bracketing n) (p : SubtermPos t.1)
      (a : SubtermPos.ExtVar p → A),
      (contextMap p a : Function.End A) = f.1 ∧
        evalBlock A p a = (subtermEvalWord A p).map (endToFun f.1) :=
  exists_realized_in_nonempty_subset (I : Set (translationMonoid A)) hne

/-- Every left ideal of `translationMonoid A` contains an element occurring as a recursive block
map. -/
theorem exists_realized_in_leftIdeal
    {A : Type*} [Fintype A] [LinearOrder A] [Mul A]
    (L : Set (translationMonoid A)) (hL : Semigroup.IsLeftIdeal (translationMonoid A) L) :
    ∃ f ∈ L, ∃ (n : ℕ) (_ : 1 ≤ n) (t : Bracketing n) (p : SubtermPos t.1)
      (a : SubtermPos.ExtVar p → A),
      (contextMap p a : Function.End A) = f.1 ∧
        evalBlock A p a = (subtermEvalWord A p).map (endToFun f.1) :=
  exists_realized_in_nonempty_subset L hL.nonempty

/-- Every right ideal of `translationMonoid A` contains an element occurring as a recursive block
map. -/
theorem exists_realized_in_rightIdeal
    {A : Type*} [Fintype A] [LinearOrder A] [Mul A]
    (R : Set (translationMonoid A)) (hR : Semigroup.IsRightIdeal (translationMonoid A) R) :
    ∃ f ∈ R, ∃ (n : ℕ) (_ : 1 ≤ n) (t : Bracketing n) (p : SubtermPos t.1)
      (a : SubtermPos.ExtVar p → A),
      (contextMap p a : Function.End A) = f.1 ∧
        evalBlock A p a = (subtermEvalWord A p).map (endToFun f.1) :=
  exists_realized_in_nonempty_subset R hR.nonempty

/-- Every Green `J`-class of `translationMonoid A` contains an element occurring as a recursive
block map. -/
theorem exists_realized_in_greenJClass
    {A : Type*} [Fintype A] [LinearOrder A] [Mul A] (x : translationMonoid A) :
    ∃ f ∈ Semigroup.greenJClass x, ∃ (n : ℕ) (_ : 1 ≤ n) (t : Bracketing n)
      (p : SubtermPos t.1) (a : SubtermPos.ExtVar p → A),
      (contextMap p a : Function.End A) = f.1 ∧
        evalBlock A p a = (subtermEvalWord A p).map (endToFun f.1) :=
  exists_realized_in_nonempty_subset (Semigroup.greenJClass x)
    ⟨x, Semigroup.mem_greenJClass_iff.mpr (Semigroup.GreenJ.refl x)⟩

/-! ### 4. Concrete Example and Non-Vacuity Witnesses -/

private def mkBool3 (a b c : Bool) : Lex (Fin 3 → Bool) :=
  toLex fun i ↦ if i = 0 then a else if i = 1 then b else c

private lemma mkBool3_lt_of_code {a b c a' b' c' : Bool}
    (h : a.toNat * 4 + b.toNat * 2 + c.toNat <
         a'.toNat * 4 + b'.toNat * 2 + c'.toNat) :
    mkBool3 a b c < mkBool3 a' b' c' := by
  have hb : b.toNat < 2 := b.toNat_lt
  have hb' : b'.toNat < 2 := b'.toNat_lt
  have hc : c.toNat < 2 := c.toNat_lt
  have hc' : c'.toNat < 2 := c'.toNat_lt
  cases a <;> cases a'
  · cases b <;> cases b'
    · cases c <;> cases c'
      · exact absurd h (by decide)
      · refine ⟨2, fun j hj ↦ ?_, ?_⟩
        · fin_cases j
          · rfl
          · rfl
          · exact absurd hj (by decide)
        · exact show false < true by decide
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · refine ⟨1, fun j hj ↦ ?_, ?_⟩
      · fin_cases j
        · rfl
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
      · exact show false < true by decide
    · exfalso; simp only [Bool.toNat_false, Bool.toNat_true] at h; omega
    · cases c <;> cases c'
      · exact absurd h (by decide)
      · refine ⟨2, fun j hj ↦ ?_, ?_⟩
        · fin_cases j
          · rfl
          · rfl
          · exact absurd hj (by decide)
        · exact show false < true by decide
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · refine ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), ?_⟩
    exact show false < true by decide
  · exfalso; simp only [Bool.toNat_false, Bool.toNat_true] at h; omega
  · cases b <;> cases b'
    · cases c <;> cases c'
      · exact absurd h (by decide)
      · refine ⟨2, fun j hj ↦ ?_, ?_⟩
        · fin_cases j
          · rfl
          · rfl
          · exact absurd hj (by decide)
        · exact show false < true by decide
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · refine ⟨1, fun j hj ↦ ?_, ?_⟩
      · fin_cases j
        · rfl
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
      · exact show false < true by decide
    · exfalso; simp only [Bool.toNat_false, Bool.toNat_true] at h; omega
    · cases c <;> cases c'
      · exact absurd h (by decide)
      · refine ⟨2, fun j hj ↦ ?_, ?_⟩
        · fin_cases j
          · rfl
          · rfl
          · exact absurd hj (by decide)
        · exact show false < true by decide
      · exact absurd h (by decide)
      · exact absurd h (by decide)

private def fin8ToBool3 (k : Fin 8) : Lex (Fin 3 → Bool) :=
  mkBool3 (decide (k.1 / 4 ≠ 0)) (decide ((k.1 / 2) % 2 ≠ 0)) (decide (k.1 % 2 ≠ 0))

private lemma toNat_decide_ne_zero {m : ℕ} (hm : m < 2) :
    (decide (m ≠ 0)).toNat = m := by
  have hm' : m = 0 ∨ m = 1 := by omega
  rcases hm' with rfl | rfl <;> rfl

private lemma decide_ne_zero_toNat (b : Bool) : decide (b.toNat ≠ 0) = b := by
  cases b <;> rfl

private lemma fin8ToBool3_strictMono : StrictMono fin8ToBool3 := by
  intro i j hij
  apply mkBool3_lt_of_code
  rw [toNat_decide_ne_zero (by omega), toNat_decide_ne_zero (by omega),
    toNat_decide_ne_zero (by omega), toNat_decide_ne_zero (by omega),
    toNat_decide_ne_zero (by omega), toNat_decide_ne_zero (by omega)]
  have hi : i.1 < 8 := i.isLt
  have hj : j.1 < 8 := j.isLt
  have hlt : i.1 < j.1 := hij
  omega

private lemma lexTuples_three_bool :
    lexTuples 3 Bool = (List.finRange 8).map fin8ToBool3 := by
  classical
  rw [lexTuples_def]
  have htoFinset : ((List.finRange 8).map fin8ToBool3).toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_univ,
      iff_true]
    obtain ⟨y, rfl⟩ := toLex.surjective x
    have h0 : (y 0).toNat < 2 := (y 0).toNat_lt
    have h1 : (y 1).toNat < 2 := (y 1).toNat_lt
    have h2 : (y 2).toNat < 2 := (y 2).toNat_lt
    have hk : (y 0).toNat * 4 + (y 1).toNat * 2 + (y 2).toNat < 8 := by omega
    refine ⟨⟨(y 0).toNat * 4 + (y 1).toNat * 2 + (y 2).toNat, hk⟩, ?_⟩
    apply ofLex.injective
    funext j
    fin_cases j
    · change decide (((y 0).toNat * 4 + (y 1).toNat * 2 + (y 2).toNat) / 4 ≠ 0) = y 0
      have hk4 : ((y 0).toNat * 4 + (y 1).toNat * 2 + (y 2).toNat) / 4 = (y 0).toNat := by omega
      rw [hk4, decide_ne_zero_toNat]
    · change decide ((((y 0).toNat * 4 + (y 1).toNat * 2 + (y 2).toNat) / 2) % 2 ≠ 0) = y 1
      have hk2 :
          (((y 0).toNat * 4 + (y 1).toNat * 2 + (y 2).toNat) / 2) % 2 = (y 1).toNat := by omega
      rw [hk2, decide_ne_zero_toNat]
    · change decide (((y 0).toNat * 4 + (y 1).toNat * 2 + (y 2).toNat) % 2 ≠ 0) = y 2
      have hk1 : ((y 0).toNat * 4 + (y 1).toNat * 2 + (y 2).toNat) % 2 = (y 2).toNat := by omega
      rw [hk1, decide_ne_zero_toNat]
  rw [← htoFinset]
  refine (List.toFinset_sort (· ≤ ·) ?_).mpr ?_
  · exact (List.nodup_finRange 8).map fin8ToBool3_strictMono.injective
  · rw [List.pairwise_map]
    exact (List.sortedLT_finRange 8).pairwise.imp
      (fun h ↦ le_of_lt (fin8ToBool3_strictMono h))

/-- Non-degenerate verification on `Bool` equipped with NAND (`a ★ b = !(a && b)`) matching
the ternary bracketing example: the two bracketings of size `3` yield distinct evaluation words
(`11110001` vs `10101011`), their context maps at `x₂` with `x₁ = false, x₃ = true` are
`L_false * R_true ≠ R_true * L_false` producing blocks `[true, true]` and `[false, false]`, and
`bracketing_contextMap_mem_translationMonoid`, `realisedContextMaps_eq_translationMonoid`, and
`exists_realized_in_greenJClass` are realised nontrivially. -/
theorem bool_nand_example_witness :
    let _ : Mul Bool := ⟨fun a b ↦ !(a && b)⟩
    let t₁ : Bracketing 3 :=
      ⟨BinaryTree.nil △ (BinaryTree.nil △ BinaryTree.nil), rfl⟩
    let t₂ : Bracketing 3 :=
      ⟨(BinaryTree.nil △ BinaryTree.nil) △ BinaryTree.nil, rfl⟩
    let p₁ : SubtermPos t₁.1 := SubtermPos.right (SubtermPos.left (SubtermPos.here .nil))
    let p₂ : SubtermPos t₂.1 := SubtermPos.left (SubtermPos.right (SubtermPos.here .nil))
    let a₁ : SubtermPos.ExtVar p₁ → Bool := fun i ↦ if i.1.1 = 0 then false else true
    let a₂ : SubtermPos.ExtVar p₂ → Bool := fun i ↦ if i.1.1 = 0 then false else true
    evalWord Bool t₁.1 = [true, true, true, true, false, false, false, true] ∧
      evalWord Bool t₂.1 = [true, false, true, false, true, false, true, true] ∧
      evalWord Bool t₁.1 ≠ evalWord Bool t₂.1 ∧
      (contextMap p₁ a₁ : Function.End Bool) =
        leftTranslation false * rightTranslation true ∧
      (contextMap p₂ a₂ : Function.End Bool) =
        rightTranslation true * leftTranslation false ∧
      (contextMap p₁ a₁ : Function.End Bool) ≠ (contextMap p₂ a₂ : Function.End Bool) ∧
      (contextMap p₁ a₁ : Function.End Bool) ∈ translationMonoid Bool ∧
      realisedContextMaps Bool = (translationMonoid Bool : Set (Function.End Bool)) ∧
      evalBlock Bool p₁ a₁ = [true, true] ∧
      evalBlock Bool p₂ a₂ = [false, false] ∧
      ∃ f ∈ Semigroup.greenJClass
          (⟨leftTranslation false,
            leftTranslation_mem_translationMonoid false⟩ : translationMonoid Bool),
        ∃ (n : ℕ) (_ : 1 ≤ n) (t : Bracketing n) (p : SubtermPos t.1)
          (a : SubtermPos.ExtVar p → Bool),
          (contextMap p a : Function.End Bool) = f.1 ∧
            evalBlock Bool p a = (subtermEvalWord Bool p).map (endToFun f.1) := by
  classical
  dsimp only
  let _ : Mul Bool := ⟨fun a b ↦ !(a && b)⟩
  have hw₁ :
      evalWord Bool (BinaryTree.nil △ (BinaryTree.nil △ BinaryTree.nil)) =
        [true, true, true, true, false, false, false, true] := by
    rw [evalWord_def]
    change (lexTuples 3 Bool).map
        (fun x ↦ evalTree (BinaryTree.nil △ (BinaryTree.nil △ BinaryTree.nil)) (ofLex x)) =
      [true, true, true, true, false, false, false, true]
    rw [lexTuples_three_bool]
    simp only [evalTree_node, evalTree_nil, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil]
    decide
  have hw₂ :
      evalWord Bool ((BinaryTree.nil △ BinaryTree.nil) △ BinaryTree.nil) =
        [true, false, true, false, true, false, true, true] := by
    rw [evalWord_def]
    change (lexTuples 3 Bool).map
        (fun x ↦ evalTree ((BinaryTree.nil △ BinaryTree.nil) △ BinaryTree.nil) (ofLex x)) =
      [true, false, true, false, true, false, true, true]
    rw [lexTuples_three_bool]
    simp only [evalTree_node, evalTree_nil, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil]
    decide
  have hw_ne :
      evalWord Bool (BinaryTree.nil △ (BinaryTree.nil △ BinaryTree.nil)) ≠
        evalWord Bool ((BinaryTree.nil △ BinaryTree.nil) △ BinaryTree.nil) := by
    rw [hw₁, hw₂]
    decide
  have hp₁ :
      (contextMap
        (SubtermPos.right (l := .nil) (SubtermPos.left (r := .nil) (SubtermPos.here .nil)))
        (fun i ↦ if i.1.1 = 0 then false else true) : Function.End Bool) =
        leftTranslation false * rightTranslation true := by
    apply end_eq_of_forall
    intro x
    simp only [contextMap_right, contextMap_left, contextMap_here, evalTree_nil]
    rw [← endToFun_apply (leftTranslation false * rightTranslation true),
      endToFun_mul, Function.comp_apply, endToFun_apply, endToFun_apply,
      leftTranslation_apply, rightTranslation_apply]
    rfl
  have hp₂ :
      (contextMap
        (SubtermPos.left (r := .nil) (SubtermPos.right (l := .nil) (SubtermPos.here .nil)))
        (fun i ↦ if i.1.1 = 0 then false else true) : Function.End Bool) =
        rightTranslation true * leftTranslation false := by
    apply end_eq_of_forall
    intro x
    simp only [contextMap_left, contextMap_right, contextMap_here, evalTree_nil]
    rw [← endToFun_apply (rightTranslation true * leftTranslation false),
      endToFun_mul, Function.comp_apply, endToFun_apply, endToFun_apply,
      rightTranslation_apply, leftTranslation_apply]
    rfl
  have hmul₁ : ∀ x : Bool,
      (leftTranslation false * rightTranslation true : Function.End Bool) x =
        false * (x * true) := by
    intro x
    rw [← endToFun_apply (leftTranslation false * rightTranslation true),
      endToFun_mul, Function.comp_apply, endToFun_apply, endToFun_apply,
      leftTranslation_apply, rightTranslation_apply]
  have hmul₂ : ∀ x : Bool,
      (rightTranslation true * leftTranslation false : Function.End Bool) x =
        (false * x) * true := by
    intro x
    rw [← endToFun_apply (rightTranslation true * leftTranslation false),
      endToFun_mul, Function.comp_apply, endToFun_apply, endToFun_apply,
      rightTranslation_apply, leftTranslation_apply]
  have hne :
      (contextMap
        (SubtermPos.right (l := .nil) (SubtermPos.left (r := .nil) (SubtermPos.here .nil)))
        (fun i ↦ if i.1.1 = 0 then false else true) : Function.End Bool) ≠
        (contextMap
          (SubtermPos.left (r := .nil) (SubtermPos.right (l := .nil) (SubtermPos.here .nil)))
          (fun i ↦ if i.1.1 = 0 then false else true) : Function.End Bool) := by
    intro h
    have hx := congrArg (fun φ : Function.End Bool ↦ (φ : Bool → Bool) false) h
    rw [hp₁, hp₂, hmul₁, hmul₂] at hx
    exact absurd hx (by decide)
  have hmem :=
    (bracketing_contextMap_mem_translationMonoid (A := Bool) (n := 3)
      ⟨BinaryTree.nil △ (BinaryTree.nil △ BinaryTree.nil), rfl⟩
      (SubtermPos.right (SubtermPos.left (SubtermPos.here .nil)))
      (fun i ↦ if i.1.1 = 0 then false else true)).1
  have hlex1 :
      lexTuples 1 Bool =
        [toLex (fun _ : Fin 1 ↦ false), toLex (fun _ : Fin 1 ↦ true)] := by
    rw [lexTuples_def]
    have htoFinset :
        ([toLex (fun _ : Fin 1 ↦ false),
          toLex (fun _ : Fin 1 ↦ true)] : List (Lex (Fin 1 → Bool))).toFinset =
          Finset.univ := by
      ext x
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_univ, iff_true]
      rcases hx0 : ofLex x 0 with _ | _
      · left
        apply ofLex.injective
        funext j
        fin_cases j
        exact hx0
      · right
        apply ofLex.injective
        funext j
        fin_cases j
        exact hx0
    rw [← htoFinset]
    refine (List.toFinset_sort (· ≤ ·) ?_).mpr ?_
    · rw [List.nodup_cons]
      refine ⟨?_, List.nodup_singleton _⟩
      intro h
      rw [List.mem_singleton] at h
      have h0 := congrArg (fun z : Lex (Fin 1 → Bool) ↦ ofLex z 0) h
      cases h0
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton] at hz
      subst hz
      exact le_of_lt (⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j),
        by decide⟩ : toLex (fun _ : Fin 1 ↦ false) < toLex (fun _ : Fin 1 ↦ true))
  have hb₁ :
      evalBlock Bool
          (SubtermPos.right (l := .nil) (SubtermPos.left (r := .nil) (SubtermPos.here .nil)))
          (fun i ↦ if i.1.1 = 0 then false else true) =
        [true, true] := by
    rw [evalBlock_eq_map_subtermEvalWord, subtermEvalWord_def, evalWord_def,
      SubtermPos.subterm_right, SubtermPos.subterm_left, SubtermPos.subterm_here]
    change List.map _ (List.map (fun x : Lex (Fin 1 → Bool) ↦
        evalTree BinaryTree.nil (ofLex x)) (lexTuples 1 Bool)) = _
    rw [hlex1]
    have hmap :
        (contextMap
            (SubtermPos.right (l := .nil) (SubtermPos.left (r := .nil) (SubtermPos.here .nil)))
            (fun i ↦ if i.1.1 = 0 then false else true) : Bool → Bool) =
          fun x ↦ false * (x * true) := by
      funext x
      rw [hp₁, hmul₁]
    rw [hmap]
    simp only [List.map_cons, List.map_nil, evalTree_nil]
    rfl
  have hb₂ :
      evalBlock Bool
          (SubtermPos.left (r := .nil) (SubtermPos.right (l := .nil) (SubtermPos.here .nil)))
          (fun i ↦ if i.1.1 = 0 then false else true) =
        [false, false] := by
    rw [evalBlock_eq_map_subtermEvalWord, subtermEvalWord_def, evalWord_def,
      SubtermPos.subterm_left, SubtermPos.subterm_right, SubtermPos.subterm_here]
    change List.map _ (List.map (fun x : Lex (Fin 1 → Bool) ↦
        evalTree BinaryTree.nil (ofLex x)) (lexTuples 1 Bool)) = _
    rw [hlex1]
    have hmap :
        (contextMap
            (SubtermPos.left (r := .nil) (SubtermPos.right (l := .nil) (SubtermPos.here .nil)))
            (fun i ↦ if i.1.1 = 0 then false else true) : Bool → Bool) =
          fun x ↦ (false * x) * true := by
      funext x
      rw [hp₂, hmul₂]
    rw [hmap]
    simp only [List.map_cons, List.map_nil, evalTree_nil]
    rfl
  exact ⟨hw₁, hw₂, hw_ne, hp₁, hp₂, hne, hmem, realisedContextMaps_eq_translationMonoid Bool,
    hb₁, hb₂, exists_realized_in_greenJClass
      (⟨leftTranslation false,
        leftTranslation_mem_translationMonoid false⟩ : translationMonoid Bool)⟩

/-- Concrete non-degenerate witness on `Fin 3` exercising
`bracketing_contextMap_mem_translationMonoid`, `realisedContextMaps_eq_translationMonoid`, and
`exists_realized_in_greenJClass`, together with separation of `GreenJ`-classes in
`translationMonoid (Fin 3)`. -/
theorem fin3_contextMonoid_witness :
    let t : Bracketing 2 := ⟨BinaryTree.nil △ BinaryTree.nil, rfl⟩
    let p : SubtermPos t.1 := SubtermPos.right (SubtermPos.here .nil)
    let a : SubtermPos.ExtVar p → Fin 3 := fun _ ↦ 2
    let f₂ : translationMonoid (Fin 3) :=
      ⟨leftTranslation (2 : Fin 3), leftTranslation_mem_translationMonoid 2⟩
    let f₀ : translationMonoid (Fin 3) :=
      ⟨leftTranslation (0 : Fin 3), leftTranslation_mem_translationMonoid 0⟩
    (contextMap p a : Function.End (Fin 3)) = leftTranslation (2 : Fin 3) ∧
      (contextMap p a : Function.End (Fin 3)) ∈ translationMonoid (Fin 3) ∧
      realisedContextMaps (Fin 3) = (translationMonoid (Fin 3) : Set (Function.End (Fin 3))) ∧
      ¬ Semigroup.GreenJ f₀ f₂ ∧
      (∃ g ∈ Semigroup.greenJClass f₂,
        ∃ (n : ℕ) (_ : 1 ≤ n) (t' : Bracketing n) (p' : SubtermPos t'.1)
          (a' : SubtermPos.ExtVar p' → Fin 3),
          (contextMap p' a' : Function.End (Fin 3)) = g.1 ∧
            evalBlock (Fin 3) p' a' = (subtermEvalWord (Fin 3) p').map (endToFun g.1)) := by
  dsimp only
  have hctx :
      (contextMap (SubtermPos.right (l := .nil) (SubtermPos.here .nil))
        (fun _ ↦ (2 : Fin 3)) : Function.End (Fin 3)) = leftTranslation (2 : Fin 3) := by
    apply end_eq_of_forall
    intro x
    rw [contextMap_right, contextMap_here, evalTree_nil, leftTranslation_apply]
  have hmem :=
    (bracketing_contextMap_mem_translationMonoid (A := Fin 3) (n := 2)
      ⟨BinaryTree.nil △ BinaryTree.nil, rfl⟩
      (SubtermPos.right (SubtermPos.here .nil))
      (fun _ ↦ (2 : Fin 3))).1
  have hnotJ :
      ¬ Semigroup.GreenJ
          (⟨leftTranslation (0 : Fin 3),
            leftTranslation_mem_translationMonoid 0⟩ : translationMonoid (Fin 3))
          (⟨leftTranslation (2 : Fin 3),
            leftTranslation_mem_translationMonoid 2⟩ : translationMonoid (Fin 3)) := by
    intro hJ
    rw [Semigroup.greenJ_iff, Semigroup.greenJLE_monoid_iff, Semigroup.greenJLE_monoid_iff] at hJ
    obtain ⟨u, v, huv⟩ := hJ.2
    have h0 := congrArg (fun φ : translationMonoid (Fin 3) ↦ (φ.1 : Fin 3 → Fin 3) 0) huv
    have h1 := congrArg (fun φ : translationMonoid (Fin 3) ↦ (φ.1 : Fin 3 → Fin 3) 1) huv
    simp only [translationMonoid_mul_apply, leftTranslation_apply] at h0 h1
    have eq_01 : (u.1 : Fin 3 → Fin 3) (0 * (v.1 : Fin 3 → Fin 3) 0) =
        (u.1 : Fin 3 → Fin 3) (0 * (v.1 : Fin 3 → Fin 3) 1) := by
      simp [zero_mul]
    rw [h0, h1] at eq_01
    exact absurd eq_01 (by decide)
  exact ⟨hctx, hmem, realisedContextMaps_eq_translationMonoid (Fin 3), hnotJ,
    exists_realized_in_greenJClass
      (⟨leftTranslation (2 : Fin 3),
        leftTranslation_mem_translationMonoid 2⟩ : translationMonoid (Fin 3))⟩

end Papers.arxiv_2604_01486
