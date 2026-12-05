module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Finkel, Jérôme Leroux, "Extending the
   Ginsburg-Spanier Theorem to Functions and Mixed Arithmetic", arXiv:2607.05701,
   https://arxiv.org/abs/2607.05701. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05701.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Language Equivalences for Mixed Linear Arithmetic (Section 5.4)

This module proves that the three standard signatures for first-order mixed linear arithmetic over
`ℝ` define the exact same subsets of `ℝ^n`:
- `mixedLang`: `FO(ℝ, 0, 1, +, ≤, ∈ ℤ)`
- `pureMixedLang`: `FO(ℝ, +, ≤, ∈ ℤ)` (without constant symbols)
- `mixedRelLang`: `FO(ℝ, ℤ, ℝ_{≥ 0}, G_+)` (the purely relational signature of Section 5.4,
  `main.tex:580-583`)

It also establishes embedding lemmas showing that `FO(ℝ, +, ≤)`-definable subsets of `ℝ^n` and
images of `FO(ℤ, +, ≤)`-definable subsets of `ℤ^n` are definable in `FO(ℝ, ℤ, +, ≤)`.

## Main results

- `IsRealAddDefinable.isMixedDefinable`: every `FO(ℝ, +, ≤)`-definable subset of `ℝ^n` is
  definable in `FO(ℝ, ℤ, +, ≤)`.
- `IsIntAddDefinable.image_intVecToReal_isMixedDefinable`: the image in `ℝ^n` of any
  `FO(ℤ, +, ≤)`-definable subset of `ℤ^n` is definable in `FO(ℝ, ℤ, +, ≤)`.
- `mixedDefinable_iff_pureMixed`: `FO(ℝ, 0, 1, +, ≤, ∈ ℤ)` and `FO(ℝ, +, ≤, ∈ ℤ)` define the
  same sets.
- `mixedDefinable_iff_mixedRel`: `FO(ℝ, 0, 1, +, ≤, ∈ ℤ)` and `FO(ℝ, ℤ, ℝ_{≥ 0}, G_+)` define the
  same sets.
-/

public section

namespace Papers.arxiv_2607_05701

open FirstOrder FirstOrder.Language Set

/-! ### Embeddings of `FO(ℝ, +, ≤)` and `FO(ℤ, +, ≤)` into `FO(ℝ, ℤ, +, ≤)` -/

private def pureMixedToMixed : pureMixedLang →ᴸ mixedLang where
  onFunction
    | 2, .add => FirstOrder.presburgerFunc.add
  onRelation
    | 2, .le => MixedRel.le
    | 1, .isInt => MixedRel.isInt

private theorem pureMixedToMixed_isExpansionOn_real : pureMixedToMixed.IsExpansionOn ℝ where
  map_onFunction f x := by cases f; rfl
  map_onRelation R x := by cases R <;> rfl

private def addOrderToMixed : addOrderLang →ᴸ mixedLang where
  onFunction
    | 0, .zero => FirstOrder.presburgerFunc.zero
    | 0, .one => FirstOrder.presburgerFunc.one
    | 2, .add => FirstOrder.presburgerFunc.add
  onRelation
    | 2, .le => MixedRel.le

private theorem addOrderToMixed_isExpansionOn_real : addOrderToMixed.IsExpansionOn ℝ where
  map_onFunction f x := by cases f <;> rfl
  map_onRelation R x := by cases R; rfl

/-- Every `FO(ℝ, +, ≤)`-definable set is definable in `FO(ℝ, ℤ, +, ≤)`. -/
theorem IsRealAddDefinable.isMixedDefinable {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsRealAddDefinable S) : IsMixedDefinable S := by
  rw [isRealAddDefinable_iff] at hS
  rw [isMixedDefinable_iff]
  let : addOrderToMixed.IsExpansionOn ℝ := addOrderToMixed_isExpansionOn_real
  exact hS.map_expansion addOrderToMixed

/-- Relativize an `addOrderLang` formula over `ℤ` to a `mixedLang` formula over `ℝ` by guarding
all universal quantifiers with `isInt`. -/
private def relativizeAddOrderToMixed {α : Type*} :
    {m : ℕ} → addOrderLang.BoundedFormula α m → mixedLang.BoundedFormula α m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
    (addOrderToMixed.onTerm t₁).bdEqual (addOrderToMixed.onTerm t₂)
  | _, .rel .le ts =>
    mixedLe (addOrderToMixed.onTerm (ts 0)) (addOrderToMixed.onTerm (ts 1))
  | _, .imp φ₁ φ₂ => (relativizeAddOrderToMixed φ₁).imp (relativizeAddOrderToMixed φ₂)
  | m, .all φ =>
    (mixedIsInt (Term.var (Sum.inr (Fin.last m))) ⟹ relativizeAddOrderToMixed φ).all

private theorem realize_addOrderToMixed_onTerm_int {α : Type*} (v : α → ℤ)
    (t : addOrderLang.Term α) :
    (addOrderToMixed.onTerm t).realize (fun a ↦ (v a : ℝ)) = ((t.realize v : ℤ) : ℝ) := by
  induction t with
  | var a => rfl
  | @func l f ts ih =>
    cases f with
    | zero =>
      change (0 : ℝ) = ((0 : ℤ) : ℝ)
      simp
    | one =>
      change (1 : ℝ) = ((1 : ℤ) : ℝ)
      simp
    | add =>
      change (addOrderToMixed.onTerm (ts 0)).realize (fun a ↦ (v a : ℝ)) +
          (addOrderToMixed.onTerm (ts 1)).realize (fun a ↦ (v a : ℝ)) =
        (((ts 0).realize v + (ts 1).realize v : ℤ) : ℝ)
      rw [ih 0, ih 1, Int.cast_add]

private theorem realize_relativizeAddOrderToMixed {α : Type*} {m : ℕ}
    (φ : addOrderLang.BoundedFormula α m) (v : α → ℤ) (xs : Fin m → ℤ) :
    (relativizeAddOrderToMixed φ).Realize (fun a ↦ (v a : ℝ)) (fun j ↦ (xs j : ℝ)) ↔
      φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | @equal m t₁ t₂ =>
    have hcomp : Sum.elim (fun a : α ↦ (v a : ℝ)) (fun j : Fin m ↦ (xs j : ℝ)) =
        fun s : α ⊕ Fin m ↦ ((Sum.elim v xs s : ℤ) : ℝ) := by
      ext s; rcases s with a | j <;> rfl
    change (addOrderToMixed.onTerm t₁).realize
          (Sum.elim (fun a ↦ (v a : ℝ)) (fun j ↦ (xs j : ℝ))) =
        (addOrderToMixed.onTerm t₂).realize
          (Sum.elim (fun a ↦ (v a : ℝ)) (fun j ↦ (xs j : ℝ))) ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
    rw [hcomp, realize_addOrderToMixed_onTerm_int, realize_addOrderToMixed_onTerm_int,
      Int.cast_inj]
  | @rel m l R ts =>
    cases R with
    | le =>
      have hcomp : Sum.elim (fun a : α ↦ (v a : ℝ)) (fun j : Fin m ↦ (xs j : ℝ)) =
          fun s : α ⊕ Fin m ↦ ((Sum.elim v xs s : ℤ) : ℝ) := by
        ext s; rcases s with a | j <;> rfl
      change (addOrderToMixed.onTerm (ts 0)).realize
            (Sum.elim (fun a ↦ (v a : ℝ)) (fun j ↦ (xs j : ℝ))) ≤
          (addOrderToMixed.onTerm (ts 1)).realize
            (Sum.elim (fun a ↦ (v a : ℝ)) (fun j ↦ (xs j : ℝ))) ↔
        (ts 0).realize (Sum.elim v xs) ≤ (ts 1).realize (Sum.elim v xs)
      rw [hcomp, realize_addOrderToMixed_onTerm_int, realize_addOrderToMixed_onTerm_int,
        Int.cast_le]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [relativizeAddOrderToMixed, BoundedFormula.realize_imp, ih₁, ih₂]
  | @all m φ ih =>
    simp only [relativizeAddOrderToMixed, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_mixedIsInt, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
    constructor
    · intro h k
      have hk := h (k : ℝ) ⟨k, rfl⟩
      have hsnoc : Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin m ↦ (xs j : ℝ)) (k : ℝ) =
          fun j : Fin (m + 1) ↦ ((Fin.snoc (α := fun _ ↦ ℤ) xs k j : ℤ) : ℝ) := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hsnoc] at hk
      exact (ih (Fin.snoc xs k)).mp hk
    · rintro h r ⟨k, rfl⟩
      have hsnoc : Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin m ↦ (xs j : ℝ)) (k : ℝ) =
          fun j : Fin (m + 1) ↦ ((Fin.snoc (α := fun _ ↦ ℤ) xs k j : ℤ) : ℝ) := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hsnoc]
      exact (ih (Fin.snoc xs k)).mpr (h k)

/-- The image in `ℝ^n` of any Presburger-definable subset `Z ⊆ ℤ^n` is definable in
`FO(ℝ, ℤ, +, ≤)`. -/
theorem IsIntAddDefinable.image_intVecToReal_isMixedDefinable {n : ℕ} {Z : Set (Fin n → ℤ)}
    (hZ : IsIntAddDefinable Z) : IsMixedDefinable (intVecToReal '' Z) := by
  rw [isIntAddDefinable_iff, Set.empty_definable_iff] at hZ
  rcases hZ with ⟨φ, rfl⟩
  rw [isMixedDefinable_iff]
  have hint : ∀ i : Fin n,
      (∅ : Set ℝ).Definable mixedLang { x : Fin n → ℝ | ∃ k : ℤ, (k : ℝ) = x i } := by
    intro i
    rw [Set.empty_definable_iff]
    exact ⟨mixedIsInt (Term.var (Sum.inl i)), by ext x; rfl⟩
  have hall_int : (∅ : Set ℝ).Definable mixedLang
      { x : Fin n → ℝ | ∀ i : Fin n, ∃ k : ℤ, (k : ℝ) = x i } := by
    convert Set.definable_iInter_of_finite hint using 1
    ext x; simp
  let ψ : mixedLang.Formula (Fin n) := relativizeAddOrderToMixed φ
  have hrel : (∅ : Set ℝ).Definable mixedLang (Set.ofPred ψ.Realize) :=
    Set.empty_definable_iff.mpr ⟨ψ, rfl⟩
  convert hall_int.inter hrel using 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun i ↦ ⟨z i, rfl⟩, ?_⟩
    rw [Formula.Realize]
    have hint_eq : intVecToReal z = fun a ↦ (z a : ℝ) := by ext i; exact intVecToReal_apply z i
    have h0 : (@default (Fin 0 → ℝ) Unique.instInhabited) =
        fun j ↦ ((Fin.elim0 j : ℤ) : ℝ) := Subsingleton.elim _ _
    rw [hint_eq, h0]
    exact (realize_relativizeAddOrderToMixed φ z Fin.elim0).mpr
      ((Iff.of_eq (congr_arg (BoundedFormula.Realize φ z) (Subsingleton.elim _ _))).mp hz)
  · rintro ⟨hzi, hreal⟩
    choose z hz using hzi
    have hzx : intVecToReal z = x := by ext i; exact hz i
    refine ⟨z, ?_, hzx⟩
    subst hzx
    rw [Formula.Realize] at hreal ⊢
    have hint_eq : intVecToReal z = fun a ↦ (z a : ℝ) := by ext i; exact intVecToReal_apply z i
    have h0 : (@default (Fin 0 → ℝ) Unique.instInhabited) =
        fun j ↦ ((Fin.elim0 j : ℤ) : ℝ) := Subsingleton.elim _ _
    rw [hint_eq, h0] at hreal
    have hφ := (realize_relativizeAddOrderToMixed φ z Fin.elim0).mp hreal
    exact (Iff.of_eq (congr_arg (BoundedFormula.Realize φ z) (Subsingleton.elim _ _))).mp hφ

/-! ### Equivalence with Pure `FO(ℝ, +, ≤, ∈ ℤ)` Without Constants -/

private def liftPureMixedTerm {α : Type*} :
    mixedLang.Term α → pureMixedLang.Term (Fin 2 ⊕ α)
  | .var a => .var (Sum.inr a)
  | .func .zero _ => .var (Sum.inl 0)
  | .func .one _ => .var (Sum.inl 1)
  | .func .add ts =>
    Term.func (L := pureMixedLang) (l := 2) (PureAddFunc.add : pureMixedLang.Functions 2)
      ![liftPureMixedTerm (ts 0), liftPureMixedTerm (ts 1)]

private theorem realize_liftPureMixedTerm {α : Type*} (v : α → ℝ) (t : mixedLang.Term α) :
    (liftPureMixedTerm t).realize (Sum.elim ![(0 : ℝ), 1] v) = t.realize v := by
  induction t with
  | var a => rfl
  | @func l f ts ih =>
    cases f with
    | zero => rfl
    | one => rfl
    | add =>
      change (liftPureMixedTerm (ts 0)).realize (Sum.elim ![(0 : ℝ), 1] v) +
          (liftPureMixedTerm (ts 1)).realize (Sum.elim ![(0 : ℝ), 1] v) =
        (ts 0).realize v + (ts 1).realize v
      rw [ih 0, ih 1]

private def liftPureMixedBForm {α : Type*} :
    {m : ℕ} → mixedLang.BoundedFormula α m → pureMixedLang.BoundedFormula (Fin 2 ⊕ α) m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
    let e := Equiv.sumAssoc (Fin 2) α (Fin _)
    ((liftPureMixedTerm t₁).relabel e.symm).bdEqual ((liftPureMixedTerm t₂).relabel e.symm)
  | _, .rel .le ts =>
    let e := Equiv.sumAssoc (Fin 2) α (Fin _)
    BoundedFormula.rel (L := pureMixedLang) (l := 2) (MixedRel.le : pureMixedLang.Relations 2)
      ![(liftPureMixedTerm (ts 0)).relabel e.symm, (liftPureMixedTerm (ts 1)).relabel e.symm]
  | _, .rel .isInt ts =>
    let e := Equiv.sumAssoc (Fin 2) α (Fin _)
    BoundedFormula.rel (L := pureMixedLang) (l := 1) (MixedRel.isInt : pureMixedLang.Relations 1)
      ![(liftPureMixedTerm (ts 0)).relabel e.symm]
  | _, .imp φ₁ φ₂ => (liftPureMixedBForm φ₁).imp (liftPureMixedBForm φ₂)
  | _, .all φ => (liftPureMixedBForm φ).all

private theorem realize_liftPureMixedBForm {α : Type*} {m : ℕ}
    (φ : mixedLang.BoundedFormula α m) (v : α → ℝ) (xs : Fin m → ℝ) :
    (liftPureMixedBForm φ).Realize (Sum.elim ![(0 : ℝ), 1] v) xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | @equal m t₁ t₂ =>
    have hrel : ∀ t : mixedLang.Term (α ⊕ Fin m),
        ((liftPureMixedTerm t).relabel (Equiv.sumAssoc (Fin 2) α (Fin m)).symm).realize
          (Sum.elim (Sum.elim ![(0 : ℝ), 1] v) xs) = t.realize (Sum.elim v xs) := by
      intro t
      rw [Term.realize_relabel, ← realize_liftPureMixedTerm (Sum.elim v xs) t]
      congr 1; ext s; rcases s with i | (a | j) <;> rfl
    change ((liftPureMixedTerm t₁).relabel (Equiv.sumAssoc (Fin 2) α (Fin m)).symm).realize
          (Sum.elim (Sum.elim ![(0 : ℝ), 1] v) xs) =
        ((liftPureMixedTerm t₂).relabel (Equiv.sumAssoc (Fin 2) α (Fin m)).symm).realize
          (Sum.elim (Sum.elim ![(0 : ℝ), 1] v) xs) ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
    rw [hrel, hrel]
  | @rel m l R ts =>
    have hrel : ∀ t : mixedLang.Term (α ⊕ Fin m),
        ((liftPureMixedTerm t).relabel (Equiv.sumAssoc (Fin 2) α (Fin m)).symm).realize
          (Sum.elim (Sum.elim ![(0 : ℝ), 1] v) xs) = t.realize (Sum.elim v xs) := by
      intro t
      rw [Term.realize_relabel, ← realize_liftPureMixedTerm (Sum.elim v xs) t]
      congr 1; ext s; rcases s with i | (a | j) <;> rfl
    cases R with
    | le =>
      change ((liftPureMixedTerm (ts 0)).relabel _).realize
            (Sum.elim (Sum.elim ![(0 : ℝ), 1] v) xs) ≤
          ((liftPureMixedTerm (ts 1)).relabel _).realize
            (Sum.elim (Sum.elim ![(0 : ℝ), 1] v) xs) ↔
        (ts 0).realize (Sum.elim v xs) ≤ (ts 1).realize (Sum.elim v xs)
      rw [hrel, hrel]
    | isInt =>
      change (∃ k : ℤ, (k : ℝ) = ((liftPureMixedTerm (ts 0)).relabel _).realize
            (Sum.elim (Sum.elim ![(0 : ℝ), 1] v) xs)) ↔
        (∃ k : ℤ, (k : ℝ) = (ts 0).realize (Sum.elim v xs))
      rw [hrel]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [liftPureMixedBForm, BoundedFormula.realize_imp, ih₁, ih₂]
  | all φ ih =>
    simp only [liftPureMixedBForm, BoundedFormula.realize_all, ih]

/-- **Language invariance for mixed arithmetic (constant elimination).**
`FO(ℝ, 0, 1, +, ≤, ∈ ℤ)` and pure `FO(ℝ, +, ≤, ∈ ℤ)` define the same subsets of `ℝ^n`. -/
theorem mixedDefinable_iff_pureMixed {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsMixedDefinable S ↔ (∅ : Set ℝ).Definable pureMixedLang S := by
  constructor
  · intro hS
    rw [isMixedDefinable_iff, Set.empty_definable_iff] at hS
    rcases hS with ⟨φ, rfl⟩
    let ψ_pre : pureMixedLang.Formula (Fin n ⊕ Fin 2) :=
      Formula.relabel (Equiv.sumComm (Fin 2) (Fin n)) (liftPureMixedBForm φ)
    have h1 : (∅ : Set ℝ).Definable pureMixedLang
        { u : Fin n ⊕ Fin 2 → ℝ | u (Sum.inr 0) + u (Sum.inr 0) = u (Sum.inr 0) } := by
      rw [Set.empty_definable_iff]
      refine ⟨(Term.func (L := pureMixedLang) (l := 2)
          (PureAddFunc.add : pureMixedLang.Functions 2)
          ![Term.var (Sum.inl (Sum.inr 0)), Term.var (Sum.inl (Sum.inr 0))]).bdEqual
          (Term.var (Sum.inl (Sum.inr 0))), ?_⟩
      ext u; rfl
    have h2 : (∅ : Set ℝ).Definable pureMixedLang
        { u : Fin n ⊕ Fin 2 → ℝ |
          (∃ k : ℤ, (k : ℝ) = u (Sum.inr 1)) ∧ u (Sum.inr 0) < u (Sum.inr 1) ∧
          ∀ y : ℝ, (∃ m : ℤ, (m : ℝ) = y) → u (Sum.inr 0) < y → u (Sum.inr 1) ≤ y } := by
      rw [Set.empty_definable_iff]
      let le0 {m : ℕ} (t₁ t₂ : pureMixedLang.Term ((Fin n ⊕ Fin 2) ⊕ Fin m)) :
          pureMixedLang.BoundedFormula (Fin n ⊕ Fin 2) m :=
        BoundedFormula.rel (L := pureMixedLang) (l := 2)
          (MixedRel.le : pureMixedLang.Relations 2) ![t₁, t₂]
      let lt0 {m : ℕ} (t₁ t₂ : pureMixedLang.Term ((Fin n ⊕ Fin 2) ⊕ Fin m)) :
          pureMixedLang.BoundedFormula (Fin n ⊕ Fin 2) m :=
        le0 t₁ t₂ ⊓ ∼(le0 t₂ t₁)
      let int0 {m : ℕ} (t : pureMixedLang.Term ((Fin n ⊕ Fin 2) ⊕ Fin m)) :
          pureMixedLang.BoundedFormula (Fin n ⊕ Fin 2) m :=
        BoundedFormula.rel (L := pureMixedLang) (l := 1)
          (MixedRel.isInt : pureMixedLang.Relations 1) ![t]
      refine ⟨int0 (Term.var (Sum.inl (Sum.inr 1))) ⊓
        lt0 (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inl (Sum.inr 1))) ⊓
        (int0 (Term.var (Sum.inr 0)) ⟹
          (lt0 (Term.var (Sum.inl (Sum.inr 0))) (Term.var (Sum.inr 0)) ⟹
            le0 (Term.var (Sum.inl (Sum.inr 1))) (Term.var (Sum.inr 0)))).all, ?_⟩
      ext u
      simp only [Set.mem_ofPred_eq, Formula.Realize, BoundedFormula.realize_inf,
        BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
        lt0, le0, int0]
      change ((∃ k : ℤ, (k : ℝ) = u (Sum.inr 1)) ∧ u (Sum.inr 0) < u (Sum.inr 1) ∧
          ∀ y : ℝ, (∃ m : ℤ, (m : ℝ) = y) → u (Sum.inr 0) < y → u (Sum.inr 1) ≤ y) ↔
        ((∃ k : ℤ, (k : ℝ) = u (Sum.inr 1)) ∧
          (u (Sum.inr 0) ≤ u (Sum.inr 1) ∧ ¬ u (Sum.inr 1) ≤ u (Sum.inr 0))) ∧
        ∀ y : ℝ, (∃ m : ℤ, (m : ℝ) = y) →
          (u (Sum.inr 0) ≤ y ∧ ¬ y ≤ u (Sum.inr 0)) → u (Sum.inr 1) ≤ y
      simp only [lt_iff_le_not_ge, and_assoc]
    have h3 : (∅ : Set ℝ).Definable pureMixedLang (Set.ofPred ψ_pre.Realize) :=
      Set.empty_definable_iff.mpr ⟨ψ_pre, rfl⟩
    have hψ_def : (∅ : Set ℝ).Definable pureMixedLang
        { u : Fin n ⊕ Fin 2 → ℝ |
          u (Sum.inr 0) + u (Sum.inr 0) = u (Sum.inr 0) ∧
          ((∃ k : ℤ, (k : ℝ) = u (Sum.inr 1)) ∧ u (Sum.inr 0) < u (Sum.inr 1) ∧
            ∀ y : ℝ, (∃ m : ℤ, (m : ℝ) = y) → u (Sum.inr 0) < y → u (Sum.inr 1) ≤ y) ∧
          ψ_pre.Realize u } := by
      convert h1.inter (h2.inter h3) using 1
      ext u; rfl
    have hex := hψ_def.exists_of_finite
    convert hex using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨![(0 : ℝ), 1], by simp,
        ⟨⟨1, by simp⟩, by simp, fun y ⟨m, hm⟩ hy ↦ ?_⟩, ?_⟩
      · simp only [Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hy ⊢
        rw [← hm] at hy ⊢
        have hmpos : (0 : ℤ) < m := by exact_mod_cast hy
        have hm1 : (1 : ℤ) ≤ m := by omega
        exact_mod_cast hm1
      · rw [Formula.realize_relabel, Formula.Realize]
        have hcomp : Sum.elim x ![(0 : ℝ), 1] ∘ Equiv.sumComm (Fin 2) (Fin n) =
            Sum.elim ![(0 : ℝ), 1] x := by
          ext s; rcases s with i | j <;> rfl
        rw [hcomp, realize_liftPureMixedBForm]
        exact hx
    · rintro ⟨z, hz0, ⟨⟨k, hk⟩, hzlt, hzmin⟩, hreal⟩
      simp only [Sum.elim_inr] at hz0 hk hzlt hzmin
      have h0 : z 0 = 0 := by linarith
      have hk_pos : (0 : ℤ) < k := by
        have : (0 : ℝ) < (k : ℝ) := by linarith
        exact_mod_cast this
      have hk_le : (k : ℝ) ≤ 1 := by
        have h1 := hzmin 1 ⟨1, by simp⟩ (by linarith)
        linarith
      have hk_leZ : k ≤ 1 := by exact_mod_cast hk_le
      have h1 : z 1 = 1 := by
        have : k = 1 := by omega
        rw [← hk, this]; simp
      have hz_eq : z = ![(0 : ℝ), 1] := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [Formula.realize_relabel, Formula.Realize] at hreal
      have hcomp : Sum.elim x z ∘ Equiv.sumComm (Fin 2) (Fin n) = Sum.elim ![(0 : ℝ), 1] x := by
        rw [hz_eq]; ext s; rcases s with i | j <;> rfl
      rw [hcomp, realize_liftPureMixedBForm] at hreal
      exact hreal
  · intro hS
    rw [isMixedDefinable_iff]
    let : pureMixedToMixed.IsExpansionOn ℝ := pureMixedToMixed_isExpansionOn_real
    exact hS.map_expansion pureMixedToMixed

/-! ### Equivalence with the Relational Mixed Language `FO(ℝ, ℤ, ℝ_{≥ 0}, G_+)` -/

private def mixedRelTermToMixed {α : Type*} : mixedRelLang.Term α → mixedLang.Term α
  | .var a => .var a
  | .func f _ => f.elim

private theorem realize_mixedRelTermToMixed {α : Type*} (v : α → ℝ) (t : mixedRelLang.Term α) :
    (mixedRelTermToMixed t).realize v = t.realize v := by
  cases t with
  | var a => rfl
  | func f _ => exact f.elim

private def mixedRelBFormToMixed {α : Type*} :
    {m : ℕ} → mixedRelLang.BoundedFormula α m → mixedLang.BoundedFormula α m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (mixedRelTermToMixed t₁).bdEqual (mixedRelTermToMixed t₂)
  | _, .rel .isInt ts => mixedIsInt (mixedRelTermToMixed (ts 0))
  | _, .rel .isNonneg ts => mixedLe mixedZero (mixedRelTermToMixed (ts 0))
  | _, .rel .addGraph ts =>
    (mixedAdd (mixedRelTermToMixed (ts 0)) (mixedRelTermToMixed (ts 1))).bdEqual
      (mixedRelTermToMixed (ts 2))
  | _, .imp φ₁ φ₂ => (mixedRelBFormToMixed φ₁).imp (mixedRelBFormToMixed φ₂)
  | _, .all φ => (mixedRelBFormToMixed φ).all

private theorem realize_mixedRelBFormToMixed {α : Type*} {m : ℕ}
    (φ : mixedRelLang.BoundedFormula α m) (v : α → ℝ) (xs : Fin m → ℝ) :
    (mixedRelBFormToMixed φ).Realize v xs ↔ φ.Realize v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change (mixedRelTermToMixed t₁).realize (Sum.elim v xs) =
        (mixedRelTermToMixed t₂).realize (Sum.elim v xs) ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
    rw [realize_mixedRelTermToMixed, realize_mixedRelTermToMixed]
  | rel R ts =>
    cases R with
    | isInt =>
      change (∃ k : ℤ, (k : ℝ) = (mixedRelTermToMixed (ts 0)).realize (Sum.elim v xs)) ↔
        (∃ k : ℤ, (k : ℝ) = (ts 0).realize (Sum.elim v xs))
      rw [realize_mixedRelTermToMixed]
    | isNonneg =>
      change (0 : ℝ) ≤ (mixedRelTermToMixed (ts 0)).realize (Sum.elim v xs) ↔
        (0 : ℝ) ≤ (ts 0).realize (Sum.elim v xs)
      rw [realize_mixedRelTermToMixed]
    | addGraph =>
      change (mixedRelTermToMixed (ts 0)).realize (Sum.elim v xs) +
          (mixedRelTermToMixed (ts 1)).realize (Sum.elim v xs) =
          (mixedRelTermToMixed (ts 2)).realize (Sum.elim v xs) ↔
        (ts 0).realize (Sum.elim v xs) + (ts 1).realize (Sum.elim v xs) =
          (ts 2).realize (Sum.elim v xs)
      rw [realize_mixedRelTermToMixed, realize_mixedRelTermToMixed, realize_mixedRelTermToMixed]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [mixedRelBFormToMixed, BoundedFormula.realize_imp, ih₁, ih₂]
  | all φ ih =>
    simp only [mixedRelBFormToMixed, BoundedFormula.realize_all, ih]

private theorem mixedRel_definable_isInt {α : Type*} (i : α) :
    (∅ : Set ℝ).Definable mixedRelLang { w : α → ℝ | ∃ k : ℤ, (k : ℝ) = w i } := by
  rw [Set.empty_definable_iff]
  refine ⟨BoundedFormula.rel (L := mixedRelLang) (l := 1)
    (MixedPureRel.isInt : mixedRelLang.Relations 1) ![Term.var (Sum.inl i)], ?_⟩
  ext w; rfl

private theorem mixedRel_definable_isNonneg {α : Type*} (i : α) :
    (∅ : Set ℝ).Definable mixedRelLang { w : α → ℝ | 0 ≤ w i } := by
  rw [Set.empty_definable_iff]
  refine ⟨BoundedFormula.rel (L := mixedRelLang) (l := 1)
    (MixedPureRel.isNonneg : mixedRelLang.Relations 1) ![Term.var (Sum.inl i)], ?_⟩
  ext w; rfl

private theorem mixedRel_definable_addGraph {α : Type*} (i j k : α) :
    (∅ : Set ℝ).Definable mixedRelLang { w : α → ℝ | w i + w j = w k } := by
  rw [Set.empty_definable_iff]
  refine ⟨BoundedFormula.rel (L := mixedRelLang) (l := 3)
    (MixedPureRel.addGraph : mixedRelLang.Relations 3)
    ![Term.var (Sum.inl i), Term.var (Sum.inl j), Term.var (Sum.inl k)], ?_⟩
  ext w; rfl

private theorem mixedRel_definable_eq {α : Type*} (i j : α) :
    (∅ : Set ℝ).Definable mixedRelLang { w : α → ℝ | w i = w j } := by
  rw [Set.empty_definable_iff]
  refine ⟨(Term.var (Sum.inl i)).bdEqual (Term.var (Sum.inl j)), ?_⟩
  ext w; rfl

private theorem mixedRel_definable_le {α : Type*} (i j : α) :
    (∅ : Set ℝ).Definable mixedRelLang { w : α → ℝ | w i ≤ w j } := by
  have h1 : (∅ : Set ℝ).Definable mixedRelLang
      { u : α ⊕ Fin 1 → ℝ | 0 ≤ u (Sum.inr 0) ∧ u (Sum.inl i) + u (Sum.inr 0) = u (Sum.inl j) } :=
    (mixedRel_definable_isNonneg (Sum.inr 0)).inter
      (mixedRel_definable_addGraph (Sum.inl i) (Sum.inr 0) (Sum.inl j))
  convert h1.exists_of_finite using 1
  ext w
  simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun hle ↦ ⟨fun _ ↦ w j - w i, by linarith, by ring⟩,
    fun ⟨d, hd, heq⟩ ↦ by linarith⟩

private theorem mixedRel_definable_eq_zero {α : Type*} (i : α) :
    (∅ : Set ℝ).Definable mixedRelLang { w : α → ℝ | w i = 0 } := by
  convert mixedRel_definable_addGraph i i i using 1
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

private theorem mixedRel_definable_posInt {α : Type*} (i : α) :
    (∅ : Set ℝ).Definable mixedRelLang
      { u : α → ℝ | (∃ k : ℤ, (k : ℝ) = u i) ∧ 0 ≤ u i ∧ u i ≠ 0 } := by
  have h1 := mixedRel_definable_isInt i
  have h2 := mixedRel_definable_isNonneg i
  have h3 := (mixedRel_definable_eq_zero i).compl
  convert h1.inter (h2.inter h3) using 1
  ext u; rfl

private theorem mixedRel_definable_eq_one {α : Type*} (i : α) :
    (∅ : Set ℝ).Definable mixedRelLang { w : α → ℝ | w i = 1 } := by
  have hbody : (∅ : Set ℝ).Definable mixedRelLang
      { u : α ⊕ Fin 1 → ℝ |
        ((∃ k : ℤ, (k : ℝ) = u (Sum.inr 0)) ∧ 0 ≤ u (Sum.inr 0) ∧ u (Sum.inr 0) ≠ 0) →
          u (Sum.inl i) ≤ u (Sum.inr 0) } :=
    (mixedRel_definable_posInt (Sum.inr 0)).himp
      (mixedRel_definable_le (Sum.inl i) (Sum.inr 0))
  have hmin : (∅ : Set ℝ).Definable mixedRelLang
      { w : α → ℝ | ∀ y : Fin 1 → ℝ,
        ((∃ k : ℤ, (k : ℝ) = y 0) ∧ 0 ≤ y 0 ∧ y 0 ≠ 0) → w i ≤ y 0 } := by
    convert hbody.forall_of_finite using 1
    ext w
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
  have hcomb := (mixedRel_definable_posInt i).inter hmin
  convert hcomb using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · intro hw
    rw [hw]
    refine ⟨⟨⟨1, by simp⟩, by norm_num, by norm_num⟩, fun y ⟨⟨k, hk⟩, hnn, hne⟩ ↦ ?_⟩
    rw [← hk] at hnn hne ⊢
    have hk_pos : (0 : ℤ) < k := by
      have h0 : (0 : ℝ) < (k : ℝ) := lt_of_le_of_ne hnn hne.symm
      exact_mod_cast h0
    have hk1 : (1 : ℤ) ≤ k := by omega
    exact_mod_cast hk1
  · rintro ⟨⟨⟨k, hk⟩, hnn, hne⟩, hle⟩
    have hle1 : w i ≤ 1 := hle (fun _ ↦ 1) ⟨⟨1, by simp⟩, by norm_num, by norm_num⟩
    rw [← hk] at hnn hne hle1 ⊢
    have hk_pos : (0 : ℤ) < k := by
      have h0 : (0 : ℝ) < (k : ℝ) := lt_of_le_of_ne hnn hne.symm
      exact_mod_cast h0
    have hk_le : k ≤ 1 := by exact_mod_cast hle1
    have : k = 1 := by omega
    rw [this]; simp

private theorem mixedRel_definable_termGraph {α : Type*} (t : mixedLang.Term α) :
    (∅ : Set ℝ).Definable mixedRelLang
      { u : α ⊕ Fin 1 → ℝ | t.realize (u ∘ Sum.inl) = u (Sum.inr 0) } := by
  induction t with
  | var a =>
    exact mixedRel_definable_eq (Sum.inl a) (Sum.inr 0)
  | @func l f ts ih =>
    cases f with
    | zero =>
      have heq : { u : α ⊕ Fin 1 → ℝ |
            (Term.func (L := mixedLang) FirstOrder.presburgerFunc.zero ts).realize (u ∘ Sum.inl) =
              u (Sum.inr 0) } =
          { u : α ⊕ Fin 1 → ℝ | u (Sum.inr 0) = 0 } := by
        ext u
        change (0 : ℝ) = u (Sum.inr 0) ↔ u (Sum.inr 0) = 0
        exact eq_comm
      rw [heq]
      exact mixedRel_definable_eq_zero (Sum.inr 0)
    | one =>
      have heq : { u : α ⊕ Fin 1 → ℝ |
            (Term.func (L := mixedLang) FirstOrder.presburgerFunc.one ts).realize (u ∘ Sum.inl) =
              u (Sum.inr 0) } =
          { u : α ⊕ Fin 1 → ℝ | u (Sum.inr 0) = 1 } := by
        ext u
        change (1 : ℝ) = u (Sum.inr 0) ↔ u (Sum.inr 0) = 1
        exact eq_comm
      rw [heq]
      exact mixedRel_definable_eq_one (Sum.inr 0)
    | add =>
      let f0 : α ⊕ Fin 1 → (α ⊕ Fin 1) ⊕ Fin 2 :=
        Sum.elim (fun a ↦ Sum.inl (Sum.inl a)) (fun _ ↦ Sum.inr 0)
      let f1 : α ⊕ Fin 1 → (α ⊕ Fin 1) ⊕ Fin 2 :=
        Sum.elim (fun a ↦ Sum.inl (Sum.inl a)) (fun _ ↦ Sum.inr 1)
      have h0 : (∅ : Set ℝ).Definable mixedRelLang
          { v : (α ⊕ Fin 1) ⊕ Fin 2 → ℝ |
            (ts 0).realize (v ∘ Sum.inl ∘ Sum.inl) = v (Sum.inr 0) } := by
        convert (ih 0).preimage_comp f0 using 1
        ext v; rfl
      have h1 : (∅ : Set ℝ).Definable mixedRelLang
          { v : (α ⊕ Fin 1) ⊕ Fin 2 → ℝ |
            (ts 1).realize (v ∘ Sum.inl ∘ Sum.inl) = v (Sum.inr 1) } := by
        convert (ih 1).preimage_comp f1 using 1
        ext v; rfl
      have hsum : (∅ : Set ℝ).Definable mixedRelLang
          { v : (α ⊕ Fin 1) ⊕ Fin 2 → ℝ |
            v (Sum.inr 0) + v (Sum.inr 1) = v (Sum.inl (Sum.inr 0)) } :=
        mixedRel_definable_addGraph (Sum.inr 0) (Sum.inr 1) (Sum.inl (Sum.inr 0))
      have hex := (h0.inter (h1.inter hsum)).exists_of_finite
      convert hex using 1
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Sum.elim_inl, Sum.elim_inr]
      change (ts 0).realize (u ∘ Sum.inl) + (ts 1).realize (u ∘ Sum.inl) = u (Sum.inr 0) ↔
        ∃ y : Fin 2 → ℝ,
          (ts 0).realize (Sum.elim u y ∘ Sum.inl ∘ Sum.inl) = y 0 ∧
          (ts 1).realize (Sum.elim u y ∘ Sum.inl ∘ Sum.inl) = y 1 ∧
          y 0 + y 1 = u (Sum.inr 0)
      have hcomp : ∀ y : Fin 2 → ℝ, Sum.elim u y ∘ Sum.inl ∘ Sum.inl = u ∘ Sum.inl := by
        intro y; ext a; rfl
      simp_rw [hcomp]
      constructor
      · intro h
        exact ⟨![(ts 0).realize (u ∘ Sum.inl), (ts 1).realize (u ∘ Sum.inl)], rfl, rfl, h⟩
      · rintro ⟨y, hy0, hy1, hadd⟩
        rw [hy0, hy1, hadd]

private theorem mixedLang_bform_definable_mixedRel {n m : ℕ}
    (φ : mixedLang.BoundedFormula (Fin n) m) :
    (∅ : Set ℝ).Definable mixedRelLang
      { w : Fin (n + m) → ℝ |
        φ.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } := by
  induction φ with
  | @falsum m =>
    convert (Set.definable_empty : (∅ : Set ℝ).Definable mixedRelLang (∅ : Set (Fin (n + m) → ℝ)))
      using 1
    ext w; simp [BoundedFormula.Realize]
  | @equal m t₁ t₂ =>
    let idx : Fin n ⊕ Fin m → Fin (n + m) := Sum.elim (Fin.castAdd m) (Fin.natAdd n)
    let f : (Fin n ⊕ Fin m) ⊕ Fin 1 → Fin (n + m) ⊕ Fin 1 :=
      Sum.elim (fun s ↦ Sum.inl (idx s)) (fun j ↦ Sum.inr j)
    have h1 := (mixedRel_definable_termGraph t₁).preimage_comp f
    have h2 := (mixedRel_definable_termGraph t₂).preimage_comp f
    have hex := (h1.inter h2).exists_of_finite
    convert hex using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    change t₁.realize (Sum.elim (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j))) =
        t₂.realize (Sum.elim (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j))) ↔
      ∃ y : Fin 1 → ℝ,
        t₁.realize (Sum.elim w y ∘ f ∘ Sum.inl) = (Sum.elim w y ∘ f) (Sum.inr 0) ∧
        t₂.realize (Sum.elim w y ∘ f ∘ Sum.inl) = (Sum.elim w y ∘ f) (Sum.inr 0)
    have hf_inl : ∀ y : Fin 1 → ℝ,
        Sum.elim w y ∘ f ∘ Sum.inl =
          Sum.elim (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) := by
      intro y; ext s; rcases s with i | j <;> rfl
    simp_rw [hf_inl]
    constructor
    · intro h
      exact ⟨fun _ ↦ t₁.realize (Sum.elim (fun i ↦ w (Fin.castAdd m i))
        (fun j ↦ w (Fin.natAdd n j))), rfl, h.symm⟩
    · rintro ⟨y, h1, h2⟩
      exact h1.trans h2.symm
  | @rel m l R ts =>
    let idx : Fin n ⊕ Fin m → Fin (n + m) := Sum.elim (Fin.castAdd m) (Fin.natAdd n)
    cases R with
    | le =>
      let f0 : (Fin n ⊕ Fin m) ⊕ Fin 1 → Fin (n + m) ⊕ Fin 2 :=
        Sum.elim (fun s ↦ Sum.inl (idx s)) (fun _ ↦ Sum.inr 0)
      let f1 : (Fin n ⊕ Fin m) ⊕ Fin 1 → Fin (n + m) ⊕ Fin 2 :=
        Sum.elim (fun s ↦ Sum.inl (idx s)) (fun _ ↦ Sum.inr 1)
      have h0 := (mixedRel_definable_termGraph (ts 0)).preimage_comp f0
      have h1 := (mixedRel_definable_termGraph (ts 1)).preimage_comp f1
      have hle := mixedRel_definable_le (α := Fin (n + m) ⊕ Fin 2) (Sum.inr 0) (Sum.inr 1)
      have hex := (h0.inter (h1.inter hle)).exists_of_finite
      convert hex using 1
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      change (ts 0).realize (Sum.elim (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j))) ≤
          (ts 1).realize (Sum.elim (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j))) ↔
        ∃ y : Fin 2 → ℝ,
          (ts 0).realize (Sum.elim w y ∘ f0 ∘ Sum.inl) = y 0 ∧
          (ts 1).realize (Sum.elim w y ∘ f1 ∘ Sum.inl) = y 1 ∧ y 0 ≤ y 1
      have hf0 : ∀ y : Fin 2 → ℝ,
          Sum.elim w y ∘ f0 ∘ Sum.inl =
            Sum.elim (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) := by
        intro y; ext s; rcases s with i | j <;> rfl
      have hf1 : ∀ y : Fin 2 → ℝ,
          Sum.elim w y ∘ f1 ∘ Sum.inl =
            Sum.elim (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) := by
        intro y; ext s; rcases s with i | j <;> rfl
      simp_rw [hf0, hf1]
      constructor
      · intro h
        exact ⟨![(ts 0).realize (Sum.elim (fun i ↦ w (Fin.castAdd m i))
            (fun j ↦ w (Fin.natAdd n j))),
          (ts 1).realize (Sum.elim (fun i ↦ w (Fin.castAdd m i))
            (fun j ↦ w (Fin.natAdd n j)))], rfl, rfl, h⟩
      · rintro ⟨y, h0, h1, hle⟩
        rw [h0, h1]; exact hle
    | isInt =>
      let f0 : (Fin n ⊕ Fin m) ⊕ Fin 1 → Fin (n + m) ⊕ Fin 1 :=
        Sum.elim (fun s ↦ Sum.inl (idx s)) (fun j ↦ Sum.inr j)
      have h0 := (mixedRel_definable_termGraph (ts 0)).preimage_comp f0
      have hint := mixedRel_definable_isInt (α := Fin (n + m) ⊕ Fin 1) (Sum.inr 0)
      have hex := (h0.inter hint).exists_of_finite
      convert hex using 1
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      change (∃ k : ℤ, (k : ℝ) = (ts 0).realize
          (Sum.elim (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)))) ↔
        ∃ y : Fin 1 → ℝ,
          (ts 0).realize (Sum.elim w y ∘ f0 ∘ Sum.inl) = y 0 ∧ ∃ k : ℤ, (k : ℝ) = y 0
      have hf0 : ∀ y : Fin 1 → ℝ,
          Sum.elim w y ∘ f0 ∘ Sum.inl =
            Sum.elim (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) := by
        intro y; ext s; rcases s with i | j <;> rfl
      simp_rw [hf0]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨fun _ ↦ (k : ℝ), hk.symm, k, rfl⟩
      · rintro ⟨y, hy, k, hk⟩
        exact ⟨k, hk.trans hy.symm⟩
  | @imp m φ₁ φ₂ ih₁ ih₂ =>
    have heq :
        { w : Fin (n + m) → ℝ |
          (φ₁.imp φ₂).Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } =
        { w : Fin (n + m) → ℝ |
          φ₁.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) }ᶜ ∪
        { w : Fin (n + m) → ℝ |
          φ₂.Realize (fun i ↦ w (Fin.castAdd m i)) (fun j ↦ w (Fin.natAdd n j)) } := by
      ext w; simp [imp_iff_not_or]
    rw [heq]
    exact ih₁.compl.union ih₂
  | @all m φ ih =>
    let e : Fin (n + (m + 1)) → Fin (n + m) ⊕ Fin 1 := fun k ↦
      if hk : k = Fin.last (n + m) then Sum.inr 0 else Sum.inl (k.castPred hk)
    have hpre := ih.preimage_comp e
    have hall := hpre.forall_of_finite
    convert hall using 1
    ext w
    simp only [Set.mem_ofPred_eq, BoundedFormula.realize_all, Set.mem_preimage]
    constructor
    · intro h y
      have hleft : (fun i : Fin n ↦ (Sum.elim w y ∘ e) (Fin.castAdd (m + 1) i)) =
          (fun i : Fin n ↦ w (Fin.castAdd m i)) := by
        ext i
        have hne : Fin.castAdd (m + 1) i ≠ Fin.last (n + m) := by
          intro heq
          have := congr_arg Fin.val heq
          simp at this; omega
        simp only [Function.comp_apply, e, hne, ↓reduceDIte, Sum.elim_inl]
        congr 1
      have hright : (fun j : Fin (m + 1) ↦ (Sum.elim w y ∘ e) (Fin.natAdd n j)) =
          Fin.snoc (fun j : Fin m ↦ w (Fin.natAdd n j)) (y 0) := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have heql : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := by ext; simp
          simp [e, heql, Fin.snoc_last]
        · have hne : Fin.natAdd n j'.castSucc ≠ Fin.last (n + m) := by
            intro heq
            have := congr_arg Fin.val heq
            simp at this; omega
          simp only [Function.comp_apply, e, hne, ↓reduceDIte, Sum.elim_inl, Fin.snoc_castSucc]
          congr 1
      rw [hleft, hright]
      exact h (y 0)
    · intro h r
      have hr := h (fun _ ↦ r)
      have hleft : (fun i : Fin n ↦ (Sum.elim w (fun _ : Fin 1 ↦ r) ∘ e) (Fin.castAdd (m + 1) i)) =
          (fun i : Fin n ↦ w (Fin.castAdd m i)) := by
        ext i
        have hne : Fin.castAdd (m + 1) i ≠ Fin.last (n + m) := by
          intro heq
          have := congr_arg Fin.val heq
          simp at this; omega
        simp only [Function.comp_apply, e, hne, ↓reduceDIte, Sum.elim_inl]
        congr 1
      have hright : (fun j : Fin (m + 1) ↦
            (Sum.elim w (fun _ : Fin 1 ↦ r) ∘ e) (Fin.natAdd n j)) =
          Fin.snoc (fun j : Fin m ↦ w (Fin.natAdd n j)) r := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · have heql : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := by ext; simp
          simp [e, heql, Fin.snoc_last]
        · have hne : Fin.natAdd n j'.castSucc ≠ Fin.last (n + m) := by
            intro heq
            have := congr_arg Fin.val heq
            simp at this; omega
          simp only [Function.comp_apply, e, hne, ↓reduceDIte, Sum.elim_inl, Fin.snoc_castSucc]
          congr 1
      rwa [hleft, hright] at hr

/-- **Equivalence with the relational mixed language (Section 5.4, `main.tex:580-583`).**
The first-order theories `FO(ℝ, 0, 1, +, ≤, ∈ ℤ)` and `FO(ℝ, ℤ, ℝ_{≥ 0}, G_+)` define the exact
same subsets of `ℝ^n`. -/
theorem mixedDefinable_iff_mixedRel {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsMixedDefinable S ↔ (∅ : Set ℝ).Definable mixedRelLang S := by
  constructor
  · intro hS
    rw [isMixedDefinable_iff, Set.empty_definable_iff] at hS
    rcases hS with ⟨φ, rfl⟩
    have h := mixedLang_bform_definable_mixedRel φ
    have heq : Set.ofPred φ.Realize =
        { w : Fin n → ℝ | BoundedFormula.Realize φ
            (fun i ↦ w (Fin.castAdd 0 i)) (fun j ↦ w (Fin.natAdd n j)) } := by
      ext x
      simp only [Set.mem_ofPred_eq, Formula.Realize]
      have h1 : (fun i : Fin n ↦ x (Fin.castAdd 0 i)) = x := by ext i; rfl
      rw [h1]
      exact Iff.of_eq (congr_arg (BoundedFormula.Realize φ x) (Subsingleton.elim _ _))
    exact heq.symm ▸ h
  · intro hS
    rw [isMixedDefinable_iff, Set.empty_definable_iff]
    rw [Set.empty_definable_iff] at hS
    rcases hS with ⟨φ, rfl⟩
    refine ⟨mixedRelBFormToMixed φ, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Formula.Realize, realize_mixedRelBFormToMixed]

end Papers.arxiv_2607_05701
