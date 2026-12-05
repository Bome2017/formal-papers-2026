module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Ayala, "The number of labeled
   partial orders and topologies on 19 points", arXiv:2606.31526 (v1),
   https://arxiv.org/abs/2606.31526v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31526.Defs
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Fin.Basic

/-!
# One-Point Insertion and Moment Harvest (`arXiv:2606.31526v1`, Section 2.2)

Formalizes admissible one-point insertions into a finite poset `Q`, the child poset
`insertPoint Q ins` (`Q + z`), Lemma 1 (`idealCount_insertPoint`, `d(Q + z) = cSub J + cSup D`),
the admissible region `bStar Q J`, maximal-element and covering-arc identities for `bStar`, the
deletion correspondence `partialOrderSuccEquiv` on `Fin (m + 1)`, the labeled and
automorphism-weighted harvest identities (`moment_succ_eq_sum_insertion`,
`moment_succ_eq_finsum_posetClass_insertion`), and the one-point parent example on `Fin 1`.
-/

namespace Papers.arxiv_2606_31526

public section

/-! ### Admissible One-Point Insertions and the Child Poset `Q + z` -/

section Insertion

/-- An admissible one-point insertion of a new point `z` into a poset `Q`, specifying a
down-set `below` (`D`) of elements below `z` and a disjoint up-set `above` (`U`) of elements
above `z` such that every element of `D` lies below every element of `U`. -/
@[ext]
structure AdmissibleInsertion (Q : Type*) [PartialOrder Q] where
  /-- Order ideal `D` of elements of `Q` placed below `z`. -/
  below : LowerSet Q
  /-- Filter `U` of elements of `Q` placed above `z`. -/
  above : UpperSet Q
  /-- No element of `Q` lies both below and above `z`. -/
  disjoint' : Disjoint (below : Set Q) (above : Set Q)
  /-- Every element placed below `z` is below every element placed above `z` in `Q`. -/
  le_of_mem' : ∀ ⦃d : Q⦄, d ∈ below → ∀ ⦃u : Q⦄, u ∈ above → d ≤ u

section

variable {Q : Type*} [PartialOrder Q]

theorem AdmissibleInsertion.disjoint (ins : AdmissibleInsertion Q) :
    Disjoint (ins.below : Set Q) (ins.above : Set Q) :=
  ins.disjoint'

theorem AdmissibleInsertion.le_of_mem (ins : AdmissibleInsertion Q) {d u : Q}
    (hd : d ∈ ins.below) (hu : u ∈ ins.above) : d ≤ u :=
  ins.le_of_mem' hd hu

theorem AdmissibleInsertion.notMem_above_of_mem_below (ins : AdmissibleInsertion Q) {x : Q}
    (hx : x ∈ ins.below) : x ∉ ins.above :=
  Set.disjoint_left.mp ins.disjoint' hx

theorem AdmissibleInsertion.notMem_below_of_mem_above (ins : AdmissibleInsertion Q) {x : Q}
    (hx : x ∈ ins.above) : x ∉ ins.below :=
  Set.disjoint_right.mp ins.disjoint' hx

/-- The order ideal `J = Q \ U` (`above.compl`) of elements not placed above `z`. -/
def AdmissibleInsertion.notAbove (ins : AdmissibleInsertion Q) : LowerSet Q :=
  ins.above.compl

theorem AdmissibleInsertion.notAbove_def (ins : AdmissibleInsertion Q) :
    ins.notAbove = ins.above.compl := by
  rfl

@[simp]
theorem AdmissibleInsertion.mem_notAbove_iff (ins : AdmissibleInsertion Q) {x : Q} :
    x ∈ ins.notAbove ↔ x ∉ ins.above := by
  rfl

theorem AdmissibleInsertion.below_le_notAbove (ins : AdmissibleInsertion Q) :
    ins.below ≤ ins.notAbove :=
  fun _ hx => ins.notMem_above_of_mem_below hx

end

private theorem finite_admissibleInsertion (Q : Type*) [PartialOrder Q] [Finite Q] :
    Finite (AdmissibleInsertion Q) :=
  Finite.of_injective (fun ins : AdmissibleInsertion Q => (ins.below, ins.above))
    fun _ _ h => AdmissibleInsertion.ext (congr_arg Prod.fst h) (congr_arg Prod.snd h)

scoped instance instFiniteAdmissibleInsertion (Q : Type*) [PartialOrder Q] [Finite Q] :
    Finite (AdmissibleInsertion Q) :=
  finite_admissibleInsertion Q

/-- Finite enumeration of admissible one-point insertions into a finite poset `Q`. -/
noncomputable scoped instance instFintypeAdmissibleInsertion (Q : Type*) [PartialOrder Q]
    [Finite Q] : Fintype (AdmissibleInsertion Q) :=
  Fintype.ofFinite _

private def insertRel (Q : Type*) [PartialOrder Q] (ins : AdmissibleInsertion Q) :
    Option Q → Option Q → Prop
  | some x, some y => x ≤ y
  | some x, none => x ∈ ins.below
  | none, some y => y ∈ ins.above
  | none, none => True

/-- The child poset `Q + z` on `Option Q` obtained by inserting `z = none` into `Q` according
to the admissible insertion data `ins`. -/
@[instance_reducible]
def insertPoint (Q : Type*) [PartialOrder Q] (ins : AdmissibleInsertion Q) :
    PartialOrder (Option Q) where
  le := insertRel Q ins
  lt a b := insertRel Q ins a b ∧ ¬ insertRel Q ins b a
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl a := by cases a with | none => trivial | some x => exact le_rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c
    · trivial
    · exact hbc
    · trivial
    · exact ins.above.upper hbc hab
    · exact hab
    · exact ins.le_of_mem hab hbc
    · exact ins.below.lower hab hbc
    · exact le_trans hab hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b
    · rfl
    · exact False.elim (ins.notMem_above_of_mem_below hba hab)
    · exact False.elim (ins.notMem_above_of_mem_below hab hba)
    · exact congr_arg some (le_antisymm hab hba)

variable {Q : Type*} [PartialOrder Q]

theorem insertPoint_le_iff (ins : AdmissibleInsertion Q) (a b : Option Q) :
    @LE.le (Option Q) (insertPoint Q ins).toLE a b ↔
      match a, b with
      | some x, some y => x ≤ y
      | some x, none => x ∈ ins.below
      | none, some y => y ∈ ins.above
      | none, none => True := by
  cases a <;> cases b <;> rfl

@[simp]
theorem insertPoint_le_some_some (ins : AdmissibleInsertion Q) (x y : Q) :
    @LE.le (Option Q) (insertPoint Q ins).toLE (some x) (some y) ↔ x ≤ y := by
  rfl

@[simp]
theorem insertPoint_le_some_none (ins : AdmissibleInsertion Q) (x : Q) :
    @LE.le (Option Q) (insertPoint Q ins).toLE (some x) none ↔ x ∈ ins.below := by
  rfl

@[simp]
theorem insertPoint_le_none_some (ins : AdmissibleInsertion Q) (y : Q) :
    @LE.le (Option Q) (insertPoint Q ins).toLE none (some y) ↔ y ∈ ins.above := by
  rfl

theorem insertPoint_le_none_none (ins : AdmissibleInsertion Q) :
    @LE.le (Option Q) (insertPoint Q ins).toLE none none := by
  trivial

@[simp]
theorem insertPoint_lt_some_some (ins : AdmissibleInsertion Q) (x y : Q) :
    @LT.lt (Option Q) (insertPoint Q ins).toLT (some x) (some y) ↔ x < y := by
  rw [@Preorder.lt_iff_le_not_ge (Option Q) (insertPoint Q ins).toPreorder]
  simp [lt_iff_le_not_ge]

@[simp]
theorem insertPoint_lt_some_none (ins : AdmissibleInsertion Q) (x : Q) :
    @LT.lt (Option Q) (insertPoint Q ins).toLT (some x) none ↔ x ∈ ins.below := by
  rw [@Preorder.lt_iff_le_not_ge (Option Q) (insertPoint Q ins).toPreorder]
  simp only [insertPoint_le_some_none, insertPoint_le_none_some]
  exact ⟨And.left, fun hx => ⟨hx, ins.notMem_above_of_mem_below hx⟩⟩

@[simp]
theorem insertPoint_lt_none_some (ins : AdmissibleInsertion Q) (y : Q) :
    @LT.lt (Option Q) (insertPoint Q ins).toLT none (some y) ↔ y ∈ ins.above := by
  rw [@Preorder.lt_iff_le_not_ge (Option Q) (insertPoint Q ins).toPreorder]
  simp only [insertPoint_le_none_some, insertPoint_le_some_none]
  exact ⟨And.left, fun hy => ⟨hy, ins.notMem_below_of_mem_above hy⟩⟩

/-- The inserted element `none` is maximal in `insertPoint Q ins` iff `ins.above = ⊤` (`∅`). -/
theorem insertPoint_isMax_none_iff (ins : AdmissibleInsertion Q) :
    @IsMax (Option Q) (insertPoint Q ins).toLE none ↔ ins.above = ⊤ := by
  constructor
  · intro h
    rw [← UpperSet.coe_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro y hy
    have hle : @LE.le (Option Q) (insertPoint Q ins).toLE (some y) none :=
      h ((insertPoint_le_none_some ins y).mpr hy)
    exact ins.notMem_above_of_mem_below ((insertPoint_le_some_none ins y).mp hle) hy
  · intro h a ha
    cases a with
    | none => exact insertPoint_le_none_none ins
    | some y =>
      have hy : y ∈ ins.above := (insertPoint_le_none_some ins y).mp ha
      rw [h] at hy
      exact False.elim (UpperSet.notMem_top hy)

end Insertion

/-! ### Ideal-Count Splitting (Lemma 1, `lem:childcount`) -/

section ChildCount

/-- `cSub J` is the number of order ideals of `Q` contained in `J`. -/
noncomputable def cSub {Q : Type*} [PartialOrder Q] (J : LowerSet Q) : ℕ :=
  Nat.card { I : LowerSet Q // I ≤ J }

theorem cSub_def {Q : Type*} [PartialOrder Q] (J : LowerSet Q) :
    cSub J = Nat.card { I : LowerSet Q // I ≤ J } := by rfl

/-- `cSup D` is the number of order ideals of `Q` containing `D`. -/
noncomputable def cSup {Q : Type*} [PartialOrder Q] (D : LowerSet Q) : ℕ :=
  Nat.card { I : LowerSet Q // D ≤ I }

theorem cSup_def {Q : Type*} [PartialOrder Q] (D : LowerSet Q) :
    cSup D = Nat.card { I : LowerSet Q // D ≤ I } := by rfl

@[simp]
theorem cSub_bot (Q : Type*) [PartialOrder Q] : cSub (⊥ : LowerSet Q) = 1 := by
  have : Unique { I : LowerSet Q // I ≤ ⊥ } :=
    { default := ⟨⊥, le_rfl⟩, uniq := fun ⟨_, h⟩ => Subtype.ext (le_bot_iff.mp h) }
  rw [cSub_def, Nat.card_unique]

@[simp]
theorem cSup_top (Q : Type*) [PartialOrder Q] : cSup (⊤ : LowerSet Q) = 1 := by
  have : Unique { I : LowerSet Q // ⊤ ≤ I } :=
    { default := ⟨⊤, le_rfl⟩, uniq := fun ⟨_, h⟩ => Subtype.ext (top_le_iff.mp h) }
  rw [cSup_def, Nat.card_unique]

@[simp]
theorem cSub_top (Q : Type*) [PartialOrder Q] : cSub (⊤ : LowerSet Q) = idealCount Q := by
  rw [cSub_def, idealCount_def]
  exact Nat.card_congr
    { toFun := Subtype.val, invFun := fun I => ⟨I, le_top⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

@[simp]
theorem cSup_bot (Q : Type*) [PartialOrder Q] : cSup (⊥ : LowerSet Q) = idealCount Q := by
  rw [cSup_def, idealCount_def]
  exact Nat.card_congr
    { toFun := Subtype.val, invFun := fun I => ⟨I, bot_le⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

variable {Q : Type*} [PartialOrder Q]

private def insertLowerWithout (ins : AdmissibleInsertion Q) (I : LowerSet Q)
    (hI : I ≤ ins.above.compl) : @LowerSet (Option Q) (insertPoint Q ins).toLE :=
  @LowerSet.mk (Option Q) (insertPoint Q ins).toLE { a | ∃ x ∈ I, a = some x }
    (fun _ b hba ha => by
      rcases ha with ⟨y, hy, rfl⟩
      cases b with
      | none => exact False.elim (hI hy ((insertPoint_le_none_some ins y).mp hba))
      | some x => exact ⟨x, I.lower ((insertPoint_le_some_some ins x y).mp hba) hy, rfl⟩)

private theorem mem_insertLowerWithout (ins : AdmissibleInsertion Q) (I : LowerSet Q)
    (hI : I ≤ ins.above.compl) (a : Option Q) :
    a ∈ insertLowerWithout ins I hI ↔ ∃ x ∈ I, a = some x := by
  rfl

private def insertLowerWith (ins : AdmissibleInsertion Q) (I : LowerSet Q)
    (hI : ins.below ≤ I) : @LowerSet (Option Q) (insertPoint Q ins).toLE :=
  @LowerSet.mk (Option Q) (insertPoint Q ins).toLE { a | a = none ∨ ∃ x ∈ I, a = some x }
    (fun a b hba ha => by
      cases a with
      | none =>
        cases b with
        | none => exact Or.inl rfl
        | some x => exact Or.inr ⟨x, hI ((insertPoint_le_some_none ins x).mp hba), rfl⟩
      | some y =>
        rcases ha with hne | ⟨y', hy', hyy'⟩
        · exact False.elim (Option.some_ne_none y hne)
        · cases hyy'
          cases b with
          | none => exact Or.inl rfl
          | some x =>
            exact Or.inr ⟨x, I.lower ((insertPoint_le_some_some ins x y).mp hba) hy', rfl⟩)

private theorem mem_insertLowerWith (ins : AdmissibleInsertion Q) (I : LowerSet Q)
    (hI : ins.below ≤ I) (a : Option Q) :
    a ∈ insertLowerWith ins I hI ↔ a = none ∨ ∃ x ∈ I, a = some x := by
  rfl

private def restrictLower (ins : AdmissibleInsertion Q)
    (K : @LowerSet (Option Q) (insertPoint Q ins).toLE) : LowerSet Q :=
  ⟨{ x : Q | some x ∈ K }, fun _ _ hxy hy =>
    @LowerSet.lower' (Option Q) (insertPoint Q ins).toLE K _ _
      ((insertPoint_le_some_some ins _ _).mpr hxy) hy⟩

private theorem mem_restrictLower (ins : AdmissibleInsertion Q)
    (K : @LowerSet (Option Q) (insertPoint Q ins).toLE) (x : Q) :
    x ∈ restrictLower ins K ↔ some x ∈ K := by
  rfl

private theorem restrictLower_le_compl (ins : AdmissibleInsertion Q)
    (K : @LowerSet (Option Q) (insertPoint Q ins).toLE) (h : none ∉ K) :
    restrictLower ins K ≤ ins.above.compl :=
  fun x hx hu => h (@LowerSet.lower' (Option Q) (insertPoint Q ins).toLE K _ _
    ((insertPoint_le_none_some ins x).mpr hu) hx)

private theorem below_le_restrictLower (ins : AdmissibleInsertion Q)
    (K : @LowerSet (Option Q) (insertPoint Q ins).toLE) (h : none ∈ K) :
    ins.below ≤ restrictLower ins K :=
  fun x hx => @LowerSet.lower' (Option Q) (insertPoint Q ins).toLE K _ _
    ((insertPoint_le_some_none ins x).mpr hx) h

private noncomputable def lowerSetSplitToFun (ins : AdmissibleInsertion Q)
    (K : @LowerSet (Option Q) (insertPoint Q ins).toLE) :
    { I : LowerSet Q // I ≤ ins.above.compl } ⊕ { I : LowerSet Q // ins.below ≤ I } := by
  classical
  exact if h : none ∈ K then
    Sum.inr ⟨restrictLower ins K, below_le_restrictLower ins K h⟩
  else
    Sum.inl ⟨restrictLower ins K, restrictLower_le_compl ins K h⟩

private def lowerSetSplitInvFun (ins : AdmissibleInsertion Q)
    (s : { I : LowerSet Q // I ≤ ins.above.compl } ⊕ { I : LowerSet Q // ins.below ≤ I }) :
    @LowerSet (Option Q) (insertPoint Q ins).toLE :=
  match s with
  | Sum.inl ⟨I, hI⟩ => insertLowerWithout ins I hI
  | Sum.inr ⟨I, hI⟩ => insertLowerWith ins I hI

private theorem lowerSetSplit_left_inv (ins : AdmissibleInsertion Q)
    (K : @LowerSet (Option Q) (insertPoint Q ins).toLE) :
    lowerSetSplitInvFun ins (lowerSetSplitToFun ins K) = K := by
  classical
  unfold lowerSetSplitToFun
  split_ifs with h
  · refine @SetLike.ext (@LowerSet (Option Q) (insertPoint Q ins).toLE) _
      (@LowerSet.instSetLike (Option Q) (insertPoint Q ins).toLE) _ _ fun a => ?_
    dsimp only [lowerSetSplitInvFun]
    rw [mem_insertLowerWith]
    cases a with
    | none => simp [h]
    | some x => simp [mem_restrictLower]
  · refine @SetLike.ext (@LowerSet (Option Q) (insertPoint Q ins).toLE) _
      (@LowerSet.instSetLike (Option Q) (insertPoint Q ins).toLE) _ _ fun a => ?_
    dsimp only [lowerSetSplitInvFun]
    rw [mem_insertLowerWithout]
    cases a with
    | none => simp [h]
    | some x => simp [mem_restrictLower]

private theorem lowerSetSplit_right_inv (ins : AdmissibleInsertion Q)
    (s : { I : LowerSet Q // I ≤ ins.above.compl } ⊕ { I : LowerSet Q // ins.below ≤ I }) :
    lowerSetSplitToFun ins (lowerSetSplitInvFun ins s) = s := by
  classical
  unfold lowerSetSplitToFun lowerSetSplitInvFun
  rcases s with ⟨I, hI⟩ | ⟨I, hI⟩
  · have hnone : none ∉ insertLowerWithout ins I hI := by
      rw [mem_insertLowerWithout]
      rintro ⟨x, _, h⟩
      exact Option.some_ne_none x h.symm
    split_ifs with h
    · exact absurd h hnone
    · congr 1; ext x
      exact (mem_restrictLower ins _ x).trans (by simp [mem_insertLowerWithout])
  · have hnone : none ∈ insertLowerWith ins I hI :=
      (mem_insertLowerWith ins I hI none).mpr (Or.inl rfl)
    split_ifs with h
    · congr 1; ext x
      exact (mem_restrictLower ins _ x).trans (by simp [mem_insertLowerWith])
    · exact absurd hnone h

/-- Equivalence splitting order ideals of `insertPoint Q ins` by membership of `z = none`. -/
noncomputable def lowerSetInsertPointEquiv (ins : AdmissibleInsertion Q) :
    @LowerSet (Option Q) (insertPoint Q ins).toLE ≃
      { I : LowerSet Q // I ≤ ins.above.compl } ⊕ { I : LowerSet Q // ins.below ≤ I } where
  toFun := lowerSetSplitToFun ins
  invFun := lowerSetSplitInvFun ins
  left_inv := lowerSetSplit_left_inv ins
  right_inv := lowerSetSplit_right_inv ins

/-- Lemma 1 (`lem:childcount`, `eq:childcount`): the order-ideal count of `Q + z` splits as
`cSub (Q \ U) + cSup D`. -/
theorem idealCount_insertPoint [Finite Q] (ins : AdmissibleInsertion Q) :
    @idealCount (Option Q) (insertPoint Q ins) = cSub ins.above.compl + cSup ins.below := by
  have : Finite (LowerSet Q) := inferInstance
  rw [idealCount_def, cSub_def, cSup_def, Nat.card_congr (lowerSetInsertPointEquiv ins),
    Nat.card_sum]

theorem idealCount_insertPoint_notAbove [Finite Q] (ins : AdmissibleInsertion Q) :
    @idealCount (Option Q) (insertPoint Q ins) = cSub ins.notAbove + cSup ins.below :=
  idealCount_insertPoint ins

end ChildCount

/-! ### Admissible Region `B*(J)` (`eq:bstar`) and Covering-Arc Update -/

section BStar

section

variable (Q : Type*) [PartialOrder Q]

/-- The admissible region `B*(J) := J ⊓ ⨅ u ∉ J, ↓u` (`eq:bstar`) of elements of `J` lying below
every element outside `J`. -/
def bStar (J : LowerSet Q) : LowerSet Q :=
  J ⊓ ⨅ (u : Q) (_ : u ∉ J), LowerSet.Iic u

theorem bStar_def (J : LowerSet Q) :
    bStar Q J = J ⊓ ⨅ (u : Q) (_ : u ∉ J), LowerSet.Iic u := by
  rfl

variable {Q}

@[simp]
theorem mem_bStar_iff {J : LowerSet Q} {x : Q} :
    x ∈ bStar Q J ↔ x ∈ J ∧ ∀ u : Q, u ∉ J → x ≤ u := by
  rw [bStar_def]
  simp only [LowerSet.mem_inf_iff, LowerSet.mem_iInf_iff, LowerSet.mem_Iic_iff]

theorem bStar_le_self (J : LowerSet Q) : bStar Q J ≤ J :=
  fun _ hx => (mem_bStar_iff.mp hx).1

theorem bStar_le_Iic {J : LowerSet Q} {u : Q} (hu : u ∉ J) : bStar Q J ≤ LowerSet.Iic u :=
  fun _ hx => (mem_bStar_iff.mp hx).2 u hu

private def admissibleInsertionToSigma (ins : AdmissibleInsertion Q) :
    Σ J : LowerSet Q, { D : LowerSet Q // D ≤ bStar Q J } :=
  ⟨ins.above.compl, ⟨ins.below, LowerSet.coe_subset_coe.mp fun _ hd =>
    mem_bStar_iff.mpr ⟨UpperSet.mem_compl_iff.mpr (ins.notMem_above_of_mem_below hd),
      fun _ hu => ins.le_of_mem hd (not_not.mp (UpperSet.mem_compl_iff.not.mp hu))⟩⟩⟩

private def admissibleInsertionOfSigma
    (p : Σ J : LowerSet Q, { D : LowerSet Q // D ≤ bStar Q J }) :
    AdmissibleInsertion Q where
  below := p.2.1
  above := p.1.compl
  disjoint' := Set.disjoint_left.mpr fun _ hd hdu => hdu (bStar_le_self p.1 (p.2.2 hd))
  le_of_mem' := fun _ hd _ hu => (mem_bStar_iff.mp (p.2.2 hd)).2 _ hu

private theorem sigma_bStar_ext {J₁ J₂ : LowerSet Q}
    {D₁ : { D : LowerSet Q // D ≤ bStar Q J₁ }}
    {D₂ : { D : LowerSet Q // D ≤ bStar Q J₂ }}
    (hJ : J₁ = J₂) (hD : D₁.1 = D₂.1) :
    (⟨J₁, D₁⟩ : Σ J : LowerSet Q, { D : LowerSet Q // D ≤ bStar Q J }) = ⟨J₂, D₂⟩ := by
  subst hJ
  exact congr_arg _ (Subtype.ext hD)

private theorem admissibleInsertion_right_inv
    (p : Σ J : LowerSet Q, { D : LowerSet Q // D ≤ bStar Q J }) :
    admissibleInsertionToSigma (admissibleInsertionOfSigma p) = p := by
  rcases p with ⟨J, ⟨D, hD⟩⟩
  exact sigma_bStar_ext (LowerSet.compl_compl J) rfl

end

/-- Equivalence between admissible insertions into `Q` and pairs `(J, D)` of order ideals with
`D ≤ bStar Q J` (`J = Q \ U`, `D` below `z`). -/
def admissibleInsertionEquiv (Q : Type*) [PartialOrder Q] :
    AdmissibleInsertion Q ≃ Σ J : LowerSet Q, { D : LowerSet Q // D ≤ bStar Q J } where
  toFun := admissibleInsertionToSigma
  invFun := admissibleInsertionOfSigma
  left_inv ins := AdmissibleInsertion.ext rfl (UpperSet.compl_compl ins.above)
  right_inv := admissibleInsertion_right_inv

section

variable {Q : Type*} [PartialOrder Q]

@[simp]
theorem admissibleInsertionEquiv_apply_fst (ins : AdmissibleInsertion Q) :
    (admissibleInsertionEquiv Q ins).1 = ins.above.compl := by
  rfl

@[simp]
theorem admissibleInsertionEquiv_apply_snd_val (ins : AdmissibleInsertion Q) :
    (admissibleInsertionEquiv Q ins).2.1 = ins.below := by
  rfl

@[simp]
theorem admissibleInsertionEquiv_symm_apply_below
    (p : Σ J : LowerSet Q, { D : LowerSet Q // D ≤ bStar Q J }) :
    ((admissibleInsertionEquiv Q).symm p).below = p.2.1 := by
  rfl

@[simp]
theorem admissibleInsertionEquiv_symm_apply_above
    (p : Σ J : LowerSet Q, { D : LowerSet Q // D ≤ bStar Q J }) :
    ((admissibleInsertionEquiv Q).symm p).above = p.1.compl := by
  rfl

end

/-- Maximal-element case: when `U = ⊤` (`∅`), `J = U.compl = ⊤` and `bStar Q ⊤ = ⊤`. -/
@[simp]
theorem bStar_top (Q : Type*) [PartialOrder Q] : bStar Q ⊤ = ⊤ := by
  ext x; simp

theorem bStar_compl_top (Q : Type*) [PartialOrder Q] :
    bStar Q (⊤ : UpperSet Q).compl = ⊤ := by
  rw [UpperSet.compl_top, bStar_top]

variable {Q : Type*} [PartialOrder Q]

/-- Covering relations in `LowerSet Q` correspond to single-element extensions. -/
theorem lowerSet_covBy_iff_exists_insert {J J' : LowerSet Q} :
    J ⋖ J' ↔ ∃ x : Q, x ∉ J ∧ (J' : Set Q) = insert x (J : Set Q) := by
  constructor
  · intro hcov
    obtain ⟨x, hxJ', hxJ⟩ := Set.exists_of_ssubset (LowerSet.coe_ssubset_coe.mpr hcov.lt)
    refine ⟨x, hxJ, Set.Subset.antisymm ?_ (Set.insert_subset hxJ' hcov.le)⟩
    intro y hyJ'
    by_cases hyJ : y ∈ J
    · exact Or.inr hyJ
    · left
      have hHx_eq : J ⊔ LowerSet.Iic x = J' := eq_of_le_of_not_lt
        (sup_le hcov.le (LowerSet.Iic_le.mpr hxJ'))
        (hcov.2 (lt_of_le_of_ne le_sup_left fun heq =>
          hxJ (heq ▸ le_sup_right (b := LowerSet.Iic x) le_rfl)))
      have hHy_eq : J ⊔ LowerSet.Iic y = J' := eq_of_le_of_not_lt
        (sup_le hcov.le (LowerSet.Iic_le.mpr hyJ'))
        (hcov.2 (lt_of_le_of_ne le_sup_left fun heq =>
          hyJ (heq ▸ le_sup_right (b := LowerSet.Iic y) le_rfl)))
      exact le_antisymm
        (Or.resolve_left (LowerSet.mem_sup_iff.mp (hHx_eq ▸ hyJ')) hyJ)
        (Or.resolve_left (LowerSet.mem_sup_iff.mp (hHy_eq ▸ hxJ')) hxJ)
  · rintro ⟨x, hxJ, hJ'⟩
    have hle : J ≤ J' := LowerSet.coe_subset_coe.mp (hJ' ▸ Set.subset_insert x _)
    have hlt : J < J' := lt_of_le_of_ne hle fun heq =>
      hxJ (heq ▸ (Set.ext_iff.mp hJ' x).mpr (Or.inl rfl))
    refine ⟨hlt, fun H hJH hHJ' => ?_⟩
    obtain ⟨y, hyH, hyJ⟩ := Set.exists_of_ssubset (LowerSet.coe_ssubset_coe.mpr hJH)
    rcases (Set.ext_iff.mp hJ' y).mp (hHJ'.le hyH) with rfl | hyJ'
    · exact hHJ'.not_ge (LowerSet.coe_subset_coe.mp (hJ' ▸ Set.insert_subset hyH hJH.le))
    · exact hyJ hyJ'

/-- Covering-arc update for `bStar`: when `J' = J ∪ {x}` with `x ∉ J`, intersecting with
`J` and `↓x` updates `bStar Q J'` to `bStar Q J`. -/
theorem bStar_eq_inf_of_insert {J J' : LowerSet Q} {x : Q} (hx : x ∉ J)
    (hJ' : (J' : Set Q) = insert x (J : Set Q)) :
    bStar Q J = J ⊓ bStar Q J' ⊓ LowerSet.Iic x := by
  ext y
  have mem_J'_iff : ∀ z : Q, z ∈ J' ↔ z = x ∨ z ∈ J := fun z => by
    rw [← SetLike.mem_coe, hJ', Set.mem_insert_iff, SetLike.mem_coe]
  simp only [SetLike.mem_coe, LowerSet.mem_inf_iff, mem_bStar_iff, LowerSet.mem_Iic_iff]
  constructor
  · rintro ⟨hyJ, hyall⟩
    refine ⟨⟨hyJ, (mem_J'_iff y).mpr (Or.inr hyJ), fun u huJ' => hyall u ?_⟩, hyall x hx⟩
    exact fun huJ => huJ' ((mem_J'_iff u).mpr (Or.inr huJ))
  · rintro ⟨⟨hyJ, _, hyall⟩, hyx⟩
    refine ⟨hyJ, fun u huJ => ?_⟩
    by_cases hux : u = x
    · exact hux ▸ hyx
    · exact hyall u fun huJ' => ((mem_J'_iff u).mp huJ').elim hux huJ

/-- Covering-arc update in terms of `J ⋖ J'`. -/
theorem bStar_eq_inf_of_covBy {J J' : LowerSet Q} (hcov : J ⋖ J') {x : Q}
    (hxJ' : x ∈ J') (hxJ : x ∉ J) :
    bStar Q J = J ⊓ bStar Q J' ⊓ LowerSet.Iic x := by
  obtain ⟨z, _, hzJ'⟩ := lowerSet_covBy_iff_exists_insert.mp hcov
  have hxz : x = z := Or.resolve_right ((Set.ext_iff.mp hzJ' x).mp hxJ') hxJ
  subst hxz
  exact bStar_eq_inf_of_insert hxJ hzJ'

end BStar

/-! ### Deletion Correspondence and Harvest Identity (`eq:harvest`) -/

section Harvest

private theorem sigma_admissibleInsertion_ext {m : ℕ}
    {Q₁ Q₂ : PartialOrder (Fin m)}
    {ins₁ : @AdmissibleInsertion (Fin m) Q₁}
    {ins₂ : @AdmissibleInsertion (Fin m) Q₂}
    (hQ : Q₁ = Q₂)
    (hb : ∀ i : Fin m, i ∈ @AdmissibleInsertion.below (Fin m) Q₁ ins₁ ↔
      i ∈ @AdmissibleInsertion.below (Fin m) Q₂ ins₂)
    (ha : ∀ i : Fin m, i ∈ @AdmissibleInsertion.above (Fin m) Q₁ ins₁ ↔
      i ∈ @AdmissibleInsertion.above (Fin m) Q₂ ins₂) :
    (⟨Q₁, ins₁⟩ : Σ Q : PartialOrder (Fin m), @AdmissibleInsertion (Fin m) Q) = ⟨Q₂, ins₂⟩ := by
  subst hQ
  congr 1
  exact AdmissibleInsertion.ext
    (@SetLike.ext (@LowerSet (Fin m) Q₁.toLE) _ (@LowerSet.instSetLike (Fin m) Q₁.toLE) _ _ hb)
    (@SetLike.ext (@UpperSet (Fin m) Q₁.toLE) _ (@UpperSet.instSetLike (Fin m) Q₁.toLE) _ _ ha)

private def partialOrderDelete (m : ℕ) (P : PartialOrder (Fin (m + 1))) :
    Σ Q : PartialOrder (Fin m), @AdmissibleInsertion (Fin m) Q :=
  let Q : PartialOrder (Fin m) :=
    { le := fun i j => @LE.le (Fin (m + 1)) P.toLE i.castSucc j.castSucc
      lt := fun i j => @LT.lt (Fin (m + 1)) P.toLT i.castSucc j.castSucc
      lt_iff_le_not_ge := fun i j =>
        @Preorder.lt_iff_le_not_ge (Fin (m + 1)) P.toPreorder i.castSucc j.castSucc
      le_refl := fun i => P.le_refl i.castSucc
      le_trans := fun _ _ _ hij hjk => P.le_trans _ _ _ hij hjk
      le_antisymm := fun _ _ hij hji => Fin.castSucc_injective m (P.le_antisymm _ _ hij hji) }
  let below : @LowerSet (Fin m) Q.toLE :=
    @LowerSet.mk (Fin m) Q.toLE
      { i : Fin m | @LE.le (Fin (m + 1)) P.toLE i.castSucc (Fin.last m) }
      (fun _ _ hij hj => P.le_trans _ _ _ hij hj)
  let above : @UpperSet (Fin m) Q.toLE :=
    @UpperSet.mk (Fin m) Q.toLE
      { i : Fin m | @LE.le (Fin (m + 1)) P.toLE (Fin.last m) i.castSucc }
      (fun _ _ hij hi => P.le_trans _ _ _ hi hij)
  ⟨Q, { below := below
        above := above
        disjoint' := Set.disjoint_left.mpr fun i hib hia =>
          Nat.ne_of_lt i.isLt (congr_arg Fin.val (P.le_antisymm _ _ hib hia))
        le_of_mem' := fun _ hd _ hu => P.le_trans _ _ _ hd hu }⟩

@[instance_reducible]
private def partialOrderInsert (m : ℕ)
    (p : Σ Q : PartialOrder (Fin m), @AdmissibleInsertion (Fin m) Q) :
    PartialOrder (Fin (m + 1)) where
  le x y := @LE.le (Option (Fin m)) (@insertPoint (Fin m) p.1 p.2).toLE
    (finSuccEquivLast x) (finSuccEquivLast y)
  lt x y := @LT.lt (Option (Fin m)) (@insertPoint (Fin m) p.1 p.2).toLT
    (finSuccEquivLast x) (finSuccEquivLast y)
  lt_iff_le_not_ge _ _ :=
    @Preorder.lt_iff_le_not_ge (Option (Fin m)) (@insertPoint (Fin m) p.1 p.2).toPreorder _ _
  le_refl _ := (@insertPoint (Fin m) p.1 p.2).le_refl _
  le_trans _ _ _ := (@insertPoint (Fin m) p.1 p.2).le_trans _ _ _
  le_antisymm _ _ hxy hyx :=
    finSuccEquivLast.injective ((@insertPoint (Fin m) p.1 p.2).le_antisymm _ _ hxy hyx)

private theorem partialOrderInsert_le_iff {m : ℕ}
    (p : Σ Q : PartialOrder (Fin m), @AdmissibleInsertion (Fin m) Q) (x y : Fin (m + 1)) :
    @LE.le (Fin (m + 1)) (partialOrderInsert m p).toLE x y ↔
      @LE.le (Option (Fin m)) (@insertPoint (Fin m) p.1 p.2).toLE
        (finSuccEquivLast x) (finSuccEquivLast y) := by
  rfl

private theorem partialOrderInsert_delete (m : ℕ) (P : PartialOrder (Fin (m + 1))) :
    partialOrderInsert m (partialOrderDelete m P) = P := by
  apply PartialOrder.ext
  intro x y
  rw [partialOrderInsert_le_iff]
  induction x using Fin.lastCases <;> induction y using Fin.lastCases
  · simp
  · simp; rfl
  · simp; rfl
  · simp; rfl

private theorem partialOrderDelete_insert (m : ℕ)
    (p : Σ Q : PartialOrder (Fin m), @AdmissibleInsertion (Fin m) Q) :
    partialOrderDelete m (partialOrderInsert m p) = p := by
  rcases p with ⟨Q, ins⟩
  refine sigma_admissibleInsertion_ext ?_ ?_ ?_
  · apply PartialOrder.ext; intro i j
    change @LE.le (Fin (m + 1)) (partialOrderInsert m ⟨Q, ins⟩).toLE i.castSucc j.castSucc ↔
      @LE.le (Fin m) Q.toLE i j
    simp [partialOrderInsert_le_iff]
  · intro i
    change @LE.le (Fin (m + 1)) (partialOrderInsert m ⟨Q, ins⟩).toLE i.castSucc (Fin.last m) ↔
      i ∈ ins.below
    simp [partialOrderInsert_le_iff]
  · intro i
    change @LE.le (Fin (m + 1)) (partialOrderInsert m ⟨Q, ins⟩).toLE (Fin.last m) i.castSucc ↔
      i ∈ ins.above
    simp [partialOrderInsert_le_iff]

/-- Deletion correspondence on `Fin (m + 1)`: deleting `Fin.last m` gives a bijection between
labeled posets on `Fin (m + 1)` and pairs `(Q, ins)` of a labeled poset on `Fin m` together
with an admissible insertion into `Q`. -/
def partialOrderSuccEquiv (m : ℕ) :
    PartialOrder (Fin (m + 1)) ≃ Σ Q : PartialOrder (Fin m), @AdmissibleInsertion (Fin m) Q where
  toFun := partialOrderDelete m
  invFun := partialOrderInsert m
  left_inv := partialOrderInsert_delete m
  right_inv := partialOrderDelete_insert m

private theorem partialOrderSuccEquiv_symm_le_iff {m : ℕ} (Q : PartialOrder (Fin m))
    (ins : @AdmissibleInsertion (Fin m) Q) (a b : Fin (m + 1)) :
    @LE.le (Fin (m + 1)) ((partialOrderSuccEquiv m).symm ⟨Q, ins⟩).toLE a b ↔
      @LE.le (Option (Fin m)) (@insertPoint (Fin m) Q ins).toLE
        (finSuccEquivLast a) (finSuccEquivLast b) := by
  rfl

/-- Order isomorphism between `(Fin (m + 1), (partialOrderSuccEquiv m).symm ⟨Q, ins⟩)` and
`(Option (Fin m), insertPoint Q ins)`. -/
def partialOrderSuccIso {m : ℕ} (Q : PartialOrder (Fin m))
    (ins : @AdmissibleInsertion (Fin m) Q) :
    @OrderIso (Fin (m + 1)) (Option (Fin m))
      ((partialOrderSuccEquiv m).symm ⟨Q, ins⟩).toLE
      (@insertPoint (Fin m) Q ins).toLE where
  toEquiv := finSuccEquivLast
  map_rel_iff' := fun {a b} => (partialOrderSuccEquiv_symm_le_iff Q ins a b).symm

theorem idealCount_partialOrderSuccEquiv_symm {m : ℕ} (Q : PartialOrder (Fin m))
    (ins : @AdmissibleInsertion (Fin m) Q) :
    @idealCount (Fin (m + 1)) ((partialOrderSuccEquiv m).symm ⟨Q, ins⟩) =
      @idealCount (Option (Fin m)) (@insertPoint (Fin m) Q ins) :=
  @orderIso_idealCount_eq (Fin (m + 1)) (Option (Fin m))
    ((partialOrderSuccEquiv m).symm ⟨Q, ins⟩) (@insertPoint (Fin m) Q ins)
    (partialOrderSuccIso Q ins)

/-- Per-parent insertion moment sum `S_k(Q) = ∑_z d(Q + z)^k` over all admissible one-point
insertions into `Q`. -/
noncomputable def insertionMomentSum (Q : Type*) [PartialOrder Q] (k : ℕ) : ℕ :=
  ∑ᶠ ins : AdmissibleInsertion Q, @idealCount (Option Q) (insertPoint Q ins) ^ k

theorem insertionMomentSum_def (Q : Type*) [PartialOrder Q] (k : ℕ) :
    insertionMomentSum Q k =
      ∑ᶠ ins : AdmissibleInsertion Q, @idealCount (Option Q) (insertPoint Q ins) ^ k := by
  rfl

theorem insertionMomentSum_eq_sum (Q : Type*) [PartialOrder Q] (k : ℕ)
    [Fintype (AdmissibleInsertion Q)] :
    insertionMomentSum Q k =
      ∑ ins : AdmissibleInsertion Q, @idealCount (Option Q) (insertPoint Q ins) ^ k := by
  rw [insertionMomentSum_def, finsum_eq_sum_of_fintype]

theorem insertionMomentSum_eq_sum_cSub_cSup (Q : Type*) [PartialOrder Q] [Finite Q] (k : ℕ)
    [Fintype (AdmissibleInsertion Q)] :
    insertionMomentSum Q k =
      ∑ ins : AdmissibleInsertion Q, (cSub ins.above.compl + cSup ins.below) ^ k := by
  rw [insertionMomentSum_eq_sum]
  exact Finset.sum_congr rfl fun ins _ => by rw [idealCount_insertPoint ins]

/-- Labeled harvest identity (`eq:harvest`): `G(m + 1, k)` equals the double sum over labeled
`m`-point parents `Q` and admissible insertions into `Q`. -/
theorem moment_succ_eq_sum_insertion (m k : ℕ) :
    moment (m + 1) k =
      ∑ Q : PartialOrder (Fin m), ∑ ins : @AdmissibleInsertion (Fin m) Q,
        @idealCount (Option (Fin m)) (@insertPoint (Fin m) Q ins) ^ k := by
  rw [moment_eq_sum]
  let instSig : Fintype (Σ Q : PartialOrder (Fin m), @AdmissibleInsertion (Fin m) Q) :=
    @Sigma.instFintype (PartialOrder (Fin m)) (fun Q => @AdmissibleInsertion (Fin m) Q)
      (fun Q => @instFintypeAdmissibleInsertion (Fin m) Q _) _
  rw [← @Fintype.sum_equiv (Σ Q : PartialOrder (Fin m), @AdmissibleInsertion (Fin m) Q)
    (PartialOrder (Fin (m + 1))) ℕ instSig _ _ (partialOrderSuccEquiv m).symm
    (fun p => @idealCount (Fin (m + 1)) ((partialOrderSuccEquiv m).symm p) ^ k)
    (fun P => @idealCount (Fin (m + 1)) P ^ k) (fun _ => rfl)]
  rw [@Fintype.sum_sigma (PartialOrder (Fin m)) (fun Q => @AdmissibleInsertion (Fin m) Q) ℕ
    _ (fun Q => @instFintypeAdmissibleInsertion (Fin m) Q _) _]
  refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun ins _ => ?_
  rw [idealCount_partialOrderSuccEquiv_symm Q ins]

theorem moment_succ_eq_sum_insertionMomentSum (m k : ℕ) :
    moment (m + 1) k =
      ∑ Q : PartialOrder (Fin m), @insertionMomentSum (Fin m) Q k := by
  rw [moment_succ_eq_sum_insertion]
  exact Finset.sum_congr rfl fun Q _ => (@insertionMomentSum_eq_sum (Fin m) Q k _).symm

theorem moment_succ_eq_finsum_insertionMomentSum (m k : ℕ) :
    moment (m + 1) k =
      ∑ᶠ Q : PartialOrder (Fin m), @insertionMomentSum (Fin m) Q k := by
  rw [moment_succ_eq_sum_insertionMomentSum, finsum_eq_sum_of_fintype]

/-- Transport of admissible insertions along an order isomorphism `e : Q ≃o R`. -/
def admissibleInsertionEquivOfOrderIso {Q R : Type*} [PartialOrder Q] [PartialOrder R]
    (e : Q ≃o R) : AdmissibleInsertion Q ≃ AdmissibleInsertion R where
  toFun ins :=
    { below := LowerSet.map e ins.below
      above := UpperSet.map e ins.above
      disjoint' := Set.disjoint_left.mpr fun _ hr1 hr2 => by
        rw [SetLike.mem_coe, LowerSet.mem_map] at hr1
        rw [SetLike.mem_coe, UpperSet.mem_map] at hr2
        exact ins.notMem_above_of_mem_below hr1 hr2
      le_of_mem' := fun _ hd _ hu => by
        rw [LowerSet.mem_map] at hd; rw [UpperSet.mem_map] at hu
        exact e.symm.map_rel_iff.mp (ins.le_of_mem hd hu) }
  invFun ins :=
    { below := LowerSet.map e.symm ins.below
      above := UpperSet.map e.symm ins.above
      disjoint' := Set.disjoint_left.mpr fun _ hq1 hq2 => by
        rw [SetLike.mem_coe, LowerSet.mem_map] at hq1
        rw [SetLike.mem_coe, UpperSet.mem_map] at hq2
        exact ins.notMem_above_of_mem_below hq1 hq2
      le_of_mem' := fun _ hd _ hu => by
        rw [LowerSet.mem_map] at hd; rw [UpperSet.mem_map] at hu
        exact e.map_rel_iff.mp (ins.le_of_mem hd hu) }
  left_inv ins := AdmissibleInsertion.ext (by ext x; simp) (by ext x; simp)
  right_inv ins := AdmissibleInsertion.ext (by ext y; simp) (by ext y; simp)

@[simp]
theorem admissibleInsertionEquivOfOrderIso_below {Q R : Type*} [PartialOrder Q] [PartialOrder R]
    (e : Q ≃o R) (ins : AdmissibleInsertion Q) :
    (admissibleInsertionEquivOfOrderIso e ins).below = LowerSet.map e ins.below := by
  rfl

@[simp]
theorem admissibleInsertionEquivOfOrderIso_above {Q R : Type*} [PartialOrder Q] [PartialOrder R]
    (e : Q ≃o R) (ins : AdmissibleInsertion Q) :
    (admissibleInsertionEquivOfOrderIso e ins).above = UpperSet.map e ins.above := by
  rfl

/-- Order isomorphism between child posets induced by `e : Q ≃o R`. -/
def insertPointOrderIso {Q R : Type*} [PartialOrder Q] [PartialOrder R]
    (e : Q ≃o R) (ins : AdmissibleInsertion Q) :
    @OrderIso (Option Q) (Option R) (insertPoint Q ins).toLE
      (insertPoint R (admissibleInsertionEquivOfOrderIso e ins)).toLE where
  toEquiv := Equiv.optionCongr e.toEquiv
  map_rel_iff' := by intro a b; cases a <;> cases b <;> simp

/-- Order-isomorphic posets have identical insertion moment sums. -/
theorem orderIso_insertionMomentSum_eq {Q R : Type*} [PartialOrder Q] [PartialOrder R]
    [Finite Q] [Finite R] (e : Q ≃o R) (k : ℕ) :
    insertionMomentSum Q k = insertionMomentSum R k := by
  rw [insertionMomentSum_eq_sum, insertionMomentSum_eq_sum]
  refine Fintype.sum_equiv (admissibleInsertionEquivOfOrderIso e) _ _ fun ins => ?_
  rw [@orderIso_idealCount_eq (Option Q) (Option R)
    (insertPoint Q ins) (insertPoint R (admissibleInsertionEquivOfOrderIso e ins))
    (insertPointOrderIso e ins)]

/-- Per-parent insertion moment sum lifted to isomorphism classes `PosetClass m`. -/
noncomputable def classInsertionMomentSum {m : ℕ} (k : ℕ) : PosetClass m → ℕ :=
  Quotient.lift (fun Q : PartialOrder (Fin m) => @insertionMomentSum (Fin m) Q k)
    fun Q₁ Q₂ h =>
      let ⟨e⟩ := posetIsoSetoid_rel_iff.mp h
      @orderIso_insertionMomentSum_eq (Fin m) (Fin m) Q₁ Q₂ _ _ e k

@[simp]
theorem classInsertionMomentSum_mk {m : ℕ} (k : ℕ) (Q : PartialOrder (Fin m)) :
    classInsertionMomentSum k (Quotient.mk (posetIsoSetoid m) Q) =
      @insertionMomentSum (Fin m) Q k := by
  rfl

private theorem card_posetClass_fiber_eq_labelingWeight {m : ℕ} (Q : PartialOrder (Fin m))
    [Fintype { Q' : PartialOrder (Fin m) //
      Quotient.mk (posetIsoSetoid m) Q' = Quotient.mk (posetIsoSetoid m) Q }] :
    Fintype.card { Q' : PartialOrder (Fin m) //
      Quotient.mk (posetIsoSetoid m) Q' = Quotient.mk (posetIsoSetoid m) Q } =
      labelingWeight m Q := by
  classical
  let instAct : MulAction (Equiv.Perm (Fin m)) (PartialOrder (Fin m)) :=
    { smul := fun σ P =>
        { le := fun x y => @LE.le (Fin m) P.toLE (σ.symm x) (σ.symm y)
          lt := fun x y => @LT.lt (Fin m) P.toLT (σ.symm x) (σ.symm y)
          lt_iff_le_not_ge := fun x y =>
            @Preorder.lt_iff_le_not_ge (Fin m) P.toPreorder (σ.symm x) (σ.symm y)
          le_refl := fun x => P.le_refl (σ.symm x)
          le_trans := fun x y z => P.le_trans (σ.symm x) (σ.symm y) (σ.symm z)
          le_antisymm := fun x y hxy hyx => σ.symm.injective (P.le_antisymm _ _ hxy hyx) }
      one_smul := fun _ => PartialOrder.ext fun _ _ => Iff.rfl
      mul_smul := fun σ τ P => PartialOrder.ext fun x y => by
        change @LE.le (Fin m) P.toLE (Equiv.symm (σ * τ) x) (Equiv.symm (σ * τ) y) ↔
          @LE.le (Fin m) P.toLE (τ.symm (σ.symm x)) (τ.symm (σ.symm y))
        rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          Equiv.Perm.inv_def, Equiv.Perm.inv_def] }
  let horb : MulAction.orbit (Equiv.Perm (Fin m)) Q ≃
      { Q' : PartialOrder (Fin m) //
        Quotient.mk (posetIsoSetoid m) Q' = Quotient.mk (posetIsoSetoid m) Q } :=
    { toFun := fun ⟨Q', hQ'⟩ =>
        ⟨Q', (Quotient.sound (posetIsoSetoid_rel_iff.mpr <| by
          obtain ⟨σ, hσ⟩ := hQ'
          exact ⟨{ toEquiv := σ
                   map_rel_iff' := fun {a b} => by
                     have hle := congr_arg
                       (fun P : PartialOrder (Fin m) => @LE.le (Fin m) P.toLE (σ a) (σ b)) hσ
                     change (@LE.le (Fin m) Q.toLE (σ.symm (σ a)) (σ.symm (σ b)) =
                       @LE.le (Fin m) Q'.toLE (σ a) (σ b)) at hle
                     rw [σ.symm_apply_apply, σ.symm_apply_apply] at hle
                     exact (eq_iff_iff.mp hle).symm }⟩)).symm⟩
      invFun := fun ⟨Q', hQ'⟩ =>
        let e : @OrderIso (Fin m) (Fin m) Q.toLE Q'.toLE :=
          Classical.choice (posetIsoSetoid_rel_iff.mp (Quotient.exact hQ'.symm))
        ⟨Q', e.toEquiv, PartialOrder.ext fun a b => by
          change @LE.le (Fin m) Q.toLE (e.toEquiv.symm a) (e.toEquiv.symm b) ↔
            @LE.le (Fin m) Q'.toLE a b
          have h := e.map_rel_iff' (a := e.toEquiv.symm a) (b := e.toEquiv.symm b)
          change @LE.le (Fin m) Q'.toLE (e.toEquiv (e.toEquiv.symm a))
            (e.toEquiv (e.toEquiv.symm b)) ↔
            @LE.le (Fin m) Q.toLE (e.toEquiv.symm a) (e.toEquiv.symm b) at h
          rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h
          exact h.symm⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
      right_inv := fun ⟨_, _⟩ => Subtype.ext rfl }
  let hstab : MulAction.stabilizer (Equiv.Perm (Fin m)) Q ≃
      @OrderIso (Fin m) (Fin m) Q.toLE Q.toLE :=
    { toFun := fun ⟨σ, hσ⟩ =>
        { toEquiv := σ
          map_rel_iff' := fun {a b} => by
            have hle := congr_arg (fun P : PartialOrder (Fin m) =>
              @LE.le (Fin m) P.toLE (σ a) (σ b)) hσ
            change (@LE.le (Fin m) Q.toLE (σ.symm (σ a)) (σ.symm (σ b)) =
              @LE.le (Fin m) Q.toLE (σ a) (σ b)) at hle
            rw [σ.symm_apply_apply, σ.symm_apply_apply] at hle
            exact (eq_iff_iff.mp hle).symm }
      invFun := fun e =>
        ⟨e.toEquiv, PartialOrder.ext fun a b => by
          change @LE.le (Fin m) Q.toLE (e.toEquiv.symm a) (e.toEquiv.symm b) ↔
            @LE.le (Fin m) Q.toLE a b
          have h := e.map_rel_iff' (a := e.toEquiv.symm a) (b := e.toEquiv.symm b)
          change @LE.le (Fin m) Q.toLE (e.toEquiv (e.toEquiv.symm a))
            (e.toEquiv (e.toEquiv.symm b)) ↔
            @LE.le (Fin m) Q.toLE (e.toEquiv.symm a) (e.toEquiv.symm b) at h
          rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h
          exact h.symm⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext (Equiv.ext fun _ => rfl)
      right_inv := fun _ => RelIso.ext fun _ => rfl }
  have : Finite (@OrderIso (Fin m) (Fin m) Q.toLE Q.toLE) :=
    Finite.of_injective (fun f => f.toEquiv) fun _ _ h =>
      RelIso.ext fun x => congr_arg (fun e : Fin m ≃ Fin m => e x) h
  let instFinIso : Fintype (@OrderIso (Fin m) (Fin m) Q.toLE Q.toLE) := Fintype.ofFinite _
  have hcard_stab : Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin m)) Q) = autOrder m Q := by
    rw [autOrder_def, Nat.card_eq_fintype_card]
    exact @Fintype.card_congr _ _ _ instFinIso hstab
  have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin m)) Q
  rw [Fintype.card_perm, Fintype.card_fin, hcard_stab, Fintype.card_congr horb] at hos
  rw [labelingWeight_def]
  exact Nat.eq_div_of_mul_eq_left (autOrder_pos m Q).ne' hos

/-- Automorphism-weighted harvest identity (`eq:harvest`): `G(m + 1, k)` equals the sum over
isomorphism classes `c : PosetClass m` of `classWeight c * classInsertionMomentSum k c`. -/
theorem moment_succ_eq_sum_posetClass_insertion (m k : ℕ) [Fintype (PosetClass m)] :
    moment (m + 1) k = ∑ c : PosetClass m, classWeight c * classInsertionMomentSum k c := by
  classical
  rw [moment_succ_eq_sum_insertionMomentSum]
  have hmk : ∑ Q : PartialOrder (Fin m), @insertionMomentSum (Fin m) Q k =
      ∑ Q : PartialOrder (Fin m), classInsertionMomentSum k (Quotient.mk (posetIsoSetoid m) Q) :=
    rfl
  rw [hmk, ← Fintype.sum_fiberwise' (Quotient.mk (posetIsoSetoid m)) (classInsertionMomentSum k)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  induction c using Quotient.inductionOn with
  | h Q => rw [classWeight_mk]; exact card_posetClass_fiber_eq_labelingWeight Q

theorem moment_succ_eq_finsum_posetClass_insertion (m k : ℕ) :
    moment (m + 1) k = ∑ᶠ c : PosetClass m, classWeight c * classInsertionMomentSum k c := by
  have : Finite (PosetClass m) := Finite.of_surjective _ Quotient.mk_surjective
  let instFin : Fintype (PosetClass m) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  exact moment_succ_eq_sum_posetClass_insertion m k

end Harvest

/-! ### One-Point Parent Example (`Q = Fin 1`, `p19.tex`, Section 2.2) -/

section Fin1Example

private theorem lowerSet_fin1_eq_bot_or_top (I : LowerSet (Fin 1)) : I = ⊥ ∨ I = ⊤ := by
  by_cases h0 : (0 : Fin 1) ∈ I
  · right; ext x; rw [Fin.eq_zero x]; simp [h0]
  · left; ext x; rw [Fin.eq_zero x]; simp [h0]

private theorem upperSet_fin1_eq_bot_or_top (U : UpperSet (Fin 1)) : U = ⊥ ∨ U = ⊤ := by
  rcases lowerSet_fin1_eq_bot_or_top U.compl with h | h
  · left; have h' := congr_arg LowerSet.compl h; simpa using h'
  · right; have h' := congr_arg LowerSet.compl h; simpa using h'

/-- Insertion into `Fin 1` placing `z` incomparable to `0`. -/
def fin1InsertionIncomp : AdmissibleInsertion (Fin 1) where
  below := ⊥
  above := ⊤
  disjoint' := Set.disjoint_empty _
  le_of_mem' := fun _ hd _ _ => False.elim (LowerSet.notMem_bot hd)

/-- Insertion into `Fin 1` placing `0 < z`. -/
def fin1InsertionAbove : AdmissibleInsertion (Fin 1) where
  below := ⊤
  above := ⊤
  disjoint' := Set.disjoint_empty _
  le_of_mem' := fun _ _ _ hu => False.elim (UpperSet.notMem_top hu)

/-- Insertion into `Fin 1` placing `z < 0`. -/
def fin1InsertionBelow : AdmissibleInsertion (Fin 1) where
  below := ⊥
  above := ⊥
  disjoint' := Set.empty_disjoint _
  le_of_mem' := fun _ hd _ _ => False.elim (LowerSet.notMem_bot hd)

theorem idealCount_fin1 : idealCount (Fin 1) = 2 := by
  rw [idealCount_def]
  have heq : LowerSet (Fin 1) ≃ Bool :=
    { toFun := fun I => by classical exact decide ((0 : Fin 1) ∈ I)
      invFun := fun b => if b then ⊤ else ⊥
      left_inv := fun I => by rcases lowerSet_fin1_eq_bot_or_top I with rfl | rfl <;> simp
      right_inv := fun b => by cases b <;> simp }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]

theorem fin1InsertionIncomp_counts :
    cSub fin1InsertionIncomp.above.compl = 2 ∧
      cSup fin1InsertionIncomp.below = 2 ∧
      @idealCount (Option (Fin 1)) (insertPoint (Fin 1) fin1InsertionIncomp) = 4 := by
  have ha : fin1InsertionIncomp.above = ⊤ := by rfl
  have hb : fin1InsertionIncomp.below = ⊥ := by rfl
  have hc1 : cSub fin1InsertionIncomp.above.compl = 2 := by
    rw [ha, UpperSet.compl_top, cSub_top, idealCount_fin1]
  have hc2 : cSup fin1InsertionIncomp.below = 2 := by rw [hb, cSup_bot, idealCount_fin1]
  exact ⟨hc1, hc2, by rw [idealCount_insertPoint, hc1, hc2]⟩

theorem fin1InsertionAbove_counts :
    cSub fin1InsertionAbove.above.compl = 2 ∧
      cSup fin1InsertionAbove.below = 1 ∧
      @idealCount (Option (Fin 1)) (insertPoint (Fin 1) fin1InsertionAbove) = 3 := by
  have ha : fin1InsertionAbove.above = ⊤ := by rfl
  have hb : fin1InsertionAbove.below = ⊤ := by rfl
  have hc1 : cSub fin1InsertionAbove.above.compl = 2 := by
    rw [ha, UpperSet.compl_top, cSub_top, idealCount_fin1]
  have hc2 : cSup fin1InsertionAbove.below = 1 := by rw [hb, cSup_top]
  exact ⟨hc1, hc2, by rw [idealCount_insertPoint, hc1, hc2]⟩

theorem fin1InsertionBelow_counts :
    cSub fin1InsertionBelow.above.compl = 1 ∧
      cSup fin1InsertionBelow.below = 2 ∧
      @idealCount (Option (Fin 1)) (insertPoint (Fin 1) fin1InsertionBelow) = 3 := by
  have ha : fin1InsertionBelow.above = ⊥ := by rfl
  have hb : fin1InsertionBelow.below = ⊥ := by rfl
  have hc1 : cSub fin1InsertionBelow.above.compl = 1 := by
    rw [ha, UpperSet.compl_bot, cSub_bot]
  have hc2 : cSup fin1InsertionBelow.below = 2 := by rw [hb, cSup_bot, idealCount_fin1]
  exact ⟨hc1, hc2, by rw [idealCount_insertPoint, hc1, hc2]⟩

/-- Bijection between the admissible insertions into `Fin 1` and `Fin 3`. -/
noncomputable def admissibleInsertionFin1Equiv : AdmissibleInsertion (Fin 1) ≃ Fin 3 where
  toFun ins := by
    classical
    exact if (0 : Fin 1) ∈ ins.below then 1
      else if (0 : Fin 1) ∈ ins.above then 2
      else 0
  invFun i :=
    match i with
    | 0 => fin1InsertionIncomp
    | 1 => fin1InsertionAbove
    | 2 => fin1InsertionBelow
  left_inv ins := by
    classical
    dsimp only
    split_ifs with hb ha
    · exact AdmissibleInsertion.ext
        ((lowerSet_fin1_eq_bot_or_top ins.below).resolve_left fun h => by simp [h] at hb).symm
        ((upperSet_fin1_eq_bot_or_top ins.above).resolve_left fun h =>
          ins.notMem_above_of_mem_below hb (h ▸ UpperSet.mem_bot)).symm
    · exact AdmissibleInsertion.ext
        ((lowerSet_fin1_eq_bot_or_top ins.below).resolve_right fun h =>
          hb (h ▸ LowerSet.mem_top)).symm
        ((upperSet_fin1_eq_bot_or_top ins.above).resolve_right fun h => by simp [h] at ha).symm
    · exact AdmissibleInsertion.ext
        ((lowerSet_fin1_eq_bot_or_top ins.below).resolve_right fun h =>
          hb (h ▸ LowerSet.mem_top)).symm
        ((upperSet_fin1_eq_bot_or_top ins.above).resolve_left fun h =>
          ha (h ▸ UpperSet.mem_bot)).symm
  right_inv i := by
    classical
    rcases i with ⟨i, hi⟩
    match i with
    | 0 =>
      change (if (0 : Fin 1) ∈ fin1InsertionIncomp.below then (1 : Fin 3)
        else if (0 : Fin 1) ∈ fin1InsertionIncomp.above then 2 else 0) = 0
      have hb : fin1InsertionIncomp.below = ⊥ := by rfl
      have ha : fin1InsertionIncomp.above = ⊤ := by rfl
      simp [hb, ha]
    | 1 =>
      change (if (0 : Fin 1) ∈ fin1InsertionAbove.below then (1 : Fin 3)
        else if (0 : Fin 1) ∈ fin1InsertionAbove.above then 2 else 0) = 1
      have hb : fin1InsertionAbove.below = ⊤ := by rfl
      simp [hb]
    | 2 =>
      change (if (0 : Fin 1) ∈ fin1InsertionBelow.below then (1 : Fin 3)
        else if (0 : Fin 1) ∈ fin1InsertionBelow.above then 2 else 0) = 2
      have hb : fin1InsertionBelow.below = ⊥ := by rfl
      have ha : fin1InsertionBelow.above = ⊥ := by rfl
      simp [hb, ha]
    | _ + 3 => omega

theorem card_admissibleInsertion_fin1 : Fintype.card (AdmissibleInsertion (Fin 1)) = 3 := by
  rw [Fintype.card_congr admissibleInsertionFin1Equiv, Fintype.card_fin]

theorem insertionMomentSum_fin1 (k : ℕ) :
    insertionMomentSum (Fin 1) k = 4 ^ k + 3 ^ k + 3 ^ k := by
  rw [insertionMomentSum_eq_sum]
  rw [Fintype.sum_equiv admissibleInsertionFin1Equiv
    (fun ins : AdmissibleInsertion (Fin 1) =>
      @idealCount (Option (Fin 1)) (insertPoint (Fin 1) ins) ^ k)
    (fun i : Fin 3 => @idealCount (Option (Fin 1))
      (insertPoint (Fin 1) (admissibleInsertionFin1Equiv.symm i)) ^ k)
    (fun ins => by rw [Equiv.symm_apply_apply])]
  rw [Fin.sum_univ_three]
  have h0 : @idealCount (Option (Fin 1))
      (insertPoint (Fin 1) (admissibleInsertionFin1Equiv.symm 0)) = 4 := by
    change @idealCount (Option (Fin 1)) (insertPoint (Fin 1) fin1InsertionIncomp) = 4
    exact fin1InsertionIncomp_counts.2.2
  have h1 : @idealCount (Option (Fin 1))
      (insertPoint (Fin 1) (admissibleInsertionFin1Equiv.symm 1)) = 3 := by
    change @idealCount (Option (Fin 1)) (insertPoint (Fin 1) fin1InsertionAbove) = 3
    exact fin1InsertionAbove_counts.2.2
  have h2 : @idealCount (Option (Fin 1))
      (insertPoint (Fin 1) (admissibleInsertionFin1Equiv.symm 2)) = 3 := by
    change @idealCount (Option (Fin 1)) (insertPoint (Fin 1) fin1InsertionBelow) = 3
    exact fin1InsertionBelow_counts.2.2
  rw [h0, h1, h2]

theorem moment_two_eq (k : ℕ) : moment 2 k = 4 ^ k + 3 ^ k + 3 ^ k := by
  have : Subsingleton (PartialOrder (Fin 1)) :=
    ⟨fun Q₁ Q₂ => PartialOrder.ext fun x y => by
      rw [Fin.eq_zero x, Fin.eq_zero y]
      exact ⟨fun _ => Q₂.le_refl 0, fun _ => Q₁.le_refl 0⟩⟩
  rw [moment_succ_eq_sum_insertionMomentSum 1 k,
    Fintype.sum_subsingleton _ (inferInstance : PartialOrder (Fin 1))]
  exact insertionMomentSum_fin1 k

theorem moment_two_zero : moment 2 0 = 3 := by rw [moment_two_eq 0]; decide

theorem moment_two_one : moment 2 1 = 10 := by rw [moment_two_eq 1]; decide

theorem moment_two_two : moment 2 2 = 34 := by rw [moment_two_eq 2]; decide

end Fin1Example

end

end Papers.arxiv_2606_31526
