module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michel Viana Smykalla and Hugo Luiz Mariano,
"Relating forcing relations", arXiv:2605.26896v1 (2026-05-26), https://arxiv.org/abs/2605.26896v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2605.26896/README.md.
-/

public import «Papers».arxiv_2605_26896.FunctionalNames

/-!
# Internal Boolean Algebra Operations and Atomic Boolean Truth Values in Transitive Models

Internal complete Boolean algebra identities, first-order definability of Boolean operations, and
the mutually recursive atomic Boolean truth values `‖x = y‖_B` (`bvEqM`) and `‖x ∈ y‖_B`
(`bvMemM`) inside an arbitrary transitive `ZF` model `M` (supporting Sections 1.2 and 3 of
Smykalla and Mariano, *Relating forcing relations*, `arXiv:2605.26896`, dated 2026-05-26):

1. **Internal Boolean algebra laws & definability**:
   commutativity, associativity, identity/zero absorption, complement laws (`bLe_bNeg_iff`,
   `bNeg_bNeg`, `bMul_bNeg_eq_bZero_iff_le`), implication monotonicity (`le_bHimp_of_le`), and
   uniform `IsDef` definability of `bMul`, `bAdd`, `bNeg`, and `bHimp`.
2. **Internal atomic Boolean truth values (`bvEqM`, `bvMemM`)**:
   mutually recursive evaluation on `ZFSet` (`Def BooleanValuesForV^B`, L272–279), unfolding
   equations (`bvEqM_unfold`, `bvMemM_unfold`), and internal closure and first-order definability
   via maximal partial evaluation tables (`IsZFModel.bvAtomicVal_mem_and_def`, `sep_bvMemM_mem`,
   `sep_bvHalfEq_mem`).

## Source correspondence

- `main.tex` (`arXiv:2605.26896`, L211–288):
  - `Def \ref{BooleanValuesForV^B}` (L272–279): `bvEqM`, `bvMemM`,
    `bvEqM_unfold`, `bvMemM_unfold`, `IsZFModel.bvAtomicVal_mem_and_def`.
-/

@[expose] public section

namespace Papers.arxiv_2605_26896

open ZFClass ZFSet Forcing

universe u


/-! ### 1. Internal CBA Identities and Definability of Boolean Operations -/

section InternalCBALaws

variable {M : ZFClass.{u}} {bSet leB bZero bOne : ZFSet.{u}}

theorem bLe_refl (hB : IsModelCBA M bSet leB bZero bOne) {a : ZFSet.{u}} (ha : a ∈ bSet) :
    ZFSet.pair a a ∈ leB :=
  hB.2.2.2.2.1.2.2.1 a ha

theorem bLe_trans (hB : IsModelCBA M bSet leB bZero bOne) {a b c : ZFSet.{u}}
    (ha : a ∈ bSet) (hb : b ∈ bSet) (hc : c ∈ bSet)
    (hab : ZFSet.pair a b ∈ leB) (hbc : ZFSet.pair b c ∈ leB) : ZFSet.pair a c ∈ leB :=
  hB.2.2.2.2.1.2.2.2.1 a ha b hb c hc hab hbc

theorem bLe_antisymm (hB : IsModelCBA M bSet leB bZero bOne) {a b : ZFSet.{u}}
    (ha : a ∈ bSet) (hb : b ∈ bSet)
    (hab : ZFSet.pair a b ∈ leB) (hba : ZFSet.pair b a ∈ leB) : a = b :=
  hB.2.2.2.2.2.1 a ha b hb hab hba

theorem bZero_le (hB : IsModelCBA M bSet leB bZero bOne) {a : ZFSet.{u}} (ha : a ∈ bSet) :
    ZFSet.pair bZero a ∈ leB :=
  hB.2.2.2.2.2.2.1 a ha

theorem le_bOne (hB : IsModelCBA M bSet leB bZero bOne) {a : ZFSet.{u}} (ha : a ∈ bSet) :
    ZFSet.pair a bOne ∈ leB :=
  hB.2.2.2.2.1.2.2.2.2 a ha

theorem bAdd_comm (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    bAdd bSet leB bZero a b = bAdd bSet leB bZero b a :=
  bLe_antisymm hB (bAdd_mem hB hM ha hb) (bAdd_mem hB hM hb ha)
    (bAdd_le hB hM ha hb (bAdd_mem hB hM hb ha)
      (le_bAdd_right hB hM hb ha) (le_bAdd_left hB hM hb ha))
    (bAdd_le hB hM hb ha (bAdd_mem hB hM ha hb)
      (le_bAdd_right hB hM ha hb) (le_bAdd_left hB hM ha hb))

theorem bMul_comm (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    bMul bSet leB bOne a b = bMul bSet leB bOne b a :=
  bLe_antisymm hB (bMul_mem hB hM ha hb) (bMul_mem hB hM hb ha)
    (le_bMul hB hM hb ha (bMul_mem hB hM ha hb)
      (bMul_le_right hB hM ha hb) (bMul_le_left hB hM ha hb))
    (le_bMul hB hM ha hb (bMul_mem hB hM hb ha)
      (bMul_le_right hB hM hb ha) (bMul_le_left hB hM hb ha))

theorem bMul_bOne (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a : ZFSet.{u}} (ha : a ∈ bSet) :
    bMul bSet leB bOne a bOne = a :=
  bLe_antisymm hB (bMul_mem hB hM ha hB.2.2.2.1) ha
    (bMul_le_left hB hM ha hB.2.2.2.1)
    (le_bMul hB hM ha hB.2.2.2.1 ha (bLe_refl hB ha) (le_bOne hB ha))

theorem bOne_bMul (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a : ZFSet.{u}} (ha : a ∈ bSet) :
    bMul bSet leB bOne bOne a = a :=
  (bMul_comm hB hM hB.2.2.2.1 ha).trans (bMul_bOne hB hM ha)

theorem bZero_bAdd (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a : ZFSet.{u}} (ha : a ∈ bSet) :
    bAdd bSet leB bZero bZero a = a :=
  bLe_antisymm hB (bAdd_mem hB hM hB.2.2.1 ha) ha
    (bAdd_le hB hM hB.2.2.1 ha ha (bZero_le hB ha) (bLe_refl hB ha))
    (le_bAdd_right hB hM hB.2.2.1 ha)

theorem bAdd_bZero (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a : ZFSet.{u}} (ha : a ∈ bSet) :
    bAdd bSet leB bZero a bZero = a :=
  (bAdd_comm hB hM ha hB.2.2.1).trans (bZero_bAdd hB hM ha)

theorem bMul_bZero (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a : ZFSet.{u}} (ha : a ∈ bSet) :
    bMul bSet leB bOne a bZero = bZero :=
  bLe_antisymm hB (bMul_mem hB hM ha hB.2.2.1) hB.2.2.1
    (bMul_le_right hB hM ha hB.2.2.1) (bZero_le hB (bMul_mem hB hM ha hB.2.2.1))

theorem bMul_assoc (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b c : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) (hc : c ∈ bSet) :
    bMul bSet leB bOne (bMul bSet leB bOne a b) c =
      bMul bSet leB bOne a (bMul bSet leB bOne b c) := by
  have hab := bMul_mem hB hM ha hb
  have hbc := bMul_mem hB hM hb hc
  refine bLe_antisymm hB (bMul_mem hB hM hab hc) (bMul_mem hB hM ha hbc) ?_ ?_
  · refine le_bMul hB hM ha hbc (bMul_mem hB hM hab hc)
      (bLe_trans hB (bMul_mem hB hM hab hc) hab ha
        (bMul_le_left hB hM hab hc) (bMul_le_left hB hM ha hb))
      (le_bMul hB hM hb hc (bMul_mem hB hM hab hc)
        (bLe_trans hB (bMul_mem hB hM hab hc) hab hb
          (bMul_le_left hB hM hab hc) (bMul_le_right hB hM ha hb))
        (bMul_le_right hB hM hab hc))
  · refine le_bMul hB hM hab hc (bMul_mem hB hM ha hbc)
      (le_bMul hB hM ha hb (bMul_mem hB hM ha hbc)
        (bMul_le_left hB hM ha hbc)
        (bLe_trans hB (bMul_mem hB hM ha hbc) hbc hb
          (bMul_le_right hB hM ha hbc) (bMul_le_left hB hM hb hc)))
      (bLe_trans hB (bMul_mem hB hM ha hbc) hbc hc
        (bMul_le_right hB hM ha hbc) (bMul_le_right hB hM hb hc))

theorem bMul_le_bMul (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a₁ a₂ b₁ b₂ : ZFSet.{u}} (ha₁ : a₁ ∈ bSet) (ha₂ : a₂ ∈ bSet)
    (hb₁ : b₁ ∈ bSet) (hb₂ : b₂ ∈ bSet)
    (ha : ZFSet.pair a₁ a₂ ∈ leB) (hb : ZFSet.pair b₁ b₂ ∈ leB) :
    ZFSet.pair (bMul bSet leB bOne a₁ b₁) (bMul bSet leB bOne a₂ b₂) ∈ leB :=
  le_bMul hB hM ha₂ hb₂ (bMul_mem hB hM ha₁ hb₁)
    (bLe_trans hB (bMul_mem hB hM ha₁ hb₁) ha₁ ha₂ (bMul_le_left hB hM ha₁ hb₁) ha)
    (bLe_trans hB (bMul_mem hB hM ha₁ hb₁) hb₁ hb₂ (bMul_le_right hB hM ha₁ hb₁) hb)

theorem bLe_bNeg_iff (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    ZFSet.pair b (bNeg bSet leB bZero bOne a) ∈ leB ↔
      bMul bSet leB bOne b a = bZero := by
  let na := bNeg bSet leB bZero bOne a
  have hna : na ∈ bSet := bNeg_mem hB ha
  constructor
  · intro hbna
    have hspec := bNeg_spec hB ha
    exact hspec.2.1 _ (bMul_mem hB hM hb ha)
      (bMul_le_right hB hM hb ha)
      (bLe_trans hB (bMul_mem hB hM hb ha) hb hna (bMul_le_left hB hM hb ha) hbna)
  · intro hba
    have h1 : ZFSet.pair b (bMul bSet leB bOne b (bAdd bSet leB bZero a na)) ∈ leB := by
      rw [bAdd_bNeg hB hM ha, bMul_bOne hB hM hb]
      exact bLe_refl hB hb
    have h2 : ZFSet.pair (bMul bSet leB bOne b (bAdd bSet leB bZero a na))
        (bAdd bSet leB bZero (bMul bSet leB bOne b a) (bMul bSet leB bOne b na)) ∈ leB :=
      bMul_bAdd_le hB hM hb ha hna
    have h3 : ZFSet.pair
        (bAdd bSet leB bZero (bMul bSet leB bOne b a) (bMul bSet leB bOne b na)) na ∈ leB := by
      rw [hba, bZero_bAdd hB hM (bMul_mem hB hM hb hna)]
      exact bMul_le_right hB hM hb hna
    have h12 := bLe_trans hB hb (bMul_mem hB hM hb (bAdd_mem hB hM ha hna))
      (bAdd_mem hB hM (bMul_mem hB hM hb ha) (bMul_mem hB hM hb hna)) h1 h2
    exact bLe_trans hB hb (bAdd_mem hB hM (bMul_mem hB hM hb ha) (bMul_mem hB hM hb hna))
      hna h12 h3

theorem bNeg_bNeg (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a : ZFSet.{u}} (ha : a ∈ bSet) :
    bNeg bSet leB bZero bOne (bNeg bSet leB bZero bOne a) = a := by
  let na := bNeg bSet leB bZero bOne a
  let nna := bNeg bSet leB bZero bOne na
  have hna : na ∈ bSet := bNeg_mem hB ha
  have hnna : nna ∈ bSet := bNeg_mem hB hna
  refine bLe_antisymm hB hnna ha ?_ ?_
  · have hmul0 : bMul bSet leB bOne nna na = bZero := by
      rw [bMul_comm hB hM hnna hna]
      exact bMul_bNeg hB hM hna
    have h1 : ZFSet.pair nna (bMul bSet leB bOne nna (bAdd bSet leB bZero a na)) ∈ leB := by
      rw [bAdd_bNeg hB hM ha, bMul_bOne hB hM hnna]
      exact bLe_refl hB hnna
    have h2 := bMul_bAdd_le hB hM hnna ha hna
    have h3 : ZFSet.pair
        (bAdd bSet leB bZero (bMul bSet leB bOne nna a) (bMul bSet leB bOne nna na)) a ∈ leB := by
      rw [hmul0, bAdd_bZero hB hM (bMul_mem hB hM hnna ha)]
      exact bMul_le_right hB hM hnna ha
    exact bLe_trans hB hnna
      (bAdd_mem hB hM (bMul_mem hB hM hnna ha) (bMul_mem hB hM hnna hna)) ha
      (bLe_trans hB hnna (bMul_mem hB hM hnna (bAdd_mem hB hM ha hna))
        (bAdd_mem hB hM (bMul_mem hB hM hnna ha) (bMul_mem hB hM hnna hna)) h1 h2) h3
  · refine (bLe_bNeg_iff hB hM hna ha).mpr ?_
    exact bMul_bNeg hB hM ha

theorem bMul_bNeg_eq_bZero_iff_le (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    bMul bSet leB bOne a (bNeg bSet leB bZero bOne b) = bZero ↔ ZFSet.pair a b ∈ leB := by
  have hnb := bNeg_mem hB hb
  calc bMul bSet leB bOne a (bNeg bSet leB bZero bOne b) = bZero
      ↔ ZFSet.pair a (bNeg bSet leB bZero bOne (bNeg bSet leB bZero bOne b)) ∈ leB :=
        (bLe_bNeg_iff hB hM hnb ha).symm
    _ ↔ ZFSet.pair a b ∈ leB := by rw [bNeg_bNeg hB hM hb]

theorem bHimp_mem (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    bHimp bSet leB bZero bOne a b ∈ bSet :=
  bAdd_mem hB hM (bNeg_mem hB ha) hb

theorem bBihimp_mem (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    bBihimp bSet leB bZero bOne a b ∈ bSet :=
  bMul_mem hB hM (bHimp_mem hB hM ha hb) (bHimp_mem hB hM hb ha)

theorem le_bHimp_of_le (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a₁ a₂ b₁ b₂ : ZFSet.{u}} (ha₁ : a₁ ∈ bSet) (ha₂ : a₂ ∈ bSet)
    (hb₁ : b₁ ∈ bSet) (hb₂ : b₂ ∈ bSet)
    (ha : ZFSet.pair a₂ a₁ ∈ leB) (hb : ZFSet.pair b₁ b₂ ∈ leB) :
    ZFSet.pair (bHimp bSet leB bZero bOne a₁ b₁) (bHimp bSet leB bZero bOne a₂ b₂) ∈ leB := by
  rw [← bMul_le_iff_le_bHimp hB hM ha₂ (bHimp_mem hB hM ha₁ hb₁) hb₂]
  have h1 := bMul_le_bMul hB hM ha₂ ha₁ (bHimp_mem hB hM ha₁ hb₁) (bHimp_mem hB hM ha₁ hb₁) ha
    (bLe_refl hB (bHimp_mem hB hM ha₁ hb₁))
  have h2 := (bMul_le_iff_le_bHimp hB hM ha₁ (bHimp_mem hB hM ha₁ hb₁) hb₁).mpr
    (bLe_refl hB (bHimp_mem hB hM ha₁ hb₁))
  exact bLe_trans hB (bMul_mem hB hM ha₂ (bHimp_mem hB hM ha₁ hb₁))
    (bMul_mem hB hM ha₁ (bHimp_mem hB hM ha₁ hb₁)) hb₂
    h1 (bLe_trans hB (bMul_mem hB hM ha₁ (bHimp_mem hB hM ha₁ hb₁)) hb₁ hb₂ h2 hb)

theorem bAdd_le_iff (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b c : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) (hc : c ∈ bSet) :
    ZFSet.pair (bAdd bSet leB bZero a b) c ∈ leB ↔
      ZFSet.pair a c ∈ leB ∧ ZFSet.pair b c ∈ leB :=
  ⟨fun h ↦ ⟨bLe_trans hB ha (bAdd_mem hB hM ha hb) hc (le_bAdd_left hB hM ha hb) h,
      bLe_trans hB hb (bAdd_mem hB hM ha hb) hc (le_bAdd_right hB hM ha hb) h⟩,
   fun ⟨hac, hbc⟩ ↦ bAdd_le hB hM ha hb hc hac hbc⟩

theorem le_bMul_iff (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b c : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) (hc : c ∈ bSet) :
    ZFSet.pair c (bMul bSet leB bOne a b) ∈ leB ↔
      ZFSet.pair c a ∈ leB ∧ ZFSet.pair c b ∈ leB :=
  ⟨fun h ↦ ⟨bLe_trans hB hc (bMul_mem hB hM ha hb) ha h (bMul_le_left hB hM ha hb),
      bLe_trans hB hc (bMul_mem hB hM ha hb) hb h (bMul_le_right hB hM ha hb)⟩,
   fun ⟨hca, hcb⟩ ↦ le_bMul hB hM ha hb hc hca hcb⟩

/-- First-order internal characterization of `bMul` inside `M`. -/
def IsBMul (bSet leB a b m : ZFSet.{u}) : Prop :=
  m ∈ bSet ∧ ZFSet.pair m a ∈ leB ∧ ZFSet.pair m b ∈ leB ∧
    ∀ u ∈ bSet, ZFSet.pair u a ∈ leB → ZFSet.pair u b ∈ leB → ZFSet.pair u m ∈ leB

/-- First-order internal characterization of `bAdd` inside `M`. -/
def IsBAdd (bSet leB a b j : ZFSet.{u}) : Prop :=
  j ∈ bSet ∧ ZFSet.pair a j ∈ leB ∧ ZFSet.pair b j ∈ leB ∧
    ∀ u ∈ bSet, ZFSet.pair a u ∈ leB → ZFSet.pair b u ∈ leB → ZFSet.pair j u ∈ leB

/-- First-order internal characterization of `bNeg` inside `M`. -/
def IsBNeg (bSet leB bZero bOne a c : ZFSet.{u}) : Prop :=
  c ∈ bSet ∧
  (∀ u ∈ bSet, ZFSet.pair u a ∈ leB → ZFSet.pair u c ∈ leB → u = bZero) ∧
  (∀ v ∈ bSet, ZFSet.pair a v ∈ leB → ZFSet.pair c v ∈ leB → v = bOne)

/-- First-order internal characterization of `bHimp` inside `M`. -/
def IsBHimp (bSet leB bZero bOne a b h : ZFSet.{u}) : Prop :=
  ∃ na ∈ bSet, IsBNeg bSet leB bZero bOne a na ∧ IsBAdd bSet leB na b h

theorem isBMul_iff (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b m : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    IsBMul bSet leB a b m ↔ m = bMul bSet leB bOne a b := by
  constructor
  · rintro ⟨hmB, hma, hmb, hmin⟩
    exact bLe_antisymm hB hmB (bMul_mem hB hM ha hb)
      (le_bMul hB hM ha hb hmB hma hmb)
      (hmin _ (bMul_mem hB hM ha hb) (bMul_le_left hB hM ha hb) (bMul_le_right hB hM ha hb))
  · rintro rfl
    exact ⟨bMul_mem hB hM ha hb, bMul_le_left hB hM ha hb, bMul_le_right hB hM ha hb,
      fun u hu ↦ le_bMul hB hM ha hb hu⟩

theorem isBAdd_iff (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b j : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    IsBAdd bSet leB a b j ↔ j = bAdd bSet leB bZero a b := by
  constructor
  · rintro ⟨hjB, haj, hbj, hmax⟩
    exact bLe_antisymm hB hjB (bAdd_mem hB hM ha hb)
      (hmax _ (bAdd_mem hB hM ha hb) (le_bAdd_left hB hM ha hb) (le_bAdd_right hB hM ha hb))
      (bAdd_le hB hM ha hb hjB haj hbj)
  · rintro rfl
    exact ⟨bAdd_mem hB hM ha hb, le_bAdd_left hB hM ha hb, le_bAdd_right hB hM ha hb,
      fun u hu ↦ bAdd_le hB hM ha hb hu⟩

theorem isBNeg_iff (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a c : ZFSet.{u}} (ha : a ∈ bSet) :
    IsBNeg bSet leB bZero bOne a c ↔ c = bNeg bSet leB bZero bOne a := by
  let na := bNeg bSet leB bZero bOne a
  constructor
  · rintro ⟨hcB, hc0, hc1⟩
    have hna : na ∈ bSet := bNeg_mem hB ha
    have hca0 : bMul bSet leB bOne c a = bZero :=
      hc0 _ (bMul_mem hB hM hcB ha) (bMul_le_right hB hM hcB ha) (bMul_le_left hB hM hcB ha)
    have hca : ZFSet.pair c na ∈ leB := (bLe_bNeg_iff hB hM ha hcB).mpr hca0
    have hnc1 : bAdd bSet leB bZero a c = bOne :=
      hc1 _ (bAdd_mem hB hM ha hcB) (le_bAdd_left hB hM ha hcB) (le_bAdd_right hB hM ha hcB)
    have hna_le : ZFSet.pair na c ∈ leB := by
      have h1 : ZFSet.pair na (bMul bSet leB bOne na (bAdd bSet leB bZero a c)) ∈ leB := by
        rw [hnc1, bMul_bOne hB hM hna]; exact bLe_refl hB hna
      have h2 := bMul_bAdd_le hB hM hna ha hcB
      have h3 : ZFSet.pair
          (bAdd bSet leB bZero (bMul bSet leB bOne na a) (bMul bSet leB bOne na c)) c ∈ leB := by
        rw [bMul_comm hB hM hna ha, bMul_bNeg hB hM ha,
          bZero_bAdd hB hM (bMul_mem hB hM hna hcB)]
        exact bMul_le_right hB hM hna hcB
      exact bLe_trans hB hna
        (bAdd_mem hB hM (bMul_mem hB hM hna ha) (bMul_mem hB hM hna hcB)) hcB
        (bLe_trans hB hna (bMul_mem hB hM hna (bAdd_mem hB hM ha hcB))
          (bAdd_mem hB hM (bMul_mem hB hM hna ha) (bMul_mem hB hM hna hcB)) h1 h2) h3
    exact bLe_antisymm hB hcB hna hca hna_le
  · rintro rfl
    exact bNeg_spec hB ha

theorem isBHimp_iff (hB : IsModelCBA M bSet leB bZero bOne) (hM : M.IsZFModel)
    {a b h : ZFSet.{u}} (ha : a ∈ bSet) (hb : b ∈ bSet) :
    IsBHimp bSet leB bZero bOne a b h ↔ h = bHimp bSet leB bZero bOne a b := by
  constructor
  · rintro ⟨na, _, hna, hj⟩
    obtain rfl := (isBNeg_iff hB hM ha).mp hna
    exact (isBAdd_iff hB hM (bNeg_mem hB ha) hb).mp hj
  · rintro rfl
    exact ⟨bNeg bSet leB bZero bOne a, bNeg_mem hB ha,
      (isBNeg_iff hB hM ha).mpr rfl, (isBAdd_iff hB hM (bNeg_mem hB ha) hb).mpr rfl⟩

theorem isDef_isBMul (hM : M.IsZFModel) {bSet leB : ZFSet.{u}} (hbM : bSet ∈ M) (hleM : leB ∈ M) :
    IsDef M 3 (fun xs ↦ IsBMul bSet leB (xs 0).1 (xs 1).1 (xs 2).1) :=
  IsDef.congr (fun _ ↦ by
    simp only [IsBMul]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h u hu ↦ h u.1 hu, fun h u hu ↦ h ⟨u, hM.isTransitiveClass.mem_of_mem hbM hu⟩ hu⟩) <|
  (IsDef.of_mem_const 2 ⟨bSet, hbM⟩).and <|
  (isDef_pairMem_const hM ⟨leB, hleM⟩ 2 0).and <|
  (isDef_pairMem_const hM ⟨leB, hleM⟩ 2 1).and <|
  IsDef.all ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).imp
    ((isDef_pairMem_const hM ⟨leB, hleM⟩ 0 1).imp
      ((isDef_pairMem_const hM ⟨leB, hleM⟩ 0 2).imp
        (isDef_pairMem_const hM ⟨leB, hleM⟩ 0 3))))

theorem isDef_isBAdd (hM : M.IsZFModel) {bSet leB : ZFSet.{u}} (hbM : bSet ∈ M) (hleM : leB ∈ M) :
    IsDef M 3 (fun xs ↦ IsBAdd bSet leB (xs 0).1 (xs 1).1 (xs 2).1) :=
  IsDef.congr (fun _ ↦ by
    simp only [IsBAdd]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h u hu ↦ h u.1 hu, fun h u hu ↦ h ⟨u, hM.isTransitiveClass.mem_of_mem hbM hu⟩ hu⟩) <|
  (IsDef.of_mem_const 2 ⟨bSet, hbM⟩).and <|
  (isDef_pairMem_const hM ⟨leB, hleM⟩ 0 2).and <|
  (isDef_pairMem_const hM ⟨leB, hleM⟩ 1 2).and <|
  IsDef.all ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).imp
    ((isDef_pairMem_const hM ⟨leB, hleM⟩ 1 0).imp
      ((isDef_pairMem_const hM ⟨leB, hleM⟩ 2 0).imp
        (isDef_pairMem_const hM ⟨leB, hleM⟩ 3 0))))

theorem isDef_isBNeg (hM : M.IsZFModel) {bSet leB bZero bOne : ZFSet.{u}}
    (hbM : bSet ∈ M) (hleM : leB ∈ M) (hb0M : bZero ∈ M) (hb1M : bOne ∈ M) :
    IsDef M 2 (fun xs ↦ IsBNeg bSet leB bZero bOne (xs 0).1 (xs 1).1) :=
  IsDef.congr (fun _ ↦ by
    simp only [IsBNeg]
    exact and_congr_right fun _ ↦ and_congr
      ⟨fun h u hu ↦ h u.1 hu, fun h u hu ↦ h ⟨u, hM.isTransitiveClass.mem_of_mem hbM hu⟩ hu⟩
      ⟨fun h v hv ↦ h v.1 hv, fun h v hv ↦ h ⟨v, hM.isTransitiveClass.mem_of_mem hbM hv⟩ hv⟩) <|
  (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
  (IsDef.all ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).imp
    ((isDef_pairMem_const hM ⟨leB, hleM⟩ 0 1).imp
      ((isDef_pairMem_const hM ⟨leB, hleM⟩ 0 2).imp
        (IsDef.of_const_eq 0 ⟨bZero, hb0M⟩))))).and <|
  IsDef.all ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).imp
    ((isDef_pairMem_const hM ⟨leB, hleM⟩ 1 0).imp
      ((isDef_pairMem_const hM ⟨leB, hleM⟩ 2 0).imp
        (IsDef.of_const_eq 0 ⟨bOne, hb1M⟩))))

theorem isDef_isBHimp (hM : M.IsZFModel) {bSet leB bZero bOne : ZFSet.{u}}
    (hbM : bSet ∈ M) (hleM : leB ∈ M) (hb0M : bZero ∈ M) (hb1M : bOne ∈ M) :
    IsDef M 3 (fun xs ↦ IsBHimp bSet leB bZero bOne (xs 0).1 (xs 1).1 (xs 2).1) :=
  IsDef.congr (fun _ ↦ by
    simp only [IsBHimp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨fun ⟨na, hna, h1, h2⟩ ↦ ⟨⟨na, hM.isTransitiveClass.mem_of_mem hbM hna⟩, hna, h1, h2⟩,
      fun ⟨na, hna, h1, h2⟩ ↦ ⟨na.1, hna, h1, h2⟩⟩) <|
  IsDef.ex ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and
    (((isDef_isBNeg hM hbM hleM hb0M hb1M).relabel ![1, 0]).and
      ((isDef_isBAdd hM hbM hleM).relabel ![0, 2, 3])))

end InternalCBALaws

/-! ### 2. Internal Boolean Truth Values `bvEqM` and `bvMemM` (`Def BooleanValuesForV^B`) -/

section InternalBVTruth

/-- Mutually recursive internal Boolean evaluation unifying `bvEqM` (`true`) and `bvMemM`
(`false`) inside `M` (`Def BooleanValuesForV^B`, L272–279). -/
noncomputable def bvAtomicVal (bSet leB bZero bOne : ZFSet.{u}) :
    (Bool × ZFSet.{u} × ZFSet.{u}) → ZFSet.{u} :=
  WellFounded.fix wf_atomicRel fun k ih ↦
    if hEq : k.1 = true then
      bMul bSet leB bOne
        (bInf bSet leB bOne (bSet.sep fun b ↦
          ∃ t s : ZFSet.{u}, ∃ hts : ZFSet.pair t s ∈ k.2.1, s ∈ bSet ∧
            b = bHimp bSet leB bZero bOne s
              (ih (false, t, k.2.2) (atomicRel_mem_right_eq_k hEq
                (ZFSet.mem_union.mpr (.inl (mem_nameDom_iff.mpr ⟨s, hts⟩)))))))
        (bInf bSet leB bOne (bSet.sep fun b ↦
          ∃ t s : ZFSet.{u}, ∃ hts : ZFSet.pair t s ∈ k.2.2, s ∈ bSet ∧
            b = bHimp bSet leB bZero bOne s
              (ih (false, t, k.2.1) (atomicRel_mem_left_eq_k hEq
                (ZFSet.mem_union.mpr (.inr (mem_nameDom_iff.mpr ⟨s, hts⟩)))))))
    else
      bSup bSet leB bZero (bSet.sep fun b ↦
        ∃ t s : ZFSet.{u}, ∃ hts : ZFSet.pair t s ∈ k.2.2, s ∈ bSet ∧
          b = bMul bSet leB bOne
            (ih (true, k.2.1, t) (atomicRel_eq_mem_k (Bool.eq_false_iff.mpr hEq) hts)) s)

/-- Internal Boolean equality `‖x = y‖_B` in `bSet`. -/
noncomputable def bvEqM (bSet leB bZero bOne x y : ZFSet.{u}) : ZFSet.{u} :=
  bvAtomicVal bSet leB bZero bOne (true, x, y)

/-- Internal Boolean membership `‖x ∈ y‖_B` in `bSet`. -/
noncomputable def bvMemM (bSet leB bZero bOne x y : ZFSet.{u}) : ZFSet.{u} :=
  bvAtomicVal bSet leB bZero bOne (false, x, y)

theorem bvEqM_unfold (bSet leB bZero bOne x y : ZFSet.{u}) :
    bvEqM bSet leB bZero bOne x y =
      bMul bSet leB bOne
        (bInf bSet leB bOne (bSet.sep fun b ↦
          ∃ t s : ZFSet.{u}, ZFSet.pair t s ∈ x ∧ s ∈ bSet ∧
            b = bHimp bSet leB bZero bOne s (bvMemM bSet leB bZero bOne t y)))
        (bInf bSet leB bOne (bSet.sep fun b ↦
          ∃ t s : ZFSet.{u}, ZFSet.pair t s ∈ y ∧ s ∈ bSet ∧
            b = bHimp bSet leB bZero bOne s (bvMemM bSet leB bZero bOne t x))) := by
  conv_lhs => rw [bvEqM, bvAtomicVal, WellFounded.fix_eq]
  simp only [↓reduceDIte]
  congr 1 <;> congr 1 <;> ext b <;> simp only [ZFSet.mem_sep, exists_prop] <;> rfl

theorem bvMemM_unfold (bSet leB bZero bOne x y : ZFSet.{u}) :
    bvMemM bSet leB bZero bOne x y =
      bSup bSet leB bZero (bSet.sep fun b ↦
        ∃ t s : ZFSet.{u}, ZFSet.pair t s ∈ y ∧ s ∈ bSet ∧
          b = bMul bSet leB bOne (bvEqM bSet leB bZero bOne x t) s) := by
  conv_lhs => rw [bvMemM, bvAtomicVal, WellFounded.fix_eq]
  simp only [Bool.false_eq_true, ↓reduceDIte]
  congr 1; ext b; simp only [ZFSet.mem_sep, exists_prop]; rfl

private def IsBVMemStep (bSet leB E u v val : ZFSet.{u}) : Prop :=
  val ∈ bSet ∧
  (∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ v → s ∈ bSet →
    ∀ w ∈ bSet, ZFSet.pair (ZFSet.pair {∅} (ZFSet.pair u t)) w ∈ E →
      ∀ m : ZFSet.{u}, IsBMul bSet leB w s m → ZFSet.pair m val ∈ leB) ∧
  ∀ z ∈ bSet,
    (∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ v → s ∈ bSet →
      ∀ w ∈ bSet, ZFSet.pair (ZFSet.pair {∅} (ZFSet.pair u t)) w ∈ E →
        ∀ m : ZFSet.{u}, IsBMul bSet leB w s m → ZFSet.pair m z ∈ leB) →
    ZFSet.pair val z ∈ leB

private def IsBVHalfEqStep (bSet leB bZero bOne E u v l : ZFSet.{u}) : Prop :=
  l ∈ bSet ∧
  (∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ u → s ∈ bSet →
    ∀ w ∈ bSet, ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair t v)) w ∈ E →
      ∀ h : ZFSet.{u}, IsBHimp bSet leB bZero bOne s w h → ZFSet.pair l h ∈ leB) ∧
  ∀ z ∈ bSet,
    (∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ u → s ∈ bSet →
      ∀ w ∈ bSet, ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair t v)) w ∈ E →
        ∀ h : ZFSet.{u}, IsBHimp bSet leB bZero bOne s w h → ZFSet.pair z h ∈ leB) →
    ZFSet.pair z l ∈ leB

private def IsBVEqStep (bSet leB bZero bOne E u v val : ZFSet.{u}) : Prop :=
  ∃ l ∈ bSet, ∃ r ∈ bSet,
    IsBVHalfEqStep bSet leB bZero bOne E u v l ∧
    IsBVHalfEqStep bSet leB bZero bOne E v u r ∧
    IsBMul bSet leB l r val

private lemma isDef_keyMem {M : ZFClass.{u}} (hM : M.IsZFModel) (c : M) :
    IsDef M 4 (fun xs ↦
      ZFSet.pair (ZFSet.pair c.1 (ZFSet.pair (xs 0).1 (xs 1).1)) (xs 2).1 ∈ (xs 3).1) := by
  let htr := hM.isTransitiveClass
  have hdPair := zfDef_isPair.toIsDef hM
  have hdPM := zfDef_pairMem.toIsDef hM
  refine IsDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h
      have hpM := htr.mem_of_mem (xs 3).2 h
      have hkeyM := pair_left_mem_of_isTransitive htr hpM
      exact ⟨⟨ZFSet.pair (xs 0).1 (xs 1).1, pair_right_mem_of_isTransitive htr hkeyM⟩, rfl,
        c, rfl, ⟨ZFSet.pair c.1 (ZFSet.pair (xs 0).1 (xs 1).1), hkeyM⟩, rfl, h⟩
    · rintro ⟨p1, hp1, cb, hcb, p2, hp2, h⟩
      have hp1' : p1.1 = ZFSet.pair (xs 0).1 (xs 1).1 := hp1
      have hcb' : cb.1 = c.1 := hcb
      have hp2' : p2.1 = ZFSet.pair cb.1 p1.1 := hp2
      rwa [hp2', hcb', hp1'] at h) <|
    IsDef.ex ((hdPair.relabel ![1, 2, 0]).and <|
      IsDef.ex ((IsDef.of_const_eq 0 c).and <|
        IsDef.ex ((hdPair.relabel ![1, 2, 0]).and (hdPM.relabel ![0, 5, 6]))))

private lemma isDef_keyEq {M : ZFClass.{u}} (hM : M.IsZFModel) (c : M) :
    IsDef M 4 (fun xs ↦
      (xs 0).1 = ZFSet.pair (ZFSet.pair c.1 (ZFSet.pair (xs 1).1 (xs 2).1)) (xs 3).1) := by
  let htr := hM.isTransitiveClass
  have hdPair := zfDef_isPair.toIsDef hM
  refine IsDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro hp
      have hkeyM := pair_left_mem_of_isTransitive htr (hp ▸ (xs 0).2)
      exact ⟨⟨ZFSet.pair (xs 1).1 (xs 2).1, pair_right_mem_of_isTransitive htr hkeyM⟩, rfl,
        c, rfl, ⟨ZFSet.pair c.1 (ZFSet.pair (xs 1).1 (xs 2).1), hkeyM⟩, rfl, hp⟩
    · rintro ⟨p1, hp1, cb, hcb, p2, hp2, hp⟩
      have hp1' : p1.1 = ZFSet.pair (xs 1).1 (xs 2).1 := hp1
      have hcb' : cb.1 = c.1 := hcb
      have hp2' : p2.1 = ZFSet.pair cb.1 p1.1 := hp2
      rwa [hp2', hcb', hp1'] at hp) <|
    IsDef.ex ((hdPair.relabel ![2, 3, 0]).and <|
      IsDef.ex ((IsDef.of_const_eq 0 c).and <|
        IsDef.ex ((hdPair.relabel ![1, 2, 0]).and (hdPair.relabel ![0, 6, 3]))))

private lemma isDef_isBVMemStep {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB : ZFSet.{u}} (hbM : bSet ∈ M) (hleM : leB ∈ M) :
    IsDef M 4 (fun xs ↦ IsBVMemStep bSet leB (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) := by
  let htr := hM.isTransitiveClass
  have hdPM := zfDef_pairMem.toIsDef hM
  have hb1M : ({∅} : ZFSet.{u}) ∈ M :=
    hM.isRudimentaryClosed.singleton_mem hM.isRudimentaryClosed.empty_mem
  have hdKM := isDef_keyMem hM ⟨{∅}, hb1M⟩
  have hdMul := isDef_isBMul hM hbM hleM
  let CandMem (E u v m : ZFSet.{u}) : Prop :=
    ∃ t s w : ZFSet.{u}, ZFSet.pair t s ∈ v ∧ s ∈ bSet ∧ w ∈ bSet ∧
      ZFSet.pair (ZFSet.pair {∅} (ZFSet.pair u t)) w ∈ E ∧ IsBMul bSet leB w s m
  have hdCand : IsDef M 4 fun xs ↦ CandMem (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 :=
    IsDef.congr (fun xs ↦ by
      simp only [CandMem, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨t, s, w, hts, hs, hw, hE, hm⟩
        exact ⟨⟨t, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 2).2 hts)⟩,
          ⟨s, htr.mem_of_mem hbM hs⟩, ⟨w, htr.mem_of_mem hbM hw⟩, hts, hs, hw, hE, hm⟩
      · rintro ⟨t, s, w, hts, hs, hw, hE, hm⟩
        exact ⟨t.1, s.1, w.1, hts, hs, hw, hE, hm⟩) <|
    IsDef.ex (IsDef.ex (IsDef.ex <|
      (hdPM.relabel ![2, 1, 5]).and <|
      (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
      (IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and <|
      (hdKM.relabel ![4, 2, 0, 3]).and (hdMul.relabel ![0, 1, 6])))
  have hcand_iff : ∀ {E u v b : ZFSet.{u}},
      (∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ v → s ∈ bSet →
        ∀ w ∈ bSet, ZFSet.pair (ZFSet.pair {∅} (ZFSet.pair u t)) w ∈ E →
          ∀ m : ZFSet.{u}, IsBMul bSet leB w s m → ZFSet.pair m b ∈ leB) ↔
        ∀ m : M, CandMem E u v m.1 → ZFSet.pair m.1 b ∈ leB := fun {E u v b} ↦
    ⟨fun h m ⟨t, s, w, hts, hs, hw, hE, hm⟩ ↦ h t s hts hs w hw hE m.1 hm,
     fun h t s hts hs w hw hE m hm ↦ h ⟨m, htr.mem_of_mem hbM hm.1⟩ ⟨t, s, w, hts, hs, hw, hE, hm⟩⟩
  refine IsDef.congr (fun _ ↦ by
    simp only [IsBVMemStep, hcand_iff]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h z hz ↦ h z.1 hz, fun h z hz ↦ h ⟨z, htr.mem_of_mem hbM hz⟩ hz⟩) <|
    (IsDef.of_mem_const 3 ⟨bSet, hbM⟩).and <|
    (IsDef.all ((hdCand.relabel ![1, 2, 3, 0]).imp
      (isDef_pairMem_const hM ⟨leB, hleM⟩ 0 4))).and <|
    IsDef.all ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).imp <|
      (IsDef.all ((hdCand.relabel ![2, 3, 4, 0]).imp
        (isDef_pairMem_const hM ⟨leB, hleM⟩ 0 1))).imp
        (isDef_pairMem_const hM ⟨leB, hleM⟩ 4 0))

private lemma isDef_isBVHalfEqStep {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}}
    (hbM : bSet ∈ M) (hleM : leB ∈ M) (hb0M : bZero ∈ M) (hb1M : bOne ∈ M) :
    IsDef M 4 (fun xs ↦
      IsBVHalfEqStep bSet leB bZero bOne (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) := by
  let htr := hM.isTransitiveClass
  have hdPM := zfDef_pairMem.toIsDef hM
  have hEmptyM : (∅ : ZFSet.{u}) ∈ M := hM.isRudimentaryClosed.empty_mem
  have hdKM := isDef_keyMem hM ⟨∅, hEmptyM⟩
  have hdHimp := isDef_isBHimp hM hbM hleM hb0M hb1M
  let CandHEq (E u v h : ZFSet.{u}) : Prop :=
    ∃ t s w : ZFSet.{u}, ZFSet.pair t s ∈ u ∧ s ∈ bSet ∧ w ∈ bSet ∧
      ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair t v)) w ∈ E ∧ IsBHimp bSet leB bZero bOne s w h
  have hdCand : IsDef M 4 fun xs ↦ CandHEq (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1 :=
    IsDef.congr (fun xs ↦ by
      simp only [CandHEq, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨t, s, w, hts, hs, hw, hE, hh⟩
        exact ⟨⟨t, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 1).2 hts)⟩,
          ⟨s, htr.mem_of_mem hbM hs⟩, ⟨w, htr.mem_of_mem hbM hw⟩, hts, hs, hw, hE, hh⟩
      · rintro ⟨t, s, w, hts, hs, hw, hE, hh⟩
        exact ⟨t.1, s.1, w.1, hts, hs, hw, hE, hh⟩) <|
    IsDef.ex (IsDef.ex (IsDef.ex <|
      (hdPM.relabel ![2, 1, 4]).and <|
      (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
      (IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and <|
      (hdKM.relabel ![2, 5, 0, 3]).and (hdHimp.relabel ![1, 0, 6])))
  have hcand_iff : ∀ {E u v b : ZFSet.{u}},
      (∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ u → s ∈ bSet →
        ∀ w ∈ bSet, ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair t v)) w ∈ E →
          ∀ h : ZFSet.{u}, IsBHimp bSet leB bZero bOne s w h → ZFSet.pair b h ∈ leB) ↔
        ∀ h : M, CandHEq E u v h.1 → ZFSet.pair b h.1 ∈ leB := fun {E u v b} ↦
    ⟨fun h' h ⟨t, s, w, hts, hs, hw, hE, hh⟩ ↦ h' t s hts hs w hw hE h.1 hh,
     fun h' t s hts hs w hw hE h ⟨na, hna, hbn, hj⟩ ↦
      h' ⟨h, htr.mem_of_mem hbM hj.1⟩ ⟨t, s, w, hts, hs, hw, hE, na, hna, hbn, hj⟩⟩
  refine IsDef.congr (fun _ ↦ by
    simp only [IsBVHalfEqStep, hcand_iff]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h z hz ↦ h z.1 hz, fun h z hz ↦ h ⟨z, htr.mem_of_mem hbM hz⟩ hz⟩) <|
    (IsDef.of_mem_const 3 ⟨bSet, hbM⟩).and <|
    (IsDef.all ((hdCand.relabel ![1, 2, 3, 0]).imp
      (isDef_pairMem_const hM ⟨leB, hleM⟩ 4 0))).and <|
    IsDef.all ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).imp <|
      (IsDef.all ((hdCand.relabel ![2, 3, 4, 0]).imp
        (isDef_pairMem_const hM ⟨leB, hleM⟩ 1 0))).imp
        (isDef_pairMem_const hM ⟨leB, hleM⟩ 0 4))

private lemma isDef_isBVEqStep {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}}
    (hbM : bSet ∈ M) (hleM : leB ∈ M) (hb0M : bZero ∈ M) (hb1M : bOne ∈ M) :
    IsDef M 4 (fun xs ↦
      IsBVEqStep bSet leB bZero bOne (xs 0).1 (xs 1).1 (xs 2).1 (xs 3).1) := by
  let htr := hM.isTransitiveClass
  have hdHalf := isDef_isBVHalfEqStep hM hbM hleM hb0M hb1M
  have hdMul := isDef_isBMul hM hbM hleM
  refine IsDef.congr (fun _ ↦ by
    simp only [IsBVEqStep, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨fun ⟨l, hl, r, hr, h1, h2, hm⟩ ↦
        ⟨⟨l, htr.mem_of_mem hbM hl⟩, hl, ⟨r, htr.mem_of_mem hbM hr⟩, hr, h1, h2, hm⟩,
      fun ⟨l, hl, r, hr, h1, h2, hm⟩ ↦ ⟨l.1, hl, r.1, hr, h1, h2, hm⟩⟩) <|
    IsDef.ex ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and <|
      IsDef.ex ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and <|
        ((hdHalf.relabel ![2, 3, 4, 1]).and
          ((hdHalf.relabel ![2, 4, 3, 0]).and (hdMul.relabel ![1, 0, 5])))))

private noncomputable def bvKey (b : Bool) (u v : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair (if b then {∅} else ∅) (ZFSet.pair u v)

private lemma bvTag_ne : (∅ : ZFSet.{u}) ≠ {∅} := by
  intro h
  have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  rw [← h] at hm
  exact ZFSet.notMem_empty ∅ hm

private def IsPartialBVTable (bSet leB bZero bOne T E : ZFSet.{u}) : Prop :=
  E ⊆ (({∅, {∅}} : ZFSet.{u}).prod (T.prod T)).prod bSet ∧
  ZFSet.IsZFPartialFunc E ∧
  ∀ p ∈ E, ∃ u ∈ T, ∃ v ∈ T, ∃ val ∈ bSet,
    (p = ZFSet.pair (ZFSet.pair {∅} (ZFSet.pair u v)) val ∧
      (∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ u → s ∈ bSet →
        ∃ w ∈ bSet, ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair t v)) w ∈ E) ∧
      (∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ v → s ∈ bSet →
        ∃ w ∈ bSet, ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair t u)) w ∈ E) ∧
      IsBVEqStep bSet leB bZero bOne E u v val) ∨
    (p = ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair u v)) val ∧
      (∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ v → s ∈ bSet →
        ∃ w ∈ bSet, ZFSet.pair (ZFSet.pair {∅} (ZFSet.pair u t)) w ∈ E) ∧
      IsBVMemStep bSet leB E u v val)

private def IsBVTable (bSet leB bZero bOne T E : ZFSet.{u}) : Prop :=
  T.IsTransitive ∧
  (∀ p ∈ E, ∃ b u v val : ZFSet.{u}, (b = ∅ ∨ b = {∅}) ∧ u ∈ T ∧ v ∈ T ∧ val ∈ bSet ∧
    p = ZFSet.pair (ZFSet.pair b (ZFSet.pair u v)) val) ∧
  ZFSet.IsZFPartialFunc E ∧
  (∀ b : ZFSet.{u}, (b = ∅ ∨ b = {∅}) → ∀ u ∈ T, ∀ v ∈ T,
    ∃ val ∈ bSet, ZFSet.pair (ZFSet.pair b (ZFSet.pair u v)) val ∈ E) ∧
  ∀ u ∈ T, ∀ v ∈ T, ∀ val ∈ bSet,
    (ZFSet.pair (ZFSet.pair {∅} (ZFSet.pair u v)) val ∈ E →
      IsBVEqStep bSet leB bZero bOne E u v val) ∧
    (ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair u v)) val ∈ E →
      IsBVMemStep bSet leB E u v val)

private lemma isDef_isBVTable {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}}
    (hbM : bSet ∈ M) (hleM : leB ∈ M) (hb0M : bZero ∈ M) (hb1M : bOne ∈ M) :
    IsDef M 2 (fun xs ↦ IsBVTable bSet leB bZero bOne (xs 0).1 (xs 1).1) := by
  let htr := hM.isTransitiveClass
  have hdPF := isDef_isZFPartialFunc hM
  have hdBVEq := isDef_isBVEqStep hM hbM hleM hb0M hb1M
  have hdBVMem := isDef_isBVMemStep hM hbM hleM
  have hEmptyM : (∅ : ZFSet.{u}) ∈ M := hM.isRudimentaryClosed.empty_mem
  have hSingM : ({∅} : ZFSet.{u}) ∈ M := hM.isRudimentaryClosed.singleton_mem hEmptyM
  have hdKM0 := isDef_keyMem hM ⟨∅, hEmptyM⟩
  have hdKM1 := isDef_keyMem hM ⟨{∅}, hSingM⟩
  have hdKE0 := isDef_keyEq hM ⟨∅, hEmptyM⟩
  have hdKE1 := isDef_keyEq hM ⟨{∅}, hSingM⟩
  refine IsDef.congr (fun xs ↦ by
    simp only [IsBVTable, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦ and_congr ?_ (and_congr_right fun _ ↦ and_congr ?_ ?_)
    · refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
      · obtain ⟨b, u, v, val, hb, hu, hv, hval, hpEq⟩ := h p.1 hp
        refine ⟨⟨u, htr.mem_of_mem (xs 0).2 hu⟩, hu, ⟨v, htr.mem_of_mem (xs 0).2 hv⟩, hv,
          ⟨val, htr.mem_of_mem hbM hval⟩, hval, ?_⟩
        exact hb.elim (fun e ↦ .inl (e ▸ hpEq)) (fun e ↦ .inr (e ▸ hpEq))
      · obtain ⟨u, hu, v, hv, val, hval, hcase⟩ := h ⟨p, htr.mem_of_mem (xs 1).2 hp⟩ hp
        exact hcase.elim (fun e ↦ ⟨∅, u.1, v.1, val.1, .inl rfl, hu, hv, hval, e⟩)
          (fun e ↦ ⟨{∅}, u.1, v.1, val.1, .inr rfl, hu, hv, hval, e⟩)
    · refine ⟨fun h u hu v hv ↦ ?_, fun h b hb u hu v hv ↦ ?_⟩
      · obtain ⟨v0, hv0, h0⟩ := h ∅ (.inl rfl) u.1 hu v.1 hv
        obtain ⟨v1, hv1, h1⟩ := h {∅} (.inr rfl) u.1 hu v.1 hv
        exact ⟨⟨⟨v0, htr.mem_of_mem hbM hv0⟩, hv0, h0⟩, ⟨⟨v1, htr.mem_of_mem hbM hv1⟩, hv1, h1⟩⟩
      · obtain ⟨⟨v0, hv0, h0⟩, ⟨v1, hv1, h1⟩⟩ :=
          h ⟨u, htr.mem_of_mem (xs 0).2 hu⟩ hu ⟨v, htr.mem_of_mem (xs 0).2 hv⟩ hv
        exact hb.elim (fun e ↦ ⟨v0.1, hv0, e ▸ h0⟩) (fun e ↦ ⟨v1.1, hv1, e ▸ h1⟩)
    · exact ⟨fun h u hu v hv val hval ↦ h u.1 hu v.1 hv val.1 hval,
        fun h u hu v hv val hval ↦
          h ⟨u, htr.mem_of_mem (xs 0).2 hu⟩ hu ⟨v, htr.mem_of_mem (xs 0).2 hv⟩ hv
            ⟨val, htr.mem_of_mem hbM hval⟩ hval⟩) <|
    (zfDef_isTrans.toIsDef hM).relabel ![0] |>.and <|
    (IsDef.all ((IsDef.of_mem 0 2).imp <|
      IsDef.ex ((IsDef.of_mem 0 2).and <|
        IsDef.ex ((IsDef.of_mem 0 3).and <|
          IsDef.ex ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and <|
            (hdKE0.relabel ![3, 2, 1, 0]).or (hdKE1.relabel ![3, 2, 1, 0])))))).and <|
    (hdPF.relabel ![1]).and <|
    (IsDef.all ((IsDef.of_mem 0 1).imp <|
      IsDef.all ((IsDef.of_mem 0 2).imp <|
        (IsDef.ex ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and (hdKM0.relabel ![2, 1, 0, 4]))).and
        (IsDef.ex ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and (hdKM1.relabel ![2, 1, 0, 4])))))).and <|
    IsDef.all ((IsDef.of_mem 0 1).imp <|
      IsDef.all ((IsDef.of_mem 0 2).imp <|
        IsDef.all ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).imp <|
          ((hdKM1.relabel ![2, 1, 0, 4]).imp (hdBVEq.relabel ![4, 2, 1, 0])).and
            ((hdKM0.relabel ![2, 1, 0, 4]).imp (hdBVMem.relabel ![4, 2, 1, 0])))))

private lemma isBVTable_sound {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {T E : ZFSet.{u}} (hTab : IsBVTable bSet leB bZero bOne T E) :
    ∀ k : Bool × ZFSet.{u} × ZFSet.{u}, k.2.1 ∈ T → k.2.2 ∈ T → ∀ val : ZFSet.{u},
      ZFSet.pair (bvKey k.1 k.2.1 k.2.2) val ∈ E ↔
        val = bvAtomicVal bSet leB bZero bOne k := by
  intro k
  induction k using wf_atomicRel.induction with
  | h k ih =>
    rcases k with ⟨b, u, v⟩
    intro hu hv val
    have htag : (if b then ({∅} : ZFSet.{u}) else ∅) = ∅ ∨
        (if b then ({∅} : ZFSet.{u}) else ∅) = {∅} := by cases b <;> simp
    obtain ⟨w, hwB, hwE⟩ := hTab.2.2.2.1 _ htag u hu v hv
    have hval_uniq : ∀ v', ZFSet.pair (bvKey b u v) v' ∈ E → v' = w :=
      fun v' hv' ↦ hTab.2.2.1.2 (bvKey b u v) v' w hv' hwE
    suffices hw_eq : w = bvAtomicVal bSet leB bZero bOne (b, u, v) by
      exact ⟨fun hmem ↦ (hval_uniq val hmem).trans hw_eq, fun hEq ↦ hEq ▸ hw_eq ▸ hwE⟩
    cases b with
    | false =>
      have hstep := (hTab.2.2.2.2 u hu v hv w hwB).2 hwE
      let S := bSet.sep fun c ↦ ∃ t s : ZFSet.{u}, ZFSet.pair t s ∈ v ∧ s ∈ bSet ∧
        c = bMul bSet leB bOne (bvEqM bSet leB bZero bOne u t) s
      have hLUB : IsModelLUB bSet leB S w := by
        refine ⟨hstep.1, fun c hc ↦ ?_, fun z hz hle ↦ ?_⟩
        · obtain ⟨_, t, s, hts, hs, rfl⟩ := ZFSet.mem_sep.mp hc
          have htT : t ∈ T := pair_left_mem_of_isTransitive hTab.1 (hTab.1.mem_trans hts hv)
          have hw_eq := (ih (true, u, t) (atomicRel_eq_mem_k (k := (false, u, v)) rfl hts)
            hu htT (bvEqM bSet leB bZero bOne u t)).mpr rfl
          have hw_b : bvEqM bSet leB bZero bOne u t ∈ bSet := by
            obtain ⟨_, _, _, wb, _, _, _, wbB, heq⟩ := hTab.2.1 _ hw_eq
            exact (ZFSet.pair_injective heq).2 ▸ wbB
          exact hstep.2.1 t s hts hs (bvEqM bSet leB bZero bOne u t) hw_b hw_eq _
            ((isBMul_iff hB hM hw_b hs).mpr rfl)
        · refine hstep.2.2 z hz fun t s hts hs w' hw'B hw'E m hm ↦ ?_
          have htT : t ∈ T := pair_left_mem_of_isTransitive hTab.1 (hTab.1.mem_trans hts hv)
          have hw'Eq := (ih (true, u, t) (atomicRel_eq_mem_k (k := (false, u, v)) rfl hts)
            hu htT w').mp hw'E
          have hmEq := (isBMul_iff hB hM hw'B hs).mp hm
          exact hle m (ZFSet.mem_sep.mpr ⟨hm.1, t, s, hts, hs, hmEq.trans (hw'Eq ▸ rfl)⟩)
      rw [← bvMemM, bvMemM_unfold]
      exact (bSup_eq_of_isModelLUB hB hLUB).symm
    | true =>
      obtain ⟨l, hlB, r, hrB, hlStep, hrStep, hmul⟩ := (hTab.2.2.2.2 u hu v hv w hwB).1 hwE
      have half_eq : ∀ {x y l' : ZFSet.{u}}, x ∈ T → y ∈ T →
          (∀ t : ZFSet.{u}, t ∈ nameDom x → atomicRel (false, t, y) (true, u, v)) →
          IsBVHalfEqStep bSet leB bZero bOne E x y l' →
          l' = bInf bSet leB bOne (bSet.sep fun b ↦
            ∃ t s : ZFSet.{u}, ZFSet.pair t s ∈ x ∧ s ∈ bSet ∧
              b = bHimp bSet leB bZero bOne s (bvMemM bSet leB bZero bOne t y)) := by
        intro x y l' hxT hyT hrel hxStep
        let S := bSet.sep fun b ↦ ∃ t s : ZFSet.{u}, ZFSet.pair t s ∈ x ∧ s ∈ bSet ∧
          b = bHimp bSet leB bZero bOne s (bvMemM bSet leB bZero bOne t y)
        have hGLB : IsModelGLB bSet leB S l' := by
          refine ⟨hxStep.1, fun b hb ↦ ?_, fun z hz hle ↦ ?_⟩
          · obtain ⟨_, t, s, hts, hs, rfl⟩ := ZFSet.mem_sep.mp hb
            have htT : t ∈ T := pair_left_mem_of_isTransitive hTab.1 (hTab.1.mem_trans hts hxT)
            have hmemE := (ih (false, t, y)
              (hrel t (mem_nameDom_iff.mpr ⟨s, hts⟩)) htT hyT
              (bvMemM bSet leB bZero bOne t y)).mpr rfl
            have hmemB : bvMemM bSet leB bZero bOne t y ∈ bSet := by
              obtain ⟨_, _, _, wb, _, _, _, wbB, heq⟩ := hTab.2.1 _ hmemE
              exact (ZFSet.pair_injective heq).2 ▸ wbB
            exact hxStep.2.1 t s hts hs (bvMemM bSet leB bZero bOne t y) hmemB hmemE _
              ((isBHimp_iff hB hM hs hmemB).mpr rfl)
          · refine hxStep.2.2 z hz fun t s hts hs w' hw'B hw'E h hh ↦ ?_
            have htT : t ∈ T := pair_left_mem_of_isTransitive hTab.1 (hTab.1.mem_trans hts hxT)
            have hw'Eq := (ih (false, t, y)
              (hrel t (mem_nameDom_iff.mpr ⟨s, hts⟩)) htT hyT w').mp hw'E
            have hhEq := (isBHimp_iff hB hM hs hw'B).mp hh
            exact hle h (ZFSet.mem_sep.mpr ⟨hh.choose_spec.2.2.1, t, s, hts, hs,
              hhEq.trans (hw'Eq ▸ rfl)⟩)
        exact (bInf_eq_of_isModelGLB hB hGLB).symm
      have hl_eq := half_eq hu hv (fun t ht ↦
        atomicRel_mem_right_eq_k (k := (true, u, v)) rfl (ZFSet.mem_union.mpr (.inl ht))) hlStep
      have hr_eq := half_eq hv hu (fun t ht ↦
        atomicRel_mem_left_eq_k (k := (true, u, v)) rfl (ZFSet.mem_union.mpr (.inr ht))) hrStep
      have hmulEq := (isBMul_iff hB hM hlB hrB).mp hmul
      rw [← bvEqM, bvEqM_unfold, ← hl_eq, ← hr_eq, hmulEq]

private lemma isPartialBVTable_mono {bSet leB bZero bOne T E E' p : ZFSet.{u}}
    (hE : IsPartialBVTable bSet leB bZero bOne T E) (hsub : E ⊆ E')
    (hpf' : ZFSet.IsZFPartialFunc E') (hp : p ∈ E) :
    ∃ u ∈ T, ∃ v ∈ T, ∃ val ∈ bSet,
      (p = ZFSet.pair (ZFSet.pair {∅} (ZFSet.pair u v)) val ∧
        (∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ u → s ∈ bSet →
          ∃ w ∈ bSet, ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair t v)) w ∈ E') ∧
        (∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ v → s ∈ bSet →
          ∃ w ∈ bSet, ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair t u)) w ∈ E') ∧
        IsBVEqStep bSet leB bZero bOne E' u v val) ∨
      (p = ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair u v)) val ∧
        (∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ v → s ∈ bSet →
          ∃ w ∈ bSet, ZFSet.pair (ZFSet.pair {∅} (ZFSet.pair u t)) w ∈ E') ∧
        IsBVMemStep bSet leB E' u v val) := by
  obtain ⟨u, hu, v, hv, val, hval, hc⟩ := hE.2.2 p hp
  have heq_mem : ∀ {k w : ZFSet.{u}},
      (∃ w₀ ∈ bSet, ZFSet.pair k w₀ ∈ E) →
      ZFSet.pair k w ∈ E' → w ∈ bSet ∧ ZFSet.pair k w ∈ E := by
    rintro k w ⟨w₀, hw₀B, hw₀⟩ hkE'
    obtain rfl : w = w₀ := hpf'.2 k w w₀ hkE' (hsub hw₀)
    exact ⟨hw₀B, hw₀⟩
  refine ⟨u, hu, v, hv, val, hval, ?_⟩
  rcases hc with ⟨rfl, hr1, hr2, l, hlB, r, hrB, hlS, hrS, hmul⟩ | ⟨rfl, hr, hs⟩
  · refine .inl ⟨rfl, fun t s hts hsb ↦
        let ⟨w, hwB, hwE⟩ := hr1 t s hts hsb; ⟨w, hwB, hsub hwE⟩,
      fun t s hts hsb ↦ let ⟨w, hwB, hwE⟩ := hr2 t s hts hsb; ⟨w, hwB, hsub hwE⟩,
      l, hlB, r, hrB, ?_, ?_, hmul⟩
    · refine ⟨hlS.1, fun t s hts hsb w _ hwE h hh ↦ ?_,
        fun z hz hle ↦ hlS.2.2 z hz fun t s hts hsb w hwB hwE h hh ↦
          hle t s hts hsb w hwB (hsub hwE) h hh⟩
      obtain ⟨hwB, hwE'⟩ := heq_mem (hr1 t s hts hsb) hwE
      exact hlS.2.1 t s hts hsb w hwB hwE' h hh
    · refine ⟨hrS.1, fun t s hts hsb w _ hwE h hh ↦ ?_,
        fun z hz hle ↦ hrS.2.2 z hz fun t s hts hsb w hwB hwE h hh ↦
          hle t s hts hsb w hwB (hsub hwE) h hh⟩
      obtain ⟨hwB, hwE'⟩ := heq_mem (hr2 t s hts hsb) hwE
      exact hrS.2.1 t s hts hsb w hwB hwE' h hh
  · refine .inr ⟨rfl, fun t s hts hsb ↦
        let ⟨w, hwB, hwE⟩ := hr t s hts hsb; ⟨w, hwB, hsub hwE⟩,
      hs.1, fun t s hts hsb w _ hwE m hm ↦ ?_,
      fun z hz hle ↦ hs.2.2 z hz fun t s hts hsb w hwB hwE m hm ↦
        hle t s hts hsb w hwB (hsub hwE) m hm⟩
    obtain ⟨hwB, hwE'⟩ := heq_mem (hr t s hts hsb) hwE
    exact hs.2.1 t s hts hsb w hwB hwE' m hm

private lemma isDef_isPartialBVTable {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne T U : ZFSet.{u}}
    (hbM : bSet ∈ M) (hleM : leB ∈ M) (hb0M : bZero ∈ M) (hb1M : bOne ∈ M)
    (hTM : T ∈ M) (hUM : U ∈ M) :
    IsDef M 1 (fun xs ↦ IsPartialBVTable bSet leB bZero bOne T (xs 0).1) := by
  let htr := hM.isTransitiveClass
  have hdPM := zfDef_pairMem.toIsDef hM
  have hdPF := isDef_isZFPartialFunc hM
  have hdBVEq := isDef_isBVEqStep hM hbM hleM hb0M hb1M
  have hdBVMem := isDef_isBVMemStep hM hbM hleM
  have hEmptyM : (∅ : ZFSet.{u}) ∈ M := hM.isRudimentaryClosed.empty_mem
  have hSingM : ({∅} : ZFSet.{u}) ∈ M := hM.isRudimentaryClosed.singleton_mem hEmptyM
  have hdKM0 := isDef_keyMem hM ⟨∅, hEmptyM⟩
  have hdKM1 := isDef_keyMem hM ⟨{∅}, hSingM⟩
  have hdKE0 := isDef_keyEq hM ⟨∅, hEmptyM⟩
  have hdKE1 := isDef_keyEq hM ⟨{∅}, hSingM⟩
  have hdReady : IsDef M 3 (fun xs ↦ ∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ (xs 1).1 → s ∈ bSet →
      ∃ w ∈ bSet, ZFSet.pair (ZFSet.pair {∅} (ZFSet.pair (xs 2).1 t)) w ∈ (xs 0).1) :=
    IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun h t s hts hs ↦ ?_, fun h t s hts hs ↦ ?_⟩
      · obtain ⟨w, hw, hE⟩ := h t.1 s.1 hts hs
        exact ⟨⟨w, htr.mem_of_mem hbM hw⟩, hw, hE⟩
      · obtain ⟨w, hw, hE⟩ :=
          h ⟨t, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 1).2 hts)⟩
            ⟨s, htr.mem_of_mem hbM hs⟩ hts hs
        exact ⟨w.1, hw, hE⟩) <|
    IsDef.all (IsDef.all ((hdPM.relabel ![1, 0, 3]).imp ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).imp <|
      IsDef.ex ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and (hdKM1.relabel ![5, 2, 0, 3])))))
  have hdReadySwap : IsDef M 3 (fun xs ↦ ∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ (xs 1).1 → s ∈ bSet →
      ∃ w ∈ bSet, ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair t (xs 2).1)) w ∈ (xs 0).1) :=
    IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun h t s hts hs ↦ ?_, fun h t s hts hs ↦ ?_⟩
      · obtain ⟨w, hw, hE⟩ := h t.1 s.1 hts hs
        exact ⟨⟨w, htr.mem_of_mem hbM hw⟩, hw, hE⟩
      · obtain ⟨w, hw, hE⟩ :=
          h ⟨t, pair_left_mem_of_isTransitive htr (htr.mem_of_mem (xs 1).2 hts)⟩
            ⟨s, htr.mem_of_mem hbM hs⟩ hts hs
        exact ⟨w.1, hw, hE⟩) <|
    IsDef.all (IsDef.all ((hdPM.relabel ![1, 0, 3]).imp ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).imp <|
      IsDef.ex ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and (hdKM0.relabel ![2, 5, 0, 3])))))
  have hUeq : U = (({∅, {∅}} : ZFSet.{u}).prod (T.prod T)).prod bSet →
      IsDef M 1 (fun xs ↦ IsPartialBVTable bSet leB bZero bOne T (xs 0).1) := fun hU ↦
    IsDef.congr (fun xs ↦ by
      simp only [IsPartialBVTable, ← hU, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      refine and_congr
        ⟨fun h p hp ↦ h hp, fun h p hp ↦ h ⟨p, htr.mem_of_mem (xs 0).2 hp⟩ hp⟩
        (and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩)
      · obtain ⟨u, hu, v, hv, val, hval, hcase⟩ := h p.1 hp
        exact ⟨⟨u, htr.mem_of_mem hTM hu⟩, hu, ⟨v, htr.mem_of_mem hTM hv⟩, hv,
          ⟨val, htr.mem_of_mem hbM hval⟩, hval, hcase⟩
      · obtain ⟨u, hu, v, hv, val, hval, hcase⟩ := h ⟨p, htr.mem_of_mem (xs 0).2 hp⟩ hp
        exact ⟨u.1, hu, v.1, hv, val.1, hval, hcase⟩) <|
    (IsDef.all ((IsDef.of_mem 0 1).imp (IsDef.of_mem_const 0 ⟨U, hUM⟩))).and <|
    (hdPF.relabel ![0]).and <|
    IsDef.all ((IsDef.of_mem 0 1).imp <|
      IsDef.ex ((IsDef.of_mem_const 0 ⟨T, hTM⟩).and <|
        IsDef.ex ((IsDef.of_mem_const 0 ⟨T, hTM⟩).and <|
          IsDef.ex ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and <|
            ((hdKE1.relabel ![3, 2, 1, 0]).and
              ((hdReadySwap.relabel ![4, 2, 1]).and
                ((hdReadySwap.relabel ![4, 1, 2]).and
                  (hdBVEq.relabel ![4, 2, 1, 0])))).or
            ((hdKE0.relabel ![3, 2, 1, 0]).and
              ((hdReady.relabel ![4, 1, 2]).and
                (hdBVMem.relabel ![4, 2, 1, 0])))))))
  have hU_eq : (({∅, {∅}} : ZFSet.{u}).prod (T.prod T)).prod bSet ∈ M :=
    hM.isRudimentaryClosed.prod_mem
      (hM.isRudimentaryClosed.prod_mem (hM.isRudimentaryClosed.upair_mem hEmptyM hSingM)
        (hM.isRudimentaryClosed.prod_mem hTM hTM)) hbM
  exact IsDef.congr (fun xs ↦ by
    simp only [IsPartialBVTable, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    refine and_congr
      ⟨fun h p hp ↦ h hp, fun h p hp ↦ h ⟨p, htr.mem_of_mem (xs 0).2 hp⟩ hp⟩
      (and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩)
    · obtain ⟨u, hu, v, hv, val, hval, hcase⟩ := h p.1 hp
      exact ⟨⟨u, htr.mem_of_mem hTM hu⟩, hu, ⟨v, htr.mem_of_mem hTM hv⟩, hv,
        ⟨val, htr.mem_of_mem hbM hval⟩, hval, hcase⟩
    · obtain ⟨u, hu, v, hv, val, hval, hcase⟩ := h ⟨p, htr.mem_of_mem (xs 0).2 hp⟩ hp
      exact ⟨u.1, hu, v.1, hv, val.1, hval, hcase⟩) <|
    (IsDef.all ((IsDef.of_mem 0 1).imp
      (IsDef.of_mem_const 0 ⟨(({∅, {∅}} : ZFSet.{u}).prod (T.prod T)).prod bSet, hU_eq⟩))).and <|
    (hdPF.relabel ![0]).and <|
    IsDef.all ((IsDef.of_mem 0 1).imp <|
      IsDef.ex ((IsDef.of_mem_const 0 ⟨T, hTM⟩).and <|
        IsDef.ex ((IsDef.of_mem_const 0 ⟨T, hTM⟩).and <|
          IsDef.ex ((IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and <|
            ((hdKE1.relabel ![3, 2, 1, 0]).and
              ((hdReadySwap.relabel ![4, 2, 1]).and
                ((hdReadySwap.relabel ![4, 1, 2]).and
                  (hdBVEq.relabel ![4, 2, 1, 0])))).or
            ((hdKE0.relabel ![3, 2, 1, 0]).and
              ((hdReady.relabel ![4, 1, 2]).and
                (hdBVMem.relabel ![4, 2, 1, 0])))))))

private lemma exists_isBVTable {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {T : ZFSet.{u}} (hTM : T ∈ M) (hTtr : T.IsTransitive) :
    ∃ E ∈ M, IsBVTable bSet leB bZero bOne T E := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have hbM : bSet ∈ M := hB.1
  have hleM : leB ∈ M := hB.2.1
  have hb0M : bZero ∈ M := htr.mem_of_mem hbM hB.2.2.1
  have hb1M : bOne ∈ M := htr.mem_of_mem hbM hB.2.2.2.1
  have hEmptyM : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have hSingM : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem hEmptyM
  let U : ZFSet.{u} := (({∅, {∅}} : ZFSet.{u}).prod (T.prod T)).prod bSet
  have hUM : U ∈ M := hrud.prod_mem
    (hrud.prod_mem (hrud.upair_mem hEmptyM hSingM) (hrud.prod_mem hTM hTM)) hbM
  let Pow : ZFSet.{u} := U.powerset.sep (· ∈ M)
  have hPowM : Pow ∈ M := hM.satisfiesPowerset U hUM
  let PTab := Pow.sep (IsPartialBVTable bSet leB bZero bOne T)
  have hPTabM : PTab ∈ M := (isDef_isPartialBVTable hM hbM hleM hb0M hb1M hTM hUM).sep_mem
    htr hM.satisfiesComprehension hPowM
  let E₀ := PTab.sUnion
  have hE₀M : E₀ ∈ M := hrud.sUnion_mem hPTabM
  have hdKM0 := isDef_keyMem hM ⟨∅, hEmptyM⟩
  have hdKM1 := isDef_keyMem hM ⟨{∅}, hSingM⟩
  have hpart_agree : ∀ {E₁ E₂ : ZFSet.{u}},
      IsPartialBVTable bSet leB bZero bOne T E₁ →
      IsPartialBVTable bSet leB bZero bOne T E₂ →
      ∀ k : Bool × ZFSet.{u} × ZFSet.{u}, ∀ v₁ v₂ : ZFSet.{u},
        ZFSet.pair (bvKey k.1 k.2.1 k.2.2) v₁ ∈ E₁ →
        ZFSet.pair (bvKey k.1 k.2.1 k.2.2) v₂ ∈ E₂ → v₁ = v₂ := by
    intro E₁ E₂ hE₁ hE₂ k
    induction k using wf_atomicRel.induction with
    | h k ih =>
      rcases k with ⟨b, u, v⟩
      intro v₁ v₂ h1 h2
      obtain ⟨u₁, _, v'₁, _, val₁, _, hc1⟩ := hE₁.2.2 _ h1
      obtain ⟨u₂, _, v'₂, _, val₂, _, hc2⟩ := hE₂.2.2 _ h2
      cases b with
      | false =>
        rcases hc1 with ⟨heq1, _⟩ | ⟨heq1, hrm1, hs1⟩
        · exact (bvTag_ne (ZFSet.pair_injective (ZFSet.pair_injective heq1).1).1).elim
        · rcases hc2 with ⟨heq2, _⟩ | ⟨heq2, hrm2, hs2⟩
          · exact (bvTag_ne (ZFSet.pair_injective (ZFSet.pair_injective heq2).1).1).elim
          · obtain ⟨hk1, rfl⟩ := ZFSet.pair_injective heq1
            obtain ⟨hu1, hv1⟩ := ZFSet.pair_injective (ZFSet.pair_injective hk1).2
            obtain ⟨hk2, rfl⟩ := ZFSet.pair_injective heq2
            obtain ⟨hu2, hv2⟩ := ZFSet.pair_injective (ZFSet.pair_injective hk2).2
            subst hu1 hv1 hu2 hv2
            have hle12 : ZFSet.pair v₁ v₂ ∈ leB :=
              hs1.2.2 v₂ hs2.1 fun t s hts hs w hwB hwE₁ m hm ↦ by
                obtain ⟨w', hw'B, hw'E₂⟩ := hrm2 t s hts hs
                have hweq : w = w' := ih (true, u, t) (atomicRel_eq_mem_k rfl hts) w w' hwE₁ hw'E₂
                exact hs2.2.1 t s hts hs w' hw'B hw'E₂ m (hweq ▸ hm)
            have hle21 : ZFSet.pair v₂ v₁ ∈ leB :=
              hs2.2.2 v₁ hs1.1 fun t s hts hs w hwB hwE₂ m hm ↦ by
                obtain ⟨w', hw'B, hw'E₁⟩ := hrm1 t s hts hs
                have hweq : w' = w := ih (true, u, t) (atomicRel_eq_mem_k rfl hts) w' w hw'E₁ hwE₂
                exact hs1.2.1 t s hts hs w' hw'B hw'E₁ m (hweq.symm ▸ hm)
            exact bLe_antisymm hB hs1.1 hs2.1 hle12 hle21
      | true =>
        rcases hc1 with ⟨heq1, hre1₁, hre1₂, l₁, hl₁B, r₁, hr₁B, h1l, h1r, hm1⟩ | ⟨heq1, _⟩
        · rcases hc2 with ⟨heq2, hre2₁, hre2₂, l₂, hl₂B, r₂, hr₂B, h2l, h2r, hm2⟩ | ⟨heq2, _⟩
          · obtain ⟨hk1, rfl⟩ := ZFSet.pair_injective heq1
            obtain ⟨hu1, hv1⟩ := ZFSet.pair_injective (ZFSet.pair_injective hk1).2
            obtain ⟨hk2, rfl⟩ := ZFSet.pair_injective heq2
            obtain ⟨hu2, hv2⟩ := ZFSet.pair_injective (ZFSet.pair_injective hk2).2
            subst hu1 hv1 hu2 hv2
            have half_eq : ∀ {x y l₁' l₂' : ZFSet.{u}},
                (∀ t, t ∈ nameDom x → atomicRel (false, t, y) (true, u, v)) →
                (∀ t s, ZFSet.pair t s ∈ x → s ∈ bSet →
                  ∃ w ∈ bSet, ZFSet.pair (bvKey false t y) w ∈ E₁) →
                (∀ t s, ZFSet.pair t s ∈ x → s ∈ bSet →
                  ∃ w ∈ bSet, ZFSet.pair (bvKey false t y) w ∈ E₂) →
                IsBVHalfEqStep bSet leB bZero bOne E₁ x y l₁' →
                IsBVHalfEqStep bSet leB bZero bOne E₂ x y l₂' → l₁' = l₂' := by
              intro x y l₁' l₂' hrel hrE1 hrE2 hs1' hs2'
              have hle12 : ZFSet.pair l₁' l₂' ∈ leB :=
                hs2'.2.2 l₁' hs1'.1 fun t s hts hs w hwB hwE₂ h hh ↦ by
                  obtain ⟨w', hw'B, hw'E₁⟩ := hrE1 t s hts hs
                  have hweq : w' = w := ih (false, t, y)
                    (hrel t (mem_nameDom_iff.mpr ⟨s, hts⟩)) w' w hw'E₁ hwE₂
                  exact hs1'.2.1 t s hts hs w' hw'B hw'E₁ h (hweq ▸ hh)
              have hle21 : ZFSet.pair l₂' l₁' ∈ leB :=
                hs1'.2.2 l₂' hs2'.1 fun t s hts hs w hwB hwE₁ h hh ↦ by
                  obtain ⟨w', hw'B, hw'E₂⟩ := hrE2 t s hts hs
                  have hweq : w = w' := ih (false, t, y)
                    (hrel t (mem_nameDom_iff.mpr ⟨s, hts⟩)) w w' hwE₁ hw'E₂
                  exact hs2'.2.1 t s hts hs w' hw'B hw'E₂ h (hweq.symm ▸ hh)
              exact bLe_antisymm hB hs1'.1 hs2'.1 hle12 hle21
            have hlEq := half_eq (fun t ht ↦
              atomicRel_mem_right_eq_k (k := (true, u, v)) rfl (ZFSet.mem_union.mpr (.inl ht)))
              hre1₁ hre2₁ h1l h2l
            have hrEq := half_eq (fun t ht ↦
              atomicRel_mem_left_eq_k (k := (true, u, v)) rfl (ZFSet.mem_union.mpr (.inr ht)))
              hre1₂ hre2₂ h1r h2r
            rw [(isBMul_iff hB hM hl₁B hr₁B).mp hm1, (isBMul_iff hB hM hl₂B hr₂B).mp hm2,
              hlEq, hrEq]
          · exact (bvTag_ne.symm (ZFSet.pair_injective (ZFSet.pair_injective heq2).1).1).elim
        · exact (bvTag_ne.symm (ZFSet.pair_injective (ZFSet.pair_injective heq1).1).1).elim
  have hE₀_pf : ZFSet.IsZFPartialFunc E₀ := by
    refine ⟨fun p hp ↦ ?_, fun k v₁ v₂ h1 h2 ↦ ?_⟩
    · obtain ⟨E, hE, hpE⟩ := ZFSet.mem_sUnion.mp hp
      exact (ZFSet.mem_sep.mp hE).2.2.1.1 p hpE
    · obtain ⟨E₁, hE₁P, h1'⟩ := ZFSet.mem_sUnion.mp h1
      obtain ⟨E₂, hE₂P, h2'⟩ := ZFSet.mem_sUnion.mp h2
      have hE₁ := (ZFSet.mem_sep.mp hE₁P).2
      have hE₂ := (ZFSet.mem_sep.mp hE₂P).2
      obtain ⟨u, _, v, _, _, _, hcase⟩ := hE₁.2.2 _ h1'
      rcases hcase with ⟨heq, _⟩ | ⟨heq, _⟩
      · obtain ⟨hk, _⟩ := ZFSet.pair_injective heq
        rw [hk] at h1' h2'
        exact hpart_agree hE₁ hE₂ (true, u, v) v₁ v₂ h1' h2'
      · obtain ⟨hk, _⟩ := ZFSet.pair_injective heq
        rw [hk] at h1' h2'
        exact hpart_agree hE₁ hE₂ (false, u, v) v₁ v₂ h1' h2'
  have hE₀_part : IsPartialBVTable bSet leB bZero bOne T E₀ := by
    refine ⟨fun p hp ↦ ?_, hE₀_pf, fun p hp ↦ ?_⟩
    · obtain ⟨E, hE, hpE⟩ := ZFSet.mem_sUnion.mp hp
      exact (ZFSet.mem_sep.mp hE).2.1 hpE
    · obtain ⟨E, hE, hpE⟩ := ZFSet.mem_sUnion.mp hp
      exact isPartialBVTable_mono (ZFSet.mem_sep.mp hE).2
        (fun q hq ↦ ZFSet.mem_sUnion.mpr ⟨E, hE, hq⟩) hE₀_pf hpE
  have hE₀_cov : ∀ k : Bool × ZFSet.{u} × ZFSet.{u}, k.2.1 ∈ T → k.2.2 ∈ T →
      ∃ val ∈ bSet, ZFSet.pair (bvKey k.1 k.2.1 k.2.2) val ∈ E₀ := by
    intro k
    induction k using wf_atomicRel.induction with
    | h k ih =>
      rcases k with ⟨b, u, v⟩
      intro hu hv
      by_cases hex : ∃ val ∈ bSet, ZFSet.pair (bvKey b u v) val ∈ E₀
      · exact hex
      · have huM := htr.mem_of_mem hTM hu
        have hvM := htr.mem_of_mem hTM hv
        have mkInsert : ∀ val : ZFSet.{u}, val ∈ bSet →
            (∀ p, p = ZFSet.pair (bvKey b u v) val →
              (b = true → (∀ t s, ZFSet.pair t s ∈ u → s ∈ bSet →
                  ∃ w ∈ bSet, ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair t v)) w ∈ insert p E₀) ∧
                (∀ t s, ZFSet.pair t s ∈ v → s ∈ bSet →
                  ∃ w ∈ bSet, ZFSet.pair (ZFSet.pair ∅ (ZFSet.pair t u)) w ∈ insert p E₀) ∧
                IsBVEqStep bSet leB bZero bOne (insert p E₀) u v val) ∧
              (b = false → (∀ t s, ZFSet.pair t s ∈ v → s ∈ bSet →
                  ∃ w ∈ bSet, ZFSet.pair (ZFSet.pair {∅} (ZFSet.pair u t)) w ∈ insert p E₀) ∧
                IsBVMemStep bSet leB (insert p E₀) u v val)) →
            ∃ val' ∈ bSet, ZFSet.pair (bvKey b u v) val' ∈ E₀ := by
          intro val hvalB hnew
          let pnew := ZFSet.pair (bvKey b u v) val
          let E₁ := insert pnew E₀
          have hpnew_dom : pnew ∈ U :=
            ZFSet.pair_mem_prod.mpr ⟨ZFSet.pair_mem_prod.mpr
              ⟨by cases b <;> simp [ZFSet.mem_insert_iff], ZFSet.pair_mem_prod.mpr ⟨hu, hv⟩⟩,
              hvalB⟩
          have hpnewM : pnew ∈ M := hrud.pair_mem (hrud.pair_mem
            (by cases b; exacts [hEmptyM, hSingM]) (hrud.pair_mem huM hvM))
            (htr.mem_of_mem hbM hvalB)
          have hE₁M : E₁ ∈ M := hrud.insert_mem hpnewM hE₀M
          have hE₁_pf : ZFSet.IsZFPartialFunc E₁ := by
            refine ⟨fun p hp ↦ (ZFSet.mem_insert_iff.mp hp).elim
                (fun e ↦ ⟨_, _, e⟩) (hE₀_pf.1 p),
              fun k v₁ v₂ h1 h2 ↦ ?_⟩
            rcases ZFSet.mem_insert_iff.mp h1 with h1' | h1₀ <;>
              rcases ZFSet.mem_insert_iff.mp h2 with h2' | h2₀
            · exact (ZFSet.pair_injective h1').2.trans (ZFSet.pair_injective h2').2.symm
            · obtain ⟨hk, _⟩ := ZFSet.pair_injective h1'
              exact (hex ⟨v₂, (ZFSet.pair_mem_prod.mp (hE₀_part.1 h2₀)).2, hk ▸ h2₀⟩).elim
            · obtain ⟨hk, _⟩ := ZFSet.pair_injective h2'
              exact (hex ⟨v₁, (ZFSet.pair_mem_prod.mp (hE₀_part.1 h1₀)).2, hk ▸ h1₀⟩).elim
            · exact hE₀_pf.2 k v₁ v₂ h1₀ h2₀
          have hE₁_part : IsPartialBVTable bSet leB bZero bOne T E₁ := by
            refine ⟨fun p hp ↦ (ZFSet.mem_insert_iff.mp hp).elim (· ▸ hpnew_dom) (hE₀_part.1 ·),
              hE₁_pf, fun p hp ↦ ?_⟩
            rcases ZFSet.mem_insert_iff.mp hp with rfl | hp₀
            · refine ⟨u, hu, v, hv, val, hvalB, ?_⟩
              cases b with
              | false => exact .inr ⟨rfl, (hnew pnew rfl).2 rfl⟩
              | true => exact .inl ⟨rfl, (hnew pnew rfl).1 rfl⟩
            · exact isPartialBVTable_mono hE₀_part (fun q hq ↦ ZFSet.mem_insert_of_mem _ hq)
                hE₁_pf hp₀
          have hE₁_PTab : E₁ ∈ PTab := ZFSet.mem_sep.mpr
            ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr hE₁_part.1, hE₁M⟩, hE₁_part⟩
          exact ⟨val, hvalB, ZFSet.mem_sUnion.mpr ⟨E₁, hE₁_PTab, ZFSet.mem_insert _ _⟩⟩
        cases b with
        | false =>
          have hready : ∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ v → s ∈ bSet →
              ∃ w ∈ bSet, ZFSet.pair (bvKey true u t) w ∈ E₀ := fun t s hts _ ↦
            ih (true, u, t) (atomicRel_eq_mem_k (k := (false, u, v)) rfl hts) hu
              (pair_left_mem_of_isTransitive hTtr (hTtr.mem_trans hts hv))
          let S := bSet.sep fun m ↦ ∃ t s w : ZFSet.{u}, ZFSet.pair t s ∈ v ∧ s ∈ bSet ∧
            w ∈ bSet ∧ ZFSet.pair (bvKey true u t) w ∈ E₀ ∧ IsBMul bSet leB w s m
          have hSM : S ∈ M :=
            (IsDef.congr (fun xs ↦ by
              simp only [bvKey, ↓reduceIte, Function.comp_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val]
              exact ⟨fun ⟨t, s, w, hts, hs, hw, hE, hm⟩ ↦
                  ⟨⟨t, pair_left_mem_of_isTransitive htr (htr.mem_of_mem hvM hts)⟩,
                    ⟨s, htr.mem_of_mem hbM hs⟩, ⟨w, htr.mem_of_mem hbM hw⟩, hts, hs, hw, hE, hm⟩,
                fun ⟨t, s, w, hts, hs, hw, hE, hm⟩ ↦ ⟨t.1, s.1, w.1, hts, hs, hw, hE, hm⟩⟩) <|
              IsDef.ex (IsDef.ex (IsDef.ex <|
                (isDef_pairMem_const hM ⟨v, hvM⟩ 2 1).and <|
                (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
                (IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and <|
                ((((hdKM1.fix ⟨u, huM⟩).relabel ![1, 2, 0]).fix ⟨E₀, hE₀M⟩).relabel ![2, 0]).and
                ((isDef_isBMul hM hbM hleM).relabel ![0, 1, 3])))).sep_mem
              htr hM.satisfiesComprehension hbM
          let val := bSup bSet leB bZero S
          have hLUB := isModelLUB_bSup hB hSM ZFSet.sep_subset
          refine mkInsert val hLUB.1 fun p hp ↦ ⟨fun h ↦ by simp at h, fun _ ↦
            ⟨fun t s hts hs ↦ let ⟨w, hwB, hwE⟩ := hready t s hts hs
                ⟨w, hwB, ZFSet.mem_insert_of_mem _ hwE⟩, hLUB.1,
              fun t s hts hs w hwB hwE m hm ↦ ?_, fun z hz hle ↦ ?_⟩⟩
          · rcases ZFSet.mem_insert_iff.mp hwE with heq | hwE₀
            · rw [hp] at heq
              exact (bvTag_ne.symm (ZFSet.pair_injective (ZFSet.pair_injective heq).1).1).elim
            · exact hLUB.2.1 m (ZFSet.mem_sep.mpr ⟨hm.1, t, s, w, hts, hs, hwB, hwE₀, hm⟩)
          · refine hLUB.2.2 z hz fun m hmS ↦ ?_
            obtain ⟨_, t, s, w, hts, hs, hwB, hwE₀, hm'⟩ := ZFSet.mem_sep.mp hmS
            exact hle t s hts hs w hwB (ZFSet.mem_insert_of_mem _ hwE₀) m hm'
        | true =>
          have hr1 : ∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ u → s ∈ bSet →
              ∃ w ∈ bSet, ZFSet.pair (bvKey false t v) w ∈ E₀ := fun t s hts _ ↦
            ih (false, t, v)
              (atomicRel_mem_right_eq_k (k := (true, u, v)) rfl
                (ZFSet.mem_union.mpr (.inl (mem_nameDom_iff.mpr ⟨s, hts⟩))))
              (pair_left_mem_of_isTransitive hTtr (hTtr.mem_trans hts hu)) hv
          have hr2 : ∀ t s : ZFSet.{u}, ZFSet.pair t s ∈ v → s ∈ bSet →
              ∃ w ∈ bSet, ZFSet.pair (bvKey false t u) w ∈ E₀ := fun t s hts _ ↦
            ih (false, t, u)
              (atomicRel_mem_left_eq_k (k := (true, u, v)) rfl
                (ZFSet.mem_union.mpr (.inr (mem_nameDom_iff.mpr ⟨s, hts⟩))))
              (pair_left_mem_of_isTransitive hTtr (hTtr.mem_trans hts hv)) hu
          have mkHalf : ∀ x y : ZFSet.{u}, x ∈ M → y ∈ M →
              ∃ l ∈ bSet, IsBVHalfEqStep bSet leB bZero bOne E₀ x y l := by
            intro x y hxM hyM
            let S := bSet.sep fun h ↦ ∃ t s w : ZFSet.{u}, ZFSet.pair t s ∈ x ∧ s ∈ bSet ∧
              w ∈ bSet ∧ ZFSet.pair (bvKey false t y) w ∈ E₀ ∧ IsBHimp bSet leB bZero bOne s w h
            have hSM : S ∈ M :=
              (IsDef.congr (fun xs ↦ by
                simp only [bvKey, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                exact ⟨fun ⟨t, s, w, hts, hs, hw, hE, hh⟩ ↦
                    ⟨⟨t, pair_left_mem_of_isTransitive htr (htr.mem_of_mem hxM hts)⟩,
                      ⟨s, htr.mem_of_mem hbM hs⟩, ⟨w, htr.mem_of_mem hbM hw⟩, hts, hs, hw, hE, hh⟩,
                  fun ⟨t, s, w, hts, hs, hw, hE, hh⟩ ↦ ⟨t.1, s.1, w.1, hts, hs, hw, hE, hh⟩⟩) <|
                IsDef.ex (IsDef.ex (IsDef.ex <|
                  (isDef_pairMem_const hM ⟨x, hxM⟩ 2 1).and <|
                  (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
                  (IsDef.of_mem_const 0 ⟨bSet, hbM⟩).and <|
                  (((((hdKM0.relabel ![1, 0, 2, 3]).fix ⟨y, hyM⟩).relabel ![1, 2, 0]).fix
                    ⟨E₀, hE₀M⟩).relabel ![2, 0]).and
                  ((isDef_isBHimp hM hbM hleM hb0M hb1M).relabel ![1, 0, 3])))).sep_mem
                htr hM.satisfiesComprehension hbM
            have hGLB := isModelGLB_bInf hB hM hSM ZFSet.sep_subset
            refine ⟨bInf bSet leB bOne S, hGLB.1, hGLB.1,
              fun t s hts hs w hwB hwE h hh ↦
                hGLB.2.1 h (ZFSet.mem_sep.mpr ⟨hh.choose_spec.2.2.1, t, s, w, hts, hs, hwB, hwE,
                  hh⟩),
              fun z hz hle ↦ hGLB.2.2 z hz fun h hhS ↦ ?_⟩
            obtain ⟨_, t, s, w, hts, hs, hwB, hwE, hh'⟩ := ZFSet.mem_sep.mp hhS
            exact hle t s hts hs w hwB hwE h hh'
          obtain ⟨l, hlB, hlStep⟩ := mkHalf u v huM hvM
          obtain ⟨r, hrB, hrStep⟩ := mkHalf v u hvM huM
          let val := bMul bSet leB bOne l r
          have hvalB : val ∈ bSet := bMul_mem hB hM hlB hrB
          refine mkInsert val hvalB fun p hp ↦ ⟨fun _ ↦ ?_, fun h ↦ by cases h⟩
          refine ⟨fun t s hts hs ↦ let ⟨w, hwB, hwE⟩ := hr1 t s hts hs
              ⟨w, hwB, ZFSet.mem_insert_of_mem _ hwE⟩,
            fun t s hts hs ↦ let ⟨w, hwB, hwE⟩ := hr2 t s hts hs
              ⟨w, hwB, ZFSet.mem_insert_of_mem _ hwE⟩,
            l, hlB, r, hrB, ?_, ?_, (isBMul_iff hB hM hlB hrB).mpr rfl⟩
          · refine ⟨hlStep.1, fun t s hts hs w hwB hwE h hh ↦ ?_,
              fun z hz hle ↦ hlStep.2.2 z hz fun t s hts hs w hwB hwE₀ h hh ↦
                hle t s hts hs w hwB (ZFSet.mem_insert_of_mem _ hwE₀) h hh⟩
            rcases ZFSet.mem_insert_iff.mp hwE with heq | hwE₀
            · rw [hp] at heq
              exact (bvTag_ne (ZFSet.pair_injective (ZFSet.pair_injective heq).1).1).elim
            · exact hlStep.2.1 t s hts hs w hwB hwE₀ h hh
          · refine ⟨hrStep.1, fun t s hts hs w hwB hwE h hh ↦ ?_,
              fun z hz hle ↦ hrStep.2.2 z hz fun t s hts hs w hwB hwE₀ h hh ↦
                hle t s hts hs w hwB (ZFSet.mem_insert_of_mem _ hwE₀) h hh⟩
            rcases ZFSet.mem_insert_iff.mp hwE with heq | hwE₀
            · rw [hp] at heq
              exact (bvTag_ne (ZFSet.pair_injective (ZFSet.pair_injective heq).1).1).elim
            · exact hrStep.2.1 t s hts hs w hwB hwE₀ h hh
  refine ⟨E₀, hE₀M, hTtr, fun p hp ↦ ?_, hE₀_pf, fun b hb u hu v hv ↦ ?_,
    fun u _ v _ val _ ↦ ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩⟩
  · obtain ⟨u, hu, v, hv, val, hval, hc⟩ := hE₀_part.2.2 p hp
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨{∅}, u, v, val, .inr rfl, hu, hv, hval, rfl⟩
    · exact ⟨∅, u, v, val, .inl rfl, hu, hv, hval, rfl⟩
  · rcases hb with rfl | rfl
    · exact hE₀_cov (false, u, v) hu hv
    · exact hE₀_cov (true, u, v) hu hv
  · obtain ⟨u', _, v', _, val', _, hc⟩ := hE₀_part.2.2 _ hmem
    rcases hc with ⟨heq, _, _, step⟩ | ⟨heq, _⟩
    · obtain ⟨hk, rfl⟩ := ZFSet.pair_injective heq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (ZFSet.pair_injective hk).2
      exact step
    · exact (bvTag_ne.symm (ZFSet.pair_injective (ZFSet.pair_injective heq).1).1).elim
  · obtain ⟨u', _, v', _, val', _, hc⟩ := hE₀_part.2.2 _ hmem
    rcases hc with ⟨heq, _⟩ | ⟨heq, _, step⟩
    · exact (bvTag_ne (ZFSet.pair_injective (ZFSet.pair_injective heq).1).1).elim
    · obtain ⟨hk, rfl⟩ := ZFSet.pair_injective heq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective (ZFSet.pair_injective hk).2
      exact step

/-- Internal closure and definability of `bvAtomicVal` (`bvEqM` and `bvMemM`) inside any
transitive `ZF` model `M` equipped with an `M`-CBA `(bSet, leB, bZero, bOne)`. -/
theorem IsZFModel.bvAtomicVal_mem_and_def {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne) :
    (∀ k : Bool × ZFSet.{u} × ZFSet.{u}, k.2.1 ∈ M → k.2.2 ∈ M →
      bvAtomicVal bSet leB bZero bOne k ∈ bSet) ∧
    (IsDef M 3 fun xs ↦ (xs 2).1 = bvEqM bSet leB bZero bOne (xs 0).1 (xs 1).1) ∧
    (IsDef M 3 fun xs ↦ (xs 2).1 = bvMemM bSet leB bZero bOne (xs 0).1 (xs 1).1) := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have hbM : bSet ∈ M := hB.1
  have hleM : leB ∈ M := hB.2.1
  have hb0M : bZero ∈ M := htr.mem_of_mem hbM hB.2.2.1
  have hb1M : bOne ∈ M := htr.mem_of_mem hbM hB.2.2.2.1
  have hdTab := isDef_isBVTable hM hbM hleM hb0M hb1M
  have hEmptyM : (∅ : ZFSet.{u}) ∈ M := hrud.empty_mem
  have hSingM : ({∅} : ZFSet.{u}) ∈ M := hrud.singleton_mem hEmptyM
  have hmemB : ∀ k : Bool × ZFSet.{u} × ZFSet.{u}, k.2.1 ∈ M → k.2.2 ∈ M →
      bvAtomicVal bSet leB bZero bOne k ∈ bSet := by
    rintro ⟨b, u, v⟩ hu hv
    let T := (insert u u.transitiveClosure) ∪ (insert v v.transitiveClosure)
    have hTM : T ∈ M := hrud.union_mem (hM.insert_transitiveClosure_mem hu).1
      (hM.insert_transitiveClosure_mem hv).1
    have hTtr : T.IsTransitive := fun a ha c hca ↦
      (ZFSet.mem_union.mp ha).elim
        (fun h1 ↦ ZFSet.mem_union.mpr (.inl ((isTransitive_insert_tc u).mem_trans hca h1)))
        (fun h2 ↦ ZFSet.mem_union.mpr (.inr ((isTransitive_insert_tc v).mem_trans hca h2)))
    obtain ⟨E, _, hTab⟩ := exists_isBVTable hM hB hTM hTtr
    have huT : u ∈ T := ZFSet.mem_union.mpr (.inl (ZFSet.mem_insert_iff.mpr (.inl rfl)))
    have hvT : v ∈ T := ZFSet.mem_union.mpr (.inr (ZFSet.mem_insert_iff.mpr (.inl rfl)))
    have htag : (if b then ({∅} : ZFSet.{u}) else ∅) = ∅ ∨
        (if b then ({∅} : ZFSet.{u}) else ∅) = {∅} := by cases b <;> simp
    obtain ⟨val, hvalB, hvalE⟩ := hTab.2.2.2.1 _ htag u huT v hvT
    exact (isBVTable_sound hM hB hTab (b, u, v) huT hvT val).mp hvalE ▸ hvalB
  have hdTag (b : Bool) (c : M) (hc : c.1 = if b then {∅} else ∅) :
      IsDef M 3 fun xs ↦ (xs 2).1 = bvAtomicVal bSet leB bZero bOne (b, (xs 0).1, (xs 1).1) :=
    IsDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro heq
        let T := (insert (xs 0).1 (xs 0).1.transitiveClosure) ∪
          (insert (xs 1).1 (xs 1).1.transitiveClosure)
        have hTM : T ∈ M := hrud.union_mem (hM.insert_transitiveClosure_mem (xs 0).2).1
          (hM.insert_transitiveClosure_mem (xs 1).2).1
        have hTtr : T.IsTransitive := fun a ha x hxa ↦
          (ZFSet.mem_union.mp ha).elim
            (fun h1 ↦ ZFSet.mem_union.mpr (.inl ((isTransitive_insert_tc _).mem_trans hxa h1)))
            (fun h2 ↦ ZFSet.mem_union.mpr (.inr ((isTransitive_insert_tc _).mem_trans hxa h2)))
        obtain ⟨E, hEM, hTab⟩ := exists_isBVTable hM hB hTM hTtr
        have huT : (xs 0).1 ∈ T :=
          ZFSet.mem_union.mpr (.inl (ZFSet.mem_insert_iff.mpr (.inl rfl)))
        have hvT : (xs 1).1 ∈ T :=
          ZFSet.mem_union.mpr (.inr (ZFSet.mem_insert_iff.mpr (.inl rfl)))
        have hmem := (isBVTable_sound hM hB hTab (b, (xs 0).1, (xs 1).1) huT hvT (xs 2).1).mpr heq
        exact ⟨⟨T, hTM⟩, ⟨E, hEM⟩, hTab, huT, hvT, by simpa [bvKey, hc] using hmem⟩
      · rintro ⟨T, E, hTab, huT, hvT, hmem⟩
        have hmem' : ZFSet.pair (bvKey b (xs 0).1 (xs 1).1) (xs 2).1 ∈ E.1 := by
          simpa [bvKey, hc] using hmem
        exact (isBVTable_sound hM hB hTab (b, (xs 0).1, (xs 1).1) huT hvT (xs 2).1).mp hmem') <|
      IsDef.ex (IsDef.ex <|
        (hdTab.relabel ![1, 0]).and <|
        (IsDef.of_mem 2 1).and <|
        (IsDef.of_mem 3 1).and ((isDef_keyMem hM c).relabel ![2, 3, 4, 0]))
  exact ⟨hmemB, hdTag true ⟨{∅}, hSingM⟩ rfl, hdTag false ⟨∅, hEmptyM⟩ rfl⟩

theorem bvEqM_mem_bSet {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    bvEqM bSet leB bZero bOne x y ∈ bSet :=
  (IsZFModel.bvAtomicVal_mem_and_def hM hB).1 (true, x, y) hx hy

theorem bvMemM_mem_bSet {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    bvMemM bSet leB bZero bOne x y ∈ bSet :=
  (IsZFModel.bvAtomicVal_mem_and_def hM hB).1 (false, x, y) hx hy

theorem isDef_bvEqM {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne) :
    IsDef M 3 fun xs ↦ (xs 2).1 = bvEqM bSet leB bZero bOne (xs 0).1 (xs 1).1 :=
  (IsZFModel.bvAtomicVal_mem_and_def hM hB).2.1

theorem isDef_bvMemM {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne) :
    IsDef M 3 fun xs ↦ (xs 2).1 = bvMemM bSet leB bZero bOne (xs 0).1 (xs 1).1 :=
  (IsZFModel.bvAtomicVal_mem_and_def hM hB).2.2

theorem sep_bvMemM_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    bSet.sep (fun b ↦ ∃ t s : ZFSet.{u}, ZFSet.pair t s ∈ y ∧ s ∈ bSet ∧
      b = bMul bSet leB bOne (bvEqM bSet leB bZero bOne x t) s) ∈ M := by
  let htr := hM.isTransitiveClass
  have hbM : bSet ∈ M := hB.1
  have hleM : leB ∈ M := hB.2.1
  have hdEq := isDef_bvEqM hM hB
  have hdMul := isDef_isBMul hM hbM hleM
  refine IsDef.sep_mem htr hM.satisfiesComprehension hbM ?_
  refine IsDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨t, s, hts, hs, hb⟩
      have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hy hts)
      have hwB := bvEqM_mem_bSet hM hB hx htM
      exact ⟨⟨t, htM⟩, ⟨s, htr.mem_of_mem hbM hs⟩, ⟨bvEqM bSet leB bZero bOne x t,
        htr.mem_of_mem hbM hwB⟩, hts, hs, rfl, (isBMul_iff hB hM hwB hs).mpr hb⟩
    · rintro ⟨t, s, w, hts, hs, hw, hm⟩
      have hw' : w.1 = bvEqM bSet leB bZero bOne x t.1 := hw
      have hwB := bvEqM_mem_bSet hM hB hx t.2
      exact ⟨t.1, s.1, hts, hs, (isBMul_iff hB hM hwB hs).mp (hw' ▸ hm)⟩) <|
    IsDef.ex (IsDef.ex (IsDef.ex <|
      (isDef_pairMem_const hM ⟨y, hy⟩ 2 1).and <|
      (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
      ((hdEq.fix ⟨x, hx⟩).relabel ![2, 0]).and <|
      (hdMul.relabel ![0, 1, 3])))

theorem sep_bvHalfEq_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {bSet leB bZero bOne : ZFSet.{u}} (hB : IsModelCBA M bSet leB bZero bOne)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    bSet.sep (fun b ↦ ∃ t s : ZFSet.{u}, ZFSet.pair t s ∈ x ∧ s ∈ bSet ∧
      b = bHimp bSet leB bZero bOne s (bvMemM bSet leB bZero bOne t y)) ∈ M := by
  let htr := hM.isTransitiveClass
  have hbM : bSet ∈ M := hB.1
  have hleM : leB ∈ M := hB.2.1
  have hb0M : bZero ∈ M := htr.mem_of_mem hbM hB.2.2.1
  have hb1M : bOne ∈ M := htr.mem_of_mem hbM hB.2.2.2.1
  have hdMem := isDef_bvMemM hM hB
  have hdHimp := isDef_isBHimp hM hbM hleM hb0M hb1M
  refine IsDef.sep_mem htr hM.satisfiesComprehension hbM ?_
  refine IsDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨t, s, hts, hs, hb⟩
      have htM : t ∈ M := pair_left_mem_of_isTransitive htr (htr.mem_of_mem hx hts)
      have hwB := bvMemM_mem_bSet hM hB htM hy
      exact ⟨⟨t, htM⟩, ⟨s, htr.mem_of_mem hbM hs⟩, ⟨bvMemM bSet leB bZero bOne t y,
        htr.mem_of_mem hbM hwB⟩, hts, hs, rfl, (isBHimp_iff hB hM hs hwB).mpr hb⟩
    · rintro ⟨t, s, w, hts, hs, hw, hh⟩
      have hw' : w.1 = bvMemM bSet leB bZero bOne t.1 y := hw
      have hwB := bvMemM_mem_bSet hM hB t.2 hy
      exact ⟨t.1, s.1, hts, hs, (isBHimp_iff hB hM hs hwB).mp (hw' ▸ hh)⟩) <|
    IsDef.ex (IsDef.ex (IsDef.ex <|
      (isDef_pairMem_const hM ⟨x, hx⟩ 2 1).and <|
      (IsDef.of_mem_const 1 ⟨bSet, hbM⟩).and <|
      (((hdMem.relabel ![2, 0, 1]).fix ⟨y, hy⟩).relabel ![0, 2]).and <|
      (hdHimp.relabel ![1, 0, 3])))

end InternalBVTruth


end Papers.arxiv_2605_26896
