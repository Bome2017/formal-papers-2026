module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Accadia, Danilo Lewański, Sergej
   Monavari, "On the combinatorics of the refined 1-leg DT/PT correspondence", arXiv:2603.29435,
   https://arxiv.org/abs/2603.29435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Int.Interval
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Foundations for Young diagrams, internal/external hooks, and contents

This module develops the basic Young diagram and hook combinatorics for
*On the combinatorics of the refined 1-leg DT/PT correspondence*, formalized in Lean with standard
axioms on top of Mathlib's `YoungDiagram` and `TauCeti`'s hook-length library.

## Main declarations

* `youngDiagramsOfSize`, `YoungDiagramOfSize`: Young diagrams of integer or natural size `d`,
  together with `Fintype` and `DecidableEq` instances and emptiness for negative sizes.
* `InternalCell`, `ExternalCell`, `internalHook`, `externalHook`, `boxHook`, `extArmSet`,
  `extLegSet`, `extArmLength`, `extLegLength`, `extHookLength`, `boxArmLength`, `boxLegLength`,
  `boxHookLength`, `boxHookType`, `intHookType`, `extHookType`: internal and external hooks,
  their arm, leg, and hook lengths, and their hook types.
* `cellContent`, `cellCocontent`, `contentSet`, `intHand`, `intFoot`, `extArmEnd`, `extLegEnd`,
  `boxHand`, `boxFoot`: content, cocontent, and extremal cells of internal and external hooks.
* `InternalHookPair`, `ExternalHookPair`: finite collections of pairs `(λ, c)` of a diagram of
  size `d` and an internal or external cell of hook length `ℓ`, for all `d, ℓ : ℤ`.

## Source correspondence

* §1.2 (`thm: Bessen_original`), §1.3: `youngDiagramsOfSize`, `InternalHookPair`,
  `ExternalHookPair`.
* §2.1.1, Figure `fig:arm leg`: `internalHook`, `externalHook`, `boxHook`, `extArmLength`,
  `extLegLength`, `extHookLength`, `cellContent`, `cellCocontent`, `contentSet`, `intHand`,
  `intFoot`, `extArmEnd`, `extLegEnd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_29435

/-! ### Partitions and Young diagrams of size `d` -/

/-- The set of Young diagrams whose number of cells equals `d : ℤ`. -/
def youngDiagramsOfSize (d : ℤ) : Set YoungDiagram :=
  {μ : YoungDiagram | (μ.card : ℤ) = d}

theorem mem_youngDiagramsOfSize_iff (d : ℤ) (μ : YoungDiagram) :
    μ ∈ youngDiagramsOfSize d ↔ (μ.card : ℤ) = d := Iff.rfl

/-- For negative `d`, there are no Young diagrams of size `d`. -/
theorem youngDiagramsOfSize_eq_empty_of_neg {d : ℤ} (hd : d < 0) :
    youngDiagramsOfSize d = ∅ := by
  ext μ; simp only [mem_youngDiagramsOfSize_iff, Set.mem_empty_iff_false, iff_false]; omega

/-- For `d : ℕ`, `youngDiagramsOfSize (d : ℤ)` is the set of Young diagrams with `d` cells. -/
theorem youngDiagramsOfSize_natCast (d : ℕ) :
    youngDiagramsOfSize (d : ℤ) = {μ : YoungDiagram | μ.card = d} := by
  ext μ; simp [mem_youngDiagramsOfSize_iff]

/-- The subtype of Young diagrams with exactly `d : ℕ` cells. -/
def YoungDiagramOfSize (d : ℕ) : Type := {μ : YoungDiagram // μ.card = d}

/-- Equivalence between `YoungDiagramOfSize d` and `Nat.Partition d`. -/
def youngDiagramOfSizeEquivPartition (d : ℕ) : YoungDiagramOfSize d ≃ Nat.Partition d :=
  YoungDiagram.equivPartition

@[simp]
theorem youngDiagramOfSizeEquivPartition_symm_val {d : ℕ} (p : Nat.Partition d) :
    ((youngDiagramOfSizeEquivPartition d).symm p).1 = YoungDiagram.ofPartition p := rfl

instance instDecidableEqYoungDiagramOfSize (d : ℕ) : DecidableEq (YoungDiagramOfSize d) :=
  fun a b ↦ decidable_of_iff (a.1.cells = b.1.cells)
    ⟨fun h ↦ Subtype.ext (YoungDiagram.ext h), fun h ↦ by cases h; rfl⟩

noncomputable instance instFintypeYoungDiagramOfSize (d : ℕ) :
    Fintype (YoungDiagramOfSize d) :=
  Fintype.ofEquiv (Nat.Partition d) (youngDiagramOfSizeEquivPartition d).symm

/-- Every `youngDiagramsOfSize d` is finite, for all `d : ℤ`. -/
theorem finite_youngDiagramsOfSize (d : ℤ) : (youngDiagramsOfSize d).Finite := by
  by_cases hd : d < 0
  · rw [youngDiagramsOfSize_eq_empty_of_neg hd]; exact Set.finite_empty
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hd)
    rw [youngDiagramsOfSize_natCast]
    refine ((Set.finite_univ : (Set.univ : Set (YoungDiagramOfSize n)).Finite).image
      Subtype.val).subset ?_
    intro μ hμ; exact ⟨⟨μ, hμ⟩, Set.mem_univ _, rfl⟩

/-! ### Internal and external cells and hooks -/

/-- A cell lying inside the Young diagram `μ`. -/
def InternalCell (μ : YoungDiagram) : Type := {c : ℕ × ℕ // c ∈ μ}

instance instDecidableEqInternalCell (μ : YoungDiagram) : DecidableEq (InternalCell μ) :=
  inferInstanceAs (DecidableEq {c : ℕ × ℕ // c ∈ μ.cells})

instance instFintypeInternalCell (μ : YoungDiagram) : Fintype (InternalCell μ) :=
  inferInstanceAs (Fintype {c : ℕ × ℕ // c ∈ μ.cells})

@[simp]
theorem card_internalCell (μ : YoungDiagram) : Fintype.card (InternalCell μ) = μ.card :=
  Fintype.card_coe μ.cells

/-- A cell in `ℕ × ℕ` lying outside the Young diagram `μ`. -/
def ExternalCell (μ : YoungDiagram) : Type := {c : ℕ × ℕ // c ∉ μ}

instance instDecidableEqExternalCell (μ : YoungDiagram) : DecidableEq (ExternalCell μ) :=
  inferInstanceAs (DecidableEq {c : ℕ × ℕ // c ∉ μ.cells})

instance instInfiniteExternalCell (μ : YoungDiagram) : Infinite (ExternalCell μ) := by
  refine Infinite.of_injective
    (fun j : ℕ ↦ (⟨(0, μ.rowLen 0 + j), by rw [YoungDiagram.mem_iff_lt_rowLen]; omega⟩ :
      ExternalCell μ)) ?_
  intro j₁ j₂ h
  have := congrArg (fun x : ExternalCell μ ↦ x.1.2) h
  dsimp only at this; omega

/-- External cells of the empty Young diagram `⊥` are in bijection with `ℕ × ℕ`. -/
def externalCellBotEquiv : ExternalCell (⊥ : YoungDiagram) ≃ ℕ × ℕ where
  toFun x := x.1
  invFun c := ⟨c, YoungDiagram.notMem_bot c⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem externalCellBotEquiv_apply (x : ExternalCell (⊥ : YoungDiagram)) :
    externalCellBotEquiv x = x.1 := rfl

@[simp]
theorem externalCellBotEquiv_symm_apply (c : ℕ × ℕ) :
    (externalCellBotEquiv.symm c).1 = c := rfl

/-- The internal hook of `c` in `μ`: the cells of `μ` weakly below or to the right of `c` in its
row or column. -/
def internalHook (μ : YoungDiagram) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun d ↦ (d.1 = c.1 ∧ c.2 ≤ d.2) ∨ (c.1 ≤ d.1 ∧ d.2 = c.2)

theorem internalHook_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    internalHook μ c =
      μ.cells.filter fun d ↦ (d.1 = c.1 ∧ c.2 ≤ d.2) ∨ (c.1 ≤ d.1 ∧ d.2 = c.2) := rfl

@[simp, grind =]
theorem mem_internalHook {μ : YoungDiagram} {c d : ℕ × ℕ} :
    d ∈ internalHook μ c ↔ d ∈ μ ∧ ((d.1 = c.1 ∧ c.2 ≤ d.2) ∨ (c.1 ≤ d.1 ∧ d.2 = c.2)) := by
  simp [internalHook]

/-- For a cell `c ∈ μ`, `internalHook μ c` agrees with `YoungDiagram.hook μ c`. -/
theorem internalHook_eq_hook_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    internalHook μ c = μ.hook c := by
  ext d; rw [mem_internalHook, YoungDiagram.mem_hook]
  constructor
  · rintro ⟨hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rcases eq_or_lt_of_le h2 with h2 | h2
      · exact Or.inl (Prod.ext h1 h2.symm)
      · exact Or.inr (Or.inl ⟨hd, h1, h2⟩)
    · rcases eq_or_lt_of_le h1 with h1 | h1
      · exact Or.inl (Prod.ext h1.symm h2)
      · exact Or.inr (Or.inr ⟨hd, h2, h1⟩)
  · rintro (rfl | ⟨hd, h1, h2⟩ | ⟨hd, h1, h2⟩)
    · exact ⟨hc, Or.inl ⟨rfl, le_rfl⟩⟩
    · exact ⟨hd, Or.inl ⟨h1, h2.le⟩⟩
    · exact ⟨hd, Or.inr ⟨h2.le, h1⟩⟩

/-- For a cell `c ∉ μ`, `internalHook μ c` is empty. -/
theorem internalHook_eq_empty_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    internalHook μ c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨i, j⟩ hd; rw [mem_internalHook] at hd
  rcases hd with ⟨hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · dsimp only at h1 h2; rw [h1] at hd; exact hc (μ.up_left_mem le_rfl h2 hd)
  · dsimp only at h1 h2; rw [h2] at hd; exact hc (μ.up_left_mem h1 le_rfl hd)

/-- The external hook of `c` with respect to `μ`: the cells outside `μ` weakly above or to the
left of `c` in its row or column. -/
def externalHook (μ : YoungDiagram) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Iic c.1 ×ˢ Finset.Iic c.2).filter fun d ↦ d ∉ μ).filter
    fun d ↦ (d.1 = c.1 ∧ d.2 ≤ c.2) ∨ (d.1 ≤ c.1 ∧ d.2 = c.2)

theorem externalHook_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    externalHook μ c =
      ((Finset.Iic c.1 ×ˢ Finset.Iic c.2).filter fun d ↦ d ∉ μ).filter
        fun d ↦ (d.1 = c.1 ∧ d.2 ≤ c.2) ∨ (d.1 ≤ c.1 ∧ d.2 = c.2) := rfl

@[simp, grind =]
theorem mem_externalHook {μ : YoungDiagram} {c d : ℕ × ℕ} :
    d ∈ externalHook μ c ↔ d ∉ μ ∧ ((d.1 = c.1 ∧ d.2 ≤ c.2) ∨ (d.1 ≤ c.1 ∧ d.2 = c.2)) := by
  simp only [externalHook, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
  constructor
  · rintro ⟨⟨_, hd⟩, h⟩; exact ⟨hd, h⟩
  · rintro ⟨hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨⟨⟨h1.le, h2⟩, hd⟩, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨⟨⟨h1, h2.le⟩, hd⟩, Or.inr ⟨h1, h2⟩⟩

/-- For a cell `c ∈ μ`, `externalHook μ c` is empty. -/
theorem externalHook_eq_empty_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    externalHook μ c = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨i, j⟩ hd; rw [mem_externalHook] at hd
  rcases hd with ⟨hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · dsimp only at h1 h2; exact hd (μ.up_left_mem h1.le h2 hc)
  · dsimp only at h1 h2; exact hd (μ.up_left_mem h1 h2.le hc)

/-- Unified hook `H_λ(□)` of a cell `c` in `μ` (internal if `c ∈ μ`, external if `c ∉ μ`). -/
def boxHook (μ : YoungDiagram) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  if c ∈ μ then internalHook μ c else externalHook μ c

theorem boxHook_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    boxHook μ c = if c ∈ μ then internalHook μ c else externalHook μ c := rfl

@[simp]
theorem boxHook_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    boxHook μ c = internalHook μ c := by simp [boxHook, hc]

@[simp]
theorem boxHook_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    boxHook μ c = externalHook μ c := by simp [boxHook, hc]

theorem mem_boxHook_self (μ : YoungDiagram) (c : ℕ × ℕ) : c ∈ boxHook μ c := by
  by_cases hc : c ∈ μ
  · rw [boxHook_of_mem hc, mem_internalHook]; exact ⟨hc, Or.inl ⟨rfl, le_rfl⟩⟩
  · rw [boxHook_of_notMem hc, mem_externalHook]; exact ⟨hc, Or.inl ⟨rfl, le_rfl⟩⟩

theorem boxHook_nonempty (μ : YoungDiagram) (c : ℕ × ℕ) : (boxHook μ c).Nonempty :=
  ⟨c, mem_boxHook_self μ c⟩

/-- The external arm of `c` with respect to `μ`: cells outside `μ` strictly to the left of `c`
in the same row. -/
def extArmSet (μ : YoungDiagram) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range c.2).map ⟨fun j' ↦ (c.1, j'), fun _ _ h ↦ (Prod.mk.inj h).2⟩).filter
    fun d ↦ d ∉ μ

/-- The external leg of `c` with respect to `μ`: cells outside `μ` strictly above `c` in the
same column. -/
def extLegSet (μ : YoungDiagram) (c : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range c.1).map ⟨fun i' ↦ (i', c.2), fun _ _ h ↦ (Prod.mk.inj h).1⟩).filter
    fun d ↦ d ∉ μ

@[simp, grind =]
theorem mem_extArmSet {μ : YoungDiagram} {c d : ℕ × ℕ} :
    d ∈ extArmSet μ c ↔ d ∉ μ ∧ d.1 = c.1 ∧ d.2 < c.2 := by
  rcases d with ⟨i, j⟩
  simp only [extArmSet, Finset.mem_filter, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨⟨j', hj', heq⟩, hd⟩
    have heq' : (c.1, j') = (i, j) := heq
    rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
    exact ⟨hd, rfl, hj'⟩
  · rintro ⟨hd, rfl, hj⟩; exact ⟨⟨j, hj, rfl⟩, hd⟩

@[simp, grind =]
theorem mem_extLegSet {μ : YoungDiagram} {c d : ℕ × ℕ} :
    d ∈ extLegSet μ c ↔ d ∉ μ ∧ d.2 = c.2 ∧ d.1 < c.1 := by
  rcases d with ⟨i, j⟩
  simp only [extLegSet, Finset.mem_filter, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨⟨i', hi', heq⟩, hd⟩
    have heq' : (i', c.2) = (i, j) := heq
    rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
    exact ⟨hd, rfl, hi'⟩
  · rintro ⟨hd, rfl, hi⟩; exact ⟨⟨i, hi, rfl⟩, hd⟩

theorem notMem_extArmSet_self (μ : YoungDiagram) (c : ℕ × ℕ) : c ∉ extArmSet μ c := by simp
theorem notMem_extLegSet_self (μ : YoungDiagram) (c : ℕ × ℕ) : c ∉ extLegSet μ c := by simp

theorem disjoint_extArmSet_extLegSet (μ : YoungDiagram) (c : ℕ × ℕ) :
    Disjoint (extArmSet μ c) (extLegSet μ c) := by
  rw [Finset.disjoint_left]; intro d h1 h2
  rw [mem_extArmSet] at h1; rw [mem_extLegSet] at h2; omega

theorem externalHook_eq_insert_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    externalHook μ c = insert c (extArmSet μ c ∪ extLegSet μ c) := by
  ext d; simp only [mem_externalHook, Finset.mem_insert, Finset.mem_union, mem_extArmSet,
    mem_extLegSet]
  constructor
  · rintro ⟨hd, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rcases eq_or_lt_of_le h2 with h2 | h2
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Or.inl ⟨hd, h1, h2⟩)
    · rcases eq_or_lt_of_le h1 with h1 | h1
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Or.inr ⟨hd, h2, h1⟩)
  · rintro (rfl | ⟨hd, h1, h2⟩ | ⟨hd, h1, h2⟩)
    · exact ⟨hc, Or.inl ⟨rfl, le_rfl⟩⟩
    · exact ⟨hd, Or.inl ⟨h1, h2.le⟩⟩
    · exact ⟨hd, Or.inr ⟨h2.le, h1⟩⟩

/-- External arm length of `c` with respect to `μ`. -/
def extArmLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := (extArmSet μ c).card

/-- External leg length of `c` with respect to `μ`. -/
def extLegLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := (extLegSet μ c).card

/-- External hook length of `c` with respect to `μ`: `extArmLength μ c + extLegLength μ c + 1`. -/
def extHookLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ := extArmLength μ c + extLegLength μ c + 1

theorem extArmLength_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    extArmLength μ c = (extArmSet μ c).card := rfl

theorem extLegLength_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    extLegLength μ c = (extLegSet μ c).card := rfl

theorem extHookLength_def (μ : YoungDiagram) (c : ℕ × ℕ) :
    extHookLength μ c = extArmLength μ c + extLegLength μ c + 1 := rfl

theorem extHookLength_pos (μ : YoungDiagram) (c : ℕ × ℕ) : 0 < extHookLength μ c :=
  Nat.succ_pos _

private theorem rowLen_le_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    μ.rowLen c.1 ≤ c.2 := by rw [YoungDiagram.mem_iff_lt_rowLen, not_lt] at hc; exact hc

private theorem colLen_le_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    μ.colLen c.2 ≤ c.1 := by rw [YoungDiagram.mem_iff_lt_colLen, not_lt] at hc; exact hc

/-- Closed formula for external arm length: `c.2 - μ.rowLen c.1`. -/
@[simp, grind =]
theorem extArmLength_eq (μ : YoungDiagram) (c : ℕ × ℕ) :
    extArmLength μ c = c.2 - μ.rowLen c.1 := by
  have himg : extArmSet μ c = (Finset.Ico (μ.rowLen c.1) c.2).image (fun j' ↦ (c.1, j')) := by
    ext ⟨i, j⟩
    simp only [mem_extArmSet, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq,
      YoungDiagram.mem_iff_lt_rowLen, not_lt]
    exact ⟨fun ⟨hj, rfl, h2⟩ ↦ ⟨j, ⟨hj, h2⟩, rfl, rfl⟩,
      fun ⟨j', ⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h4 ▸ h3 ▸ h1, h3.symm, h4 ▸ h2⟩⟩
  rw [extArmLength_def, himg,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Ico]

/-- Closed formula for external leg length: `c.1 - μ.colLen c.2`. -/
@[simp, grind =]
theorem extLegLength_eq (μ : YoungDiagram) (c : ℕ × ℕ) :
    extLegLength μ c = c.1 - μ.colLen c.2 := by
  have himg : extLegSet μ c = (Finset.Ico (μ.colLen c.2) c.1).image (fun i' ↦ (i', c.2)) := by
    ext ⟨i, j⟩
    simp only [mem_extLegSet, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq,
      YoungDiagram.mem_iff_lt_colLen, not_lt]
    exact ⟨fun ⟨hi, rfl, h2⟩ ↦ ⟨i, ⟨hi, h2⟩, rfl, rfl⟩,
      fun ⟨i', ⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h3 ▸ h4 ▸ h1, h4.symm, h3 ▸ h2⟩⟩
  rw [extLegLength_def, himg,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Nat.card_Ico]

/-- For an external cell `c ∉ μ`, the cardinality of `externalHook μ c` is `extHookLength μ c`. -/
@[simp]
theorem card_externalHook_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    (externalHook μ c).card = extHookLength μ c := by
  have hmem : c ∉ extArmSet μ c ∪ extLegSet μ c :=
    Finset.notMem_union.mpr ⟨notMem_extArmSet_self μ c, notMem_extLegSet_self μ c⟩
  rw [externalHook_eq_insert_of_notMem hc, Finset.card_insert_of_notMem hmem,
    Finset.card_union_of_disjoint (disjoint_extArmSet_extLegSet μ c),
    ← extArmLength_def, ← extLegLength_def, extHookLength_def]

/-- Unified arm length of a cell `c` with respect to `μ`. -/
def boxArmLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  if c ∈ μ then μ.armLength c else extArmLength μ c

/-- Unified leg length of a cell `c` with respect to `μ`. -/
def boxLegLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  if c ∈ μ then μ.legLength c else extLegLength μ c

/-- Unified hook length of a cell `c` with respect to `μ`. -/
def boxHookLength (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  boxArmLength μ c + boxLegLength μ c + 1

/-- Unified hook type `(a_λ(□), ℓ_λ(□))` of a cell `c` with respect to `μ`. -/
def boxHookType (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ × ℕ :=
  (boxArmLength μ c, boxLegLength μ c)

@[simp]
theorem boxArmLength_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    boxArmLength μ c = μ.armLength c := by simp [boxArmLength, hc]

@[simp]
theorem boxArmLength_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    boxArmLength μ c = extArmLength μ c := by simp [boxArmLength, hc]

@[simp]
theorem boxLegLength_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    boxLegLength μ c = μ.legLength c := by simp [boxLegLength, hc]

@[simp]
theorem boxLegLength_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    boxLegLength μ c = extLegLength μ c := by simp [boxLegLength, hc]

@[simp]
theorem boxHookLength_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    boxHookLength μ c = μ.hookLength c := by simp [boxHookLength, hc, YoungDiagram.hookLength_def]

@[simp]
theorem boxHookLength_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    boxHookLength μ c = extHookLength μ c := by simp [boxHookLength, hc, extHookLength_def]

theorem boxHookLength_pos (μ : YoungDiagram) (c : ℕ × ℕ) : 0 < boxHookLength μ c :=
  Nat.succ_pos _

@[simp]
theorem card_boxHook (μ : YoungDiagram) (c : ℕ × ℕ) :
    (boxHook μ c).card = boxHookLength μ c := by
  by_cases hc : c ∈ μ
  · rw [boxHook_of_mem hc, internalHook_eq_hook_of_mem hc, YoungDiagram.card_hook,
      boxHookLength_of_mem hc]
  · rw [boxHook_of_notMem hc, card_externalHook_of_notMem hc, boxHookLength_of_notMem hc]

/-- Hook type `(a_λ(□), ℓ_λ(□))` of an internal cell. -/
def intHookType (μ : YoungDiagram) (x : InternalCell μ) : ℕ × ℕ :=
  (μ.armLength x.1, μ.legLength x.1)

/-- Hook type `(a_λ(□), ℓ_λ(□))` of an external cell. -/
def extHookType (μ : YoungDiagram) (x : ExternalCell μ) : ℕ × ℕ :=
  (extArmLength μ x.1, extLegLength μ x.1)

theorem boxHookType_of_mem {μ : YoungDiagram} (x : InternalCell μ) :
    boxHookType μ x.1 = intHookType μ x := by simp [boxHookType, intHookType, x.2]

theorem boxHookType_of_notMem {μ : YoungDiagram} (x : ExternalCell μ) :
    boxHookType μ x.1 = extHookType μ x := by simp [boxHookType, extHookType, x.2]

@[simp]
theorem extHookType_bot (x : ExternalCell (⊥ : YoungDiagram)) :
    extHookType (⊥ : YoungDiagram) x = (x.1.2, x.1.1) := by
  simp [extHookType, YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot]

/-- Verification of the concrete internal hook example on `λ = (8, 4, 3, 2, 2)` at cell `(1, 1)`.
-/
theorem example_arm_leg_hook_84322 :
    let lam : YoungDiagram := YoungDiagram.ofRowLens [8, 4, 3, 2, 2] (by decide)
    (1, 1) ∈ lam ∧ lam.armLength (1, 1) = 2 ∧ lam.legLength (1, 1) = 3 ∧
      lam.hookLength (1, 1) = 6 := by
  intro lam
  have hmem : (1, 1) ∈ lam := by rw [YoungDiagram.mem_ofRowLens]; exact ⟨by decide, by decide⟩
  have hrow1 : lam.rowLen 1 = 4 := by
    simpa [lam] using YoungDiagram.rowLen_ofRowLens (w := [8, 4, 3, 2, 2])
      (hw := by decide) ⟨1, by decide⟩
  have hcol1 : lam.colLen 1 = 5 := by
    rw [YoungDiagram.colLen, Nat.find_eq_iff]
    refine ⟨by simp [lam, YoungDiagram.mem_ofRowLens], fun n hn ↦ ?_⟩
    simp only [YoungDiagram.mem_cells, not_not, lam, YoungDiagram.mem_ofRowLens]
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine ⟨hmem, ?_, ?_, ?_⟩
  · simp [YoungDiagram.armLength_def, hrow1]
  · simp [YoungDiagram.legLength_def, hcol1]
  · simp [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
      hrow1, hcol1]

/-! ### Content, cocontent, hands, and feet -/

/-- The content of a cell `(i, j)`, defined as `j - i : ℤ`. -/
def cellContent (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) - (c.1 : ℤ)

theorem cellContent_def (c : ℕ × ℕ) : cellContent c = (c.2 : ℤ) - (c.1 : ℤ) := rfl

@[simp, grind =]
theorem cellContent_mk (i j : ℕ) : cellContent (i, j) = (j : ℤ) - (i : ℤ) := rfl

theorem cellContent_eq_youngDiagram (c : ℕ × ℕ) :
    cellContent c = YoungDiagram.cellContent c := by
  rw [cellContent_def, YoungDiagram.cellContent_def]

/-- The cocontent of a cell `(i, j)`, defined as `j + i : ℤ`. -/
def cellCocontent (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) + (c.1 : ℤ)

theorem cellCocontent_def (c : ℕ × ℕ) : cellCocontent c = (c.2 : ℤ) + (c.1 : ℤ) := rfl

@[simp, grind =]
theorem cellCocontent_mk (i j : ℕ) : cellCocontent (i, j) = (j : ℤ) + (i : ℤ) := rfl

/-- The set of contents of a finite set of cells. -/
def contentSet (s : Finset (ℕ × ℕ)) : Finset ℤ := s.image cellContent

theorem contentSet_def (s : Finset (ℕ × ℕ)) : contentSet s = s.image cellContent := rfl

@[simp, grind =]
theorem mem_contentSet {s : Finset (ℕ × ℕ)} {k : ℤ} :
    k ∈ contentSet s ↔ ∃ c ∈ s, cellContent c = k := Finset.mem_image

/-- The hand of an internal hook at `c` in `μ`: the rightmost cell in row `c.1` of `μ`. -/
def intHand (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ × ℕ := (c.1, μ.rowLen c.1 - 1)

/-- The foot of an internal hook at `c` in `μ`: the lowest cell in column `c.2` of `μ`. -/
def intFoot (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ × ℕ := (μ.colLen c.2 - 1, c.2)

theorem intHand_mem_internalHook {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    intHand μ c ∈ internalHook μ c := by
  have hrow : c.2 < μ.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp hc
  rw [mem_internalHook, intHand]
  exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega), Or.inl ⟨rfl, by omega⟩⟩

theorem intFoot_mem_internalHook {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    intFoot μ c ∈ internalHook μ c := by
  have hcol : c.1 < μ.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
  rw [mem_internalHook, intFoot]
  exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega), Or.inr ⟨by omega, rfl⟩⟩

/-- The content set of an internal hook is the closed integer interval from the content of its
foot to the content of its hand. -/
theorem contentSet_internalHook {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    contentSet (internalHook μ c) =
      Finset.Icc (cellContent (intFoot μ c)) (cellContent (intHand μ c)) := by
  have hrow : c.2 < μ.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have hcol : c.1 < μ.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
  ext k; simp only [mem_contentSet, mem_internalHook, Finset.mem_Icc, intHand, intFoot,
    cellContent_mk]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hmem, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, hk⟩
    · dsimp only at h1 h2; rw [h1] at hmem
      have hj : j < μ.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [cellContent_mk] at hk; omega
    · dsimp only at h1 h2; rw [h2] at hmem
      have hi : i < μ.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hmem
      rw [cellContent_mk] at hk; omega
  · intro hk; rcases le_or_gt ((c.2 : ℤ) - (c.1 : ℤ)) k with hle | hlt
    · have hj : c.2 ≤ (k + c.1).toNat := by omega
      have hmem : (c.1, (k + c.1).toNat) ∈ μ := by rw [YoungDiagram.mem_iff_lt_rowLen]; omega
      refine ⟨(c.1, (k + c.1).toNat), ⟨hmem, Or.inl ⟨rfl, hj⟩⟩, ?_⟩
      rw [cellContent_mk]; omega
    · have hi : c.1 ≤ (c.2 - k).toNat := by omega
      have hmem : ((c.2 - k).toNat, c.2) ∈ μ := by rw [YoungDiagram.mem_iff_lt_colLen]; omega
      refine ⟨((c.2 - k).toNat, c.2), ⟨hmem, Or.inr ⟨hi, rfl⟩⟩, ?_⟩
      rw [cellContent_mk]; omega

theorem cellContent_intHand_sub_intFoot {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    cellContent (intHand μ c) - cellContent (intFoot μ c) + 1 = (μ.hookLength c : ℤ) := by
  have hrow : c.2 < μ.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp hc
  have hcol : c.1 < μ.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
  simp only [intHand, intFoot, cellContent_mk, YoungDiagram.hookLength_def,
    YoungDiagram.armLength_def, YoungDiagram.legLength_def]; omega

/-- The lower-left extremal cell `(c.1, μ.rowLen c.1)` at the end of the external arm of `c`
(minimum content cell of `externalHook μ c`, i.e., its foot). -/
def extArmEnd (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ × ℕ := (c.1, μ.rowLen c.1)

/-- The upper-right extremal cell `(μ.colLen c.2, c.2)` at the end of the external leg of `c`
(maximum content cell of `externalHook μ c`, i.e., its hand). -/
def extLegEnd (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ × ℕ := (μ.colLen c.2, c.2)

theorem extArmEnd_mem_externalHook {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    extArmEnd μ c ∈ externalHook μ c := by
  have hrow : μ.rowLen c.1 ≤ c.2 := rowLen_le_of_notMem hc
  rw [mem_externalHook, extArmEnd]
  exact ⟨by rw [YoungDiagram.mem_iff_lt_rowLen]; exact lt_irrefl _, Or.inl ⟨rfl, hrow⟩⟩

theorem extLegEnd_mem_externalHook {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    extLegEnd μ c ∈ externalHook μ c := by
  have hcol : μ.colLen c.2 ≤ c.1 := colLen_le_of_notMem hc
  rw [mem_externalHook, extLegEnd]
  exact ⟨by rw [YoungDiagram.mem_iff_lt_colLen]; exact lt_irrefl _, Or.inr ⟨hcol, rfl⟩⟩

/-- The content set of an external hook is the closed integer interval from the content of
`extArmEnd μ c` (minimum content) to the content of `extLegEnd μ c` (maximum content). -/
theorem contentSet_externalHook {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    contentSet (externalHook μ c) =
      Finset.Icc (cellContent (extArmEnd μ c)) (cellContent (extLegEnd μ c)) := by
  have hrow : μ.rowLen c.1 ≤ c.2 := rowLen_le_of_notMem hc
  have hcol : μ.colLen c.2 ≤ c.1 := colLen_le_of_notMem hc
  ext k; simp only [mem_contentSet, mem_externalHook, Finset.mem_Icc, extArmEnd, extLegEnd,
    cellContent_mk]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hmem, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, hk⟩
    · dsimp only at h1 h2; rw [h1, YoungDiagram.mem_iff_lt_rowLen, not_lt] at hmem
      rw [cellContent_mk] at hk; omega
    · dsimp only at h1 h2; rw [h2, YoungDiagram.mem_iff_lt_colLen, not_lt] at hmem
      rw [cellContent_mk] at hk; omega
  · intro hk; rcases le_or_gt k ((c.2 : ℤ) - (c.1 : ℤ)) with hle | hlt
    · have hj : (k + c.1).toNat ≤ c.2 := by omega
      have hmem : (c.1, (k + c.1).toNat) ∉ μ := by
        rw [YoungDiagram.mem_iff_lt_rowLen, not_lt]; omega
      refine ⟨(c.1, (k + c.1).toNat), ⟨hmem, Or.inl ⟨rfl, hj⟩⟩, ?_⟩
      rw [cellContent_mk]; omega
    · have hi : (c.2 - k).toNat ≤ c.1 := by omega
      have hmem : ((c.2 - k).toNat, c.2) ∉ μ := by
        rw [YoungDiagram.mem_iff_lt_colLen, not_lt]; omega
      refine ⟨((c.2 - k).toNat, c.2), ⟨hmem, Or.inr ⟨hi, rfl⟩⟩, ?_⟩
      rw [cellContent_mk]; omega

theorem cellContent_extLegEnd_sub_extArmEnd {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    cellContent (extLegEnd μ c) - cellContent (extArmEnd μ c) + 1 = (extHookLength μ c : ℤ) := by
  have hrow : μ.rowLen c.1 ≤ c.2 := rowLen_le_of_notMem hc
  have hcol : μ.colLen c.2 ≤ c.1 := colLen_le_of_notMem hc
  simp only [extArmEnd, extLegEnd, cellContent_mk, extHookLength_def, extArmLength_eq,
    extLegLength_eq]; omega

/-- Unified hand (maximum-content extremal cell) of the hook of `c` with respect to `μ`. -/
def boxHand (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ × ℕ :=
  if c ∈ μ then intHand μ c else extLegEnd μ c

/-- Unified foot (minimum-content extremal cell) of the hook of `c` with respect to `μ`. -/
def boxFoot (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ × ℕ :=
  if c ∈ μ then intFoot μ c else extArmEnd μ c

@[simp]
theorem boxHand_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    boxHand μ c = intHand μ c := by simp [boxHand, hc]

@[simp]
theorem boxHand_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    boxHand μ c = extLegEnd μ c := by simp [boxHand, hc]

@[simp]
theorem boxFoot_of_mem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ μ) :
    boxFoot μ c = intFoot μ c := by simp [boxFoot, hc]

@[simp]
theorem boxFoot_of_notMem {μ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ μ) :
    boxFoot μ c = extArmEnd μ c := by simp [boxFoot, hc]

theorem contentSet_boxHook (μ : YoungDiagram) (c : ℕ × ℕ) :
    contentSet (boxHook μ c) =
      Finset.Icc (cellContent (boxFoot μ c)) (cellContent (boxHand μ c)) := by
  by_cases hc : c ∈ μ <;> simp [hc, contentSet_internalHook, contentSet_externalHook]

theorem cellContent_boxHand_sub_boxFoot (μ : YoungDiagram) (c : ℕ × ℕ) :
    cellContent (boxHand μ c) - cellContent (boxFoot μ c) + 1 = (boxHookLength μ c : ℤ) := by
  by_cases hc : c ∈ μ <;>
    simp [hc, cellContent_intHand_sub_intFoot, cellContent_extLegEnd_sub_extArmEnd]

/-! ### Pairs of partitions and hooks `S_{d, ℓ}` and `S'_{d, ℓ}` -/

/-- The collection `S_{d, ℓ}` of pairs `(λ, c)` where `λ` is a Young diagram of size `d` and
`c ∈ λ` is an internal cell of hook length `ℓ`. -/
def InternalHookPair (d ℓ : ℤ) : Type :=
  {p : YoungDiagram × (ℕ × ℕ) //
    (p.1.card : ℤ) = d ∧ p.2 ∈ p.1 ∧ (p.1.hookLength p.2 : ℤ) = ℓ}

/-- The collection `S'_{d, ℓ}` of pairs `(λ, c)` where `λ` is a Young diagram of size `d` and
`c ∉ λ` is an external cell of external hook length `ℓ`. -/
def ExternalHookPair (d ℓ : ℤ) : Type :=
  {p : YoungDiagram × (ℕ × ℕ) //
    (p.1.card : ℤ) = d ∧ p.2 ∉ p.1 ∧ (extHookLength p.1 p.2 : ℤ) = ℓ}

instance instDecidableEqInternalHookPair (d ℓ : ℤ) : DecidableEq (InternalHookPair d ℓ) :=
  fun a b ↦ decidable_of_iff (a.1.1.cells = b.1.1.cells ∧ a.1.2 = b.1.2)
    ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext (YoungDiagram.ext h1) h2),
      fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩

instance instDecidableEqExternalHookPair (d ℓ : ℤ) : DecidableEq (ExternalHookPair d ℓ) :=
  fun a b ↦ decidable_of_iff (a.1.1.cells = b.1.1.cells ∧ a.1.2 = b.1.2)
    ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext (Prod.ext (YoungDiagram.ext h1) h2),
      fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩

theorem isEmpty_internalHookPair_of_neg {d ℓ : ℤ} (hd : d < 0) :
    IsEmpty (InternalHookPair d ℓ) := ⟨fun p ↦ by have := p.2.1; omega⟩

theorem isEmpty_externalHookPair_of_neg {d ℓ : ℤ} (hd : d < 0) :
    IsEmpty (ExternalHookPair d ℓ) := ⟨fun p ↦ by have := p.2.1; omega⟩

theorem isEmpty_internalHookPair_of_nonpos {d ℓ : ℤ} (hℓ : ℓ ≤ 0) :
    IsEmpty (InternalHookPair d ℓ) :=
  ⟨fun p ↦ by have := p.2.2.2; have := YoungDiagram.hookLength_pos p.1.1 p.1.2; omega⟩

theorem isEmpty_externalHookPair_of_nonpos {d ℓ : ℤ} (hℓ : ℓ ≤ 0) :
    IsEmpty (ExternalHookPair d ℓ) :=
  ⟨fun p ↦ by have := p.2.2.2; have := extHookLength_pos p.1.1 p.1.2; omega⟩

theorem isEmpty_internalHookPair_of_lt {d ℓ : ℤ} (h : d < ℓ) :
    IsEmpty (InternalHookPair d ℓ) :=
  ⟨fun p ↦ by
    have h1 := p.2.1; have h2 := p.2.2.2
    have hle := YoungDiagram.hookLength_le_card p.2.2.1; omega⟩

private theorem rowLen_zero_le_card (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  have hsub : {0} ×ˢ Finset.range (μ.rowLen 0) ⊆ μ.cells := by
    rintro ⟨i, j⟩ hc; rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hc
    dsimp only at hc; rw [YoungDiagram.mem_cells, hc.1, YoungDiagram.mem_iff_lt_rowLen]; exact hc.2
  simpa using Finset.card_le_card hsub

private theorem colLen_zero_le_card (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  simpa [YoungDiagram.card_transpose] using rowLen_zero_le_card μ.transpose

instance instFiniteInternalHookPair (d ℓ : ℤ) : Finite (InternalHookPair d ℓ) := by
  by_cases hd : d < 0
  · exact @Fintype.finite _ (@Fintype.ofIsEmpty _ (isEmpty_internalHookPair_of_neg hd))
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hd)
    refine Finite.of_injective (β := YoungDiagramOfSize n × Fin n × Fin n)
      (fun p : InternalHookPair (n : ℤ) ℓ ↦
        ((⟨p.1.1, by have := p.2.1; omega⟩ : YoungDiagramOfSize n),
          (⟨p.1.2.1, Nat.lt_of_lt_of_le (YoungDiagram.lt_colLen_zero_of_mem p.2.2.1)
            ((colLen_zero_le_card p.1.1).trans_eq (by have := p.2.1; omega))⟩ : Fin n),
          (⟨p.1.2.2, Nat.lt_of_lt_of_le
            ((YoungDiagram.mem_iff_lt_rowLen.mp p.2.2.1).trans_le
              (p.1.1.rowLen_anti 0 p.1.2.1 (Nat.zero_le _)))
            ((rowLen_zero_le_card p.1.1).trans_eq (by have := p.2.1; omega))⟩ : Fin n))) ?_
    intro p q h; apply Subtype.ext; ext1
    · exact congrArg (fun x ↦ x.1.1) h
    · exact Prod.ext (congrArg (fun x ↦ x.2.1.1) h) (congrArg (fun x ↦ x.2.2.1) h)

instance instFiniteExternalHookPair (d ℓ : ℤ) : Finite (ExternalHookPair d ℓ) := by
  by_cases hd : d < 0
  · exact @Fintype.finite _ (@Fintype.ofIsEmpty _ (isEmpty_externalHookPair_of_neg hd))
  by_cases hℓ : ℓ ≤ 0
  · exact @Fintype.finite _ (@Fintype.ofIsEmpty _ (isEmpty_externalHookPair_of_nonpos hℓ))
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hd)
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp (by omega : ¬ℓ < 0))
  refine Finite.of_injective (β := YoungDiagramOfSize n × Fin (n + k) × Fin (n + k))
    (fun p : ExternalHookPair (n : ℤ) (k : ℤ) ↦
      ((⟨p.1.1, by have := p.2.1; omega⟩ : YoungDiagramOfSize n),
        (⟨p.1.2.1, ?_⟩ : Fin (n + k)), (⟨p.1.2.2, ?_⟩ : Fin (n + k)))) ?_
  · have hcard : p.1.1.card = n := by have := p.2.1; omega
    have hhl : extHookLength p.1.1 p.1.2 = k := by have := p.2.2.2; omega
    have hcol : p.1.1.colLen p.1.2.2 ≤ n :=
      (p.1.1.colLen_anti 0 p.1.2.2 (Nat.zero_le _)).trans
        ((colLen_zero_le_card p.1.1).trans_eq hcard)
    have hleg : p.1.2.1 - p.1.1.colLen p.1.2.2 < k := by
      have : extLegLength p.1.1 p.1.2 < extHookLength p.1.1 p.1.2 := by
        rw [extHookLength_def]; omega
      simpa [extLegLength_eq, hhl] using this
    omega
  · have hcard : p.1.1.card = n := by have := p.2.1; omega
    have hhl : extHookLength p.1.1 p.1.2 = k := by have := p.2.2.2; omega
    have hrow : p.1.1.rowLen p.1.2.1 ≤ n :=
      (p.1.1.rowLen_anti 0 p.1.2.1 (Nat.zero_le _)).trans
        ((rowLen_zero_le_card p.1.1).trans_eq hcard)
    have harm : p.1.2.2 - p.1.1.rowLen p.1.2.1 < k := by
      have : extArmLength p.1.1 p.1.2 < extHookLength p.1.1 p.1.2 := by
        rw [extHookLength_def]; omega
      simpa [extArmLength_eq, hhl] using this
    omega
  · intro p q h; apply Subtype.ext; ext1
    · exact congrArg (fun x ↦ x.1.1) h
    · exact Prod.ext (congrArg (fun x ↦ x.2.1.1) h) (congrArg (fun x ↦ x.2.2.1) h)

noncomputable instance instFintypeInternalHookPair (d ℓ : ℤ) : Fintype (InternalHookPair d ℓ) :=
  Fintype.ofFinite _

noncomputable instance instFintypeExternalHookPair (d ℓ : ℤ) : Fintype (ExternalHookPair d ℓ) :=
  Fintype.ofFinite _

end Papers.arxiv_2603_29435
