module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia Lambropoulou, Lucrezia Beatrice
   Lorenzi, "On pure braids and bonded braids", arXiv:2609.35340 (v1),
   https://arxiv.org/abs/2609.35340. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2609_35340.PureBraid
public import Papers.arxiv_2609_35340.TightSingular

/-!
# Sections 3.1–3.2 and Bond Threading: The Bonded Braid Monoid

This module formalizes Sections 3.1–3.2 and the bond-threading formulas of Section 3.3 of
Sofia Lambropoulou and Lucrezia Beatrice Lorenzi, *On pure braids and bonded braids*
(`arXiv:2609.35340v1`), under standard Lean axioms over `PresentedMonoid` and
`TauCeti.BraidGroup` (`0`-indexed strands `Fin n`, crossings `Fin (n - 1)`):

1. **Generic bond indexing and vertex/underpass constructors** (`BondIndex`, `BondIndex.overpass`,
   `BondIndex.underpass`, `BondIndex.tight`, `BondIndex.ofList`, `BondIndex.insertUnderpass`,
   `BondIndex.leftInner`, `BondIndex.slideLeftOver`, `BondIndex.slideLeftUnder`,
   `BondIndex.rightInner`, `BondIndex.slideRightOver`, `BondIndex.slideRightUnder`,
   `BondIndex.swapMid`): bonds $b_{ij}^{\mathcal{I}}$ joining strands $i < j$ with intermediate
   underpass set $\mathcal{I} \subseteq (i, j)$, together with canonical constructors for uniform
   overpasses, uniform underpasses, elementary tight bonds, sorted lists, and vertex/crossing
   slides.
2. **Defining presentation of the bonded braid monoid** (`BondedBraidGen`, `BondedBraidRel`,
   `BondedBraidMonoid`, `bondedSigma`, `bondedSigmaInv`, `bondedGen`, `overpassBond`, `elemBond`,
   `bondedBraidLift`, `bondedBraidHom_ext`, `ofBraidToBonded`): the full topological defining
   presentation of $BB_n$ with universal lift and canonical homomorphism from `BraidGroup n`.
3. **Right and left threading and overpass generation** (`rightThreadBraid`, `leftThreadBraid`,
   `bondedGen_ofList_eq_rightThread`, `bondedGen_eq_rightThread`, `bondedGen_ofList_eq_leftThread`,
   `bondedGen_eq_leftThread`, `closure_bondedSigma_overpassBond_eq_top`): expressing every generic
   bond as a right-pure or left-pure braid conjugate of a uniform overpass bond $b_{ij}$, and
   proving that $\sigma_k^{\pm 1}$ and uniform overpass bonds generate $BB_n$.

## Main declarations

- `BondIndex`, `BondIndex.overpass`, `BondIndex.underpass`, `BondIndex.tight`, `BondIndex.ofList`,
  `BondIndex.insertUnderpass`, `BondIndex.leftInner`, `BondIndex.slideLeftOver`,
  `BondIndex.slideLeftUnder`, `BondIndex.rightInner`, `BondIndex.slideRightOver`,
  `BondIndex.slideRightUnder`, `BondIndex.swapMid`.
- `BondedBraidGen`, `BondedBraidRel`, `BondedBraidMonoid`, `bondedSigma`, `bondedSigmaInv`,
  `bondedGen`, `overpassBond`, `elemBond`, `bondedBraidLift`, `bondedBraidHom_ext`,
  `ofBraidToBonded`.
- `rightThreadBraid`, `leftThreadBraid`, `bondedGen_ofList_eq_rightThread`,
  `bondedGen_eq_rightThread`, `bondedGen_ofList_eq_leftThread`, `bondedGen_eq_leftThread`,
  `closure_bondedSigma_overpassBond_eq_top`.

## Source correspondence (`newmain.tex`)

- `\label{definitionbondedbraid}`, `\label{BB}`: `BondIndex`, `BondedBraidGen`, `BondedBraidRel`,
  `BondedBraidMonoid`, `bondedBraidLift`, `ofBraidToBonded`.
- `\label{oversuff}`, `\label{undertooverleft}`:
  `rightThreadBraid`, `leftThreadBraid`, `bondedGen_ofList_eq_rightThread`,
  `bondedGen_eq_rightThread`, `bondedGen_ofList_eq_leftThread`, `bondedGen_eq_leftThread`,
  `closure_bondedSigma_overpassBond_eq_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35340

open TauCeti TauCeti.BraidGroup

/-! ### 1. Generic Bond Indexing -/

section BondIndexing

/-- Index `(i, j, underpasses)` of a horizontal bond on `n` strands joining strands `i < j` and
passing under each intermediate strand in `underpasses ⊆ (i, j)` (and over all remaining strands in
`(i, j)`). -/
@[ext]
structure BondIndex (n : ℕ) where
  /-- Left node strand index. -/
  i : Fin n
  /-- Right node strand index. -/
  j : Fin n
  /-- Strict ordering `i < j` of the two bonded strands. -/
  hij : i < j
  /-- Set of intermediate strands underpassed by the bond. -/
  underpasses : Finset (Fin n)
  /-- Every underpassed strand lies strictly between `i` and `j`. -/
  underpasses_mem : ∀ l ∈ underpasses, i < l ∧ l < j
  deriving DecidableEq

/-- Uniform overpassing bond index joining `i < j` with no underpasses (`underpasses = ∅`). -/
def BondIndex.overpass {n : ℕ} (i j : Fin n) (hij : i < j) : BondIndex n where
  i := i
  j := j
  hij := hij
  underpasses := ∅
  underpasses_mem := by simp

/-- Defining formula for `BondIndex.overpass`. -/
theorem BondIndex.overpass_def {n : ℕ} (i j : Fin n) (hij : i < j) :
    BondIndex.overpass i j hij = ⟨i, j, hij, ∅, by simp⟩ :=
  (rfl)

/-- Left endpoint of `BondIndex.overpass`. -/
@[simp, grind =]
theorem BondIndex.overpass_i {n : ℕ} (i j : Fin n) (hij : i < j) :
    (BondIndex.overpass i j hij).i = i := (rfl)

/-- Right endpoint of `BondIndex.overpass`. -/
@[simp, grind =]
theorem BondIndex.overpass_j {n : ℕ} (i j : Fin n) (hij : i < j) :
    (BondIndex.overpass i j hij).j = j := (rfl)

/-- Underpass set of `BondIndex.overpass`. -/
@[simp, grind =]
theorem BondIndex.overpass_underpasses {n : ℕ} (i j : Fin n) (hij : i < j) :
    (BondIndex.overpass i j hij).underpasses = ∅ := (rfl)

/-- Uniform underpassing bond index joining `i < j` and passing under every intermediate strand in
`Finset.Ioo i j`. -/
def BondIndex.underpass {n : ℕ} (i j : Fin n) (hij : i < j) : BondIndex n where
  i := i
  j := j
  hij := hij
  underpasses := Finset.Ioo i j
  underpasses_mem := by
    intro _ hl
    exact Finset.mem_Ioo.mp hl

/-- Defining formula for `BondIndex.underpass`. -/
theorem BondIndex.underpass_def {n : ℕ} (i j : Fin n) (hij : i < j) :
    BondIndex.underpass i j hij =
      ⟨i, j, hij, Finset.Ioo i j, fun _ hl ↦ Finset.mem_Ioo.mp hl⟩ :=
  (rfl)

/-- Left endpoint of `BondIndex.underpass`. -/
@[simp, grind =]
theorem BondIndex.underpass_i {n : ℕ} (i j : Fin n) (hij : i < j) :
    (BondIndex.underpass i j hij).i = i := (rfl)

/-- Right endpoint of `BondIndex.underpass`. -/
@[simp, grind =]
theorem BondIndex.underpass_j {n : ℕ} (i j : Fin n) (hij : i < j) :
    (BondIndex.underpass i j hij).j = j := (rfl)

/-- Underpass set of `BondIndex.underpass`. -/
@[simp, grind =]
theorem BondIndex.underpass_underpasses {n : ℕ} (i j : Fin n) (hij : i < j) :
    (BondIndex.underpass i j hij).underpasses = Finset.Ioo i j := (rfl)

/-- Elementary (tight) bond index joining consecutive strands `k` and `k + 1` for
`k : Fin (n - 1)`. -/
def BondIndex.tight {n : ℕ} (k : Fin (n - 1)) : BondIndex n :=
  BondIndex.overpass ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
    (by exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))

/-- Defining formula for `BondIndex.tight`. -/
theorem BondIndex.tight_def {n : ℕ} (k : Fin (n - 1)) :
    BondIndex.tight k =
      BondIndex.overpass ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)) :=
  (rfl)

/-- Left endpoint of `BondIndex.tight`. -/
@[simp, grind =]
theorem BondIndex.tight_i {n : ℕ} (k : Fin (n - 1)) :
    (BondIndex.tight k).i = ⟨k.1, by omega⟩ := (rfl)

/-- Right endpoint of `BondIndex.tight`. -/
@[simp, grind =]
theorem BondIndex.tight_j {n : ℕ} (k : Fin (n - 1)) :
    (BondIndex.tight k).j = ⟨k.1 + 1, by omega⟩ := (rfl)

/-- Underpass set of `BondIndex.tight`. -/
@[simp, grind =]
theorem BondIndex.tight_underpasses {n : ℕ} (k : Fin (n - 1)) :
    (BondIndex.tight k).underpasses = ∅ := (rfl)

/-- Bond index constructed from a strictly increasing list `l` of intermediate underpassed strands
between `i` and `j`. -/
def BondIndex.ofList {n : ℕ} (i j : Fin n) (hij : i < j) (l : List (Fin n))
    (_hord : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, i < x ∧ x < j) : BondIndex n where
  i := i
  j := j
  hij := hij
  underpasses := l.toFinset
  underpasses_mem := by
    intro x hx
    exact hmem x (List.mem_toFinset.mp hx)

/-- Defining formula for `BondIndex.ofList`. -/
theorem BondIndex.ofList_def {n : ℕ} (i j : Fin n) (hij : i < j) (l : List (Fin n))
    (hord : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, i < x ∧ x < j) :
    BondIndex.ofList i j hij l hord hmem =
      ⟨i, j, hij, l.toFinset, fun x hx ↦ hmem x (List.mem_toFinset.mp hx)⟩ :=
  (rfl)

/-- Left endpoint of `BondIndex.ofList`. -/
@[simp, grind =]
theorem BondIndex.ofList_i {n : ℕ} (i j : Fin n) (hij : i < j) (l : List (Fin n))
    (hord : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, i < x ∧ x < j) :
    (BondIndex.ofList i j hij l hord hmem).i = i := (rfl)

/-- Right endpoint of `BondIndex.ofList`. -/
@[simp, grind =]
theorem BondIndex.ofList_j {n : ℕ} (i j : Fin n) (hij : i < j) (l : List (Fin n))
    (hord : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, i < x ∧ x < j) :
    (BondIndex.ofList i j hij l hord hmem).j = j := (rfl)

/-- Underpass set of `BondIndex.ofList`. -/
@[simp, grind =]
theorem BondIndex.ofList_underpasses {n : ℕ} (i j : Fin n) (hij : i < j) (l : List (Fin n))
    (hord : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, i < x ∧ x < j) :
    (BondIndex.ofList i j hij l hord hmem).underpasses = l.toFinset := (rfl)

/-- Sorting the underpass finset of `BondIndex.ofList` recovers the strictly increasing list `l`. -/
theorem BondIndex.sort_ofList {n : ℕ} (i j : Fin n) (hij : i < j) (l : List (Fin n))
    (hord : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, i < x ∧ x < j) :
    (BondIndex.ofList i j hij l hord hmem).underpasses.sort (· ≤ ·) = l :=
  (List.toFinset_sort (· ≤ ·) (hord.imp ne_of_lt)).mpr (hord.imp le_of_lt)

/-- Bond index obtained from `b` by inserting an additional underpassed strand `x` strictly between
`b.i` and `b.j`. -/
def BondIndex.insertUnderpass {n : ℕ} (b : BondIndex n) (x : Fin n)
    (hix : b.i < x) (hxj : x < b.j) : BondIndex n where
  i := b.i
  j := b.j
  hij := b.hij
  underpasses := insert x b.underpasses
  underpasses_mem := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · exact ⟨hix, hxj⟩
    · exact b.underpasses_mem l hl'

/-- Left endpoint of `BondIndex.insertUnderpass`. -/
@[simp, grind =]
theorem BondIndex.insertUnderpass_i {n : ℕ} (b : BondIndex n) (x : Fin n)
    (hix : b.i < x) (hxj : x < b.j) :
    (b.insertUnderpass x hix hxj).i = b.i := (rfl)

/-- Right endpoint of `BondIndex.insertUnderpass`. -/
@[simp, grind =]
theorem BondIndex.insertUnderpass_j {n : ℕ} (b : BondIndex n) (x : Fin n)
    (hix : b.i < x) (hxj : x < b.j) :
    (b.insertUnderpass x hix hxj).j = b.j := (rfl)

/-- Underpass set of `BondIndex.insertUnderpass`. -/
@[simp, grind =]
theorem BondIndex.insertUnderpass_underpasses {n : ℕ} (b : BondIndex n) (x : Fin n)
    (hix : b.i < x) (hxj : x < b.j) :
    (b.insertUnderpass x hix hxj).underpasses = insert x b.underpasses := (rfl)

/-- Source bond `b_{i+1, j}^I` for left vertex slides (`i + 1 < j` and `I ⊆ (i + 1, j)`). -/
def BondIndex.leftInner {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) : BondIndex n where
  i := ⟨i.1 + 1, by have := j.2; omega⟩
  j := j
  hij := by exact Fin.mk_lt_mk.mpr hij
  underpasses := I
  underpasses_mem := by
    intro l hl
    exact ⟨Fin.mk_lt_mk.mpr (hI l hl).1, (hI l hl).2⟩

/-- Left endpoint of `BondIndex.leftInner`. -/
@[simp, grind =]
theorem BondIndex.leftInner_i {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
    (BondIndex.leftInner i j hij I hI).i = ⟨i.1 + 1, by have := j.2; omega⟩ := (rfl)

/-- Right endpoint of `BondIndex.leftInner`. -/
@[simp, grind =]
theorem BondIndex.leftInner_j {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
    (BondIndex.leftInner i j hij I hI).j = j := (rfl)

/-- Underpass set of `BondIndex.leftInner`. -/
@[simp, grind =]
theorem BondIndex.leftInner_underpasses {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1)
    (I : Finset (Fin n)) (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
    (BondIndex.leftInner i j hij I hI).underpasses = I := (rfl)

/-- Target bond `b_{i, j}^I` of a left overpassing vertex slide. -/
def BondIndex.slideLeftOver {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) : BondIndex n where
  i := i
  j := j
  hij := by exact Fin.mk_lt_mk.mpr (by omega)
  underpasses := I
  underpasses_mem := by
    intro l hl
    exact ⟨Fin.mk_lt_mk.mpr (by have := (hI l hl).1; omega), (hI l hl).2⟩

/-- Left endpoint of `BondIndex.slideLeftOver`. -/
@[simp, grind =]
theorem BondIndex.slideLeftOver_i {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
    (BondIndex.slideLeftOver i j hij I hI).i = i := (rfl)

/-- Right endpoint of `BondIndex.slideLeftOver`. -/
@[simp, grind =]
theorem BondIndex.slideLeftOver_j {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
    (BondIndex.slideLeftOver i j hij I hI).j = j := (rfl)

/-- Underpass set of `BondIndex.slideLeftOver`. -/
@[simp, grind =]
theorem BondIndex.slideLeftOver_underpasses {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1)
    (I : Finset (Fin n)) (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
    (BondIndex.slideLeftOver i j hij I hI).underpasses = I := (rfl)

/-- Target bond `b_{i, j}^{insert (i + 1) I}` of a left underpassing vertex slide. -/
def BondIndex.slideLeftUnder {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) : BondIndex n where
  i := i
  j := j
  hij := by exact Fin.mk_lt_mk.mpr (by omega)
  underpasses := insert ⟨i.1 + 1, by have := j.2; omega⟩ I
  underpasses_mem := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · exact ⟨Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1), Fin.mk_lt_mk.mpr hij⟩
    · exact ⟨Fin.mk_lt_mk.mpr (by have := (hI l hl').1; omega), (hI l hl').2⟩

/-- Left endpoint of `BondIndex.slideLeftUnder`. -/
@[simp, grind =]
theorem BondIndex.slideLeftUnder_i {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
    (BondIndex.slideLeftUnder i j hij I hI).i = i := (rfl)

/-- Right endpoint of `BondIndex.slideLeftUnder`. -/
@[simp, grind =]
theorem BondIndex.slideLeftUnder_j {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
    (BondIndex.slideLeftUnder i j hij I hI).j = j := (rfl)

/-- Underpass set of `BondIndex.slideLeftUnder`. -/
@[simp, grind =]
theorem BondIndex.slideLeftUnder_underpasses {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1)
    (I : Finset (Fin n)) (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
    (BondIndex.slideLeftUnder i j hij I hI).underpasses =
      insert ⟨i.1 + 1, by have := j.2; omega⟩ I := (rfl)

/-- Source bond `b_{i, j - 1}^I` for right vertex slides (`i + 1 < j` and `I ⊆ (i, j - 1)`). -/
def BondIndex.rightInner {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) : BondIndex n where
  i := i
  j := ⟨j.1 - 1, by have := j.2; omega⟩
  hij := by exact Fin.mk_lt_mk.mpr (by omega)
  underpasses := I
  underpasses_mem := by
    intro l hl
    exact ⟨(hI l hl).1, Fin.mk_lt_mk.mpr (hI l hl).2⟩

/-- Left endpoint of `BondIndex.rightInner`. -/
@[simp, grind =]
theorem BondIndex.rightInner_i {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
    (BondIndex.rightInner i j hij I hI).i = i := (rfl)

/-- Right endpoint of `BondIndex.rightInner`. -/
@[simp, grind =]
theorem BondIndex.rightInner_j {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
    (BondIndex.rightInner i j hij I hI).j = ⟨j.1 - 1, by have := j.2; omega⟩ := (rfl)

/-- Underpass set of `BondIndex.rightInner`. -/
@[simp, grind =]
theorem BondIndex.rightInner_underpasses {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1)
    (I : Finset (Fin n)) (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
    (BondIndex.rightInner i j hij I hI).underpasses = I := (rfl)

/-- Target bond `b_{i, j}^I` of a right overpassing vertex slide. -/
def BondIndex.slideRightOver {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) : BondIndex n where
  i := i
  j := j
  hij := by exact Fin.mk_lt_mk.mpr (by omega)
  underpasses := I
  underpasses_mem := by
    intro l hl
    exact ⟨(hI l hl).1, Fin.mk_lt_mk.mpr (by have := (hI l hl).2; omega)⟩

/-- Left endpoint of `BondIndex.slideRightOver`. -/
@[simp, grind =]
theorem BondIndex.slideRightOver_i {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
    (BondIndex.slideRightOver i j hij I hI).i = i := (rfl)

/-- Right endpoint of `BondIndex.slideRightOver`. -/
@[simp, grind =]
theorem BondIndex.slideRightOver_j {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
    (BondIndex.slideRightOver i j hij I hI).j = j := (rfl)

/-- Underpass set of `BondIndex.slideRightOver`. -/
@[simp, grind =]
theorem BondIndex.slideRightOver_underpasses {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1)
    (I : Finset (Fin n)) (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
    (BondIndex.slideRightOver i j hij I hI).underpasses = I := (rfl)

/-- Target bond `b_{i, j}^{insert (j - 1) I}` of a right underpassing vertex slide. -/
def BondIndex.slideRightUnder {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) : BondIndex n where
  i := i
  j := j
  hij := by exact Fin.mk_lt_mk.mpr (by omega)
  underpasses := insert ⟨j.1 - 1, by have := j.2; omega⟩ I
  underpasses_mem := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · exact ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega)⟩
    · exact ⟨(hI l hl').1, Fin.mk_lt_mk.mpr (by have := (hI l hl').2; omega)⟩

/-- Left endpoint of `BondIndex.slideRightUnder`. -/
@[simp, grind =]
theorem BondIndex.slideRightUnder_i {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
    (BondIndex.slideRightUnder i j hij I hI).i = i := (rfl)

/-- Right endpoint of `BondIndex.slideRightUnder`. -/
@[simp, grind =]
theorem BondIndex.slideRightUnder_j {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
    (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
    (BondIndex.slideRightUnder i j hij I hI).j = j := (rfl)

/-- Underpass set of `BondIndex.slideRightUnder`. -/
@[simp, grind =]
theorem BondIndex.slideRightUnder_underpasses {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1)
    (I : Finset (Fin n)) (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
    (BondIndex.slideRightUnder i j hij I hI).underpasses =
      insert ⟨j.1 - 1, by have := j.2; omega⟩ I := (rfl)

/-- Target bond obtained from `b` by shifting an intermediate underpass from strand `k` to strand
`k + 1` for `b.i < k` and `k + 1 < b.j`. -/
def BondIndex.swapMid {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1) : BondIndex n where
  i := b.i
  j := b.j
  hij := b.hij
  underpasses := insert ⟨k.1 + 1, by omega⟩ (b.underpasses.erase ⟨k.1, by omega⟩)
  underpasses_mem := by
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl'
    · exact ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩
    · exact b.underpasses_mem l (Finset.mem_of_mem_erase hl')

/-- Left endpoint of `BondIndex.swapMid`. -/
@[simp, grind =]
theorem BondIndex.swapMid_i {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1) :
    (b.swapMid k hrk hks).i = b.i := (rfl)

/-- Right endpoint of `BondIndex.swapMid`. -/
@[simp, grind =]
theorem BondIndex.swapMid_j {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1) :
    (b.swapMid k hrk hks).j = b.j := (rfl)

/-- Underpass set of `BondIndex.swapMid`. -/
@[simp, grind =]
theorem BondIndex.swapMid_underpasses {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1) :
    (b.swapMid k hrk hks).underpasses =
      insert ⟨k.1 + 1, by omega⟩ (b.underpasses.erase ⟨k.1, by omega⟩) := (rfl)

end BondIndexing

/-! ### 2. Defining Presentation of the Bonded Braid Monoid -/

section BondedBraidPresentation

/-- Generators of the bonded braid monoid on `n` strands: elementary crossings `σ k`, their
inverses `σ k⁻¹`, and horizontal bonds `b` indexed by `BondIndex n`. -/
inductive BondedBraidGen (n : ℕ) : Type
  | sigma (k : Fin (n - 1))
  | sigmaInv (k : Fin (n - 1))
  | bond (b : BondIndex n)
  deriving DecidableEq

/-- Defining relations of the bonded braid monoid presentation on `n` strands: two-sided monoid
inverses for `σ k` and `σ k⁻¹`, Artin braid relations, disjoint and nested bond-bond commutation,
left and right over/under vertex slides, bonded flypes, far and middle crossing-bond interactions,
and adjacent tight-bond slides. -/
inductive BondedBraidRel (n : ℕ) :
    FreeMonoid (BondedBraidGen n) → FreeMonoid (BondedBraidGen n) → Prop
  | sigma_mul_inv (k : Fin (n - 1)) :
      BondedBraidRel n (.of (.sigma k) * .of (.sigmaInv k)) 1
  | inv_mul_sigma (k : Fin (n - 1)) :
      BondedBraidRel n (.of (.sigmaInv k) * .of (.sigma k)) 1
  | braid_comm {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
      BondedBraidRel n (.of (.sigma i) * .of (.sigma j)) (.of (.sigma j) * .of (.sigma i))
  | braid_adj (i : ℕ) (hi : i + 1 < n - 1) :
      BondedBraidRel n
        (.of (.sigma ⟨i, by omega⟩) * .of (.sigma ⟨i + 1, hi⟩) * .of (.sigma ⟨i, by omega⟩))
        (.of (.sigma ⟨i + 1, hi⟩) * .of (.sigma ⟨i, by omega⟩) * .of (.sigma ⟨i + 1, hi⟩))
  | bond_comm_disjoint (b₁ b₂ : BondIndex n) (hjr : b₁.j < b₂.i) :
      BondedBraidRel n (.of (.bond b₁) * .of (.bond b₂)) (.of (.bond b₂) * .of (.bond b₁))
  | bond_comm_nested (b₁ b₂ : BondIndex n) (hir : b₁.i < b₂.i) (hsj : b₂.j < b₁.j)
      (hcond :
        (b₂.i ∈ b₁.underpasses ∧ b₂.j ∈ b₁.underpasses ∧ b₂.underpasses ⊆ b₁.underpasses) ∨
        (b₂.i ∉ b₁.underpasses ∧ b₂.j ∉ b₁.underpasses ∧
          (b₁.underpasses.filter fun t ↦ b₂.i < t ∧ t < b₂.j) ⊆ b₂.underpasses)) :
      BondedBraidRel n (.of (.bond b₁) * .of (.bond b₂)) (.of (.bond b₂) * .of (.bond b₁))
  | vertex_slide_left_over (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
      (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
      BondedBraidRel n
        (.of (.sigmaInv ⟨i.1, by have := j.2; omega⟩) *
          .of (.bond (.leftInner i j hij I hI)) *
          .of (.sigma ⟨i.1, by have := j.2; omega⟩))
        (.of (.bond (.slideLeftOver i j hij I hI)))
  | vertex_slide_left_under (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
      (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
      BondedBraidRel n
        (.of (.sigma ⟨i.1, by have := j.2; omega⟩) *
          .of (.bond (.leftInner i j hij I hI)) *
          .of (.sigmaInv ⟨i.1, by have := j.2; omega⟩))
        (.of (.bond (.slideLeftUnder i j hij I hI)))
  | vertex_slide_right_over (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
      (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
      BondedBraidRel n
        (.of (.sigma ⟨j.1 - 1, by have := j.2; omega⟩) *
          .of (.bond (.rightInner i j hij I hI)) *
          .of (.sigmaInv ⟨j.1 - 1, by have := j.2; omega⟩))
        (.of (.bond (.slideRightOver i j hij I hI)))
  | vertex_slide_right_under (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
      (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
      BondedBraidRel n
        (.of (.sigmaInv ⟨j.1 - 1, by have := j.2; omega⟩) *
          .of (.bond (.rightInner i j hij I hI)) *
          .of (.sigma ⟨j.1 - 1, by have := j.2; omega⟩))
        (.of (.bond (.slideRightUnder i j hij I hI)))
  | bond_flype (i : Fin (n - 1)) :
      BondedBraidRel n (.of (.sigma i) * .of (.bond (.tight i)))
        (.of (.bond (.tight i)) * .of (.sigma i))
  | sigma_bond_comm_far (k : Fin (n - 1)) (b : BondIndex n)
      (hfar : k.1 + 1 < b.i.1 ∨ b.j.1 < k.1) :
      BondedBraidRel n (.of (.sigma k) * .of (.bond b)) (.of (.bond b) * .of (.sigma k))
  | sigma_bond_comm_mid (k : Fin (n - 1)) (b : BondIndex n)
      (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1)
      (hmid :
        (⟨k.1, by omega⟩ ∈ b.underpasses ∧ ⟨k.1 + 1, by omega⟩ ∈ b.underpasses) ∨
        (⟨k.1, by omega⟩ ∉ b.underpasses ∧ ⟨k.1 + 1, by omega⟩ ∉ b.underpasses)) :
      BondedBraidRel n (.of (.sigma k) * .of (.bond b)) (.of (.bond b) * .of (.sigma k))
  | sigma_bond_swap_mid (k : Fin (n - 1)) (b : BondIndex n)
      (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1)
      (hk_in : ⟨k.1, by omega⟩ ∈ b.underpasses)
      (hk1_out : ⟨k.1 + 1, by omega⟩ ∉ b.underpasses) :
      BondedBraidRel n (.of (.sigma k) * .of (.bond b))
        (.of (.bond (b.swapMid k hrk hks)) * .of (.sigma k))
  | tight_slide_left (i : ℕ) (hi : i + 1 < n - 1) :
      BondedBraidRel n
        (.of (.bond (.tight ⟨i, by omega⟩)) * .of (.sigma ⟨i + 1, hi⟩) *
          .of (.sigma ⟨i, by omega⟩))
        (.of (.sigma ⟨i + 1, hi⟩) * .of (.sigma ⟨i, by omega⟩) *
          .of (.bond (.tight ⟨i + 1, hi⟩)))
  | tight_slide_right (i : ℕ) (hi : i + 1 < n - 1) :
      BondedBraidRel n
        (.of (.sigma ⟨i, by omega⟩) * .of (.sigma ⟨i + 1, hi⟩) *
          .of (.bond (.tight ⟨i, by omega⟩)))
        (.of (.bond (.tight ⟨i + 1, hi⟩)) * .of (.sigma ⟨i, by omega⟩) *
          .of (.sigma ⟨i + 1, hi⟩))

/-- The bonded braid monoid `BB_n` on `n` strands, presented by elementary braid crossings, their
inverses, and generic horizontal bonds with arbitrary intermediate underpasses. -/
abbrev BondedBraidMonoid (n : ℕ) : Type := PresentedMonoid (BondedBraidRel n)

/-- Elementary positive crossing `σ k` in `BondedBraidMonoid n`. -/
def bondedSigma {n : ℕ} (k : Fin (n - 1)) : BondedBraidMonoid n :=
  PresentedMonoid.of (BondedBraidRel n) (.sigma k)

/-- Elementary negative crossing `σ k⁻¹` in `BondedBraidMonoid n`. -/
def bondedSigmaInv {n : ℕ} (k : Fin (n - 1)) : BondedBraidMonoid n :=
  PresentedMonoid.of (BondedBraidRel n) (.sigmaInv k)

/-- Generic horizontal bond generator `b_{ij}^I` in `BondedBraidMonoid n`. -/
def bondedGen {n : ℕ} (b : BondIndex n) : BondedBraidMonoid n :=
  PresentedMonoid.of (BondedBraidRel n) (.bond b)

/-- Uniform overpassing bond `b_{ij}` in `BondedBraidMonoid n` for `i < j`. -/
def overpassBond {n : ℕ} (i j : Fin n) (hij : i < j) : BondedBraidMonoid n :=
  bondedGen (.overpass i j hij)

/-- Elementary tight bond `b_k = b_{k, k+1}` in `BondedBraidMonoid n` for `k : Fin (n - 1)`. -/
def elemBond {n : ℕ} (k : Fin (n - 1)) : BondedBraidMonoid n :=
  bondedGen (.tight k)

/-- Defining equation for `bondedSigma`. -/
theorem bondedSigma_def {n : ℕ} (k : Fin (n - 1)) :
    bondedSigma k = PresentedMonoid.of (BondedBraidRel n) (.sigma k) := (rfl)

/-- Defining equation for `bondedSigmaInv`. -/
theorem bondedSigmaInv_def {n : ℕ} (k : Fin (n - 1)) :
    bondedSigmaInv k = PresentedMonoid.of (BondedBraidRel n) (.sigmaInv k) := (rfl)

/-- Defining equation for `bondedGen`. -/
theorem bondedGen_def {n : ℕ} (b : BondIndex n) :
    bondedGen b = PresentedMonoid.of (BondedBraidRel n) (.bond b) := (rfl)

/-- Defining equation for `overpassBond`. -/
theorem overpassBond_def {n : ℕ} (i j : Fin n) (hij : i < j) :
    overpassBond i j hij = bondedGen (.overpass i j hij) := (rfl)

/-- Defining equation for `elemBond`. -/
theorem elemBond_def {n : ℕ} (k : Fin (n - 1)) :
    elemBond k = bondedGen (.tight k) := (rfl)

/-- An elementary bond coincides with the uniform overpass bond on consecutive strands. -/
theorem elemBond_eq_overpassBond {n : ℕ} (k : Fin (n - 1)) :
    elemBond k =
      overpassBond ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)) := (rfl)

/-- Right inverse relation `σ k * σ k⁻¹ = 1` in `BondedBraidMonoid n`. -/
@[simp]
theorem bondedSigma_mul_bondedSigmaInv {n : ℕ} (k : Fin (n - 1)) :
    bondedSigma k * bondedSigmaInv k = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.sigma_mul_inv k)

/-- Left inverse relation `σ k⁻¹ * σ k = 1` in `BondedBraidMonoid n`. -/
@[simp]
theorem bondedSigmaInv_mul_bondedSigma {n : ℕ} (k : Fin (n - 1)) :
    bondedSigmaInv k * bondedSigma k = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.inv_mul_sigma k)

/-- Distant Artin crossings commute in `BondedBraidMonoid n`. -/
theorem bondedSigma_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    bondedSigma i * bondedSigma j = bondedSigma j * bondedSigma i :=
  PresentedMonoid.mk_eq_mk_of_rel (.braid_comm h)

/-- Adjacent Artin crossings satisfy the braid relation in `BondedBraidMonoid n`. -/
theorem bondedSigma_braid {n : ℕ} (i : ℕ) (hi : i + 1 < n - 1) :
    bondedSigma ⟨i, by omega⟩ * bondedSigma ⟨i + 1, hi⟩ * bondedSigma ⟨i, by omega⟩ =
      bondedSigma ⟨i + 1, hi⟩ * bondedSigma ⟨i, by omega⟩ * bondedSigma ⟨i + 1, hi⟩ :=
  PresentedMonoid.mk_eq_mk_of_rel (.braid_adj i hi)

/-- Sequential disjoint bonds (`b₁.j < b₂.i`) commute in `BondedBraidMonoid n`. -/
theorem bondedGen_comm_disjoint {n : ℕ} (b₁ b₂ : BondIndex n) (hjr : b₁.j < b₂.i) :
    bondedGen b₁ * bondedGen b₂ = bondedGen b₂ * bondedGen b₁ :=
  PresentedMonoid.mk_eq_mk_of_rel (.bond_comm_disjoint b₁ b₂ hjr)

/-- Nested bonds (`b₁.i < b₂.i` and `b₂.j < b₁.j`) commute in `BondedBraidMonoid n` under the
compatible underpass inclusion condition. -/
theorem bondedGen_comm_nested {n : ℕ} (b₁ b₂ : BondIndex n)
    (hir : b₁.i < b₂.i) (hsj : b₂.j < b₁.j)
    (hcond :
      (b₂.i ∈ b₁.underpasses ∧ b₂.j ∈ b₁.underpasses ∧ b₂.underpasses ⊆ b₁.underpasses) ∨
      (b₂.i ∉ b₁.underpasses ∧ b₂.j ∉ b₁.underpasses ∧
        (b₁.underpasses.filter fun t ↦ b₂.i < t ∧ t < b₂.j) ⊆ b₂.underpasses)) :
    bondedGen b₁ * bondedGen b₂ = bondedGen b₂ * bondedGen b₁ :=
  PresentedMonoid.mk_eq_mk_of_rel (.bond_comm_nested b₁ b₂ hir hsj hcond)

/-- Left overpassing vertex slide `σ_i⁻¹ * b_{i+1, j}^I * σ_i = b_{i, j}^I` in
`BondedBraidMonoid n`. -/
theorem bondedGen_vertex_slide_left_over {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1)
    (I : Finset (Fin n)) (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
    bondedSigmaInv ⟨i.1, by have := j.2; omega⟩ *
        bondedGen (.leftInner i j hij I hI) *
        bondedSigma ⟨i.1, by have := j.2; omega⟩ =
      bondedGen (.slideLeftOver i j hij I hI) :=
  PresentedMonoid.mk_eq_mk_of_rel (.vertex_slide_left_over i j hij I hI)

/-- Left underpassing vertex slide `σ_i * b_{i+1, j}^I * σ_i⁻¹ = b_{i, j}^{insert (i+1) I}` in
`BondedBraidMonoid n`. -/
theorem bondedGen_vertex_slide_left_under {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1)
    (I : Finset (Fin n)) (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j) :
    bondedSigma ⟨i.1, by have := j.2; omega⟩ *
        bondedGen (.leftInner i j hij I hI) *
        bondedSigmaInv ⟨i.1, by have := j.2; omega⟩ =
      bondedGen (.slideLeftUnder i j hij I hI) :=
  PresentedMonoid.mk_eq_mk_of_rel (.vertex_slide_left_under i j hij I hI)

/-- Right overpassing vertex slide `σ_{j-1} * b_{i, j-1}^I * σ_{j-1}⁻¹ = b_{i, j}^I` in
`BondedBraidMonoid n`. -/
theorem bondedGen_vertex_slide_right_over {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1)
    (I : Finset (Fin n)) (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
    bondedSigma ⟨j.1 - 1, by have := j.2; omega⟩ *
        bondedGen (.rightInner i j hij I hI) *
        bondedSigmaInv ⟨j.1 - 1, by have := j.2; omega⟩ =
      bondedGen (.slideRightOver i j hij I hI) :=
  PresentedMonoid.mk_eq_mk_of_rel (.vertex_slide_right_over i j hij I hI)

/-- Right underpassing vertex slide `σ_{j-1}⁻¹ * b_{i, j-1}^I * σ_{j-1} = b_{i, j}^{insert (j-1) I}`
in `BondedBraidMonoid n`. -/
theorem bondedGen_vertex_slide_right_under {n : ℕ} (i j : Fin n) (hij : i.1 + 1 < j.1)
    (I : Finset (Fin n)) (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1) :
    bondedSigmaInv ⟨j.1 - 1, by have := j.2; omega⟩ *
        bondedGen (.rightInner i j hij I hI) *
        bondedSigma ⟨j.1 - 1, by have := j.2; omega⟩ =
      bondedGen (.slideRightUnder i j hij I hI) :=
  PresentedMonoid.mk_eq_mk_of_rel (.vertex_slide_right_under i j hij I hI)

/-- Bonded flype relation `σ_i * b_i = b_i * σ_i` in `BondedBraidMonoid n`. -/
theorem bondedSigma_comm_elemBond {n : ℕ} (i : Fin (n - 1)) :
    bondedSigma i * elemBond i = elemBond i * bondedSigma i :=
  PresentedMonoid.mk_eq_mk_of_rel (.bond_flype i)

/-- Far crossing-bond commutation `σ_k * b = b * σ_k` when `k + 1 < b.i` or `b.j < k`. -/
theorem bondedSigma_comm_far {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hfar : k.1 + 1 < b.i.1 ∨ b.j.1 < k.1) :
    bondedSigma k * bondedGen b = bondedGen b * bondedSigma k :=
  PresentedMonoid.mk_eq_mk_of_rel (.sigma_bond_comm_far k b hfar)

/-- Middle crossing-bond commutation `σ_k * b = b * σ_k` when strands `k` and `k + 1` lie strictly
inside `(b.i, b.j)` and are either both in `b.underpasses` or both outside `b.underpasses`. -/
theorem bondedSigma_comm_mid {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1)
    (hmid :
      (⟨k.1, by omega⟩ ∈ b.underpasses ∧ ⟨k.1 + 1, by omega⟩ ∈ b.underpasses) ∨
      (⟨k.1, by omega⟩ ∉ b.underpasses ∧ ⟨k.1 + 1, by omega⟩ ∉ b.underpasses)) :
    bondedSigma k * bondedGen b = bondedGen b * bondedSigma k :=
  PresentedMonoid.mk_eq_mk_of_rel (.sigma_bond_comm_mid k b hrk hks hmid)

/-- Middle crossing-bond underpass swap `σ_k * b = (b.swapMid k hrk hks) * σ_k` shifting an
underpass from strand `k` to strand `k + 1`. -/
theorem bondedSigma_swap_mid {n : ℕ} (k : Fin (n - 1)) (b : BondIndex n)
    (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1)
    (hk_in : ⟨k.1, by omega⟩ ∈ b.underpasses)
    (hk1_out : ⟨k.1 + 1, by omega⟩ ∉ b.underpasses) :
    bondedSigma k * bondedGen b = bondedGen (b.swapMid k hrk hks) * bondedSigma k :=
  PresentedMonoid.mk_eq_mk_of_rel (.sigma_bond_swap_mid k b hrk hks hk_in hk1_out)

/-- Left tight-bond slide relation `b_i * σ_{i+1} * σ_i = σ_{i+1} * σ_i * b_{i+1}` in
`BondedBraidMonoid n`. -/
theorem elemBond_tight_slide_left {n : ℕ} (i : ℕ) (hi : i + 1 < n - 1) :
    elemBond ⟨i, by omega⟩ * bondedSigma ⟨i + 1, hi⟩ * bondedSigma ⟨i, by omega⟩ =
      bondedSigma ⟨i + 1, hi⟩ * bondedSigma ⟨i, by omega⟩ * elemBond ⟨i + 1, hi⟩ :=
  PresentedMonoid.mk_eq_mk_of_rel (.tight_slide_left i hi)

/-- Right tight-bond slide relation `σ_i * σ_{i+1} * b_i = b_{i+1} * σ_i * σ_{i+1}` in
`BondedBraidMonoid n`. -/
theorem elemBond_tight_slide_right {n : ℕ} (i : ℕ) (hi : i + 1 < n - 1) :
    bondedSigma ⟨i, by omega⟩ * bondedSigma ⟨i + 1, hi⟩ * elemBond ⟨i, by omega⟩ =
      elemBond ⟨i + 1, hi⟩ * bondedSigma ⟨i, by omega⟩ * bondedSigma ⟨i + 1, hi⟩ :=
  PresentedMonoid.mk_eq_mk_of_rel (.tight_slide_right i hi)

/-- Universal property of `BondedBraidMonoid n` for constructing monoid homomorphisms into any
monoid `M`. -/
def bondedBraidLift {n : ℕ} {M : Type*} [Monoid M]
    (s sInv : Fin (n - 1) → M) (B : BondIndex n → M)
    (hmul : ∀ k, s k * sInv k = 1)
    (hinv : ∀ k, sInv k * s k = 1)
    (hbraid_comm : ∀ {i j : Fin (n - 1)},
      i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 → s i * s j = s j * s i)
    (hbraid_adj : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩)
    (hdisj : ∀ (b₁ b₂ : BondIndex n), b₁.j < b₂.i → B b₁ * B b₂ = B b₂ * B b₁)
    (hnested : ∀ (b₁ b₂ : BondIndex n), b₁.i < b₂.i → b₂.j < b₁.j →
      ((b₂.i ∈ b₁.underpasses ∧ b₂.j ∈ b₁.underpasses ∧ b₂.underpasses ⊆ b₁.underpasses) ∨
        (b₂.i ∉ b₁.underpasses ∧ b₂.j ∉ b₁.underpasses ∧
          (b₁.underpasses.filter fun t ↦ b₂.i < t ∧ t < b₂.j) ⊆ b₂.underpasses)) →
      B b₁ * B b₂ = B b₂ * B b₁)
    (h51 : ∀ (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
      (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j),
      sInv ⟨i.1, by have := j.2; omega⟩ * B (.leftInner i j hij I hI) *
        s ⟨i.1, by have := j.2; omega⟩ = B (.slideLeftOver i j hij I hI))
    (h52 : ∀ (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
      (hI : ∀ l ∈ I, i.1 + 1 < l.1 ∧ l < j),
      s ⟨i.1, by have := j.2; omega⟩ * B (.leftInner i j hij I hI) *
        sInv ⟨i.1, by have := j.2; omega⟩ = B (.slideLeftUnder i j hij I hI))
    (h53 : ∀ (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
      (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1),
      s ⟨j.1 - 1, by have := j.2; omega⟩ * B (.rightInner i j hij I hI) *
        sInv ⟨j.1 - 1, by have := j.2; omega⟩ = B (.slideRightOver i j hij I hI))
    (h54 : ∀ (i j : Fin n) (hij : i.1 + 1 < j.1) (I : Finset (Fin n))
      (hI : ∀ l ∈ I, i < l ∧ l.1 < j.1 - 1),
      sInv ⟨j.1 - 1, by have := j.2; omega⟩ * B (.rightInner i j hij I hI) *
        s ⟨j.1 - 1, by have := j.2; omega⟩ = B (.slideRightUnder i j hij I hI))
    (h6 : ∀ i : Fin (n - 1), s i * B (.tight i) = B (.tight i) * s i)
    (h7 : ∀ (k : Fin (n - 1)) (b : BondIndex n),
      k.1 + 1 < b.i.1 ∨ b.j.1 < k.1 → s k * B b = B b * s k)
    (h81 : ∀ (k : Fin (n - 1)) (b : BondIndex n), b.i.1 < k.1 → k.1 + 1 < b.j.1 →
      ((⟨k.1, by omega⟩ ∈ b.underpasses ∧ ⟨k.1 + 1, by omega⟩ ∈ b.underpasses) ∨
        (⟨k.1, by omega⟩ ∉ b.underpasses ∧ ⟨k.1 + 1, by omega⟩ ∉ b.underpasses)) →
      s k * B b = B b * s k)
    (h82 : ∀ (k : Fin (n - 1)) (b : BondIndex n) (hrk : b.i.1 < k.1) (hks : k.1 + 1 < b.j.1),
      ⟨k.1, by omega⟩ ∈ b.underpasses → ⟨k.1 + 1, by omega⟩ ∉ b.underpasses →
      s k * B b = B (b.swapMid k hrk hks) * s k)
    (h91 : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      B (.tight ⟨i, by omega⟩) * s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ =
        s ⟨i + 1, hi⟩ * s ⟨i, by omega⟩ * B (.tight ⟨i + 1, hi⟩))
    (h92 : ∀ (i : ℕ) (hi : i + 1 < n - 1),
      s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩ * B (.tight ⟨i, by omega⟩) =
        B (.tight ⟨i + 1, hi⟩) * s ⟨i, by omega⟩ * s ⟨i + 1, hi⟩) :
    BondedBraidMonoid n →* M :=
  PresentedMonoid.lift (fun g ↦ match g with
    | .sigma k => s k
    | .sigmaInv k => sInv k
    | .bond b => B b) <| by
    intro x y hrel
    cases hrel with
    | sigma_mul_inv k =>
        simp only [map_mul, map_one, FreeMonoid.lift_eval_of]; exact hmul k
    | inv_mul_sigma k =>
        simp only [map_mul, map_one, FreeMonoid.lift_eval_of]; exact hinv k
    | braid_comm h =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact hbraid_comm h
    | braid_adj i hi =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact hbraid_adj i hi
    | bond_comm_disjoint b₁ b₂ hjr =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact hdisj b₁ b₂ hjr
    | bond_comm_nested b₁ b₂ hir hsj hcond =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact hnested b₁ b₂ hir hsj hcond
    | vertex_slide_left_over i j hij I hI =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact h51 i j hij I hI
    | vertex_slide_left_under i j hij I hI =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact h52 i j hij I hI
    | vertex_slide_right_over i j hij I hI =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact h53 i j hij I hI
    | vertex_slide_right_under i j hij I hI =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact h54 i j hij I hI
    | bond_flype i =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact h6 i
    | sigma_bond_comm_far k b hfar =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact h7 k b hfar
    | sigma_bond_comm_mid k b hrk hks hmid =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact h81 k b hrk hks hmid
    | sigma_bond_swap_mid k b hrk hks hk_in hk1_out =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact h82 k b hrk hks hk_in hk1_out
    | tight_slide_left i hi =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact h91 i hi
    | tight_slide_right i hi =>
        simp only [map_mul, FreeMonoid.lift_eval_of]; exact h92 i hi

/-- Evaluation of `bondedBraidLift` on `bondedSigma k`. -/
@[simp]
theorem bondedBraidLift_bondedSigma {n : ℕ} {M : Type*} [Monoid M]
    (s sInv : Fin (n - 1) → M) (B : BondIndex n → M)
    (hmul hinv hbc hba hdisj hnested h51 h52 h53 h54 h6 h7 h81 h82 h91 h92)
    (k : Fin (n - 1)) :
    bondedBraidLift s sInv B hmul hinv hbc hba hdisj hnested h51 h52 h53 h54 h6 h7 h81 h82
      h91 h92 (bondedSigma k) = s k := by
  rw [bondedBraidLift, bondedSigma_def, PresentedMonoid.lift_of]

/-- Evaluation of `bondedBraidLift` on `bondedSigmaInv k`. -/
@[simp]
theorem bondedBraidLift_bondedSigmaInv {n : ℕ} {M : Type*} [Monoid M]
    (s sInv : Fin (n - 1) → M) (B : BondIndex n → M)
    (hmul hinv hbc hba hdisj hnested h51 h52 h53 h54 h6 h7 h81 h82 h91 h92)
    (k : Fin (n - 1)) :
    bondedBraidLift s sInv B hmul hinv hbc hba hdisj hnested h51 h52 h53 h54 h6 h7 h81 h82
      h91 h92 (bondedSigmaInv k) = sInv k := by
  rw [bondedBraidLift, bondedSigmaInv_def, PresentedMonoid.lift_of]

/-- Evaluation of `bondedBraidLift` on `bondedGen b`. -/
@[simp]
theorem bondedBraidLift_bondedGen {n : ℕ} {M : Type*} [Monoid M]
    (s sInv : Fin (n - 1) → M) (B : BondIndex n → M)
    (hmul hinv hbc hba hdisj hnested h51 h52 h53 h54 h6 h7 h81 h82 h91 h92)
    (b : BondIndex n) :
    bondedBraidLift s sInv B hmul hinv hbc hba hdisj hnested h51 h52 h53 h54 h6 h7 h81 h82
      h91 h92 (bondedGen b) = B b := by
  rw [bondedBraidLift, bondedGen_def, PresentedMonoid.lift_of]

/-- Extensionality for monoid homomorphisms out of `BondedBraidMonoid n`. -/
@[ext]
theorem bondedBraidHom_ext {n : ℕ} {M : Type*} [Monoid M]
    {φ ψ : BondedBraidMonoid n →* M}
    (hs : ∀ k, φ (bondedSigma k) = ψ (bondedSigma k))
    (hsInv : ∀ k, φ (bondedSigmaInv k) = ψ (bondedSigmaInv k))
    (hb : ∀ b, φ (bondedGen b) = ψ (bondedGen b)) :
    φ = ψ := by
  apply PresentedMonoid.ext
  rintro (k | k | b)
  · exact hs k
  · exact hsInv k
  · exact hb b

/-- Canonical monoid homomorphism from `BraidGroup n` into `BondedBraidMonoid n`. -/
def ofBraidToBonded (n : ℕ) : BraidGroup n →* BondedBraidMonoid n :=
  braidHomOfUnits bondedSigma bondedSigmaInv bondedSigma_mul_bondedSigmaInv
    bondedSigmaInv_mul_bondedSigma bondedSigma_comm bondedSigma_braid

/-- Evaluation of `ofBraidToBonded` on `sigma k`. -/
@[simp]
theorem ofBraidToBonded_sigma {n : ℕ} (k : Fin (n - 1)) :
    ofBraidToBonded n (sigma k) = bondedSigma k :=
  braidHomOfUnits_sigma ..

/-- Evaluation of `ofBraidToBonded` on `(sigma k)⁻¹`. -/
@[simp]
theorem ofBraidToBonded_sigma_inv {n : ℕ} (k : Fin (n - 1)) :
    ofBraidToBonded n (sigma k)⁻¹ = bondedSigmaInv k :=
  braidHomOfUnits_sigma_inv ..

end BondedBraidPresentation

/-! ### 3. Right and Left Threading of Generic Bonds and Overpass Generation -/

section Threading

/-- Right-threading pure braid `A_{i, l_1} * ⋯ * A_{i, l_h}` in `BraidGroup n` associated to a
left node `i` and a list `l` of strands strictly to the right of `i`. -/
def rightThreadBraid {n : ℕ} (i : Fin n) :
    (l : List (Fin n)) → (∀ x ∈ l, i < x) → BraidGroup n
  | [], _ => 1
  | x :: xs, hl =>
      rightPureGen i x (hl x List.mem_cons_self) *
        rightThreadBraid i xs (fun y hy ↦ hl y (List.mem_cons_of_mem x hy))

/-- Right-threading braid on the empty underpass list is `1`. -/
@[simp, grind =]
theorem rightThreadBraid_nil {n : ℕ} (i : Fin n) (hl : ∀ x ∈ ([] : List (Fin n)), i < x) :
    rightThreadBraid i [] hl = 1 := (rfl)

/-- Cons recurrence for `rightThreadBraid`. -/
@[simp, grind =]
theorem rightThreadBraid_cons {n : ℕ} (i x : Fin n) (xs : List (Fin n))
    (hl : ∀ y ∈ x :: xs, i < y) :
    rightThreadBraid i (x :: xs) hl =
      rightPureGen i x (hl x List.mem_cons_self) *
        rightThreadBraid i xs (fun y hy ↦ hl y (List.mem_cons_of_mem x hy)) := (rfl)

/-- Proof irrelevance for the strand-bound witness of `rightThreadBraid`. -/
theorem rightThreadBraid_congr {n : ℕ} (i : Fin n) {l₁ l₂ : List (Fin n)} (h : l₁ = l₂)
    (hl₁ : ∀ x ∈ l₁, i < x) (hl₂ : ∀ x ∈ l₂, i < x) :
    rightThreadBraid i l₁ hl₁ = rightThreadBraid i l₂ hl₂ := by
  subst h; rfl

/-- Multiplicativity of `rightThreadBraid` across list concatenation. -/
theorem rightThreadBraid_append {n : ℕ} (i : Fin n) (l₁ l₂ : List (Fin n))
    (hl : ∀ x ∈ l₁ ++ l₂, i < x) :
    rightThreadBraid i (l₁ ++ l₂) hl =
      rightThreadBraid i l₁ (fun x hx ↦ hl x (List.mem_append_left l₂ hx)) *
        rightThreadBraid i l₂ (fun x hx ↦ hl x (List.mem_append_right l₁ hx)) := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, rightThreadBraid_cons, ih, mul_assoc]

/-- Left-threading pure braid `A^{(L)}_{l_1, j} * ⋯ * A^{(L)}_{l_h, j}` in `BraidGroup n`
built from `leftPureGen` generators for a right node `j` and strands `l` strictly to the left of
`j`. -/
def leftThreadBraid {n : ℕ} (j : Fin n) :
    (l : List (Fin n)) → (∀ x ∈ l, x < j) → BraidGroup n
  | [], _ => 1
  | x :: xs, hl =>
      leftPureGen x j (hl x List.mem_cons_self) *
        leftThreadBraid j xs (fun y hy ↦ hl y (List.mem_cons_of_mem x hy))

/-- Left-threading braid on the empty underpass list is `1`. -/
@[simp, grind =]
theorem leftThreadBraid_nil {n : ℕ} (j : Fin n) (hl : ∀ x ∈ ([] : List (Fin n)), x < j) :
    leftThreadBraid j [] hl = 1 := (rfl)

/-- Cons recurrence for `leftThreadBraid`. -/
@[simp, grind =]
theorem leftThreadBraid_cons {n : ℕ} (j x : Fin n) (xs : List (Fin n))
    (hl : ∀ y ∈ x :: xs, y < j) :
    leftThreadBraid j (x :: xs) hl =
      leftPureGen x j (hl x List.mem_cons_self) *
        leftThreadBraid j xs (fun y hy ↦ hl y (List.mem_cons_of_mem x hy)) := (rfl)

/-- Proof irrelevance for the strand-bound witness of `leftThreadBraid`. -/
theorem leftThreadBraid_congr {n : ℕ} (j : Fin n) {l₁ l₂ : List (Fin n)} (h : l₁ = l₂)
    (hl₁ : ∀ x ∈ l₁, x < j) (hl₂ : ∀ x ∈ l₂, x < j) :
    leftThreadBraid j l₁ hl₁ = leftThreadBraid j l₂ hl₂ := by
  subst h; rfl

/-- Multiplicativity of `leftThreadBraid` across list concatenation. -/
theorem leftThreadBraid_append {n : ℕ} (j : Fin n) (l₁ l₂ : List (Fin n))
    (hl : ∀ x ∈ l₁ ++ l₂, x < j) :
    leftThreadBraid j (l₁ ++ l₂) hl =
      leftThreadBraid j l₁ (fun x hx ↦ hl x (List.mem_append_left l₂ hx)) *
        leftThreadBraid j l₂ (fun x hx ↦ hl x (List.mem_append_right l₁ hx)) := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, leftThreadBraid_cons, ih, mul_assoc]

private lemma conj_inv_cancel {M : Type*} [Monoid M] {s sInv x y : M}
    (hmul : s * sInv = 1) (h : sInv * x * s = y) :
    x = s * y * sInv := by
  calc x = (s * sInv) * x * (s * sInv) := by rw [hmul, one_mul, mul_one]
    _ = s * (sInv * x * s) * sInv := by simp only [mul_assoc]
    _ = s * y * sInv := by rw [h]

private lemma conj_mid_cancel {M : Type*} [Monoid M] {s sInv a b c : M}
    (hmul : s * sInv = 1) :
    sInv * (a * b * c) * s = (sInv * a * s) * (sInv * b * s) * (sInv * c * s) := by
  calc sInv * (a * b * c) * s
      = sInv * a * (s * sInv) * b * (s * sInv) * c * s := by
          rw [hmul, mul_one, mul_one]; simp only [mul_assoc]
    _ = (sInv * a * s) * (sInv * b * s) * (sInv * c * s) := by simp only [mul_assoc]

private lemma bondedGen_insert_min_eq_conj_rightPureGen {n : ℕ} (b : BondIndex n) (x : Fin n)
    (hix : b.i < x) (hxj : x < b.j) (hmin : ∀ y ∈ b.underpasses, x < y) :
    bondedGen (b.insertUnderpass x hix hxj) =
      ofBraidToBonded n (rightPureGen b.i x hix) * bondedGen b *
        ofBraidToBonded n (rightPureGen b.i x hix)⁻¹ := by
  induction hd : x.1 - 1 - b.i.1 generalizing b with
  | zero =>
    have hij1 : b.i.1 + 1 < b.j.1 := by omega
    have hx_eq : (⟨b.i.1 + 1, by have := b.j.2; omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
    have hI : ∀ l ∈ b.underpasses, b.i.1 + 1 < l.1 ∧ l < b.j := fun l hl ↦
      ⟨by have := hmin l hl; omega, (b.underpasses_mem l hl).2⟩
    have hb_over : BondIndex.slideLeftOver b.i b.j hij1 b.underpasses hI = b :=
      BondIndex.ext rfl rfl rfl
    have hb_under : BondIndex.slideLeftUnder b.i b.j hij1 b.underpasses hI =
        b.insertUnderpass x hix hxj :=
      BondIndex.ext rfl rfl (congrArg (insert · b.underpasses) hx_eq)
    have hover := bondedGen_vertex_slide_left_over b.i b.j hij1 b.underpasses hI
    have hunder := bondedGen_vertex_slide_left_under b.i b.j hij1 b.underpasses hI
    rw [hb_over] at hover
    rw [hb_under] at hunder
    have hinner := conj_inv_cancel (bondedSigma_mul_bondedSigmaInv _) hover
    rw [← hunder, hinner, rightPureGen_of_succ hix (by omega), sq]
    simp only [mul_inv_rev, map_mul, ofBraidToBonded_sigma, ofBraidToBonded_sigma_inv, mul_assoc]
  | succ m ih =>
    have hi1x : b.i.1 + 1 < x.1 := by omega
    have hij1 : b.i.1 + 1 < b.j.1 := by omega
    have hI : ∀ l ∈ b.underpasses, b.i.1 + 1 < l.1 ∧ l < b.j := fun l hl ↦
      ⟨by have := hmin l hl; omega, (b.underpasses_mem l hl).2⟩
    have hI_ins : ∀ l ∈ insert x b.underpasses, b.i.1 + 1 < l.1 ∧ l < b.j := fun l hl ↦ by
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact ⟨hi1x, hxj⟩
      · exact hI l hl'
    let b' := BondIndex.leftInner b.i b.j hij1 b.underpasses hI
    have hix' : b'.i < x := by rw [BondIndex.leftInner_i]; exact Fin.mk_lt_mk.mpr hi1x
    have hxj' : x < b'.j := by rw [BondIndex.leftInner_j]; exact hxj
    have hmin' : ∀ y ∈ b'.underpasses, x < y := by rw [BondIndex.leftInner_underpasses]; exact hmin
    have hd' : x.1 - 1 - b'.i.1 = m := by simp only [b', BondIndex.leftInner_i]; omega
    have hb_over : BondIndex.slideLeftOver b.i b.j hij1 b.underpasses hI = b :=
      BondIndex.ext rfl rfl rfl
    have hb_ins_over : BondIndex.slideLeftOver b.i b.j hij1 (insert x b.underpasses) hI_ins =
        b.insertUnderpass x hix hxj :=
      BondIndex.ext rfl rfl rfl
    have hb_ins_inner : BondIndex.leftInner b.i b.j hij1 (insert x b.underpasses) hI_ins =
        b'.insertUnderpass x hix' hxj' :=
      BondIndex.ext rfl rfl rfl
    have hover := bondedGen_vertex_slide_left_over b.i b.j hij1 b.underpasses hI
    have hover_ins :=
      bondedGen_vertex_slide_left_over b.i b.j hij1 (insert x b.underpasses) hI_ins
    rw [hb_over] at hover
    rw [hb_ins_over, hb_ins_inner] at hover_ins
    have hrg : rightPureGen b'.i x hix' =
        rightPureGen ⟨b.i.1 + 1, by have := b.j.2; omega⟩ x (Fin.mk_lt_mk.mpr hi1x) := rfl
    rw [← hover_ins, ih b' hix' hxj' hmin' hd', hrg, ← hover,
      rightPureGen_step_left (i := b.i) (j := x) hi1x]
    simp only [mul_inv_rev, inv_inv, map_mul, ofBraidToBonded_sigma, ofBraidToBonded_sigma_inv]
    simpa only [mul_assoc] using
      conj_mid_cancel (bondedSigma_mul_bondedSigmaInv ⟨b.i.1, by have := b.j.2; omega⟩)

private lemma bondedGen_insert_max_eq_conj_leftPureGen {n : ℕ} (b : BondIndex n) (x : Fin n)
    (hix : b.i < x) (hxj : x < b.j) (hmax : ∀ y ∈ b.underpasses, y < x) :
    bondedGen (b.insertUnderpass x hix hxj) =
      ofBraidToBonded n (leftPureGen x b.j hxj)⁻¹ * bondedGen b *
        ofBraidToBonded n (leftPureGen x b.j hxj) := by
  induction hd : b.j.1 - 1 - x.1 generalizing b with
  | zero =>
    have hij1 : b.i.1 + 1 < b.j.1 := by omega
    have hx_eq : (⟨b.j.1 - 1, by have := b.j.2; omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
    have hI : ∀ l ∈ b.underpasses, b.i < l ∧ l.1 < b.j.1 - 1 := fun l hl ↦
      ⟨(b.underpasses_mem l hl).1, by have := hmax l hl; omega⟩
    have hb_over : BondIndex.slideRightOver b.i b.j hij1 b.underpasses hI = b :=
      BondIndex.ext rfl rfl rfl
    have hb_under : BondIndex.slideRightUnder b.i b.j hij1 b.underpasses hI =
        b.insertUnderpass x hix hxj :=
      BondIndex.ext rfl rfl (congrArg (insert · b.underpasses) hx_eq)
    have hk_eq : (⟨x.1, by have := b.j.2; omega⟩ : Fin (n - 1)) =
        ⟨b.j.1 - 1, by have := b.j.2; omega⟩ := Fin.ext (by dsimp; omega)
    have hover := bondedGen_vertex_slide_right_over b.i b.j hij1 b.underpasses hI
    have hunder := bondedGen_vertex_slide_right_under b.i b.j hij1 b.underpasses hI
    rw [hb_over] at hover
    rw [hb_under] at hunder
    have hinner := conj_inv_cancel (bondedSigmaInv_mul_bondedSigma _) hover
    rw [← hunder, hinner, leftPureGen_of_succ hxj (by omega), hk_eq, sq]
    simp only [mul_inv_rev, map_mul, ofBraidToBonded_sigma, ofBraidToBonded_sigma_inv, mul_assoc]
  | succ m ih =>
    have hxj1 : x.1 < b.j.1 - 1 := by omega
    have hij1 : b.i.1 + 1 < b.j.1 := by omega
    have hI : ∀ l ∈ b.underpasses, b.i < l ∧ l.1 < b.j.1 - 1 := fun l hl ↦
      ⟨(b.underpasses_mem l hl).1, by have := hmax l hl; omega⟩
    have hI_ins : ∀ l ∈ insert x b.underpasses, b.i < l ∧ l.1 < b.j.1 - 1 := fun l hl ↦ by
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact ⟨hix, hxj1⟩
      · exact hI l hl'
    let b' := BondIndex.rightInner b.i b.j hij1 b.underpasses hI
    have hix' : b'.i < x := by rw [BondIndex.rightInner_i]; exact hix
    have hxj' : x < b'.j := by rw [BondIndex.rightInner_j]; exact Fin.mk_lt_mk.mpr hxj1
    have hmax' : ∀ y ∈ b'.underpasses, y < x := by rw [BondIndex.rightInner_underpasses]; exact hmax
    have hd' : b'.j.1 - 1 - x.1 = m := by simp only [b', BondIndex.rightInner_j]; omega
    have hb_over : BondIndex.slideRightOver b.i b.j hij1 b.underpasses hI = b :=
      BondIndex.ext rfl rfl rfl
    have hb_ins_over : BondIndex.slideRightOver b.i b.j hij1 (insert x b.underpasses) hI_ins =
        b.insertUnderpass x hix hxj :=
      BondIndex.ext rfl rfl rfl
    have hb_ins_inner : BondIndex.rightInner b.i b.j hij1 (insert x b.underpasses) hI_ins =
        b'.insertUnderpass x hix' hxj' :=
      BondIndex.ext rfl rfl rfl
    have hover := bondedGen_vertex_slide_right_over b.i b.j hij1 b.underpasses hI
    have hover_ins :=
      bondedGen_vertex_slide_right_over b.i b.j hij1 (insert x b.underpasses) hI_ins
    rw [hb_over] at hover
    rw [hb_ins_over, hb_ins_inner] at hover_ins
    have hlg : leftPureGen x b'.j hxj' =
        leftPureGen x ⟨b.j.1 - 1, by have := b.j.2; omega⟩ (Fin.mk_lt_mk.mpr hxj1) := rfl
    rw [← hover_ins, ih b' hix' hxj' hmax' hd', hlg, ← hover,
      leftPureGen_step_right (i := x) (j := b.j) (by omega)]
    simp only [mul_inv_rev, inv_inv, map_mul, ofBraidToBonded_sigma, ofBraidToBonded_sigma_inv]
    simpa only [mul_assoc] using
      conj_mid_cancel (bondedSigmaInv_mul_bondedSigma ⟨b.j.1 - 1, by have := b.j.2; omega⟩)

/-- Right-threading formula for a bond indexed by any strictly increasing underpass list
`l = [l_1, …, l_h]`:
`b_{ij}^l = (A_{i, l_1} ⋯ A_{i, l_h}) * b_{ij} * (A_{i, l_1} ⋯ A_{i, l_h})⁻¹`. -/
theorem bondedGen_ofList_eq_rightThread {n : ℕ} (i j : Fin n) (hij : i < j)
    (l : List (Fin n)) (hord : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, i < x ∧ x < j) :
    bondedGen (BondIndex.ofList i j hij l hord hmem) =
      ofBraidToBonded n (rightThreadBraid i l (fun x hx ↦ (hmem x hx).1)) *
        overpassBond i j hij *
        ofBraidToBonded n (rightThreadBraid i l (fun x hx ↦ (hmem x hx).1))⁻¹ := by
  induction l with
  | nil =>
    have hb : BondIndex.ofList i j hij [] hord hmem = BondIndex.overpass i j hij :=
      BondIndex.ext rfl rfl (by simp)
    simp [hb, overpassBond_def]
  | cons x xs ih =>
    obtain ⟨hord_x, hord_xs⟩ := List.pairwise_cons.mp hord
    have hmem_xs : ∀ y ∈ xs, i < y ∧ y < j := fun y hy ↦ hmem y (List.mem_cons_of_mem x hy)
    let b_xs := BondIndex.ofList i j hij xs hord_xs hmem_xs
    have hix : b_xs.i < x := by rw [BondIndex.ofList_i]; exact (hmem x List.mem_cons_self).1
    have hxj : x < b_xs.j := by rw [BondIndex.ofList_j]; exact (hmem x List.mem_cons_self).2
    have hb : BondIndex.ofList i j hij (x :: xs) hord hmem =
        b_xs.insertUnderpass x hix hxj :=
      BondIndex.ext rfl rfl (by simp [BondIndex.insertUnderpass_underpasses, b_xs])
    have hmin : ∀ y ∈ b_xs.underpasses, x < y := fun y hy ↦
      hord_x y (List.mem_toFinset.mp (by simpa [b_xs] using hy))
    have hrg : rightPureGen b_xs.i x hix = rightPureGen i x (hmem x List.mem_cons_self).1 := rfl
    rw [hb, bondedGen_insert_min_eq_conj_rightPureGen b_xs x hix hxj hmin, hrg,
      ih hord_xs hmem_xs, rightThreadBraid_cons]
    simp only [mul_inv_rev, map_mul, mul_assoc]

/-- Right-threading formula for an arbitrary generic bond `b : BondIndex n` using the canonical
sorted underpass list `b.underpasses.sort (· ≤ ·)`. -/
theorem bondedGen_eq_rightThread {n : ℕ} (b : BondIndex n) :
    let l := b.underpasses.sort (· ≤ ·)
    have hl : ∀ x ∈ l, b.i < x := fun x hx ↦
      (b.underpasses_mem x ((Finset.mem_sort (· ≤ ·)).mp hx)).1
    bondedGen b =
      ofBraidToBonded n (rightThreadBraid b.i l hl) *
        overpassBond b.i b.j b.hij *
        ofBraidToBonded n (rightThreadBraid b.i l hl)⁻¹ := by
  intro l hl
  have hord : l.Pairwise (· < ·) := (Finset.sortedLT_sort b.underpasses).pairwise
  have hmem : ∀ x ∈ l, b.i < x ∧ x < b.j := fun x hx ↦
    b.underpasses_mem x ((Finset.mem_sort (· ≤ ·)).mp hx)
  have hb : b = BondIndex.ofList b.i b.j b.hij l hord hmem :=
    BondIndex.ext rfl rfl (by simp [l])
  conv_lhs => rw [hb]
  exact bondedGen_ofList_eq_rightThread b.i b.j b.hij l hord hmem

/-- Left-threading formula for a bond indexed by any strictly increasing underpass list
`l = [l_1, …, l_h]`, expressing `b_{ij}^l` as `(leftThreadBraid j l)⁻¹ * b_{ij} *
(leftThreadBraid j l)`. -/
theorem bondedGen_ofList_eq_leftThread {n : ℕ} (i j : Fin n) (hij : i < j)
    (l : List (Fin n)) (hord : l.Pairwise (· < ·)) (hmem : ∀ x ∈ l, i < x ∧ x < j) :
    bondedGen (BondIndex.ofList i j hij l hord hmem) =
      ofBraidToBonded n (leftThreadBraid j l (fun x hx ↦ (hmem x hx).2))⁻¹ *
        overpassBond i j hij *
        ofBraidToBonded n (leftThreadBraid j l (fun x hx ↦ (hmem x hx).2)) := by
  induction l using List.reverseRecOn with
  | nil =>
    have hb : BondIndex.ofList i j hij [] hord hmem = BondIndex.overpass i j hij :=
      BondIndex.ext rfl rfl (by simp)
    simp [hb, overpassBond_def]
  | append_singleton xs x ih =>
    have hord_xs : xs.Pairwise (· < ·) := (List.pairwise_append.mp hord).1
    have hord_x : ∀ y ∈ xs, y < x := fun y hy ↦
      (List.pairwise_append.mp hord).2.2 y hy x (List.mem_singleton.mpr rfl)
    have hmem_xs : ∀ y ∈ xs, i < y ∧ y < j := fun y hy ↦ hmem y (List.mem_append_left [x] hy)
    have hx_mem : i < x ∧ x < j :=
      hmem x (List.mem_append_right xs (List.mem_singleton.mpr rfl))
    let b_xs := BondIndex.ofList i j hij xs hord_xs hmem_xs
    have hix : b_xs.i < x := by rw [BondIndex.ofList_i]; exact hx_mem.1
    have hxj : x < b_xs.j := by rw [BondIndex.ofList_j]; exact hx_mem.2
    have hb : BondIndex.ofList i j hij (xs ++ [x]) hord hmem =
        b_xs.insertUnderpass x hix hxj :=
      BondIndex.ext rfl rfl (by
        rw [BondIndex.insertUnderpass_underpasses]
        ext y; simp [b_xs])
    have hmax : ∀ y ∈ b_xs.underpasses, y < x := fun y hy ↦
      hord_x y (List.mem_toFinset.mp (by simpa [b_xs] using hy))
    have hlg : leftPureGen x b_xs.j hxj = leftPureGen x j hx_mem.2 := rfl
    rw [hb, bondedGen_insert_max_eq_conj_leftPureGen b_xs x hix hxj hmax, hlg,
      ih hord_xs hmem_xs, leftThreadBraid_append, leftThreadBraid_cons, leftThreadBraid_nil,
      mul_one]
    simp only [mul_inv_rev, map_mul, mul_assoc]

/-- Left-threading formula for an arbitrary generic bond `b : BondIndex n` using the canonical
sorted underpass list `b.underpasses.sort (· ≤ ·)`. -/
theorem bondedGen_eq_leftThread {n : ℕ} (b : BondIndex n) :
    let l := b.underpasses.sort (· ≤ ·)
    have hl : ∀ x ∈ l, x < b.j := fun x hx ↦
      (b.underpasses_mem x ((Finset.mem_sort (· ≤ ·)).mp hx)).2
    bondedGen b =
      ofBraidToBonded n (leftThreadBraid b.j l hl)⁻¹ *
        overpassBond b.i b.j b.hij *
        ofBraidToBonded n (leftThreadBraid b.j l hl) := by
  intro l hl
  have hord : l.Pairwise (· < ·) := (Finset.sortedLT_sort b.underpasses).pairwise
  have hmem : ∀ x ∈ l, b.i < x ∧ x < b.j := fun x hx ↦
    b.underpasses_mem x ((Finset.mem_sort (· ≤ ·)).mp hx)
  have hb : b = BondIndex.ofList b.i b.j b.hij l hord hmem :=
    BondIndex.ext rfl rfl (by simp [l])
  conv_lhs => rw [hb]
  exact bondedGen_ofList_eq_leftThread b.i b.j b.hij l hord hmem

/-- The elementary braidings `bondedSigma`, their inverses `bondedSigmaInv`, and the uniform
overpassing bonds `overpassBond i j hij` generate the entire monoid `BondedBraidMonoid n`. -/
theorem closure_bondedSigma_overpassBond_eq_top (n : ℕ) :
    Submonoid.closure
      (Set.range (bondedSigma (n := n)) ∪ Set.range (bondedSigmaInv (n := n)) ∪
        {x : BondedBraidMonoid n | ∃ (i j : Fin n) (hij : i < j), x = overpassBond i j hij}) =
      ⊤ := by
  let S : Set (BondedBraidMonoid n) :=
    Set.range (bondedSigma (n := n)) ∪ Set.range (bondedSigmaInv (n := n)) ∪
      {x : BondedBraidMonoid n | ∃ (i j : Fin n) (hij : i < j), x = overpassBond i j hij}
  have hbraid : ∀ g : BraidGroup n,
      ofBraidToBonded n g ∈ Submonoid.closure S ∧
        ofBraidToBonded n g⁻¹ ∈ Submonoid.closure S := by
    intro g
    induction g using BraidGroup.sigma_induction_on with
    | sigma k =>
      rw [ofBraidToBonded_sigma, ofBraidToBonded_sigma_inv]
      exact ⟨Submonoid.subset_closure (Or.inl (Or.inl ⟨k, rfl⟩)),
        Submonoid.subset_closure (Or.inl (Or.inr ⟨k, rfl⟩))⟩
    | one => simp
    | mul x y hx hy =>
      rw [map_mul, mul_inv_rev, map_mul]
      exact ⟨Submonoid.mul_mem _ hx.1 hy.1, Submonoid.mul_mem _ hy.2 hx.2⟩
    | inv x hx => rw [inv_inv]; exact ⟨hx.2, hx.1⟩
  rw [eq_top_iff]
  rintro x -
  induction x using PresentedMonoid.inductionOn with
  | h w =>
    induction w using FreeMonoid.inductionOn with
    | one => exact Submonoid.one_mem _
    | of g =>
      rcases g with k | k | b
      · exact Submonoid.subset_closure (Or.inl (Or.inl ⟨k, rfl⟩))
      · exact Submonoid.subset_closure (Or.inl (Or.inr ⟨k, rfl⟩))
      · change bondedGen b ∈ Submonoid.closure S
        rw [bondedGen_eq_rightThread b]
        refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (hbraid _).1 ?_) (hbraid _).2
        exact Submonoid.subset_closure (Or.inr ⟨b.i, b.j, b.hij, rfl⟩)
    | mul u v hu hv =>
      rw [map_mul]
      exact Submonoid.mul_mem _ hu hv

end Threading

end Papers.arxiv_2609_35340
