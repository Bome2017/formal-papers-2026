/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reginald Koo, Zhenheng Li, "Enumeration of
   Upper Triangular Symplectic Renner Monoids", arXiv:2610.05396,
   https://arxiv.org/abs/2610.05396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.InverseSemigroup.SymmetricInverse.Monoid
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Matrix.PEquiv

import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Rook Monoids and the Rook Matrix Isomorphism

Formalization of Section 1 (lines 90–114) and Section 2 (lines 221–225) of Reginald Koo and
Zhenheng Li, *Enumeration of Upper Triangular Symplectic Renner Monoids* (`arXiv:2610.05396`,
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`).

The rook monoid `R_m` (`RookMonoid m`) is realized on the canonical carrier
`(SymmetricInverseMonoid m)ᵐᵒᵖ` so that multiplication `g * f` applies `f` first and `g` second,
matching function composition `g ∘ f` and matrix multiplication `toMatrixHom m R (g * f) =
toMatrixHom m R g * toMatrixHom m R f`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2610_05396`:

- **Rook monoid API**:
  `RookMonoid`, `RookMonoid.instFintype`, `RookMonoid.apply`, `RookMonoid.apply_def`,
  `RookMonoid.ext`, `RookMonoid.ext_mem_iff`, `RookMonoid.apply_one`,
  `RookMonoid.apply_mul_eq_some_iff`, `RookMonoid.apply_inj`, `RookMonoid.partialInv`,
  `RookMonoid.partialInv_def`, `RookMonoid.apply_partialInv_eq_some_iff`,
  `RookMonoid.partialInv_partialInv`, `RookMonoid.partialInv_mul`, `RookMonoid.partialInv_one`,
  `RookMonoid.dom`, `RookMonoid.dom_def`, `RookMonoid.mem_dom_iff`, `RookMonoid.coe_dom`,
  `RookMonoid.dom_one`, `RookMonoid.dom_mul_subset`, `RookMonoid.ran`, `RookMonoid.ran_def`,
  `RookMonoid.mem_ran_iff`, `RookMonoid.coe_ran`, `RookMonoid.ran_one`, `RookMonoid.ran_mul_subset`,
  `RookMonoid.dom_partialInv`, `RookMonoid.ran_partialInv`, `RookMonoid.image`,
  `RookMonoid.image_def`, `RookMonoid.mem_image_iff`, `RookMonoid.image_empty`,
  `RookMonoid.image_one`, `RookMonoid.image_subset_ran`, `RookMonoid.image_dom`,
  `RookMonoid.image_univ`, `RookMonoid.image_mul`, `RookMonoid.image_mono`,
  `RookMonoid.dom_mul_eq`, `RookMonoid.ran_mul_eq`, `RookMonoid.partialInv_image_image`,
  `RookMonoid.card_image_of_subset_dom`, `RookMonoid.card_dom_eq_card_ran`,
  `RookMonoid.ofPairs`, `RookMonoid.apply_ofPairs_eq_some_iff`.
- **Permutations, reversal involution, and rook matrices**:
  `ofPermHom`, `ofPermHom_def`, `ofPermHom_injective`, `apply_ofPermHom`, `dom_ofPermHom`,
  `ran_ofPermHom`, `image_ofPermHom`, `partialInv_ofPermHom`, `revElt`, `revElt_def`,
  `apply_revElt`, `image_revElt`, `revElt_mul_revElt`, `toMatrixHom`, `toMatrixHom_apply`,
  `toMatrixHom_injective`, `IsRookMatrix`, `isRookMatrix_def`, `isRookMatrix_toMatrixHom`,
  `isRookMatrix_iff_exists_toMatrixHom`, `rookMatrixSubmonoid`, `mem_rookMatrixSubmonoid_iff`,
  `rookMulEquivMatrix`, `coe_rookMulEquivMatrix_apply`.
- **Full and proper transformations**:
  `RookMonoid.IsFull`, `RookMonoid.isFull_def`, `RookMonoid.isFull_iff`,
  `RookMonoid.instDecidablePredIsFull`, `RookMonoid.isFull_one`, `RookMonoid.isFull_ofPermHom`,
  `RookMonoid.isFull_iff_ran_eq_univ`, `RookMonoid.IsProper`, `RookMonoid.isProper_def`,
  `RookMonoid.isProper_iff`, `RookMonoid.instDecidablePredIsProper`,
  `RookMonoid.isProper_iff_not_isFull`, `RookMonoid.isProper_iff_ran_ne_univ`,
  `RookMonoid.isProper_partialInv_iff`, `RookMonoid.IsProper.mul_left`,
  `RookMonoid.IsProper.mul_right`, `RookMonoid.isUnit_iff_isFull`,
  `RookMonoid.isUnit_iff_exists_ofPermHom`.
- **Matrix helpers and Section 1 `M_4^*` example**:
  `row4`, `mat4`, `row2`, `mat2`, `exampleM4`, `toMatrixHom_exampleM4`, `dom_exampleM4`,
  `ran_exampleM4`, `apply_exampleM4`.

## Source correspondence

- Section 1 (lines 90–114): rook monoid `R_m` (`RookMonoid`), rook matrix monoid `M_m^*`
  (`rookMatrixSubmonoid`), monoid isomorphism `R_m ≃* M_m^*` (`rookMulEquivMatrix`), and the
  `M_4^*` example (`exampleM4`).
- Section 2 (lines 221–225), `\label{properInParTrans}`: `RookMonoid.IsFull`,
  `RookMonoid.IsProper`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_05396

open PaperLib
open scoped Nat

/-- The rook monoid `R_m` of injective partial transformations on `Fin m`, realized as the
multiplicative opposite of `SymmetricInverseMonoid m` so that `g * f` applies `f` first and
then `g`. -/
abbrev RookMonoid (m : ℕ) : Type := (SymmetricInverseMonoid m)ᵐᵒᵖ

namespace RookMonoid

/-- Scoped finite type structure on `RookMonoid m`. -/
scoped instance instFintype (m : ℕ) : Fintype (RookMonoid m) :=
  Fintype.ofEquiv (SymmetricInverseMonoid m) MulOpposite.opEquiv

section Basic

variable {m : ℕ}

/-- Pointwise evaluation of a rook monoid element `f : RookMonoid m` at `j : Fin m`. -/
def apply (f : RookMonoid m) (j : Fin m) : Option (Fin m) :=
  f.unop.toPEquiv j

/-- Definitional equality for `RookMonoid.apply`. -/
theorem apply_def (f : RookMonoid m) (j : Fin m) : f.apply j = f.unop.toPEquiv j := rfl

/-- Scoped extensionality for `RookMonoid m` via pointwise evaluation. -/
@[scoped ext]
theorem ext {f g : RookMonoid m} (h : ∀ j : Fin m, f.apply j = g.apply j) : f = g :=
  MulOpposite.unop_injective (SymmetricInverseMonoid.ext (PEquiv.ext h))

/-- Extensionality for `RookMonoid m` via graph membership. -/
theorem ext_mem_iff {f g : RookMonoid m}
    (h : ∀ j i : Fin m, i ∈ f.apply j ↔ i ∈ g.apply j) : f = g :=
  ext fun j ↦ Option.ext fun i ↦ h j i

/-- Identity evaluation on `RookMonoid m`. -/
@[simp, grind =]
theorem apply_one (j : Fin m) : (1 : RookMonoid m).apply j = some j := by
  simp [apply_def, SymmetricInverseMonoid.toPEquiv_one]

/-- Pointwise characterization for multiplication `g * f` (applying `f` first, then `g`). -/
@[grind =]
theorem apply_mul_eq_some_iff {f g : RookMonoid m} {j i : Fin m} :
    (g * f).apply j = some i ↔ ∃ k : Fin m, f.apply j = some k ∧ g.apply k = some i := by
  rw [apply_def, MulOpposite.unop_mul, SymmetricInverseMonoid.toPEquiv_mul, PEquiv.trans_eq_some]
  rfl

/-- Injectivity of a rook monoid element on its domain. -/
theorem apply_inj {f : RookMonoid m} {j₁ j₂ i : Fin m}
    (h₁ : f.apply j₁ = some i) (h₂ : f.apply j₂ = some i) : j₁ = j₂ :=
  f.unop.toPEquiv.inj h₁ h₂

/-- The partial inverse `f⁻¹` of `f : RookMonoid m`. -/
def partialInv (f : RookMonoid m) : RookMonoid m :=
  MulOpposite.op (star f.unop)

/-- Definitional equality for `RookMonoid.partialInv`. -/
theorem partialInv_def (f : RookMonoid m) : f.partialInv = MulOpposite.op (star f.unop) := rfl

/-- Pointwise characterization of `partialInv`. -/
@[simp, grind =]
theorem apply_partialInv_eq_some_iff {f : RookMonoid m} {i j : Fin m} :
    f.partialInv.apply i = some j ↔ f.apply j = some i := by
  rw [apply_def, partialInv_def, MulOpposite.unop_op, SymmetricInverseMonoid.toPEquiv_star,
    PEquiv.eq_some_iff]
  rfl

/-- Partial inversion is an involution on `RookMonoid m`. -/
@[simp, grind =]
theorem partialInv_partialInv (f : RookMonoid m) : f.partialInv.partialInv = f := by
  simp [partialInv_def]

/-- Partial inversion reverses multiplication order on `RookMonoid m`. -/
@[simp, grind =]
theorem partialInv_mul (g f : RookMonoid m) :
    (g * f).partialInv = f.partialInv * g.partialInv := by
  simp [partialInv_def, MulOpposite.unop_mul, star_mul, MulOpposite.op_mul]

/-- Partial inverse of the identity is the identity. -/
@[simp, grind =]
theorem partialInv_one : (1 : RookMonoid m).partialInv = 1 := by
  simp [partialInv_def]

/-- The domain `D(f)` of `f : RookMonoid m` as a finset of `Fin m`. -/
def dom (f : RookMonoid m) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ (f.apply j).isSome

/-- Definitional characterization of `RookMonoid.dom`. -/
theorem dom_def (f : RookMonoid m) :
    f.dom = Finset.univ.filter fun j ↦ (f.apply j).isSome := rfl

/-- Membership characterization for `RookMonoid.dom`. -/
@[simp, grind =]
theorem mem_dom_iff {f : RookMonoid m} {j : Fin m} :
    j ∈ f.dom ↔ ∃ i : Fin m, f.apply j = some i := by
  simp [dom_def, Option.isSome_iff_exists]

/-- Coercion of `f.dom` to `Set (Fin m)` equals `f.unop.dom`. -/
theorem coe_dom (f : RookMonoid m) : (f.dom : Set (Fin m)) = f.unop.dom := by
  ext j
  rw [Finset.mem_coe, mem_dom_iff, SymmetricInverseMonoid.mem_dom_iff]
  rfl

/-- The domain of `1 : RookMonoid m` is `Finset.univ`. -/
@[simp, grind =]
theorem dom_one : (1 : RookMonoid m).dom = Finset.univ := by ext j; simp

/-- The domain of a product `g * f` is contained in `f.dom`. -/
theorem dom_mul_subset (g f : RookMonoid m) : (g * f).dom ⊆ f.dom := by
  intro j hj
  rcases mem_dom_iff.mp hj with ⟨i, hi⟩
  rcases apply_mul_eq_some_iff.mp hi with ⟨k, hk, _⟩
  exact mem_dom_iff.mpr ⟨k, hk⟩

/-- The range `R(f)` of `f : RookMonoid m` as a finset of `Fin m`. -/
def ran (f : RookMonoid m) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ (f.partialInv.apply i).isSome

/-- Definitional characterization of `RookMonoid.ran`. -/
theorem ran_def (f : RookMonoid m) :
    f.ran = Finset.univ.filter fun i ↦ (f.partialInv.apply i).isSome := rfl

/-- Membership characterization for `RookMonoid.ran`. -/
@[simp, grind =]
theorem mem_ran_iff {f : RookMonoid m} {i : Fin m} :
    i ∈ f.ran ↔ ∃ j : Fin m, f.apply j = some i := by
  simp [ran_def, Option.isSome_iff_exists]

/-- Coercion of `f.ran` to `Set (Fin m)` equals `f.unop.ran`. -/
theorem coe_ran (f : RookMonoid m) : (f.ran : Set (Fin m)) = f.unop.ran := by
  ext i
  rw [Finset.mem_coe, mem_ran_iff, SymmetricInverseMonoid.mem_ran_iff]
  rfl

/-- The range of `1 : RookMonoid m` is `Finset.univ`. -/
@[simp, grind =]
theorem ran_one : (1 : RookMonoid m).ran = Finset.univ := by ext i; simp

/-- The range of a product `g * f` is contained in `g.ran`. -/
theorem ran_mul_subset (g f : RookMonoid m) : (g * f).ran ⊆ g.ran := by
  intro i hi
  rcases mem_ran_iff.mp hi with ⟨j, hj⟩
  rcases apply_mul_eq_some_iff.mp hj with ⟨k, _, hki⟩
  exact mem_ran_iff.mpr ⟨k, hki⟩

/-- The domain of `f.partialInv` equals `f.ran`. -/
@[simp, grind =]
theorem dom_partialInv (f : RookMonoid m) : f.partialInv.dom = f.ran := by ext i; simp

/-- The range of `f.partialInv` equals `f.dom`. -/
@[simp, grind =]
theorem ran_partialInv (f : RookMonoid m) : f.partialInv.ran = f.dom := by ext j; simp

/-- Image `f(I)` of a finset `I : Finset (Fin m)` under `f : RookMonoid m`. -/
def image (f : RookMonoid m) (I : Finset (Fin m)) : Finset (Fin m) :=
  I.biUnion fun j ↦ Option.elim (f.apply j) ∅ ({·})

/-- Definitional characterization of `RookMonoid.image`. -/
theorem image_def (f : RookMonoid m) (I : Finset (Fin m)) :
    f.image I = I.biUnion fun j ↦ Option.elim (f.apply j) ∅ ({·}) := rfl

/-- Membership characterization for `RookMonoid.image`. -/
@[simp, grind =]
theorem mem_image_iff {f : RookMonoid m} {I : Finset (Fin m)} {i : Fin m} :
    i ∈ f.image I ↔ ∃ j ∈ I, f.apply j = some i := by
  rw [image_def, Finset.mem_biUnion]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  cases h : f.apply j with
  | none => simp
  | some y => simp [eq_comm]

/-- Image of the empty finset is empty. -/
@[simp, grind =]
theorem image_empty (f : RookMonoid m) : f.image ∅ = ∅ := by ext i; simp

/-- Image under the identity element is the identity on finsets. -/
@[simp, grind =]
theorem image_one (I : Finset (Fin m)) : (1 : RookMonoid m).image I = I := by ext i; simp

/-- Image of any finset under `f` is contained in `f.ran`. -/
theorem image_subset_ran (f : RookMonoid m) (I : Finset (Fin m)) : f.image I ⊆ f.ran := by
  intro i hi
  rcases mem_image_iff.mp hi with ⟨j, _, hij⟩
  exact mem_ran_iff.mpr ⟨j, hij⟩

/-- Image of `f.dom` under `f` is `f.ran`. -/
@[simp, grind =]
theorem image_dom (f : RookMonoid m) : f.image f.dom = f.ran := by
  ext i
  simp only [mem_image_iff, mem_dom_iff, mem_ran_iff]
  exact ⟨fun ⟨j, _, hij⟩ ↦ ⟨j, hij⟩, fun ⟨j, hij⟩ ↦ ⟨j, ⟨i, hij⟩, hij⟩⟩

/-- Image of `Finset.univ` under `f` is `f.ran`. -/
@[simp, grind =]
theorem image_univ (f : RookMonoid m) : f.image Finset.univ = f.ran := by ext i; simp

/-- Composition of images under multiplication `g * f`. -/
@[simp, grind =]
theorem image_mul (g f : RookMonoid m) (I : Finset (Fin m)) :
    (g * f).image I = g.image (f.image I) := by
  ext i
  simp only [mem_image_iff, apply_mul_eq_some_iff]
  exact ⟨fun ⟨j, hj, k, hjk, hki⟩ ↦ ⟨k, ⟨j, hj, hjk⟩, hki⟩,
    fun ⟨k, ⟨j, hj, hjk⟩, hki⟩ ↦ ⟨j, hj, k, hjk, hki⟩⟩

/-- Monotonicity of `RookMonoid.image`. -/
theorem image_mono (f : RookMonoid m) {I J : Finset (Fin m)} (hIJ : I ⊆ J) :
    f.image I ⊆ f.image J := fun _ hi ↦
  let ⟨j, hj, hij⟩ := mem_image_iff.mp hi
  mem_image_iff.mpr ⟨j, hIJ hj, hij⟩

/-- Domain of `g * f` equals `f.partialInv.image (f.ran ∩ g.dom)`. -/
theorem dom_mul_eq (g f : RookMonoid m) :
    (g * f).dom = f.partialInv.image (f.ran ∩ g.dom) := by
  ext j
  simp only [mem_dom_iff, apply_mul_eq_some_iff, mem_image_iff, Finset.mem_inter, mem_ran_iff,
    apply_partialInv_eq_some_iff]
  exact ⟨fun ⟨i, k, hjk, hki⟩ ↦ ⟨k, ⟨⟨j, hjk⟩, i, hki⟩, hjk⟩,
    fun ⟨k, ⟨_, i, hki⟩, hjk⟩ ↦ ⟨i, k, hjk, hki⟩⟩

/-- Range of `g * f` equals `g.image (f.ran ∩ g.dom)`. -/
theorem ran_mul_eq (g f : RookMonoid m) :
    (g * f).ran = g.image (f.ran ∩ g.dom) := by
  ext i
  simp only [mem_ran_iff, apply_mul_eq_some_iff, mem_image_iff, Finset.mem_inter, mem_dom_iff]
  exact ⟨fun ⟨j, k, hjk, hki⟩ ↦ ⟨k, ⟨⟨j, hjk⟩, i, hki⟩, hki⟩,
    fun ⟨k, ⟨⟨j, hjk⟩, _⟩, hki⟩ ↦ ⟨j, k, hjk, hki⟩⟩

/-- If `I ⊆ f.dom`, applying `f.partialInv.image` recovers `I`. -/
theorem partialInv_image_image {f : RookMonoid m} {I : Finset (Fin m)} (hI : I ⊆ f.dom) :
    f.partialInv.image (f.image I) = I := by
  ext j
  simp only [mem_image_iff, apply_partialInv_eq_some_iff]
  refine ⟨fun ⟨i, ⟨k, hk, hik⟩, hij⟩ ↦ (apply_inj hij hik) ▸ hk, fun hj ↦ ?_⟩
  rcases mem_dom_iff.mp (hI hj) with ⟨i, hij⟩
  exact ⟨i, ⟨j, hj, hij⟩, hij⟩

/-- `f.image` preserves cardinality of any subset `I ⊆ f.dom`. -/
theorem card_image_of_subset_dom {f : RookMonoid m} {I : Finset (Fin m)} (hI : I ⊆ f.dom) :
    (f.image I).card = I.card := by
  refine (Finset.card_bij (fun j hj ↦ (f.apply j).get (Finset.mem_filter.mp (hI hj)).2)
    (fun j hj ↦ mem_image_iff.mpr ⟨j, hj, (Option.some_get _).symm⟩)
    (fun _ _ _ _ heq ↦ apply_inj (heq ▸ (Option.some_get _).symm) (Option.some_get _).symm)
    fun i hi ↦ ?_).symm
  rcases mem_image_iff.mp hi with ⟨j, hj, hij⟩
  exact ⟨j, hj, Option.some.inj ((Option.some_get _).trans hij)⟩

/-- The domain and range of any rook monoid element have equal cardinality. -/
theorem card_dom_eq_card_ran (f : RookMonoid m) : f.dom.card = f.ran.card := by
  rw [← f.image_dom, card_image_of_subset_dom Finset.Subset.rfl]

end Basic

/-- Lookup characterization by first coordinate in a pair list with duplicate-free first
coordinates. -/
theorem find_fst_eq_some_iff {m : ℕ} {l : List (Fin m × Fin m)}
    (hl : (l.map Prod.fst).Nodup) {i j : Fin m} :
    (l.find? fun p ↦ p.1 == i).map Prod.snd = some j ↔ (i, j) ∈ l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
    by_cases hai : a = i
    · subst hai
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq,
        List.mem_cons, Prod.mk.injEq, true_and]
      exact ⟨Or.inl ∘ Eq.symm, fun h ↦ h.elim Eq.symm fun hm ↦ False.elim (hl.1 ⟨(a, j), hm, rfl⟩)⟩
    · have hne : (a == i) = false := beq_false_of_ne hai
      simp only [List.find?_cons, hne, List.mem_cons, Prod.mk.injEq, ih hl.2]
      exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ False.elim (hai h1.1.symm)) id⟩

/-- Lookup characterization by second coordinate in a pair list with duplicate-free second
coordinates. -/
theorem find_snd_eq_some_iff {m : ℕ} {l : List (Fin m × Fin m)}
    (hl : (l.map Prod.snd).Nodup) {i j : Fin m} :
    (l.find? fun p ↦ p.2 == j).map Prod.fst = some i ↔ (i, j) ∈ l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
    by_cases hbj : b = j
    · subst hbj
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq,
        List.mem_cons, Prod.mk.injEq, and_true]
      exact ⟨Or.inl ∘ Eq.symm, fun h ↦ h.elim Eq.symm fun hm ↦ False.elim (hl.1 ⟨(i, b), hm, rfl⟩)⟩
    · have hne : (b == j) = false := beq_false_of_ne hbj
      simp only [List.find?_cons, hne, List.mem_cons, Prod.mk.injEq, ih hl.2]
      exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ False.elim (hbj h1.2.symm)) id⟩

/-- Constructs an element of `RookMonoid m` from a list of `(row, col)` pairs where `1`s occur,
sending `j ↦ i` for each `(i, j) ∈ pairs`. -/
def ofPairs {m : ℕ} (pairs : List (Fin m × Fin m))
    (hrow : (pairs.map Prod.fst).Nodup)
    (hcol : (pairs.map Prod.snd).Nodup) : RookMonoid m :=
  MulOpposite.op
    { toPEquiv :=
        { toFun := fun j ↦ (pairs.find? fun p ↦ p.2 == j).map Prod.fst
          invFun := fun i ↦ (pairs.find? fun p ↦ p.1 == i).map Prod.snd
          inv := fun _ _ ↦ (find_fst_eq_some_iff hrow).trans (find_snd_eq_some_iff hcol).symm } }

/-- Pointwise evaluation of `ofPairs`. -/
@[simp, grind =]
theorem apply_ofPairs_eq_some_iff {m : ℕ} {pairs : List (Fin m × Fin m)}
    (hrow : (pairs.map Prod.fst).Nodup) (hcol : (pairs.map Prod.snd).Nodup)
    {i j : Fin m} : (ofPairs pairs hrow hcol).apply j = some i ↔ (i, j) ∈ pairs :=
  find_snd_eq_some_iff hcol

end RookMonoid

/-! ### Permutation embedding, reversal element, and rook matrix isomorphism -/

/-- The injective monoid homomorphism `Equiv.Perm (Fin m) →* RookMonoid m` sending a permutation
`σ` to its corresponding full rook monoid element. -/
def ofPermHom (m : ℕ) : Equiv.Perm (Fin m) →* RookMonoid m where
  toFun σ := MulOpposite.op (SymmetricInverseMonoid.ofPerm σ)
  map_one' := by rw [SymmetricInverseMonoid.ofPerm_one, MulOpposite.op_one]
  map_mul' σ τ := by rw [SymmetricInverseMonoid.ofPerm_mul, MulOpposite.op_mul]

/-- Definitional evaluation of `ofPermHom`. -/
theorem ofPermHom_def (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    ofPermHom m σ = MulOpposite.op (SymmetricInverseMonoid.ofPerm σ) := rfl

/-- `ofPermHom` is injective. -/
theorem ofPermHom_injective (m : ℕ) : Function.Injective (ofPermHom m) :=
  MulOpposite.op_injective.comp SymmetricInverseMonoid.ofPerm_injective

/-- Pointwise application of `ofPermHom m σ`. -/
@[simp, grind =]
theorem apply_ofPermHom {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : Fin m) :
    (ofPermHom m σ).apply j = some (σ j) := by
  rw [RookMonoid.apply_def, ofPermHom_def, MulOpposite.unop_op,
    SymmetricInverseMonoid.toPEquiv_ofPerm, Equiv.toPEquiv_apply]

/-- Domain of `ofPermHom m σ` is `Finset.univ`. -/
@[simp, grind =]
theorem dom_ofPermHom {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (ofPermHom m σ).dom = Finset.univ := by ext j; simp

/-- Range of `ofPermHom m σ` is `Finset.univ`. -/
@[simp, grind =]
theorem ran_ofPermHom {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (ofPermHom m σ).ran = Finset.univ := by
  ext i
  simp only [RookMonoid.mem_ran_iff, apply_ofPermHom, Option.some.injEq, Finset.mem_univ, iff_true]
  exact ⟨σ⁻¹ i, by simp⟩

/-- Image of a finset under `ofPermHom m σ`. -/
@[simp, grind =]
theorem image_ofPermHom {m : ℕ} (σ : Equiv.Perm (Fin m)) (I : Finset (Fin m)) :
    (ofPermHom m σ).image I = I.image σ := by ext i; simp [eq_comm]

/-- Partial inverse of `ofPermHom m σ` is `ofPermHom m σ⁻¹`. -/
@[simp, grind =]
theorem partialInv_ofPermHom {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (ofPermHom m σ).partialInv = ofPermHom m σ⁻¹ := by
  rw [RookMonoid.partialInv_def, ofPermHom_def, MulOpposite.unop_op,
    ← SymmetricInverseMonoid.ofPerm_inv]
  rfl

/-- The order-reversing involution `θ(i) = m - 1 - i` as an element of `RookMonoid m`. -/
def revElt (m : ℕ) : RookMonoid m := ofPermHom m Fin.revPerm

/-- Definitional equality for `revElt`. -/
theorem revElt_def (m : ℕ) : revElt m = ofPermHom m Fin.revPerm := rfl

/-- Pointwise evaluation of `revElt m`. -/
@[simp, grind =]
theorem apply_revElt (m : ℕ) (j : Fin m) : (revElt m).apply j = some (Fin.rev j) := by
  simp [revElt_def]

/-- Image of a finset under `revElt m`. -/
@[simp, grind =]
theorem image_revElt (m : ℕ) (I : Finset (Fin m)) : (revElt m).image I = I.image Fin.rev := by
  ext i; simp [revElt_def]

/-- `revElt m` is an involution in `RookMonoid m`. -/
@[simp, grind =]
theorem revElt_mul_revElt (m : ℕ) : revElt m * revElt m = 1 := by
  rw [revElt_def, ← map_mul, ← map_one (ofPermHom m)]
  congr 1; ext i; simp

/-- Matrix representation `RookMonoid m →* Matrix (Fin m) (Fin m) R`, sending `f` to the matrix
with `(i, j)`-entry `1` iff `f(j) = i` and `0` otherwise. -/
def toMatrixHom (m : ℕ) (R : Type*) [CommSemiring R] :
    RookMonoid m →* Matrix (Fin m) (Fin m) R where
  toFun f := Matrix.transpose f.unop.toPEquiv.toMatrix
  map_one' := by
    rw [MulOpposite.unop_one, SymmetricInverseMonoid.toPEquiv_one,
      PEquiv.toMatrix_refl (α := R), Matrix.transpose_one]
  map_mul' g f := by
    rw [MulOpposite.unop_mul, SymmetricInverseMonoid.toPEquiv_mul, PEquiv.toMatrix_trans,
      Matrix.transpose_mul]

/-- Entrywise evaluation of `toMatrixHom`. -/
@[simp, grind =]
theorem toMatrixHom_apply (m : ℕ) (R : Type*) [CommSemiring R] (f : RookMonoid m)
    (i j : Fin m) : toMatrixHom m R f i j = if f.apply j = some i then 1 else 0 := by
  change (Matrix.transpose f.unop.toPEquiv.toMatrix) i j = _
  simp only [Matrix.transpose_apply, PEquiv.toMatrix_apply, RookMonoid.apply_def, Option.mem_def]
  by_cases h : (MulOpposite.unop f).toPEquiv j = some i <;> simp [h]

/-- `toMatrixHom` is injective over any nontrivial commutative semiring `R`. -/
theorem toMatrixHom_injective (m : ℕ) (R : Type*) [CommSemiring R] [Nontrivial R] :
    Function.Injective (toMatrixHom m R) := by
  intro f g hfg
  change Matrix.transpose (f.unop.toPEquiv.toMatrix (α := R)) =
    Matrix.transpose (g.unop.toPEquiv.toMatrix (α := R)) at hfg
  exact MulOpposite.unop_injective
    (SymmetricInverseMonoid.ext (PEquiv.toMatrix_injective (Matrix.transpose_injective hfg)))

/-- Predicate asserting that `A : Matrix (Fin m) (Fin m) ℕ` is a rook matrix: every entry is `0`
or `1`, and each row and column contains at most one `1`. -/
def IsRookMatrix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ) : Prop :=
  (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    (∀ i j₁ j₂, A i j₁ = 1 → A i j₂ = 1 → j₁ = j₂) ∧
    (∀ i₁ i₂ j, A i₁ j = 1 → A i₂ j = 1 → i₁ = i₂)

/-- Definitional characterization of `IsRookMatrix`. -/
theorem isRookMatrix_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℕ) :
    IsRookMatrix A =
      ((∀ i j, A i j = 0 ∨ A i j = 1) ∧
        (∀ i j₁ j₂, A i j₁ = 1 → A i j₂ = 1 → j₁ = j₂) ∧
        (∀ i₁ i₂ j, A i₁ j = 1 → A i₂ j = 1 → i₁ = i₂)) := rfl

private theorem toMatrixHom_ofRookMatrix {m : ℕ} {A : Matrix (Fin m) (Fin m) ℕ}
    (hA : IsRookMatrix A) : ∃ f : RookMonoid m, toMatrixHom m ℕ f = A := by
  let pairs := ((List.finRange m).product (List.finRange m)).filter fun p ↦ A p.1 p.2 == 1
  have hnd : pairs.Nodup :=
    List.Nodup.filter _ (List.Nodup.product (List.nodup_finRange m) (List.nodup_finRange m))
  have hmem : ∀ {i j : Fin m}, (i, j) ∈ pairs ↔ A i j = 1 := fun {i j} ↦ by
    simp [pairs, List.mem_finRange]
  have hrow : (pairs.map Prod.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (rfl : i₁ = i₂)
    exact Prod.ext rfl (hA.2.1 i₁ j₁ j₂ (hmem.mp h₁) (hmem.mp h₂))
  have hcol : (pairs.map Prod.snd).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (rfl : j₁ = j₂)
    exact Prod.ext (hA.2.2 i₁ i₂ j₁ (hmem.mp h₁) (hmem.mp h₂)) rfl
  refine ⟨RookMonoid.ofPairs pairs hrow hcol, ?_⟩
  ext i j
  rw [toMatrixHom_apply]
  have hiff : (RookMonoid.ofPairs pairs hrow hcol).apply j = some i ↔ A i j = 1 :=
    (RookMonoid.apply_ofPairs_eq_some_iff hrow hcol).trans hmem
  rcases hA.1 i j with h0 | h1
  · have hnot : (RookMonoid.ofPairs pairs hrow hcol).apply j ≠ some i := fun h ↦ by
      have := hiff.mp h; omega
    simp [hnot, h0]
  · simp [hiff.mpr h1, h1]

/-- Every matrix image `toMatrixHom m ℕ f` satisfies `IsRookMatrix`. -/
theorem isRookMatrix_toMatrixHom {m : ℕ} (f : RookMonoid m) :
    IsRookMatrix (toMatrixHom m ℕ f) := by
  refine ⟨fun i j ↦ ?_, fun i j₁ j₂ h₁ h₂ ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ ?_⟩
  · rw [toMatrixHom_apply]; split_ifs <;> simp
  · rw [toMatrixHom_apply] at h₁ h₂
    split_ifs at h₁ with h1
    split_ifs at h₂ with h2
    exact RookMonoid.apply_inj h1 h2
  · rw [toMatrixHom_apply] at h₁ h₂
    split_ifs at h₁ with h1
    split_ifs at h₂ with h2
    exact Option.some.inj (h1.symm.trans h2)

/-- Characterization of rook matrices as the image of `toMatrixHom m ℕ`. -/
theorem isRookMatrix_iff_exists_toMatrixHom {m : ℕ} {A : Matrix (Fin m) (Fin m) ℕ} :
    IsRookMatrix A ↔ ∃ f : RookMonoid m, toMatrixHom m ℕ f = A :=
  ⟨toMatrixHom_ofRookMatrix, fun ⟨f, hf⟩ ↦ hf ▸ isRookMatrix_toMatrixHom f⟩

/-- The submonoid `M_m^*` of `m × m` rook matrices over `ℕ`. -/
def rookMatrixSubmonoid (m : ℕ) : Submonoid (Matrix (Fin m) (Fin m) ℕ) where
  carrier := {A | IsRookMatrix A}
  one_mem' := by
    rw [Set.mem_ofPred_eq, ← (toMatrixHom m ℕ).map_one]
    exact isRookMatrix_toMatrixHom 1
  mul_mem' {A B} hA hB := by
    obtain ⟨f, rfl⟩ := isRookMatrix_iff_exists_toMatrixHom.mp hA
    obtain ⟨g, rfl⟩ := isRookMatrix_iff_exists_toMatrixHom.mp hB
    rw [Set.mem_ofPred_eq, ← map_mul]
    exact isRookMatrix_toMatrixHom (f * g)

/-- Membership in `rookMatrixSubmonoid m` is equivalent to `IsRookMatrix`. -/
@[simp, grind =]
theorem mem_rookMatrixSubmonoid_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℕ} :
    A ∈ rookMatrixSubmonoid m ↔ IsRookMatrix A := Iff.rfl

/-- Canonical monoid isomorphism `R_m ≃* M_m^*` between the rook monoid and rook matrices. -/
noncomputable def rookMulEquivMatrix (m : ℕ) : RookMonoid m ≃* rookMatrixSubmonoid m :=
  MulEquiv.ofBijective
    ((toMatrixHom m ℕ).codRestrict (rookMatrixSubmonoid m) isRookMatrix_toMatrixHom)
    ⟨fun _ _ h ↦ toMatrixHom_injective m ℕ (congrArg Subtype.val h),
      fun ⟨_, hA⟩ ↦ let ⟨f, hf⟩ := isRookMatrix_iff_exists_toMatrixHom.mp hA; ⟨f, Subtype.ext hf⟩⟩

/-- Coercion of `rookMulEquivMatrix m f` equals `toMatrixHom m ℕ f`. -/
@[simp, grind =]
theorem coe_rookMulEquivMatrix_apply (m : ℕ) (f : RookMonoid m) :
    (rookMulEquivMatrix m f : Matrix (Fin m) (Fin m) ℕ) = toMatrixHom m ℕ f := rfl

namespace RookMonoid

section FullAndProper

variable {m : ℕ}

/-- A rook monoid element `f : RookMonoid m` is *full* if `D(f)` is
all of `Fin m`. -/
def IsFull (f : RookMonoid m) : Prop := f.dom = Finset.univ

/-- Definitional characterization of `RookMonoid.IsFull`. -/
theorem isFull_def (f : RookMonoid m) : f.IsFull = (f.dom = Finset.univ) := rfl

/-- Logical characterization of `RookMonoid.IsFull`. -/
theorem isFull_iff {f : RookMonoid m} : f.IsFull ↔ f.dom = Finset.univ := Iff.rfl

/-- Decidability of `RookMonoid.IsFull`. -/
instance instDecidablePredIsFull : DecidablePred (@IsFull m) :=
  fun f ↦ decidable_of_iff (f.dom = Finset.univ) isFull_iff.symm

/-- The identity is full. -/
@[simp, grind ←]
theorem isFull_one : (1 : RookMonoid m).IsFull := by simp [isFull_iff]

/-- Every permutation element `ofPermHom m σ` is full. -/
@[simp, grind ←]
theorem isFull_ofPermHom (σ : Equiv.Perm (Fin m)) : (ofPermHom m σ).IsFull := by
  simp [isFull_iff]

/-- Fullness is equivalent to `f.ran = Finset.univ`. -/
theorem isFull_iff_ran_eq_univ {f : RookMonoid m} : f.IsFull ↔ f.ran = Finset.univ := by
  rw [isFull_iff, ← Finset.card_eq_iff_eq_univ, f.card_dom_eq_card_ran,
    Finset.card_eq_iff_eq_univ]

/-- A rook monoid element `f : RookMonoid m` is *proper* if `D(f)` is
a proper subset of `Fin m`. -/
def IsProper (f : RookMonoid m) : Prop := f.dom ≠ Finset.univ

/-- Definitional characterization of `RookMonoid.IsProper`. -/
theorem isProper_def (f : RookMonoid m) : f.IsProper = (f.dom ≠ Finset.univ) := rfl

/-- Logical characterization of `RookMonoid.IsProper`. -/
theorem isProper_iff {f : RookMonoid m} : f.IsProper ↔ f.dom ≠ Finset.univ := Iff.rfl

/-- Decidability of `RookMonoid.IsProper`. -/
instance instDecidablePredIsProper : DecidablePred (@IsProper m) :=
  fun f ↦ decidable_of_iff (f.dom ≠ Finset.univ) isProper_iff.symm

/-- `IsProper` is the negation of `IsFull`. -/
theorem isProper_iff_not_isFull {f : RookMonoid m} : f.IsProper ↔ ¬ f.IsFull := Iff.rfl

/-- `IsProper` is equivalent to `f.ran ≠ Finset.univ`. -/
theorem isProper_iff_ran_ne_univ {f : RookMonoid m} : f.IsProper ↔ f.ran ≠ Finset.univ :=
  isFull_iff_ran_eq_univ.not

/-- The partial inverse of a proper transformation is proper. -/
@[simp, grind =]
theorem isProper_partialInv_iff {f : RookMonoid m} : f.partialInv.IsProper ↔ f.IsProper := by
  rw [isProper_iff, dom_partialInv, ← isProper_iff_ran_ne_univ]

/-- A product `g * f` is proper if `f` is proper. -/
theorem IsProper.mul_left {f : RookMonoid m} (hf : f.IsProper) (g : RookMonoid m) :
    (g * f).IsProper := fun hu ↦
  hf (Finset.eq_univ_iff_forall.mpr fun j ↦ dom_mul_subset g f (hu ▸ Finset.mem_univ j))

/-- A product `g * f` is proper if `g` is proper. -/
theorem IsProper.mul_right {g : RookMonoid m} (hg : g.IsProper) (f : RookMonoid m) :
    (g * f).IsProper :=
  isProper_iff_ran_ne_univ.mpr fun hu ↦
    (isProper_iff_ran_ne_univ.mp hg)
      (Finset.eq_univ_iff_forall.mpr fun i ↦ ran_mul_subset g f (hu ▸ Finset.mem_univ i))

/-- An element `f : RookMonoid m` is a unit iff it is full. -/
theorem isUnit_iff_isFull {f : RookMonoid m} : IsUnit f ↔ f.IsFull := by
  rw [← isUnit_unop, SymmetricInverseMonoid.isUnit_iff_dom_eq_univ,
    ← coe_dom, isFull_iff, ← Finset.coe_inj, Finset.coe_univ]

/-- An element `f : RookMonoid m` is a unit iff it is of the form `ofPermHom m σ`. -/
theorem isUnit_iff_exists_ofPermHom {f : RookMonoid m} :
    IsUnit f ↔ ∃ σ : Equiv.Perm (Fin m), f = ofPermHom m σ := by
  rw [← isUnit_unop, SymmetricInverseMonoid.isUnit_iff_exists_ofPerm]
  exact exists_congr fun σ ↦
    ⟨fun h ↦ MulOpposite.unop_injective h, fun h ↦ congrArg MulOpposite.unop h⟩

end FullAndProper

end RookMonoid

/-- Row constructor for explicit `4 × 4` matrices without nested 2D notation. -/
def row4 (a b c d : ℕ) : Fin 4 → ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- Explicit `4 × 4` matrix constructor from four rows. -/
def mat4 (r₀ r₁ r₂ r₃ : Fin 4 → ℕ) : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦ match i.1 with | 0 => r₀ j | 1 => r₁ j | 2 => r₂ j | _ => r₃ j

/-- Row constructor for explicit `2 × 2` matrices without nested 2D notation. -/
def row2 (a b : ℕ) : Fin 2 → ℕ
  | 0 => a
  | 1 => b

/-- Explicit `2 × 2` matrix constructor from two rows. -/
def mat2 (r₀ r₁ : Fin 2 → ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ match i.1 with | 0 => r₀ j | _ => r₁ j

/-- The Section 1 example element `f ∈ R_4` corresponding to the matrix in `M_4^*` with ones at
`(0, 2)`, `(1, 0)`, and `(3, 3)` (zero-based). -/
def exampleM4 : RookMonoid 4 :=
  RookMonoid.ofPairs [(0, 2), (1, 0), (3, 3)] (by decide) (by decide)

/-- The rook matrix of `exampleM4` matches the `M_4^*` matrix in Section 1. -/
theorem toMatrixHom_exampleM4 :
    toMatrixHom 4 ℕ exampleM4 =
      mat4 (row4 0 0 1 0) (row4 1 0 0 0) (row4 0 0 0 0) (row4 0 0 0 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Domain of `exampleM4` is `{0, 2, 3}` (one-based `{1, 3, 4}`). -/
theorem dom_exampleM4 : exampleM4.dom = {0, 2, 3} := by decide

/-- Range of `exampleM4` is `{0, 1, 3}` (one-based `{1, 2, 4}`). -/
theorem ran_exampleM4 : exampleM4.ran = {0, 1, 3} := by decide

/-- Pointwise map values of `exampleM4`. -/
theorem apply_exampleM4 :
    exampleM4.apply 0 = some 1 ∧ exampleM4.apply 1 = none ∧
      exampleM4.apply 2 = some 0 ∧ exampleM4.apply 3 = some 3 := by decide

end Papers.arxiv_2610_05396
