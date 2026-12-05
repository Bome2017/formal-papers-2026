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

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2610_05396.RennerMonoid

/-!
# Upper Triangular Rook and Symplectic Renner Monoids

Formalization of Section 1 (lines 113–114) and Section 2.2 (lines 476–683) of
Reginald Koo and Zhenheng Li, *Enumeration of Upper Triangular Symplectic Renner Monoids*
(`arXiv:2610.05396`,
`Enumeration_of_Upper_Triangular_Symplectic_Monoids_-_Final.tex`).

An element `f : RookMonoid m` is *upper triangular* (`RookMonoid.IsUpperTriangular`) if
`f.apply j = some i → i ≤ j` for all `j i : Fin m`, matching the canonical matrix predicate
`Matrix.IsUpperTriangular` (`j < i → A i j = 0`) under `toMatrixHom m R`. These form the
upper triangular rook submonoid `B_m` (`upperTriangularRookSubmonoid m`) and, intersected with
`symplecticRennerMonoid n`, the upper triangular symplectic Renner monoid `\mathbb{B}_n`
(`upperTriangularSymplecticMonoid n`), whose unit group is trivial.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2610_05396`:

- **Upper triangular rook elements and matrices**:
  `RookMonoid.IsUpperTriangular`, `RookMonoid.isUpperTriangular_def`,
  `RookMonoid.isUpperTriangular_iff`, `RookMonoid.instDecidablePredIsUpperTriangular`,
  `RookMonoid.isUpperTriangular_one`, `RookMonoid.IsUpperTriangular.le_of_apply_eq_some`,
  `RookMonoid.IsUpperTriangular.mul`, `RookMonoid.IsUpperTriangular.apply_zero_of_mem_dom`,
  `RookMonoid.IsUpperTriangular.zero_mem_ran_of_mem_dom`,
  `RookMonoid.IsUpperTriangular.apply_rev_zero_of_mem_ran`,
  `RookMonoid.IsUpperTriangular.rev_zero_mem_dom_of_mem_ran`,
  `RookMonoid.eq_one_of_isUpperTriangular_of_isFull`, `isUpperTriangular_toMatrixHom_iff`,
  `upperTriangularRookSubmonoid`, `mem_upperTriangularRookSubmonoid_iff`,
  `mem_units_upperTriangularRookSubmonoid_iff`, `upperTriangularRookSubmonoid_units_eq_bot`,
  `card_units_upperTriangularRookSubmonoid`.
- **Upper triangular symplectic Renner monoids and unit group**:
  `upperTriangularSymplecticMonoid`, `mem_upperTriangularSymplecticMonoid_iff`,
  `upperTriangularSymplecticMonoid_le_symplecticRennerMonoid`,
  `upperTriangularSymplecticMonoid_le_upperTriangularRookSubmonoid`,
  `upperTriangularSymplecticMonoid_eq_inf`,
  `mem_upperTriangularSymplecticMonoid_of_isProper_iff`,
  `mem_units_upperTriangularSymplecticMonoid_iff`,
  `upperTriangularSymplecticMonoid_units_eq_bot`,
  `card_units_upperTriangularSymplecticMonoid`.
- **Explicit `n = 1` and `n = 2` enumerations**:
  `upperTriangularSymplecticMonoidOneList`, `upperTriangularSymplecticMonoidOneFinset`,
  `mem_upperTriangularSymplecticMonoid_one_iff`, `card_upperTriangularSymplecticMonoid_one`,
  `map_toMatrixHom_upperTriangularSymplecticMonoidOneList`,
  `upperTriangularSymplecticMonoidTwoList`, `upperTriangularSymplecticMonoidTwoFinset`,
  `mem_upperTriangularSymplecticMonoid_two_iff`, `card_upperTriangularSymplecticMonoid_two`,
  `map_toMatrixHom_upperTriangularSymplecticMonoidTwoList`.

## Source correspondence

- Section 1 (lines 113–114): `B_m` as `upperTriangularRookSubmonoid`,
  `RookMonoid.IsUpperTriangular`, `Matrix.IsUpperTriangular`, and
  `isUpperTriangular_toMatrixHom_iff`.
- Section 2.2 (lines 476–486): `\mathbb{B}_n` as `upperTriangularSymplecticMonoid`, unit group
  triviality (`mem_units_upperTriangularSymplecticMonoid_iff`,
  `upperTriangularSymplecticMonoid_units_eq_bot`, `card_units_upperTriangularSymplecticMonoid`).
- Section 2.2 (lines 487–510, 682): explicit 5-element list, matrices, and cardinality
  `|\mathbb{B}_1| = 5`.
- Section 2.2 (lines 512–682): explicit 25-element list, matrices, and cardinality
  `|\mathbb{B}_2| = 25`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_05396

open scoped RookMonoid

namespace RookMonoid

section UpperTriangular

/-- A rook monoid element `f : RookMonoid m` is *upper triangular* if `f.apply j = some i`
implies `i ≤ j` for all `j i : Fin m`. -/
def IsUpperTriangular {m : ℕ} (f : RookMonoid m) : Prop :=
  ∀ j i : Fin m, f.apply j = some i → i ≤ j

/-- Definitional characterization of `RookMonoid.IsUpperTriangular`. -/
theorem isUpperTriangular_def {m : ℕ} (f : RookMonoid m) :
    f.IsUpperTriangular = (∀ j i : Fin m, f.apply j = some i → i ≤ j) := rfl

/-- Logical characterization of `RookMonoid.IsUpperTriangular`. -/
theorem isUpperTriangular_iff {m : ℕ} {f : RookMonoid m} :
    f.IsUpperTriangular ↔ ∀ j i : Fin m, f.apply j = some i → i ≤ j := Iff.rfl

/-- Decidability of `RookMonoid.IsUpperTriangular`. -/
instance instDecidablePredIsUpperTriangular {m : ℕ} :
    DecidablePred (@IsUpperTriangular m) :=
  fun f ↦ decidable_of_iff (∀ j i : Fin m, f.apply j = some i → i ≤ j)
    isUpperTriangular_iff.symm

/-- The identity transformation `1 : RookMonoid m` is upper triangular. -/
@[simp, grind ←]
theorem isUpperTriangular_one {m : ℕ} : (1 : RookMonoid m).IsUpperTriangular := by
  intro j i h
  simp only [apply_one, Option.some.injEq] at h
  exact h ▸ le_rfl

/-- Upper-triangularity bound `i ≤ j` whenever `f.apply j = some i`. -/
theorem IsUpperTriangular.le_of_apply_eq_some {m : ℕ} {f : RookMonoid m}
    (hf : f.IsUpperTriangular) {j i : Fin m} (h : f.apply j = some i) : i ≤ j :=
  hf j i h

/-- The product of two upper triangular rook transformations is upper triangular. -/
theorem IsUpperTriangular.mul {m : ℕ} {g f : RookMonoid m}
    (hg : g.IsUpperTriangular) (hf : f.IsUpperTriangular) :
    (g * f).IsUpperTriangular := by
  intro j i h
  rcases apply_mul_eq_some_iff.mp h with ⟨k, hjk, hki⟩
  exact (hg.le_of_apply_eq_some hki).trans (hf.le_of_apply_eq_some hjk)

/-- If `f` is upper triangular and `0 ∈ f.dom` (with `1 ≤ m`), then `f` fixes `0`. -/
theorem IsUpperTriangular.apply_zero_of_mem_dom {m : ℕ} {f : RookMonoid m}
    (hf : f.IsUpperTriangular) (hm : 1 ≤ m) (hdom : (⟨0, hm⟩ : Fin m) ∈ f.dom) :
    f.apply ⟨0, hm⟩ = some ⟨0, hm⟩ := by
  rcases mem_dom_iff.mp hdom with ⟨i, hi⟩
  have hle : i.1 ≤ 0 := hf.le_of_apply_eq_some hi
  have hi0 : i = ⟨0, hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hle)
  exact hi0 ▸ hi

/-- If `f` is upper triangular and `0 ∈ f.dom` (with `1 ≤ m`), then `0 ∈ f.ran`. -/
theorem IsUpperTriangular.zero_mem_ran_of_mem_dom {m : ℕ} {f : RookMonoid m}
    (hf : f.IsUpperTriangular) (hm : 1 ≤ m) (hdom : (⟨0, hm⟩ : Fin m) ∈ f.dom) :
    (⟨0, hm⟩ : Fin m) ∈ f.ran :=
  mem_ran_iff.mpr ⟨⟨0, hm⟩, hf.apply_zero_of_mem_dom hm hdom⟩

/-- If `f` is upper triangular and `Fin.rev 0 ∈ f.ran` (with `1 ≤ m`), then `f` fixes
`Fin.rev 0`. -/
theorem IsUpperTriangular.apply_rev_zero_of_mem_ran {m : ℕ} {f : RookMonoid m}
    (hf : f.IsUpperTriangular) (hm : 1 ≤ m) (hran : Fin.rev ⟨0, hm⟩ ∈ f.ran) :
    f.apply (Fin.rev ⟨0, hm⟩) = some (Fin.rev ⟨0, hm⟩) := by
  rcases mem_ran_iff.mp hran with ⟨j, hj⟩
  have hle : (Fin.rev ⟨0, hm⟩).1 ≤ j.1 := hf.le_of_apply_eq_some hj
  have hrev_val : (Fin.rev ⟨0, hm⟩).1 = m - 1 := by simp [Fin.val_rev]
  have hj_eq : j = Fin.rev ⟨0, hm⟩ := Fin.ext (by omega)
  exact hj_eq ▸ hj

/-- If `f` is upper triangular and `Fin.rev 0 ∈ f.ran` (with `1 ≤ m`), then
`Fin.rev 0 ∈ f.dom`. -/
theorem IsUpperTriangular.rev_zero_mem_dom_of_mem_ran {m : ℕ} {f : RookMonoid m}
    (hf : f.IsUpperTriangular) (hm : 1 ≤ m) (hran : Fin.rev ⟨0, hm⟩ ∈ f.ran) :
    Fin.rev ⟨0, hm⟩ ∈ f.dom :=
  mem_dom_iff.mpr ⟨Fin.rev ⟨0, hm⟩, hf.apply_rev_zero_of_mem_ran hm hran⟩

/-- Any full upper triangular rook monoid element equals `1`. -/
theorem eq_one_of_isUpperTriangular_of_isFull {m : ℕ} {f : RookMonoid m}
    (hf : f.IsUpperTriangular) (hfull : f.IsFull) : f = 1 := by
  obtain ⟨σ, rfl⟩ := isUnit_iff_exists_ofPermHom.mp (isUnit_iff_isFull.mpr hfull)
  have hle : ∀ j : Fin m, (σ j : ℕ) ≤ (j : ℕ) := fun j ↦
    hf.le_of_apply_eq_some (apply_ofPermHom σ j)
  have hsum : ∑ j : Fin m, (σ j : ℕ) = ∑ j : Fin m, (j : ℕ) :=
    Equiv.sum_comp σ (fun i : Fin m ↦ (i : ℕ))
  have hval : ∀ j ∈ (Finset.univ : Finset (Fin m)), (σ j : ℕ) = (j : ℕ) :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum
  rw [← map_one (ofPermHom m)]
  congr 1
  exact Equiv.ext fun j ↦ Fin.ext (hval j (Finset.mem_univ j))

end UpperTriangular

end RookMonoid

/-! ### Upper triangular rook matrices and submonoids -/

/-- A rook monoid element `f` is upper triangular iff its rook matrix `toMatrixHom m R f` over any
nontrivial commutative semiring `R` satisfies `Matrix.IsUpperTriangular`. -/
theorem isUpperTriangular_toMatrixHom_iff {m : ℕ} (R : Type*) [CommSemiring R] [Nontrivial R]
    {f : RookMonoid m} :
    (toMatrixHom m R f).IsUpperTriangular ↔ f.IsUpperTriangular := by
  rw [RookMonoid.isUpperTriangular_iff]
  constructor
  · intro hA j i hij
    by_contra hlt
    have hji : j < i := not_le.mp hlt
    have hz : toMatrixHom m R f i j = 0 := hA hji
    simp only [toMatrixHom_apply, hij, ↓reduceIte] at hz
    exact one_ne_zero hz
  · intro hf i j hji
    rw [toMatrixHom_apply]
    split_ifs with hij
    · exact absurd (hf j i hij) (not_le.mpr hji)
    · rfl

/-- The upper triangular rook submonoid `B_m` of `RookMonoid m`. -/
def upperTriangularRookSubmonoid (m : ℕ) : Submonoid (RookMonoid m) where
  carrier := {f | f.IsUpperTriangular}
  one_mem' := RookMonoid.isUpperTriangular_one
  mul_mem' {_ _} hg hf := hg.mul hf

/-- Membership characterization for `upperTriangularRookSubmonoid m`. -/
@[simp, grind =]
theorem mem_upperTriangularRookSubmonoid_iff {m : ℕ} {f : RookMonoid m} :
    f ∈ upperTriangularRookSubmonoid m ↔ f.IsUpperTriangular := Iff.rfl

/-- Decidability of membership in `upperTriangularRookSubmonoid m`. -/
instance instDecidableMemUpperTriangularRookSubmonoid (m : ℕ) (f : RookMonoid m) :
    Decidable (f ∈ upperTriangularRookSubmonoid m) :=
  decidable_of_iff f.IsUpperTriangular mem_upperTriangularRookSubmonoid_iff.symm

/-- Decidability of membership in the carrier set of `upperTriangularRookSubmonoid m`. -/
instance instDecidableMemCoeUpperTriangularRookSubmonoid (m : ℕ) :
    DecidablePred (· ∈ (upperTriangularRookSubmonoid m : Set (RookMonoid m))) :=
  fun f ↦ decidable_of_iff f.IsUpperTriangular mem_upperTriangularRookSubmonoid_iff.symm

/-- The unit group of `upperTriangularRookSubmonoid m` consists only of `1`. -/
theorem mem_units_upperTriangularRookSubmonoid_iff {m : ℕ} {u : (RookMonoid m)ˣ} :
    u ∈ (upperTriangularRookSubmonoid m).units ↔ u = 1 := by
  rw [Submonoid.mem_units_iff]
  constructor
  · rintro ⟨hu, _⟩
    have hut : (u : RookMonoid m).IsUpperTriangular :=
      mem_upperTriangularRookSubmonoid_iff.mp hu
    have hfull : (u : RookMonoid m).IsFull := RookMonoid.isUnit_iff_isFull.mp u.isUnit
    exact Units.ext (RookMonoid.eq_one_of_isUpperTriangular_of_isFull hut hfull)
  · rintro rfl
    exact ⟨(upperTriangularRookSubmonoid m).one_mem, (upperTriangularRookSubmonoid m).one_mem⟩

/-- The unit group `(upperTriangularRookSubmonoid m).units` is trivial. -/
theorem upperTriangularRookSubmonoid_units_eq_bot (m : ℕ) :
    (upperTriangularRookSubmonoid m).units = ⊥ := by
  ext u
  rw [mem_units_upperTriangularRookSubmonoid_iff, Subgroup.mem_bot]

/-- Decidability of membership in `(upperTriangularRookSubmonoid m).units`. -/
instance instDecidableMemUnitsUpperTriangularRookSubmonoid (m : ℕ) (u : (RookMonoid m)ˣ) :
    Decidable (u ∈ (upperTriangularRookSubmonoid m).units) :=
  decidable_of_iff (u = 1) mem_units_upperTriangularRookSubmonoid_iff.symm

/-- Decidability of membership in the carrier set of `(upperTriangularRookSubmonoid m).units`. -/
instance instDecidableMemCoeUnitsUpperTriangularRookSubmonoid (m : ℕ) :
    DecidablePred (· ∈ ((upperTriangularRookSubmonoid m).units : Set (RookMonoid m)ˣ)) :=
  fun u ↦ decidable_of_iff (u = 1) mem_units_upperTriangularRookSubmonoid_iff.symm

/-- Cardinality of the unit group `(upperTriangularRookSubmonoid m).units` is `1`. -/
theorem card_units_upperTriangularRookSubmonoid (m : ℕ) :
    Fintype.card (upperTriangularRookSubmonoid m).units = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨1, fun u ↦ Subtype.ext (mem_units_upperTriangularRookSubmonoid_iff.mp u.2)⟩

/-! ### Section 2.2: Upper triangular symplectic Renner monoids `\mathbb{B}_n` -/

/-- The upper triangular symplectic Renner monoid `\mathbb{B}_n`, consisting of all upper
triangular symplectic transformations in `RookMonoid (2 * n)`. -/
def upperTriangularSymplecticMonoid (n : ℕ) : Submonoid (RookMonoid (2 * n)) where
  carrier := {f | f.IsSymplectic ∧ f.IsUpperTriangular}
  one_mem' := ⟨RookMonoid.isSymplectic_one, RookMonoid.isUpperTriangular_one⟩
  mul_mem' {_ _} hg hf := ⟨hg.1.mul hf.1, hg.2.mul hf.2⟩

/-- Membership characterization for `upperTriangularSymplecticMonoid n`. -/
@[simp, grind =]
theorem mem_upperTriangularSymplecticMonoid_iff {n : ℕ} {f : RookMonoid (2 * n)} :
    f ∈ upperTriangularSymplecticMonoid n ↔ f.IsSymplectic ∧ f.IsUpperTriangular := Iff.rfl

/-- `upperTriangularSymplecticMonoid n` is a submonoid of `symplecticRennerMonoid n`. -/
theorem upperTriangularSymplecticMonoid_le_symplecticRennerMonoid (n : ℕ) :
    upperTriangularSymplecticMonoid n ≤ symplecticRennerMonoid n :=
  fun _ hf ↦ mem_symplecticRennerMonoid_iff.mpr (mem_upperTriangularSymplecticMonoid_iff.mp hf).1

/-- `upperTriangularSymplecticMonoid n` is a submonoid of `upperTriangularRookSubmonoid (2 * n)`. -/
theorem upperTriangularSymplecticMonoid_le_upperTriangularRookSubmonoid (n : ℕ) :
    upperTriangularSymplecticMonoid n ≤ upperTriangularRookSubmonoid (2 * n) :=
  fun _ hf ↦ mem_upperTriangularRookSubmonoid_iff.mpr
    (mem_upperTriangularSymplecticMonoid_iff.mp hf).2

/-- `upperTriangularSymplecticMonoid n` is the intersection of `symplecticRennerMonoid n` and
`upperTriangularRookSubmonoid (2 * n)`. -/
theorem upperTriangularSymplecticMonoid_eq_inf (n : ℕ) :
    upperTriangularSymplecticMonoid n =
      symplecticRennerMonoid n ⊓ upperTriangularRookSubmonoid (2 * n) := by
  ext f
  simp

/-- Proper membership characterization for `upperTriangularSymplecticMonoid n`. -/
theorem mem_upperTriangularSymplecticMonoid_of_isProper_iff {n : ℕ}
    {f : RookMonoid (2 * n)} (hf : f.IsProper) :
    f ∈ upperTriangularSymplecticMonoid n ↔
      IsProperAdmissible f.dom ∧ IsProperAdmissible f.ran ∧ f.IsUpperTriangular := by
  rw [mem_upperTriangularSymplecticMonoid_iff, ← mem_symplecticRennerMonoid_iff,
    mem_symplecticRennerMonoid_of_isProper_iff hf, and_assoc]

/-- Decidability of membership in `upperTriangularSymplecticMonoid n`. -/
instance instDecidableMemUpperTriangularSymplecticMonoid (n : ℕ)
    (f : RookMonoid (2 * n)) : Decidable (f ∈ upperTriangularSymplecticMonoid n) :=
  decidable_of_iff (f.IsSymplectic ∧ f.IsUpperTriangular)
    mem_upperTriangularSymplecticMonoid_iff.symm

/-- Decidability of membership in the carrier set of `upperTriangularSymplecticMonoid n`. -/
instance instDecidableMemCoeUpperTriangularSymplecticMonoid (n : ℕ) :
    DecidablePred (· ∈ (upperTriangularSymplecticMonoid n : Set (RookMonoid (2 * n)))) :=
  fun f ↦ decidable_of_iff (f.IsSymplectic ∧ f.IsUpperTriangular)
    mem_upperTriangularSymplecticMonoid_iff.symm

/-- The unit group of `upperTriangularSymplecticMonoid n` consists only of `1`. -/
theorem mem_units_upperTriangularSymplecticMonoid_iff {n : ℕ}
    {u : (RookMonoid (2 * n))ˣ} :
    u ∈ (upperTriangularSymplecticMonoid n).units ↔ u = 1 := by
  rw [Submonoid.mem_units_iff]
  constructor
  · rintro ⟨hu, _⟩
    have hut : (u : RookMonoid (2 * n)).IsUpperTriangular :=
      (mem_upperTriangularSymplecticMonoid_iff.mp hu).2
    have hfull : (u : RookMonoid (2 * n)).IsFull := RookMonoid.isUnit_iff_isFull.mp u.isUnit
    exact Units.ext (RookMonoid.eq_one_of_isUpperTriangular_of_isFull hut hfull)
  · rintro rfl
    exact ⟨(upperTriangularSymplecticMonoid n).one_mem,
      (upperTriangularSymplecticMonoid n).one_mem⟩

/-- The unit group `(upperTriangularSymplecticMonoid n).units` is trivial. -/
theorem upperTriangularSymplecticMonoid_units_eq_bot (n : ℕ) :
    (upperTriangularSymplecticMonoid n).units = ⊥ := by
  ext u
  rw [mem_units_upperTriangularSymplecticMonoid_iff, Subgroup.mem_bot]

/-- Decidability of membership in `(upperTriangularSymplecticMonoid n).units`. -/
instance instDecidableMemUnitsUpperTriangularSymplecticMonoid (n : ℕ)
    (u : (RookMonoid (2 * n))ˣ) :
    Decidable (u ∈ (upperTriangularSymplecticMonoid n).units) :=
  decidable_of_iff (u = 1) mem_units_upperTriangularSymplecticMonoid_iff.symm

/-- Decidability of membership in the carrier set of
`(upperTriangularSymplecticMonoid n).units`. -/
instance instDecidableMemCoeUnitsUpperTriangularSymplecticMonoid (n : ℕ) :
    DecidablePred
      (· ∈ ((upperTriangularSymplecticMonoid n).units : Set (RookMonoid (2 * n))ˣ)) :=
  fun u ↦ decidable_of_iff (u = 1) mem_units_upperTriangularSymplecticMonoid_iff.symm

/-- Cardinality of the unit group `(upperTriangularSymplecticMonoid n).units` is `1`. -/
theorem card_units_upperTriangularSymplecticMonoid (n : ℕ) :
    Fintype.card (upperTriangularSymplecticMonoid n).units = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨1, fun u ↦ Subtype.ext (mem_units_upperTriangularSymplecticMonoid_iff.mp u.2)⟩

/-! ### Explicit small cases: `\mathbb{B}_1` and `\mathbb{B}_2` -/

/-- The 5 elements of `\mathbb{B}_1` matching lines 487–510 of the paper. -/
def upperTriangularSymplecticMonoidOneList : List (RookMonoid 2) :=
  [ RookMonoid.ofPairs [] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 0)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 1)] (by decide) (by decide),
    RookMonoid.ofPairs [(1, 1)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 0), (1, 1)] (by decide) (by decide) ]

/-- Finset of the 5 elements of `\mathbb{B}_1`. -/
def upperTriangularSymplecticMonoidOneFinset : Finset (RookMonoid 2) :=
  upperTriangularSymplecticMonoidOneList.toFinset

/-- Explicit membership characterization of `upperTriangularSymplecticMonoid 1`. -/
theorem mem_upperTriangularSymplecticMonoid_one_iff {f : RookMonoid 2} :
    f ∈ upperTriangularSymplecticMonoid 1 ↔ f ∈ upperTriangularSymplecticMonoidOneFinset := by
  have hall_adm : ∀ I : Finset (Fin 2), IsAdmissible I := by decide
  rw [mem_upperTriangularSymplecticMonoid_iff]
  constructor
  · rintro ⟨_, hut⟩
    have hcov :
        ([none, some 0] : List (Option (Fin 2))).all (fun a ↦
          ([none, some 0, some 1] : List (Option (Fin 2))).all (fun b ↦
            decide ((∀ i : Fin 2, a = some i → b = some i → False) →
              upperTriangularSymplecticMonoidOneList.any (fun g ↦
                decide (g.apply 0 = a ∧ g.apply 1 = b))))) = true := by decide
    have ha : f.apply 0 ∈ ([none, some 0] : List (Option (Fin 2))) := by
      have hsub : ∀ a : Option (Fin 2), (∀ i, a = some i → i ≤ 0) →
          a ∈ ([none, some 0] : List (Option (Fin 2))) := by decide
      exact hsub (f.apply 0) fun i h ↦ hut.le_of_apply_eq_some h
    have hb : f.apply 1 ∈ ([none, some 0, some 1] : List (Option (Fin 2))) := by
      have hall : ∀ a : Option (Fin 2),
          a ∈ ([none, some 0, some 1] : List (Option (Fin 2))) := by decide
      exact hall (f.apply 1)
    have h0 := List.all_eq_true.mp hcov (f.apply 0) ha
    have h1 := List.all_eq_true.mp h0 (f.apply 1) hb
    have hany := of_decide_eq_true h1 fun i hfa hfb ↦ by
      have := RookMonoid.apply_inj hfa hfb
      contradiction
    obtain ⟨g, hg, hgap⟩ := List.any_eq_true.mp hany
    obtain ⟨hg0, hg1⟩ := of_decide_eq_true hgap
    have hfg : f = g := by ext j; fin_cases j <;> simp [hg0, hg1]
    exact hfg ▸ List.mem_toFinset.mpr hg
  · intro hf
    have hut_list :
        upperTriangularSymplecticMonoidOneList.all (fun g ↦
          decide g.IsUpperTriangular) = true := by decide
    have hut : f.IsUpperTriangular :=
      of_decide_eq_true (List.all_eq_true.mp hut_list f (List.mem_toFinset.mp hf))
    exact ⟨⟨hall_adm _, fun _ _ _ ↦ hall_adm _⟩, hut⟩

/-- Cardinality of `upperTriangularSymplecticMonoid 1` is `5`. -/
theorem card_upperTriangularSymplecticMonoid_one :
    Fintype.card (upperTriangularSymplecticMonoid 1) = 5 := by
  have he : (upperTriangularSymplecticMonoid 1 : Type) ≃
      upperTriangularSymplecticMonoidOneFinset :=
    Equiv.subtypeEquivRight fun _ ↦ mem_upperTriangularSymplecticMonoid_one_iff
  rw [Fintype.card_congr he, Fintype.card_coe]
  decide

/-- The 5 elements of `upperTriangularSymplecticMonoidOneList` map to the exact 5 matrices in
lines 489–509 of the paper. -/
theorem map_toMatrixHom_upperTriangularSymplecticMonoidOneList :
    upperTriangularSymplecticMonoidOneList.map (toMatrixHom 2 ℕ) =
      [ mat2 (row2 0 0) (row2 0 0),
        mat2 (row2 1 0) (row2 0 0),
        mat2 (row2 0 1) (row2 0 0),
        mat2 (row2 0 0) (row2 0 1),
        mat2 (row2 1 0) (row2 0 1) ] := by decide

/-- The 25 elements of `\mathbb{B}_2` in the exact order of lines 517–679 of the paper. -/
def upperTriangularSymplecticMonoidTwoList : List (RookMonoid 4) :=
  [ RookMonoid.ofPairs [] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 0)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 1)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 2)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 3)] (by decide) (by decide),
    RookMonoid.ofPairs [(1, 1)] (by decide) (by decide),
    RookMonoid.ofPairs [(1, 2)] (by decide) (by decide),
    RookMonoid.ofPairs [(1, 3)] (by decide) (by decide),
    RookMonoid.ofPairs [(2, 2)] (by decide) (by decide),
    RookMonoid.ofPairs [(2, 3)] (by decide) (by decide),
    RookMonoid.ofPairs [(3, 3)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 0), (1, 1)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 0), (1, 2)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 0), (2, 2)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 1), (1, 3)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 1), (2, 3)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 2), (1, 3)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 2), (2, 3)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 3), (2, 2)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 3), (1, 2)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 3), (1, 1)] (by decide) (by decide),
    RookMonoid.ofPairs [(1, 1), (3, 3)] (by decide) (by decide),
    RookMonoid.ofPairs [(1, 2), (3, 3)] (by decide) (by decide),
    RookMonoid.ofPairs [(2, 2), (3, 3)] (by decide) (by decide),
    RookMonoid.ofPairs [(0, 0), (1, 1), (2, 2), (3, 3)] (by decide) (by decide) ]

/-- Finset of the 25 elements of `\mathbb{B}_2`. -/
def upperTriangularSymplecticMonoidTwoFinset : Finset (RookMonoid 4) :=
  upperTriangularSymplecticMonoidTwoList.toFinset

private def tupleDom4 (a₀ a₁ a₂ a₃ : Option (Fin 4)) : Finset (Fin 4) :=
  Option.elim a₀ ∅ (fun _ ↦ {0}) ∪ Option.elim a₁ ∅ (fun _ ↦ {1}) ∪
    Option.elim a₂ ∅ (fun _ ↦ {2}) ∪ Option.elim a₃ ∅ (fun _ ↦ {3})

private def tupleRan4 (a₀ a₁ a₂ a₃ : Option (Fin 4)) : Finset (Fin 4) :=
  Option.elim a₀ ∅ ({·}) ∪ Option.elim a₁ ∅ ({·}) ∪
    Option.elim a₂ ∅ ({·}) ∪ Option.elim a₃ ∅ ({·})

private def tupleInj4 (a₀ a₁ a₂ a₃ : Option (Fin 4)) : Prop :=
  (∀ i : Fin 4, a₀ = some i → a₁ ≠ some i ∧ a₂ ≠ some i ∧ a₃ ≠ some i) ∧
    (∀ i : Fin 4, a₁ = some i → a₂ ≠ some i ∧ a₃ ≠ some i) ∧
    (∀ i : Fin 4, a₂ = some i → a₃ ≠ some i)

private instance instDecidableTupleInj4 (a₀ a₁ a₂ a₃ : Option (Fin 4)) :
    Decidable (tupleInj4 a₀ a₁ a₂ a₃) :=
  decidable_of_iff
    ((∀ i : Fin 4, a₀ = some i → a₁ ≠ some i ∧ a₂ ≠ some i ∧ a₃ ≠ some i) ∧
      (∀ i : Fin 4, a₁ = some i → a₂ ≠ some i ∧ a₃ ≠ some i) ∧
      (∀ i : Fin 4, a₂ = some i → a₃ ≠ some i))
    Iff.rfl

private theorem mem_option_elim_const {α β : Type*} (a : Option α) (x i : β) :
    i ∈ Option.elim a (∅ : Finset β) (fun _ ↦ {x}) ↔ a.isSome ∧ i = x := by
  cases a <;> simp

private theorem mem_option_elim_singleton {α : Type*} (a : Option α) (i : α) :
    i ∈ Option.elim a (∅ : Finset α) ({·}) ↔ a = some i := by
  cases a <;> simp [eq_comm]

private theorem dom_eq_tupleDom4 (f : RookMonoid 4) :
    f.dom = tupleDom4 (f.apply 0) (f.apply 1) (f.apply 2) (f.apply 3) := by
  ext j
  simp only [RookMonoid.mem_dom_iff, tupleDom4, Finset.mem_union, mem_option_elim_const,
    Option.isSome_iff_exists]
  fin_cases j <;> simp

private theorem ran_eq_tupleRan4 (f : RookMonoid 4) :
    f.ran = tupleRan4 (f.apply 0) (f.apply 1) (f.apply 2) (f.apply 3) := by
  ext i
  simp only [RookMonoid.mem_ran_iff, tupleRan4, Finset.mem_union, mem_option_elim_singleton]
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl (Or.inl (Or.inl hj))
    · exact Or.inl (Or.inl (Or.inr hj))
    · exact Or.inl (Or.inr hj)
    · exact Or.inr hj
  · intro h
    rcases h with ((h | h) | h) | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

private theorem tupleInj4_of_rookMonoid (f : RookMonoid 4) :
    tupleInj4 (f.apply 0) (f.apply 1) (f.apply 2) (f.apply 3) := by
  refine ⟨fun i h0 ↦ ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩,
    fun i h1 ↦ ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩, fun i h2 h3 ↦ ?_⟩
  · have := RookMonoid.apply_inj h0 h1; contradiction
  · have := RookMonoid.apply_inj h0 h2; contradiction
  · have := RookMonoid.apply_inj h0 h3; contradiction
  · have := RookMonoid.apply_inj h1 h2; contradiction
  · have := RookMonoid.apply_inj h1 h3; contradiction
  · have := RookMonoid.apply_inj h2 h3; contradiction

private theorem apply_mem_upper_four {f : RookMonoid 4} (hf : f.IsUpperTriangular) :
    f.apply 0 ∈ ([none, some 0] : List (Option (Fin 4))) ∧
      f.apply 1 ∈ ([none, some 0, some 1] : List (Option (Fin 4))) ∧
      f.apply 2 ∈ ([none, some 0, some 1, some 2] : List (Option (Fin 4))) ∧
      f.apply 3 ∈ ([none, some 0, some 1, some 2, some 3] : List (Option (Fin 4))) := by
  have h0 : ∀ a : Option (Fin 4), (∀ i, a = some i → i ≤ 0) →
      a ∈ ([none, some 0] : List (Option (Fin 4))) := by decide
  have h1 : ∀ a : Option (Fin 4), (∀ i, a = some i → i ≤ 1) →
      a ∈ ([none, some 0, some 1] : List (Option (Fin 4))) := by decide
  have h2 : ∀ a : Option (Fin 4), (∀ i, a = some i → i ≤ 2) →
      a ∈ ([none, some 0, some 1, some 2] : List (Option (Fin 4))) := by decide
  have h3 : ∀ a : Option (Fin 4),
      a ∈ ([none, some 0, some 1, some 2, some 3] : List (Option (Fin 4))) := by decide
  exact ⟨h0 (f.apply 0) fun i h ↦ hf.le_of_apply_eq_some h,
    h1 (f.apply 1) fun i h ↦ hf.le_of_apply_eq_some h,
    h2 (f.apply 2) fun i h ↦ hf.le_of_apply_eq_some h, h3 (f.apply 3)⟩

/-- Explicit membership characterization of `upperTriangularSymplecticMonoid 2`. -/
theorem mem_upperTriangularSymplecticMonoid_two_iff {f : RookMonoid 4} :
    f ∈ upperTriangularSymplecticMonoid 2 ↔ f ∈ upperTriangularSymplecticMonoidTwoFinset := by
  constructor
  · intro hf
    by_cases hfull : f.IsFull
    · have h1 : f = 1 :=
        RookMonoid.eq_one_of_isUpperTriangular_of_isFull
          (mem_upperTriangularSymplecticMonoid_iff.mp hf).2 hfull
      have hmem1 : (1 : RookMonoid 4) ∈ upperTriangularSymplecticMonoidTwoFinset := by decide
      exact h1 ▸ hmem1
    · have hprop : f.IsProper := RookMonoid.isProper_iff_not_isFull.mpr hfull
      obtain ⟨hdom, hran, hut⟩ :=
        (mem_upperTriangularSymplecticMonoid_of_isProper_iff hprop).mp hf
      have hcov :
          ([none, some 0] : List (Option (Fin 4))).all (fun a₀ ↦
            ([none, some 0, some 1] : List (Option (Fin 4))).all (fun a₁ ↦
              ([none, some 0, some 1, some 2] : List (Option (Fin 4))).all (fun a₂ ↦
                ([none, some 0, some 1, some 2, some 3] : List (Option (Fin 4))).all (fun a₃ ↦
                  decide ((tupleInj4 a₀ a₁ a₂ a₃ ∧
                    IsProperAdmissible (tupleDom4 a₀ a₁ a₂ a₃) ∧
                    IsProperAdmissible (tupleRan4 a₀ a₁ a₂ a₃)) →
                    upperTriangularSymplecticMonoidTwoList.any (fun g ↦
                      decide (g.apply 0 = a₀ ∧ g.apply 1 = a₁ ∧ g.apply 2 = a₂ ∧
                        g.apply 3 = a₃))))))) = true := by decide
      obtain ⟨ha0, ha1, ha2, ha3⟩ := apply_mem_upper_four hut
      rw [dom_eq_tupleDom4 f] at hdom
      rw [ran_eq_tupleRan4 f] at hran
      have h0 := List.all_eq_true.mp hcov (f.apply 0) ha0
      have h1 := List.all_eq_true.mp h0 (f.apply 1) ha1
      have h2 := List.all_eq_true.mp h1 (f.apply 2) ha2
      have h3 := List.all_eq_true.mp h2 (f.apply 3) ha3
      have hany := of_decide_eq_true h3 ⟨tupleInj4_of_rookMonoid f, hdom, hran⟩
      obtain ⟨g, hg, hgap⟩ := List.any_eq_true.mp hany
      obtain ⟨hg0, hg1, hg2, hg3⟩ := of_decide_eq_true hgap
      have hfg : f = g := by ext j; fin_cases j <;> simp [hg0, hg1, hg2, hg3]
      exact hfg ▸ List.mem_toFinset.mpr hg
  · intro hf
    have hcheck :
        upperTriangularSymplecticMonoidTwoList.all (fun g ↦
          decide (g = 1 ∨ (g.IsProper ∧ IsProperAdmissible g.dom ∧
            IsProperAdmissible g.ran ∧ g.IsUpperTriangular))) = true := by decide
    rcases of_decide_eq_true (List.all_eq_true.mp hcheck f (List.mem_toFinset.mp hf)) with
      rfl | ⟨hprop, hdom, hran, hut⟩
    · exact (upperTriangularSymplecticMonoid 2).one_mem
    · exact (mem_upperTriangularSymplecticMonoid_of_isProper_iff hprop).mpr ⟨hdom, hran, hut⟩

/-- Cardinality of `upperTriangularSymplecticMonoid 2` is `25`. -/
theorem card_upperTriangularSymplecticMonoid_two :
    Fintype.card (upperTriangularSymplecticMonoid 2) = 25 := by
  have he : (upperTriangularSymplecticMonoid 2 : Type) ≃
      upperTriangularSymplecticMonoidTwoFinset :=
    Equiv.subtypeEquivRight fun _ ↦ mem_upperTriangularSymplecticMonoid_two_iff
  rw [Fintype.card_congr he, Fintype.card_coe]
  decide

/-- The 25 elements of `upperTriangularSymplecticMonoidTwoList` map to the exact 25 matrices in
lines 517–679 of the paper. -/
theorem map_toMatrixHom_upperTriangularSymplecticMonoidTwoList :
    upperTriangularSymplecticMonoidTwoList.map (toMatrixHom 4 ℕ) =
      [ mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 1 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 0 1 0 0) (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 0 0 1 0) (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 0 0 0 1) (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 0 0 0 0) (row4 0 1 0 0) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 0 0 0 0) (row4 0 0 1 0) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 0 0 0 0) (row4 0 0 0 1) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 1 0) (row4 0 0 0 0),
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 1) (row4 0 0 0 0),
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 0 1),
        mat4 (row4 1 0 0 0) (row4 0 1 0 0) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 1 0 0 0) (row4 0 0 1 0) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 1 0 0 0) (row4 0 0 0 0) (row4 0 0 1 0) (row4 0 0 0 0),
        mat4 (row4 0 1 0 0) (row4 0 0 0 1) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 0 1 0 0) (row4 0 0 0 0) (row4 0 0 0 1) (row4 0 0 0 0),
        mat4 (row4 0 0 1 0) (row4 0 0 0 1) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 0 0 1 0) (row4 0 0 0 0) (row4 0 0 0 1) (row4 0 0 0 0),
        mat4 (row4 0 0 0 1) (row4 0 0 0 0) (row4 0 0 1 0) (row4 0 0 0 0),
        mat4 (row4 0 0 0 1) (row4 0 0 1 0) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 0 0 0 1) (row4 0 1 0 0) (row4 0 0 0 0) (row4 0 0 0 0),
        mat4 (row4 0 0 0 0) (row4 0 1 0 0) (row4 0 0 0 0) (row4 0 0 0 1),
        mat4 (row4 0 0 0 0) (row4 0 0 1 0) (row4 0 0 0 0) (row4 0 0 0 1),
        mat4 (row4 0 0 0 0) (row4 0 0 0 0) (row4 0 0 1 0) (row4 0 0 0 1),
        mat4 (row4 1 0 0 0) (row4 0 1 0 0) (row4 0 0 1 0) (row4 0 0 0 1) ] := by decide

end Papers.arxiv_2610_05396
