module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Beerbower, Jennifer Elder, Pamela
   E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, Molly Oldham, "Lehmer Parking
   Functions and Their Outcomes", arXiv:2603.20535, https://arxiv.org/abs/2603.20535. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.InversionSequence
public import PaperLib.Combinatorics.ParkingFunction.OutcomeExt
public import Mathlib.Data.Fintype.Perm

/-!
# Lehmer Parking Functions and Parking Outcomes

This module formalizes Section 1 and the
introductory outcome definitions of Section 2 of Melissa
Beerbower, Jennifer Elder, Pamela E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, and
Molly Oldham, *Lehmer Parking Functions and Their Outcomes* (`arXiv:2603.20535v1`,
`Final_Article_August_2025.tex`).

In zero-indexed coordinates on `Fin n` (`i : Fin n` represents car or spot `i.1 + 1 ∈ {1, …, n}`),
the 1-indexed Lehmer condition `a_i ≤ n - i + 1` becomes `x i ≤ i.rev`, i.e.,
`(x i : ℕ) + i.1 < n`.

## Main declarations

- **Lehmer parking functions and inversion sequences**:
  `Papers.arxiv_2603_20535.IsLehmerParkingFunction`,
  `Papers.arxiv_2603_20535.isLehmerParkingFunction_def`,
  `Papers.arxiv_2603_20535.isLehmerParkingFunction_iff`,
  `Papers.arxiv_2603_20535.isLehmerParkingFunction_iff_add_lt`,
  `Papers.arxiv_2603_20535.isLehmerParkingFunction_of_le`,
  `Papers.arxiv_2603_20535.instDecidableIsLehmerParkingFunction`,
  `Papers.arxiv_2603_20535.lehmerParkingFunctions`,
  `Papers.arxiv_2603_20535.lehmerParkingFunctions_def`,
  `Papers.arxiv_2603_20535.mem_lehmerParkingFunctions`,
  `Papers.arxiv_2603_20535.lehmerParkingFunctionsEquivInversionSequence`,
  `Papers.arxiv_2603_20535.card_lehmerParkingFunctions`.
- **Inclusion into classical parking functions**:
  `Papers.arxiv_2603_20535.isParkingFunction_of_isLehmerParkingFunction`,
  `Papers.arxiv_2603_20535.lehmerParkingFunctions_subset_parkingFunctions`,
  `Papers.arxiv_2603_20535.lehmerParkingFunctions_ssubset_parkingFunctions`.
- **Parking outcomes and Lehmer outcomes**:
  `Papers.arxiv_2603_20535.parkingOutcomes`,
  `Papers.arxiv_2603_20535.parkingOutcomes_def`,
  `Papers.arxiv_2603_20535.mem_parkingOutcomes`,
  `Papers.arxiv_2603_20535.parkingOutcomes_eq_univ`,
  `Papers.arxiv_2603_20535.IsLehmerOutcome`,
  `Papers.arxiv_2603_20535.isLehmerOutcome_def`,
  `Papers.arxiv_2603_20535.isLehmerOutcome_iff`,
  `Papers.arxiv_2603_20535.isLehmerOutcome_iff_exists_isParkingFunction`,
  `Papers.arxiv_2603_20535.lehmerOutcomes`,
  `Papers.arxiv_2603_20535.lehmerOutcomes_def`,
  `Papers.arxiv_2603_20535.mem_lehmerOutcomes`,
  `Papers.arxiv_2603_20535.lehmerOutcomes_subset_parkingOutcomes`,
  and running witnesses `Papers.arxiv_2603_20535.isLehmerParkingFunction_witness_fin6`,
  `Papers.arxiv_2603_20535.perm524316Fin6`,
  `Papers.arxiv_2603_20535.isLehmerOutcome_perm524316Fin6`.

## Source correspondence

Anchored to Section 1 and Section 2 intro of
`Final_Article_August_2025.tex` (`arXiv:2603.20535v1`):

- Section 1 (`(2, 2, 1)` vs `(2, 2, 3)`): `isParkingFunction_221_witness_fin3`,
  `not_isParkingFunction_223_witness_fin3`.
- `\label{def:Lehmer parking function}`: `IsLehmerParkingFunction`, `lehmerParkingFunctions`,
  `lehmerParkingFunctionsEquivInversionSequence`, `card_lehmerParkingFunctions`,
  `isLehmerParkingFunction_witness_fin6`.
- `\label{lem:pf}`: `isParkingFunction_of_isLehmerParkingFunction` (generalized to all `n : ℕ`,
  covering `n ≥ 1`), `lehmerParkingFunctions_subset_parkingFunctions`,
  `lehmerParkingFunctions_ssubset_parkingFunctions`.
- Section 2 (`\Out(\PF_n) = \Sym_n` and `\Out(\IT_n)`): `parkingOutcomes`,
  `parkingOutcomes_eq_univ`, `IsLehmerOutcome`, `lehmerOutcomes`,
  `lehmerOutcomes_subset_parkingOutcomes`, `perm524316Fin6`, `isLehmerOutcome_perm524316Fin6`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_20535

/-! ### Lehmer parking functions and inversion sequences -/

section LehmerParkingFunctions

/-- A preference vector `x : Fin n → Fin n` is a *Lehmer parking function* if every coordinate
satisfies `x i ≤ i.rev`, corresponding in 1-indexed notation to `a_i ≤ n - i + 1`. -/
@[expose]
def IsLehmerParkingFunction {n : ℕ} (x : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, x i ≤ i.rev

/-- Definitional unfolding of `IsLehmerParkingFunction`. -/
theorem isLehmerParkingFunction_def {n : ℕ} (x : Fin n → Fin n) :
    IsLehmerParkingFunction x = ∀ i : Fin n, x i ≤ i.rev :=
  rfl

/-- Characterization of `IsLehmerParkingFunction`. -/
theorem isLehmerParkingFunction_iff {n : ℕ} {x : Fin n → Fin n} :
    IsLehmerParkingFunction x ↔ ∀ i : Fin n, x i ≤ i.rev :=
  Iff.rfl

/-- Equivalent sum characterization of `IsLehmerParkingFunction` in terms of natural-number
values: `(x i : ℕ) + i.1 < n` for every `i : Fin n`. -/
theorem isLehmerParkingFunction_iff_add_lt {n : ℕ} {x : Fin n → Fin n} :
    IsLehmerParkingFunction x ↔ ∀ i : Fin n, (x i : ℕ) + i.1 < n := by
  refine forall_congr' fun i ↦ ?_
  rw [Fin.le_def, Fin.val_rev]
  have hi : i.1 < n := i.isLt
  omega

/-- Decreasing entries pointwise preserves the Lehmer parking function property. -/
theorem isLehmerParkingFunction_of_le {n : ℕ} {x y : Fin n → Fin n}
    (hx : IsLehmerParkingFunction x) (hxy : ∀ i : Fin n, y i ≤ x i) :
    IsLehmerParkingFunction y :=
  fun i ↦ (hxy i).trans (hx i)

/-- Computable decidability instance for `IsLehmerParkingFunction`. -/
instance instDecidableIsLehmerParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    Decidable (IsLehmerParkingFunction x) :=
  decidable_of_iff (∀ i : Fin n, x i ≤ i.rev) isLehmerParkingFunction_iff.symm

/-- The finset of all Lehmer parking functions of length `n`. -/
@[expose]
def lehmerParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsLehmerParkingFunction

/-- Definitional unfolding of `lehmerParkingFunctions`. -/
theorem lehmerParkingFunctions_def (n : ℕ) :
    lehmerParkingFunctions n = Finset.univ.filter IsLehmerParkingFunction := by
  rfl

/-- Membership characterization for `lehmerParkingFunctions`. -/
@[simp, grind =]
theorem mem_lehmerParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ lehmerParkingFunctions n ↔ IsLehmerParkingFunction x := by
  simp only [lehmerParkingFunctions_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Canonical bijection between length-`n` Lehmer parking functions and subdiagonal inversion
sequences `Combinatorics.InversionSequence n` via index reversal `i ↦ i.rev`. -/
def lehmerParkingFunctionsEquivInversionSequence (n : ℕ) :
    {x : Fin n → Fin n // IsLehmerParkingFunction x} ≃ Combinatorics.InversionSequence n where
  toFun x i := ⟨(x.1 i.rev : ℕ), Nat.lt_succ_of_le
    ((Fin.le_def.mp (x.2 i.rev)).trans_eq (congrArg Fin.val (Fin.rev_rev i)))⟩
  invFun ρ := ⟨fun i ↦ ⟨(ρ i.rev : ℕ),
      Nat.lt_of_le_of_lt (Combinatorics.InversionSequence.val_le_coe ρ i.rev) i.rev.isLt⟩,
    fun i ↦ by
      change (ρ i.rev : ℕ) ≤ i.rev.1
      exact Combinatorics.InversionSequence.val_le_coe ρ i.rev⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrArg (fun j ↦ (x.1 j : ℕ)) (Fin.rev_rev i)
  right_inv ρ := by
    funext i
    apply Fin.ext
    exact congrArg (fun j ↦ (ρ j : ℕ)) (Fin.rev_rev i)

/-- Coordinatewise forward evaluation of `lehmerParkingFunctionsEquivInversionSequence`. -/
@[simp, grind =]
theorem val_lehmerParkingFunctionsEquivInversionSequence_apply (n : ℕ)
    (x : {x : Fin n → Fin n // IsLehmerParkingFunction x}) (i : Fin n) :
    ((lehmerParkingFunctionsEquivInversionSequence n x) i : ℕ) = (x.1 i.rev : ℕ) := by
  rfl

/-- Coordinatewise inverse evaluation of `lehmerParkingFunctionsEquivInversionSequence`. -/
@[simp, grind =]
theorem val_lehmerParkingFunctionsEquivInversionSequence_symm_apply (n : ℕ)
    (ρ : Combinatorics.InversionSequence n) (i : Fin n) :
    (((lehmerParkingFunctionsEquivInversionSequence n).symm ρ).1 i : ℕ) = (ρ i.rev : ℕ) := by
  rfl

/-- There are `n!` Lehmer parking functions of length `n`. -/
theorem card_lehmerParkingFunctions (n : ℕ) : (lehmerParkingFunctions n).card = n.factorial := by
  have e1 : {x : Fin n → Fin n // x ∈ lehmerParkingFunctions n} ≃
      {x : Fin n → Fin n // IsLehmerParkingFunction x} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_lehmerParkingFunctions
  have hcard := Fintype.card_congr (e1.trans (lehmerParkingFunctionsEquivInversionSequence n))
  rw [Fintype.card_coe, Combinatorics.InversionSequence.card] at hcard
  exact hcard

/-- Every Lehmer parking function is a classical parking function (for all `n : ℕ`, including
`n = 0`). -/
theorem isParkingFunction_of_isLehmerParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsLehmerParkingFunction x) : Combinatorics.IsParkingFunction x :=
  (Combinatorics.isParkingFunction_iff_exists_perm_le x).mpr
    ⟨Fin.revPerm, fun i ↦ by simpa [Fin.revPerm] using hx i.rev⟩

/-- The finset of Lehmer parking functions is a subset of all classical parking functions. -/
theorem lehmerParkingFunctions_subset_parkingFunctions (n : ℕ) :
    lehmerParkingFunctions n ⊆ Combinatorics.parkingFunctions n := fun _ hx ↦
  Combinatorics.mem_parkingFunctions.mpr
    (isParkingFunction_of_isLehmerParkingFunction (mem_lehmerParkingFunctions.mp hx))

/-- For `n ≥ 2`, `lehmerParkingFunctions n` is a strict subset of
`Combinatorics.parkingFunctions n`. -/
theorem lehmerParkingFunctions_ssubset_parkingFunctions {n : ℕ} (hn : 2 ≤ n) :
    lehmerParkingFunctions n ⊂ Combinatorics.parkingFunctions n := by
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨lehmerParkingFunctions_subset_parkingFunctions n, fun heq ↦ ?_⟩
  let idVec : Fin n → Fin n := fun i ↦ i
  have hpf : idVec ∈ Combinatorics.parkingFunctions n :=
    Combinatorics.mem_parkingFunctions.mpr
      ((Combinatorics.isParkingFunction_iff_exists_perm_le idVec).mpr
        ⟨Equiv.refl _, fun _ ↦ le_rfl⟩)
  rw [← heq, mem_lehmerParkingFunctions] at hpf
  have hlast := hpf ⟨n - 1, by omega⟩
  rw [Fin.le_def, Fin.val_rev] at hlast
  dsimp only [idVec] at hlast
  omega

/-- Concrete classical parking function witness `(2, 2, 1)` (`![1, 1, 0]` on `Fin 3`). -/
theorem isParkingFunction_221_witness_fin3 :
    Combinatorics.IsParkingFunction (![1, 1, 0] : Fin 3 → Fin 3) := by
  decide

/-- Concrete non-example `(2, 2, 3)` (`![1, 1, 2]` on `Fin 3`), which is not a parking
function. -/
theorem not_isParkingFunction_223_witness_fin3 :
    ¬ Combinatorics.IsParkingFunction (![1, 1, 2] : Fin 3 → Fin 3) := by
  decide

/-- Concrete Lehmer parking function witness `(5, 2, 4, 2, 1, 1)` on `Fin 6`. -/
theorem isLehmerParkingFunction_witness_fin6 :
    IsLehmerParkingFunction (![4, 1, 3, 1, 0, 0] : Fin 6 → Fin 6) := by
  decide

/-- Concrete separation witness on `Fin 2`: `![0, 1]` is a parking function that is not a Lehmer
parking function. -/
theorem not_isLehmerParkingFunction_witness_fin2 :
    ¬ IsLehmerParkingFunction (![0, 1] : Fin 2 → Fin 2) := by
  decide

end LehmerParkingFunctions

/-! ### Parking outcomes and Lehmer outcomes -/

section Outcomes

/-- The finset of all permutations realizable as parking outcomes of length-`n` parking
functions. -/
noncomputable def parkingOutcomes (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (Combinatorics.parkingFunctions n).attach.image fun x ↦
    Combinatorics.parkingOrder x.1 (Combinatorics.mem_parkingFunctions.mp x.2)

/-- Definitional unfolding of `parkingOutcomes`. -/
theorem parkingOutcomes_def (n : ℕ) :
    parkingOutcomes n =
      (Combinatorics.parkingFunctions n).attach.image fun x ↦
        Combinatorics.parkingOrder x.1 (Combinatorics.mem_parkingFunctions.mp x.2) := by
  rfl

/-- Membership characterization for `parkingOutcomes`. -/
@[simp, grind =]
theorem mem_parkingOutcomes {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ parkingOutcomes n ↔
      ∃ x : Fin n → Fin n, ∃ hx : Combinatorics.IsParkingFunction x,
        Combinatorics.parkingOrder x hx = π := by
  rw [parkingOutcomes_def]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Combinatorics.mem_parkingFunctions]

/-- Every permutation of `Fin n` is the parking outcome of some parking function (namely its
inverse preference vector `fun k ↦ π.symm k`). -/
theorem parkingOutcomes_eq_univ (n : ℕ) : parkingOutcomes n = Finset.univ := by
  ext π
  simp only [mem_parkingOutcomes, Finset.mem_univ, iff_true]
  exact ⟨fun k ↦ π.symm k, Combinatorics.isParkingFunction_perm_symm π,
    Combinatorics.parkingOrder_perm_symm π⟩

/-- Predicate stating that `π : Equiv.Perm (Fin n)` is the parking outcome of some Lehmer parking
function. -/
def IsLehmerOutcome {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ x : Fin n → Fin n, ∃ hx : IsLehmerParkingFunction x,
    Combinatorics.parkingOrder x (isParkingFunction_of_isLehmerParkingFunction hx) = π

/-- Definitional unfolding of `IsLehmerOutcome`. -/
theorem isLehmerOutcome_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsLehmerOutcome π =
      ∃ x : Fin n → Fin n, ∃ hx : IsLehmerParkingFunction x,
        Combinatorics.parkingOrder x (isParkingFunction_of_isLehmerParkingFunction hx) = π := by
  rfl

/-- Characterization of `IsLehmerOutcome`. -/
theorem isLehmerOutcome_iff {n : ℕ} {π : Equiv.Perm (Fin n)} :
    IsLehmerOutcome π ↔
      ∃ x : Fin n → Fin n, ∃ hx : IsLehmerParkingFunction x,
        Combinatorics.parkingOrder x (isParkingFunction_of_isLehmerParkingFunction hx) = π := by
  rfl

/-- Equivalent formulation of `IsLehmerOutcome` bundling the parking-function proof explicitly. -/
theorem isLehmerOutcome_iff_exists_isParkingFunction {n : ℕ} {π : Equiv.Perm (Fin n)} :
    IsLehmerOutcome π ↔
      ∃ x : Fin n → Fin n, ∃ hx : Combinatorics.IsParkingFunction x,
        IsLehmerParkingFunction x ∧ Combinatorics.parkingOrder x hx = π := by
  constructor
  · rintro ⟨x, hx, hπ⟩
    exact ⟨x, isParkingFunction_of_isLehmerParkingFunction hx, hx, hπ⟩
  · rintro ⟨x, _, hx, hπ⟩
    exact ⟨x, hx, hπ⟩

/-- The finset of all permutations realizable as outcomes of length-`n` Lehmer parking
functions. -/
noncomputable def lehmerOutcomes (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (lehmerParkingFunctions n).attach.image fun x ↦
    Combinatorics.parkingOrder x.1
      (isParkingFunction_of_isLehmerParkingFunction (mem_lehmerParkingFunctions.mp x.2))

/-- Definitional unfolding of `lehmerOutcomes`. -/
theorem lehmerOutcomes_def (n : ℕ) :
    lehmerOutcomes n =
      (lehmerParkingFunctions n).attach.image fun x ↦
        Combinatorics.parkingOrder x.1
          (isParkingFunction_of_isLehmerParkingFunction (mem_lehmerParkingFunctions.mp x.2)) := by
  rfl

/-- Membership characterization for `lehmerOutcomes`. -/
@[simp, grind =]
theorem mem_lehmerOutcomes {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ lehmerOutcomes n ↔ IsLehmerOutcome π := by
  rw [lehmerOutcomes_def]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    mem_lehmerParkingFunctions]
  rfl

/-- Every Lehmer outcome is a classical parking outcome. -/
theorem lehmerOutcomes_subset_parkingOutcomes (n : ℕ) :
    lehmerOutcomes n ⊆ parkingOutcomes n := by
  intro π hπ
  rw [mem_lehmerOutcomes, isLehmerOutcome_iff_exists_isParkingFunction] at hπ
  rw [mem_parkingOutcomes]
  obtain ⟨x, hxpf, _, hπ⟩ := hπ
  exact ⟨x, hxpf, hπ⟩

/-- The permutation `524316` on `Fin 6` (`0 ↦ 4, 1 ↦ 1, 2 ↦ 3, 3 ↦ 2, 4 ↦ 0, 5 ↦ 5`). -/
@[expose]
def perm524316Fin6 : Equiv.Perm (Fin 6) where
  toFun := ![4, 1, 3, 2, 0, 5]
  invFun := ![4, 1, 3, 2, 0, 5]
  left_inv := by decide
  right_inv := by decide

/-- Pointwise evaluation of `perm524316Fin6`. -/
@[simp, grind =]
theorem perm524316Fin6_apply (i : Fin 6) :
    perm524316Fin6 i = (![4, 1, 3, 2, 0, 5] : Fin 6 → Fin 6) i := by
  rfl

/-- Explicit parking outcome witness for `(5, 2, 4, 2, 1, 1)` yielding `524316`. -/
theorem parkingOrder_witness_fin6_eq :
    Combinatorics.parkingOrder (![4, 1, 3, 1, 0, 0] : Fin 6 → Fin 6)
      (isParkingFunction_of_isLehmerParkingFunction isLehmerParkingFunction_witness_fin6) =
      perm524316Fin6 := by
  obtain ⟨hx, heq⟩ := Combinatorics.parkingOrder_witness_fin6
  ext i
  rw [heq]
  rfl

/-- The permutation `524316` is the outcome of the Lehmer parking function `(5, 2, 4, 2, 1, 1)`. -/
theorem isLehmerOutcome_perm524316Fin6 : IsLehmerOutcome perm524316Fin6 :=
  ⟨![4, 1, 3, 1, 0, 0], isLehmerParkingFunction_witness_fin6, parkingOrder_witness_fin6_eq⟩

end Outcomes

end Papers.arxiv_2603_20535
