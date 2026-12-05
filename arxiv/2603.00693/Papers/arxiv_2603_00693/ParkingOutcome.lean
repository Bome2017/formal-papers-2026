module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjorn Andreas Ager-Hart, Melissa Beerbower,
   Pamela E. Harris, Joakim Jakovleski, Matt McClinton, "Counting ℓ-Interval Fubini Rankings
   Through their Parking Outcomes", arXiv:2603.00693 (v1), https://arxiv.org/abs/2603.00693v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.UnitInterval

/-!
# Greedy Parking Outcomes in Spot-Indexed Convention

This module adapts the canonical greedy parking outcome `Combinatorics.parkingOutcome`
(`PaperLib.Combinatorics.ParkingFunction.UnitInterval`, mapping car → spot) to the
spot-indexed permutation convention of `arXiv:2603.00693v1` (where `parkingOutcome x hx s` is
the car that parked in spot `s`), and derives the order-theoretic uniqueness characterization,
`O(π) = π⁻¹`, and the `n = 5` example `(4, 1, 1, 1, 5) ↦ 23415`.

## Main declarations

- `Papers.arxiv_2603_00693.parkingSpot`: car-to-spot assignment `Combinatorics.parkingOutcome hx`.
- `Papers.arxiv_2603_00693.parkingOutcome`: spot-to-car outcome permutation
  `(Combinatorics.parkingOutcome hx).symm`.
- `Papers.arxiv_2603_00693.parkingSpot_eq_of_spec`,
  `Papers.arxiv_2603_00693.parkingOutcome_eq_of_spec`: order-theoretic uniqueness
  characterizations of greedy parking.
- `Papers.arxiv_2603_00693.isParkingFunction_of_perm`,
  `Papers.arxiv_2603_00693.parkingOutcome_perm`,
  `Papers.arxiv_2603_00693.parkingOutcome_witness_41115`: specialization to permutations
  (`O(π) = π⁻¹`) and the `n = 5` street example `(4, 1, 1, 1, 5) ↦ 23415`.

## Source correspondence

- `Final.tex` (Section 1 & Section 2, `arXiv:2603.00693v1`):
  - L183–L192: sequential parking simulation and parking outcome `O(α)` (`fig:parking 41115`).
  - L470–L478: inverse spot map `π⁻¹` and permutation identity `O(π) = π⁻¹`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_00693

open Combinatorics

/-! ### Parking spots and spot-indexed parking outcomes -/

/-- The spot in which car `c : Fin n` parks under the sequential greedy parking process for a
parking function `x : Fin n → Fin n`, wrapping `Combinatorics.parkingOutcome`. -/
noncomputable def parkingSpot {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (c : Fin n) : Fin n :=
  Combinatorics.parkingOutcome hx c

/-- Definitional unfolding of `parkingSpot`. -/
theorem parkingSpot_def {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (c : Fin n) :
    parkingSpot x hx c = Combinatorics.parkingOutcome hx c := by
  rfl

/-- Every car parks at or after its preferred spot: `x c ≤ parkingSpot x hx c`. -/
theorem le_parkingSpot {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) (c : Fin n) :
    x c ≤ parkingSpot x hx c :=
  Combinatorics.le_parkingOutcome hx c

/-- Distinct cars park in distinct spots: `parkingSpot x hx` is injective. -/
theorem parkingSpot_injective {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    Function.Injective (parkingSpot x hx) :=
  (Combinatorics.parkingOutcome hx).injective

/-- Greedy minimality of `parkingSpot`: every spot `s` with `x c ≤ s < parkingSpot x hx c` is
already occupied by some earlier car `c' < c`. -/
theorem exists_lt_parkingSpot_eq_of_lt {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    {c s : Fin n} (hxs : x c ≤ s) (hs : s < parkingSpot x hx c) :
    ∃ c' : Fin n, c' < c ∧ parkingSpot x hx c' = s :=
  ⟨(Combinatorics.parkingOutcome hx).symm s,
    Combinatorics.parkingOutcome_symm_lt_of_lt hx hxs hs,
    (Combinatorics.parkingOutcome hx).apply_symm_apply s⟩

/-- The spot-indexed parking outcome `parkingOutcome x hx : Equiv.Perm (Fin n)` of a parking
function `x`, where `parkingOutcome x hx s` is the car that parked in spot `s`. -/
noncomputable def parkingOutcome {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    Equiv.Perm (Fin n) :=
  (Combinatorics.parkingOutcome hx).symm

/-- Definitional unfolding of `parkingOutcome`. -/
theorem parkingOutcome_def {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    parkingOutcome x hx = (Combinatorics.parkingOutcome hx).symm := by
  rfl

/-- The inverse of `parkingOutcome x hx` maps each car `c` to its parked spot
`parkingSpot x hx c`. -/
@[simp, grind =]
theorem parkingOutcome_symm_apply {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (c : Fin n) : (parkingOutcome x hx)⁻¹ c = parkingSpot x hx c := by
  rw [parkingOutcome_def, parkingSpot_def]
  rfl

/-- Car `parkingOutcome x hx s` parked in spot `s`. -/
@[simp, grind =]
theorem parkingSpot_parkingOutcome {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (s : Fin n) : parkingSpot x hx (parkingOutcome x hx s) = s :=
  (Combinatorics.parkingOutcome hx).apply_symm_apply s

/-- At the spot `parkingSpot x hx c`, `parkingOutcome x hx` returns car `c`. -/
@[simp, grind =]
theorem parkingOutcome_parkingSpot {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (c : Fin n) : parkingOutcome x hx (parkingSpot x hx c) = c :=
  (Combinatorics.parkingOutcome hx).symm_apply_apply c

/-- Uniqueness characterization of greedy parking spots: any bijection `f : Fin n ≃ Fin n` such
that `x c ≤ f c` for all `c` and `x c ≤ f c' < f c → c' < c` coincides with
`parkingSpot x hx`. -/
theorem parkingSpot_eq_of_spec {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (f : Fin n ≃ Fin n) (hle : ∀ c : Fin n, x c ≤ f c)
    (hmin : ∀ c c' : Fin n, x c ≤ f c' → f c' < f c → c' < c) :
    ∀ c : Fin n, parkingSpot x hx c = f c := by
  have heq : Combinatorics.parkingOutcome hx = f := by
    refine (Combinatorics.parkingOutcome_eq_iff hx f).mpr ⟨hle, fun c s hxs hs ↦ ?_⟩
    simpa using hmin c (f.symm s) (by simpa using hxs) (by simpa using hs)
  intro c
  simp [parkingSpot_def, heq]

/-- Uniqueness characterization of the parking outcome permutation: under the hypotheses of
`parkingSpot_eq_of_spec`, `parkingOutcome x hx = f⁻¹`. -/
theorem parkingOutcome_eq_of_spec {n : ℕ} (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (f : Equiv.Perm (Fin n)) (hle : ∀ c : Fin n, x c ≤ f c)
    (hmin : ∀ c c' : Fin n, x c ≤ f c' → f c' < f c → c' < c) :
    parkingOutcome x hx = f⁻¹ := by
  have heq : Combinatorics.parkingOutcome hx = f := by
    refine (Combinatorics.parkingOutcome_eq_iff hx f).mpr ⟨hle, fun c s hxs hs ↦ ?_⟩
    simpa using hmin c (f.symm s) (by simpa using hxs) (by simpa using hs)
  rw [parkingOutcome_def, heq]
  rfl

/-- For the identity preference vector `id : Fin n → Fin n`, the parking outcome is `1`. -/
theorem parkingOutcome_id {n : ℕ} :
    parkingOutcome (id : Fin n → Fin n)
      ((isParkingFunction_iff_exists_perm_le _).mpr ⟨Equiv.refl _, fun _ ↦ le_rfl⟩) = 1 := by
  rw [parkingOutcome_def, Combinatorics.parkingOutcome_of_monotone _ monotone_id]
  rfl

/-! ### Permutations as parking functions and concrete examples -/

/-- Every permutation `π : Equiv.Perm (Fin n)` is a parking function. -/
theorem isParkingFunction_of_perm {n : ℕ} (π : Equiv.Perm (Fin n)) : IsParkingFunction π :=
  (isParkingFunction_iff_exists_perm_le (π : Fin n → Fin n)).mpr
    ⟨π⁻¹, fun i ↦ by simp⟩

/-- For every permutation `π : Equiv.Perm (Fin n)`, its parking outcome is `π⁻¹`. -/
@[simp, grind =]
theorem parkingOutcome_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    parkingOutcome (π : Fin n → Fin n) (isParkingFunction_of_perm π) = π⁻¹ :=
  parkingOutcome_eq_of_spec π (isParkingFunction_of_perm π) π (fun _ ↦ le_rfl)
    fun _ _ h hlt ↦ (lt_irrefl _ (h.trans_lt hlt)).elim

/-- Concrete example from `arXiv:2603.00693v1` (Figure 2, Section 1): the length-`5` preference
tuple `(4, 1, 1, 1, 5)` (0-indexed `![3, 0, 0, 0, 4]`) is a parking function with parking
outcome `23415` (0-indexed `![1, 2, 3, 0, 4]`). -/
theorem parkingOutcome_witness_41115 :
    let α : Fin 5 → Fin 5 := ![3, 0, 0, 0, 4]
    ∃ hα : IsParkingFunction α,
      (fun s : Fin 5 ↦ parkingOutcome α hα s) = ![1, 2, 3, 0, 4] := by
  intro α
  have hα : IsParkingFunction α := by decide
  refine ⟨hα, ?_⟩
  let f : Equiv.Perm (Fin 5) :=
    Equiv.mk (![3, 0, 1, 2, 4] : Fin 5 → Fin 5) (![1, 2, 3, 0, 4] : Fin 5 → Fin 5)
      (by decide) (by decide)
  have hout : parkingOutcome α hα = f⁻¹ := by
    refine parkingOutcome_eq_of_spec α hα f ?_ ?_
    · decide
    · decide
  rw [hout]
  ext s : 1
  fin_cases s <;> decide

end Papers.arxiv_2603_00693
