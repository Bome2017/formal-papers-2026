module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21363.MolecularSchema

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Molecular Feasibility Counts and Early Zombie Fraction Bounds

Bit-packed polynomial dynamic programming verification of exact valence-feasible composition counts
`feasibleCount molecularSchema s` for every size `s ≤ 20`, exact zombie counts, exact rational
values, and tight two-sided bounds on finite-size zombie fractions for `arXiv:2606.21363v1` under
standard Lean axioms.

## Main declarations

* `table2ExactList`, `table2ExactList_def`: exact sequence of valence-feasible composition counts
  `feasibleCount molecularSchema s` for `s = 0, ..., 20`.
* `feasibleCount_molecularSchema_le_20`: kernel-verified equality
  `feasibleCount molecularSchema s = table2ExactList.getD s 0` for all `s ≤ 20`.
* `feasibleCount_molecularSchema_0`, `feasibleCount_molecularSchema_1` through
  `feasibleCount_molecularSchema_10`, `feasibleCount_molecularSchema_12`,
  `feasibleCount_molecularSchema_16`, `feasibleCount_molecularSchema_20`: individual exact counts.
* `zombieCount_molecularSchema_1`, `zombieCount_molecularSchema_2`, `zombieCount_molecularSchema_4`,
  `zombieCount_molecularSchema_8`: exact zombie counts at sizes `1, 2, 4, 8`.
* `zombieFraction_molecularSchema_1`, `zombieFraction_molecularSchema_2_eq`,
  `zombieFraction_molecularSchema_4_eq`, `zombieFraction_molecularSchema_8_eq`,
  `zombieFraction_molecularSchema_2_bounds`, `zombieFraction_molecularSchema_4_bounds`,
  `zombieFraction_molecularSchema_8_bounds`: exact rational fractions and two-sided Table 2 bounds
  (`32.1%`, `54.8%`, `70.4%`).

## Source correspondence (`skeleton.tex`)

* `\label{prop:ehrhart}`, `\label{tab:zombie-fractions}`, `\label{cor:zombies-cronin}` (2):
  `table2ExactList`, `feasibleCount_molecularSchema_le_20`, `feasibleCount_molecularSchema_1`
  through `feasibleCount_molecularSchema_20`, `zombieCount_molecularSchema_2`,
  `zombieCount_molecularSchema_4`, `zombieCount_molecularSchema_8`,
  `zombieFraction_molecularSchema_2_bounds`, `zombieFraction_molecularSchema_4_bounds`,
  `zombieFraction_molecularSchema_8_bounds`.

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_21363

/-! ### Section 1: Single-Integer Packed Dynamic Program and Kernel Evaluation -/

section PackedDP

private def cellIdx (c : Fin 4) (n : Fin 3) (o sO : Fin 2) : ℕ :=
  ((c.1 * 3 + n.1) * 2 + o.1) * 2 + sO.1

private def mask133 : ℕ := (1 <<< 4788) - 1

private def getCell (r : ℕ) (c : Fin 4) (n : Fin 3) (o sO : Fin 2) : ℕ :=
  (r >>> (4788 * cellIdx c n o sO)) &&& mask133

private def packCellAt (g : Fin 4 → Fin 3 → Fin 2 → Fin 2 → ℕ)
    (c : Fin 4) (n : Fin 3) (o sO : Fin 2) : ℕ :=
  g c n o sO <<< (4788 * cellIdx c n o sO)

private def pack2 (g : Fin 4 → Fin 3 → Fin 2 → Fin 2 → ℕ)
    (c : Fin 4) (n : Fin 3) (o : Fin 2) : ℕ :=
  packCellAt g c n o 0 + packCellAt g c n o 1

private def pack3 (g : Fin 4 → Fin 3 → Fin 2 → Fin 2 → ℕ) (c : Fin 4) (n : Fin 3) : ℕ :=
  pack2 g c n 0 + pack2 g c n 1

private def pack4 (g : Fin 4 → Fin 3 → Fin 2 → Fin 2 → ℕ) (c : Fin 4) : ℕ :=
  pack3 g c 0 + pack3 g c 1 + pack3 g c 2

private def packCells (g : Fin 4 → Fin 3 → Fin 2 → Fin 2 → ℕ) : ℕ :=
  pack4 g 0 + pack4 g 1 + pack4 g 2 + pack4 g 3

private def shiftPoly (w : ℤ) (x : ℕ) : ℕ :=
  if w < 0 then x >>> (36 * w.natAbs)
  else if w = 0 then x else (x <<< (36 * w.toNat)) &&& mask133

private def stepRow (Δc : Fin 4) (Δn : Fin 3) (Δo Δs : Fin 2) (w : ℤ) (prev : ℕ) : ℕ :=
  packCells fun c n o sO ↦ shiftPoly w (getCell prev (c - Δc) (n - Δn) (o - Δo) (sO - Δs))

private def unitRow : ℕ := 1 <<< (36 * 120)

private def initDP : List ℕ := unitRow :: List.replicate 20 0

private def scanBond (step : ℕ → ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, cur :: rest =>
    let next := cur + step prev
    next :: scanBond step next rest

private def applyBond (step : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | r0 :: rest => r0 :: scanBond step r0 rest

private def addBond (Δc : Fin 4) (Δn : Fin 3) (Δo Δs : Fin 2) (w : ℤ) (xs : List ℕ) : List ℕ :=
  applyBond (stepRow Δc Δn Δo Δs w) xs

private def runDPPrefix : ℕ → List ℕ
  | 0 => initDP
  | k + 1 =>
    if h : k < 19 then
      let i : Fin 19 := ⟨k, h⟩
      addBond
        ⟨molecularDemandRows 0 i % 4, Nat.mod_lt _ (by decide)⟩
        ⟨molecularDemandRows 1 i % 3, Nat.mod_lt _ (by decide)⟩
        ⟨molecularDemandRows 2 i % 2, Nat.mod_lt _ (by decide)⟩
        ⟨molecularDemandRows 3 i % 2, Nat.mod_lt _ (by decide)⟩
        (weight12 i) (runDPPrefix k)
    else runDPPrefix k

private def sumUpTo (k x : ℕ) : ℕ :=
  let ones := ((1 <<< (36 * (k + 1))) - 1) / ((1 <<< 36) - 1)
  ((x * ones) >>> (36 * k)) &&& ((1 <<< 36) - 1)

private def extractCellAt (r : ℕ) (c : Fin 4) (n : Fin 3) (o sO : Fin 2) : ℕ :=
  sumUpTo (132 - resPenalty c n o sO) (getCell r c n o sO)

private def extract2 (r : ℕ) (c : Fin 4) (n : Fin 3) (o : Fin 2) : ℕ :=
  extractCellAt r c n o 0 + extractCellAt r c n o 1

private def extract3 (r : ℕ) (c : Fin 4) (n : Fin 3) : ℕ :=
  extract2 r c n 0 + extract2 r c n 1

private def extract4 (r : ℕ) (c : Fin 4) : ℕ :=
  extract3 r c 0 + extract3 r c 1 + extract3 r c 2

private def extractRow (r : ℕ) : ℕ :=
  extract4 r 0 + extract4 r 1 + extract4 r 2 + extract4 r 3

private def table2DPCounts : List ℕ := (runDPPrefix 19).map extractRow

/-- Exact `feasibleCount molecularSchema s` sequence for `s = 0, ..., 20`. -/
def table2ExactList : List ℕ :=
  [1, 19, 129, 711, 3305, 13292, 47592, 154658, 462822, 1290656, 3384972,
   8410977, 19922513, 45212186, 98728096, 208202651, 425357153, 844156675,
   1631263158, 3075820557, 5669347602]

/-- Definitional unfolding of `table2ExactList`. -/
theorem table2ExactList_def :
    table2ExactList =
      [1, 19, 129, 711, 3305, 13292, 47592, 154658, 462822, 1290656, 3384972,
       8410977, 19922513, 45212186, 98728096, 208202651, 425357153, 844156675,
       1631263158, 3075820557, 5669347602] := by rfl

private theorem table2DPCounts_eq : table2DPCounts = table2ExactList := by decide

/-! ### Section 2: Bit-Packed Polynomials and 48-Cell Row Packing Algebra -/

private def polyBase : ℕ := 2 ^ 36
private lemma polyBase_pos : 0 < polyBase := by decide
private lemma polyBase_pow (n : ℕ) : polyBase ^ n = 2 ^ (36 * n) := by rw [polyBase, ← pow_mul]
private lemma one_shiftLeft_36 (n : ℕ) : 1 <<< (36 * n) = polyBase ^ n := by
  rw [Nat.one_shiftLeft, polyBase_pow]
private lemma mask133_eq : mask133 = polyBase ^ 133 - 1 := by
  change (1 <<< (36 * 133)) - 1 = polyBase ^ 133 - 1
  rw [one_shiftLeft_36 133]
private lemma and_polyBase_pow_sub_one (x n : ℕ) : x &&& (polyBase ^ n - 1) = x % polyBase ^ n := by
  rw [polyBase_pow, Nat.and_two_pow_sub_one_eq_mod]

private def encodePoly (f : Fin 133 → ℕ) : ℕ := ∑ j : Fin 133, f j * polyBase ^ j.1
private lemma encodePoly_zero : encodePoly (fun _ ↦ 0) = 0 := by simp [encodePoly]

private lemma encodePoly_unit120 :
    encodePoly (fun j ↦ if j.1 = 120 then 1 else 0) = 1 <<< (36 * 120) := by
  rw [one_shiftLeft_36 120, encodePoly, Finset.sum_eq_single (⟨120, by decide⟩ : Fin 133)]
  · simp
  · intro j _ hj; simp [show j.1 ≠ 120 from fun h ↦ hj (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma encodePoly_add (f g : Fin 133 → ℕ) :
    encodePoly f + encodePoly g = encodePoly (fun j ↦ f j + g j) := by
  simp only [encodePoly, ← Finset.sum_add_distrib, add_mul]

private lemma sum_prefix_lt_pow {M B n : ℕ} (hB : 0 < B) (f : Fin M → ℕ) (hn : n ≤ M)
    (hf : ∀ j : Fin M, j.1 < n → f j < B) :
    ∑ j : Fin M with j.1 < n, f j * B ^ j.1 < B ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : (Finset.univ.filter fun j : Fin M ↦ j.1 < m + 1) =
        insert ⟨m, hn⟩ (Finset.univ.filter fun j : Fin M ↦ j.1 < m) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h1 := ih (Nat.le_of_succ_le hn) fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    have h2 : f ⟨m, hn⟩ ≤ B - 1 := Nat.le_sub_one_of_lt (hf ⟨m, hn⟩ (Nat.lt_succ_self m))
    have hmul : f ⟨m, hn⟩ * B ^ m ≤ (B - 1) * B ^ m := Nat.mul_le_mul_right _ h2
    have hpow : B ^ m + (B - 1) * B ^ m = B ^ (m + 1) := by
      rw [Nat.sub_mul, one_mul, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ hB),
        pow_succ, mul_comm (B ^ m) B]
    dsimp only; omega

private lemma extract_base_digit {M B : ℕ} (hB : 0 < B) (f : Fin M → ℕ)
    (hf : ∀ j : Fin M, f j < B) (k : Fin M) :
    ((∑ j : Fin M, f j * B ^ j.1) / B ^ k.1) % B = f k := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin M)) fun j ↦ j.1 < k.1]
  have hlow : ∑ j : Fin M with j.1 < k.1, f j * B ^ j.1 < B ^ k.1 :=
    sum_prefix_lt_pow hB f k.isLt.le fun j _ ↦ hf j
  have hsplit : (Finset.univ.filter fun j : Fin M ↦ ¬j.1 < k.1) =
      insert k (Finset.univ.filter fun j : Fin M ↦ k.1 < j.1) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hdvd : B ^ (k.1 + 1) ∣ ∑ j : Fin M with k.1 < j.1, f j * B ^ j.1 :=
    Finset.dvd_sum fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      exact dvd_mul_of_dvd_right (pow_dvd_pow B hj.2) _
  obtain ⟨Q, hQ⟩ := hdvd
  have hcomb : (∑ j : Fin M with j.1 < k.1, f j * B ^ j.1) +
      (f k * B ^ k.1 + B ^ (k.1 + 1) * Q) =
      (∑ j : Fin M with j.1 < k.1, f j * B ^ j.1) + (f k + B * Q) * B ^ k.1 := by
    rw [pow_succ]; ring
  rw [hQ, hcomb, Nat.add_mul_div_right _ _ (pow_pos hB k.1), Nat.div_eq_of_lt hlow,
    zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf k)]

private lemma encodePoly_lt_pow133 (f : Fin 133 → ℕ) (hf : ∀ j : Fin 133, f j < polyBase) :
    encodePoly f < polyBase ^ 133 := by
  have huniv : Finset.univ = Finset.univ.filter fun j : Fin 133 ↦ j.1 < 133 := by ext j; simp
  rw [encodePoly, huniv]; exact sum_prefix_lt_pow polyBase_pos f le_rfl fun j _ ↦ hf j

private def cellBase : ℕ := polyBase ^ 133
private lemma cellBase_pos : 0 < cellBase := pow_pos polyBase_pos 133
private lemma cellBase_pow (n : ℕ) : cellBase ^ n = 2 ^ (4788 * n) := by
  rw [cellBase, polyBase_pow 133, show 36 * 133 = 4788 from rfl, ← pow_mul]
private lemma shiftLeft_4788 (x n : ℕ) : x <<< (4788 * n) = x * cellBase ^ n := by
  rw [Nat.shiftLeft_eq, cellBase_pow]
private lemma shiftRight_4788 (x n : ℕ) : x >>> (4788 * n) = x / cellBase ^ n := by
  rw [Nat.shiftRight_eq_div_pow, cellBase_pow]
private lemma and_mask133 (x : ℕ) : x &&& mask133 = x % cellBase := by
  rw [mask133_eq, and_polyBase_pow_sub_one, ← cellBase]

private lemma encodePoly_lt_cellBase (f : Fin 133 → ℕ) (hf : ∀ j : Fin 133, f j < polyBase) :
    encodePoly f < cellBase :=
  encodePoly_lt_pow133 f hf

private lemma encodePoly_shiftLeft_and (f : Fin 133 → ℕ) (hf : ∀ j : Fin 133, f j < polyBase)
    (d : ℕ) :
    ((encodePoly f <<< (36 * d)) &&& mask133) =
      encodePoly (fun j ↦ if h : d ≤ j.1 then f ⟨j.1 - d, by omega⟩ else 0) := by
  rw [mask133_eq, and_polyBase_pow_sub_one, Nat.shiftLeft_eq, ← polyBase_pow d, encodePoly,
    Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 133))
      fun j ↦ j.1 + d < 133]
  let g : Fin 133 → ℕ := fun j ↦ if h : d ≤ j.1 then f ⟨j.1 - d, by omega⟩ else 0
  have hlow : (∑ j ∈ Finset.univ.filter fun j : Fin 133 ↦ j.1 + d < 133,
      f j * polyBase ^ j.1 * polyBase ^ d) = encodePoly g := by
    rw [encodePoly, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 133))
      fun m ↦ d ≤ m.1]
    have hzero : (∑ m ∈ Finset.univ.filter fun m : Fin 133 ↦ ¬d ≤ m.1,
        g m * polyBase ^ m.1) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm; simp [g, hm]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1 + d, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left d _⟩)
      (fun _ _ _ _ heq ↦ Fin.ext (by simp only [Fin.mk.injEq] at heq; omega))
      (fun m hm ↦ ⟨⟨m.1 - d, Nat.lt_of_le_of_lt (Nat.sub_le m.1 d) m.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := m.isLt; have hdm := (Finset.mem_filter.mp hm).2; dsimp; omega⟩,
        Fin.ext (by have := m.isLt; have hdm := (Finset.mem_filter.mp hm).2; dsimp; omega)⟩)
      fun j _ ↦ by simp only [g, Nat.le_add_left, ↓reduceDIte, Nat.add_sub_cancel, mul_assoc,
        ← pow_add]
  have hhigh : polyBase ^ 133 ∣
      ∑ j ∈ Finset.univ.filter fun j : Fin 133 ↦ ¬(j.1 + d < 133),
        f j * polyBase ^ j.1 * polyBase ^ d :=
    Finset.dvd_sum fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      rw [mul_assoc, ← pow_add]; exact dvd_mul_of_dvd_right (pow_dvd_pow polyBase hj) _
  obtain ⟨Q, hQ⟩ := hhigh
  rw [hlow, hQ, mul_comm (polyBase ^ 133) Q, Nat.add_mul_mod_self_right]
  refine Nat.mod_eq_of_lt (encodePoly_lt_pow133 g fun j ↦ ?_)
  dsimp only [g]; split_ifs; exacts [hf _, polyBase_pos]

private lemma encodePoly_shiftRight (f : Fin 133 → ℕ) (hf : ∀ j : Fin 133, f j < polyBase)
    (d : ℕ) :
    encodePoly f >>> (36 * d) =
      encodePoly (fun j ↦ if h : j.1 + d < 133 then f ⟨j.1 + d, h⟩ else 0) := by
  rw [Nat.shiftRight_eq_div_pow, ← polyBase_pow d, encodePoly,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 133)) fun j ↦ j.1 < d]
  let g : Fin 133 → ℕ := fun j ↦ if h : j.1 + d < 133 then f ⟨j.1 + d, h⟩ else 0
  have hlow_lt : ∑ j ∈ Finset.univ.filter fun j : Fin 133 ↦ j.1 < d,
      f j * polyBase ^ j.1 < polyBase ^ d := by
    rcases le_or_gt d 133 with hd | hd
    · exact sum_prefix_lt_pow polyBase_pos f hd fun j _ ↦ hf j
    · have huniv : (Finset.univ.filter fun j : Fin 133 ↦ j.1 < d) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      rw [huniv]; exact (encodePoly_lt_pow133 f hf).trans
        (Nat.pow_lt_pow_right (by decide : 1 < polyBase) hd)
  have hhigh : (∑ j ∈ Finset.univ.filter fun j : Fin 133 ↦ ¬j.1 < d, f j * polyBase ^ j.1) =
      encodePoly g * polyBase ^ d := by
    rw [encodePoly, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin 133)) fun m ↦ m.1 + d < 133]
    have hzero : (∑ m ∈ Finset.univ.filter fun m : Fin 133 ↦ ¬(m.1 + d < 133),
        g m * polyBase ^ m.1 * polyBase ^ d) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm; simp [g, hm]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j _ ↦ ⟨j.1 - d, Nat.lt_of_le_of_lt (Nat.sub_le j.1 d) j.isLt⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := j.isLt; have hdj := (Finset.mem_filter.mp hj).2; dsimp; omega⟩)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
        simp only [Fin.mk.injEq] at heq; omega))
      (fun m hm ↦ ⟨⟨m.1 + d, (Finset.mem_filter.mp hm).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩)
      fun j hj ↦ by
        have hdj := (Finset.mem_filter.mp hj).2
        have hjd : j.1 - d + d = j.1 := Nat.sub_add_cancel (Nat.le_of_not_lt hdj)
        simp only [g, hjd, Fin.isLt, ↓reduceDIte, mul_assoc, ← pow_add, Fin.eta]
  rw [hhigh, Nat.add_mul_div_right _ _ (pow_pos polyBase_pos d), Nat.div_eq_of_lt hlow_lt, zero_add]

private lemma geom_sum_polyBase (n : ℕ) :
    (∑ i ∈ Finset.range n, polyBase ^ i) * (polyBase - 1) = polyBase ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_tsub, mul_one]
    have h1 : 1 ≤ polyBase ^ m := Nat.one_le_pow _ _ polyBase_pos
    have h2 : polyBase ^ m ≤ polyBase ^ m * polyBase := Nat.le_mul_of_pos_right _ polyBase_pos
    rw [pow_succ]; omega

private lemma ones_eq_geomSum (k : ℕ) :
    ((1 <<< (36 * (k + 1))) - 1) / ((1 <<< 36) - 1) =
      ∑ i ∈ Finset.range (k + 1), polyBase ^ i := by
  rw [one_shiftLeft_36 (k + 1), show 1 <<< 36 = polyBase by decide, ← geom_sum_polyBase (k + 1),
    Nat.mul_div_cancel _ (by decide : 0 < polyBase - 1)]

private lemma sumUpTo_encodePoly (f : Fin 133 → ℕ) (hf : ∑ j : Fin 133, f j < polyBase)
    (k : ℕ) :
    sumUpTo k (encodePoly f) = ∑ j : Fin 133 with j.1 ≤ k, f j := by
  rw [sumUpTo, ones_eq_geomSum k, Nat.shiftRight_eq_div_pow, ← polyBase_pow k,
    show 1 <<< 36 = polyBase ^ 1 by decide, and_polyBase_pow_sub_one, pow_one]
  let lowSum : Fin 133 → ℕ := fun j ↦
    if j.1 < k then ∑ i ∈ Finset.range (k - j.1), f j * polyBase ^ (j.1 + i) else 0
  let midSum : Fin 133 → ℕ := fun j ↦ if j.1 ≤ k then f j * polyBase ^ k else 0
  let highSum : Fin 133 → ℕ := fun j ↦
    if j.1 ≤ k then ∑ i ∈ Finset.Ico (k - j.1 + 1) (k + 1), f j * polyBase ^ (j.1 + i)
    else ∑ i ∈ Finset.range (k + 1), f j * polyBase ^ (j.1 + i)
  have hterm : ∀ j : Fin 133,
      f j * polyBase ^ j.1 * ∑ i ∈ Finset.range (k + 1), polyBase ^ i =
        lowSum j + midSum j + highSum j := fun j ↦ by
    rw [Finset.mul_sum]
    have hrew : (∑ i ∈ Finset.range (k + 1), f j * polyBase ^ j.1 * polyBase ^ i) =
        ∑ i ∈ Finset.range (k + 1), f j * polyBase ^ (j.1 + i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, ← pow_add]
    rw [hrew]
    by_cases hjk : j.1 ≤ k
    · have h2 : Finset.range (k + 1) =
          Finset.range (k - j.1) ∪ Finset.Ico (k - j.1) (k + 1) := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have h3 : Finset.Ico (k - j.1) (k + 1) =
          insert (k - j.1) (Finset.Ico (k - j.1 + 1) (k + 1)) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h2, Finset.sum_union (by rw [Finset.disjoint_left]; simp; omega),
        h3, Finset.sum_insert (by simp)]
      have hjk_add : j.1 + (k - j.1) = k := Nat.add_sub_of_le hjk
      by_cases hlt : j.1 < k
      · dsimp only [lowSum, midSum, highSum]; simp only [hlt, ↓reduceIte, hjk, hjk_add]; ac_rfl
      · have heq : j.1 = k := by omega
        dsimp only [lowSum, midSum, highSum]
        simp only [heq, lt_self_iff_false, ↓reduceIte, le_refl, Nat.sub_self, Finset.range_zero,
          Finset.sum_empty, zero_add, add_zero]
    · simp [lowSum, midSum, highSum, hjk, show ¬j.1 < k by omega]
  rw [encodePoly, Finset.sum_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hlow_le : ∑ j : Fin 133, lowSum j < polyBase ^ k := by
    have hle1 : ∀ j : Fin 133, lowSum j ≤ f j * ∑ m ∈ Finset.range k, polyBase ^ m := fun j ↦ by
      dsimp only [lowSum]; split_ifs with hjk
      · rw [Finset.mul_sum]
        calc
          ∑ i ∈ Finset.range (k - j.1), f j * polyBase ^ (j.1 + i)
            = ∑ m ∈ Finset.Ico j.1 k, f j * polyBase ^ m :=
              Finset.sum_bij (fun i _ ↦ j.1 + i)
                (fun i hi ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by
                  rw [Finset.mem_range] at hi; omega⟩)
                (fun _ _ _ _ h ↦ by omega)
                (fun m hm ↦ ⟨m - j.1, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hm; omega),
                  by rw [Finset.mem_Ico] at hm; omega⟩)
                (fun _ _ ↦ rfl)
          _ ≤ ∑ m ∈ Finset.range k, f j * polyBase ^ m :=
              Finset.sum_le_sum_of_subset fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
      · positivity
    calc
      ∑ j : Fin 133, lowSum j
        ≤ ∑ j : Fin 133, f j * ∑ m ∈ Finset.range k, polyBase ^ m :=
          Finset.sum_le_sum fun j _ ↦ hle1 j
      _ = (∑ j : Fin 133, f j) * ∑ m ∈ Finset.range k, polyBase ^ m := (Finset.sum_mul _ _ _).symm
      _ ≤ (polyBase - 1) * ∑ m ∈ Finset.range k, polyBase ^ m :=
          Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hf)
      _ = polyBase ^ k - 1 := by rw [mul_comm, geom_sum_polyBase k]
      _ < polyBase ^ k := Nat.sub_lt (pow_pos polyBase_pos k) zero_lt_one
  have hmid_eq : ∑ j : Fin 133, midSum j = (∑ j : Fin 133 with j.1 ≤ k, f j) * polyBase ^ k := by
    rw [Finset.sum_mul]; simp only [midSum, Finset.sum_filter]
  have hhigh_dvd : polyBase ^ (k + 1) ∣ ∑ j : Fin 133, highSum j :=
    Finset.dvd_sum fun j _ ↦ by
      dsimp only [highSum]; split_ifs
      · exact Finset.dvd_sum fun i hi ↦
          dvd_mul_of_dvd_right (pow_dvd_pow polyBase (by rw [Finset.mem_Ico] at hi; omega)) _
      · exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (pow_dvd_pow polyBase (by omega)) _
  obtain ⟨Q, hQ⟩ := hhigh_dvd
  have hsk_lt : ∑ j : Fin 133 with j.1 ≤ k, f j < polyBase :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_lt hf
  rw [hmid_eq, hQ, pow_succ', mul_assoc polyBase (polyBase ^ k) Q,
    mul_comm polyBase (polyBase ^ k * Q), mul_assoc (polyBase ^ k) Q polyBase]
  have hcomb : ∑ j : Fin 133, lowSum j +
      (∑ j : Fin 133 with j.1 ≤ k, f j) * polyBase ^ k + polyBase ^ k * (Q * polyBase) =
      ∑ j : Fin 133, lowSum j +
        ((∑ j : Fin 133 with j.1 ≤ k, f j) + Q * polyBase) * polyBase ^ k := by ring
  rw [hcomb, Nat.add_mul_div_right _ _ (pow_pos polyBase_pos k), Nat.div_eq_of_lt hlow_le,
    zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hsk_lt

/-! #### 48-cell packing, extraction, and list update lemmas -/

private lemma cellIdx_lt (c : Fin 4) (n : Fin 3) (o sO : Fin 2) :
    cellIdx c n o sO < 48 := by
  have := c.isLt; have := n.isLt; have := o.isLt; have := sO.isLt
  dsimp only [cellIdx]; omega

private def cellEquiv : (Fin 4 × Fin 3 × Fin 2 × Fin 2) ≃ Fin 48 where
  toFun x := ⟨cellIdx x.1 x.2.1 x.2.2.1 x.2.2.2, cellIdx_lt x.1 x.2.1 x.2.2.1 x.2.2.2⟩
  invFun idx :=
    (⟨idx.1 / 12, by omega⟩, ⟨(idx.1 / 4) % 3, by omega⟩,
     ⟨(idx.1 / 2) % 2, by omega⟩, ⟨idx.1 % 2, by omega⟩)
  left_inv x := by
    rcases x with ⟨c, n, o, sO⟩
    have := c.isLt; have := n.isLt; have := o.isLt; have := sO.isLt
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))) <;>
      dsimp only [cellIdx] <;> omega
  right_inv idx := by
    have := idx.isLt
    refine Fin.ext ?_
    dsimp only [cellIdx]; omega

private lemma packCells_eq_sum (g : Fin 4 → Fin 3 → Fin 2 → Fin 2 → ℕ) :
    packCells g =
      ∑ c : Fin 4, ∑ n : Fin 3, ∑ o : Fin 2, ∑ sO : Fin 2,
        g c n o sO <<< (4788 * cellIdx c n o sO) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    packCells, pack4, pack3, pack2, packCellAt]

private lemma packCells_zero : packCells (fun _ _ _ _ ↦ 0) = 0 := by
  simp [packCells_eq_sum]

private lemma packCells_single_zero (u : ℕ) :
    packCells (fun c n o sO ↦ if c = 0 ∧ n = 0 ∧ o = 0 ∧ sO = 0 then u else 0) = u := by
  simp [packCells, pack4, pack3, pack2, packCellAt, cellIdx]

private lemma packCells_unit :
    packCells (fun c n o sO ↦
      if c = 0 ∧ n = 0 ∧ o = 0 ∧ sO = 0 then 1 <<< (36 * 120) else 0) = unitRow :=
  packCells_single_zero unitRow

private lemma packCells_add (g₁ g₂ : Fin 4 → Fin 3 → Fin 2 → Fin 2 → ℕ) :
    packCells g₁ + packCells g₂ = packCells (fun c n o sO ↦ g₁ c n o sO + g₂ c n o sO) := by
  simp only [packCells_eq_sum, ← Finset.sum_add_distrib, shiftLeft_4788, ← add_mul]

private lemma getCell_packCells (g : Fin 4 → Fin 3 → Fin 2 → Fin 2 → ℕ)
    (hg : ∀ c n o sO, g c n o sO < cellBase)
    (c : Fin 4) (n : Fin 3) (o sO : Fin 2) :
    getCell (packCells g) c n o sO = g c n o sO := by
  let h : Fin 48 → ℕ := fun idx ↦
    let x := cellEquiv.symm idx
    g x.1 x.2.1 x.2.2.1 x.2.2.2
  have hpack : packCells g = ∑ idx : Fin 48, h idx * cellBase ^ idx.1 := by
    rw [packCells_eq_sum]
    simp only [shiftLeft_4788]
    let gp : Fin 4 × Fin 3 × Fin 2 × Fin 2 → ℕ := fun x ↦
      g x.1 x.2.1 x.2.2.1 x.2.2.2 * cellBase ^ (cellEquiv x).1
    have hprod : (∑ c' : Fin 4, ∑ n' : Fin 3, ∑ o' : Fin 2, ∑ sO' : Fin 2,
        g c' n' o' sO' * cellBase ^ cellIdx c' n' o' sO') =
        ∑ x : Fin 4 × Fin 3 × Fin 2 × Fin 2, gp x := by
      simp only [Fintype.sum_prod_type, gp, cellEquiv, Equiv.coe_fn_mk]
    rw [hprod, ← Equiv.sum_comp cellEquiv.symm]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [gp, h, Equiv.apply_symm_apply]
  let k : Fin 48 := cellEquiv (c, n, o, sO)
  have hk_val : cellIdx c n o sO = k.1 := rfl
  have hk_h : h k = g c n o sO := by
    dsimp only [h, k]; rw [Equiv.symm_apply_apply]
  rw [getCell, and_mask133, shiftRight_4788, hpack, hk_val, ← hk_h]
  exact extract_base_digit cellBase_pos h (fun _ ↦ hg _ _ _ _) k

private lemma extractRow_eq_sum (r : ℕ) :
    extractRow r =
      ∑ c : Fin 4, ∑ n : Fin 3, ∑ o : Fin 2, ∑ sO : Fin 2,
        sumUpTo (132 - resPenalty c n o sO) (getCell r c n o sO) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    extractRow, extract4, extract3, extract2, extractCellAt]

private lemma scanBond_spec (step : ℕ → ℕ) (prev : ℕ) (xs : List ℕ) :
    (scanBond step prev xs).length = xs.length ∧
    ∀ s : ℕ, s < xs.length →
      (scanBond step prev xs).getD s 0 =
        xs.getD s 0 + step (if s = 0 then prev else (scanBond step prev xs).getD (s - 1) 0) := by
  induction xs generalizing prev with
  | nil => simp [scanBond]
  | cons x rest ih =>
    have ih' := ih (x + step prev)
    refine ⟨by simp [scanBond, ih'.1], fun s hs ↦ ?_⟩
    cases s with
    | zero => simp [scanBond]
    | succ m =>
      simp only [scanBond, List.getD_cons_succ, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, List.length_cons, Nat.add_lt_add_iff_right] at hs ⊢
      have hm := ih'.2 m hs
      cases m with
      | zero => simp only [↓reduceIte, List.getD_cons_zero] at hm ⊢; exact hm
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_cons_succ] at hm ⊢
        exact hm

private lemma applyBond_spec (step : ℕ → ℕ) (xs : List ℕ) (hne : xs ≠ []) :
    (applyBond step xs).length = xs.length ∧
    (applyBond step xs).getD 0 0 = xs.getD 0 0 ∧
    ∀ s : ℕ, s + 1 < xs.length →
      (applyBond step xs).getD (s + 1) 0 =
        xs.getD (s + 1) 0 + step ((applyBond step xs).getD s 0) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons r0 rest =>
    have haux := scanBond_spec step r0 rest
    refine ⟨by simp [applyBond, haux.1], by simp [applyBond], fun s hs ↦ ?_⟩
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hs
    simp only [applyBond, List.getD_cons_succ]
    have hs' := haux.2 s hs
    cases s with
    | zero => simp only [↓reduceIte, List.getD_cons_zero] at hs' ⊢; exact hs'
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_cons_succ] at hs' ⊢
      exact hs'

private lemma addBond_spec (Δc : Fin 4) (Δn : Fin 3) (Δo Δs : Fin 2) (Δw : ℤ)
    (xs : List ℕ) (hne : xs ≠ []) :
    (addBond Δc Δn Δo Δs Δw xs).length = xs.length ∧
    (addBond Δc Δn Δo Δs Δw xs).getD 0 0 = xs.getD 0 0 ∧
    ∀ s : ℕ, s + 1 < xs.length →
      (addBond Δc Δn Δo Δs Δw xs).getD (s + 1) 0 =
        xs.getD (s + 1) 0 + stepRow Δc Δn Δo Δs Δw ((addBond Δc Δn Δo Δs Δw xs).getD s 0) :=
  applyBond_spec (stepRow Δc Δn Δo Δs Δw) xs hne

/-! ### Section 3: Exact Prefix Composition Buckets and Recurrence Soundness -/

private def prefixDeg (k : ℕ) (hk : k ≤ 19) (t : Fin 5) (α : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, molecularDemandRows t (Fin.castLE hk i) * α i

private def prefixWeight12 (k : ℕ) (hk : k ≤ 19) (α : Fin k → ℕ) : ℤ :=
  ∑ i : Fin k, weight12 (Fin.castLE hk i) * (α i : ℤ)

private lemma prefixDeg_snoc_zero {k : ℕ} (hk : k + 1 ≤ 19) (t : Fin 5) (α : Fin k → ℕ) :
    prefixDeg (k + 1) hk t (Fin.snoc α 0) = prefixDeg k (Nat.le_of_succ_le hk) t α := by
  rw [prefixDeg, Fin.sum_univ_castSucc, Fin.snoc_last, mul_zero, add_zero, prefixDeg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.snoc_castSucc, Fin.castLE_castSucc]

private lemma prefixWeight12_snoc_zero {k : ℕ} (hk : k + 1 ≤ 19) (α : Fin k → ℕ) :
    prefixWeight12 (k + 1) hk (Fin.snoc α 0) = prefixWeight12 k (Nat.le_of_succ_le hk) α := by
  rw [prefixWeight12, Fin.sum_univ_castSucc, Fin.snoc_last, Nat.cast_zero, mul_zero, add_zero,
    prefixWeight12]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.snoc_castSucc, Fin.castLE_castSucc]

private lemma prefixDeg_add_last {k : ℕ} (hk : k + 1 ≤ 19) (t : Fin 5) (α : Fin (k + 1) → ℕ) :
    prefixDeg (k + 1) hk t (fun i ↦ if i = Fin.last k then α i + 1 else α i) =
      prefixDeg (k + 1) hk t α + molecularDemandRows t ⟨k, hk⟩ := by
  simp only [prefixDeg, Fin.sum_univ_castSucc]
  have hcast : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := Fin.ext rfl
  have hsum : (∑ i : Fin k, molecularDemandRows t (Fin.castLE hk i.castSucc) *
      (if i.castSucc = Fin.last k then α i.castSucc + 1 else α i.castSucc)) =
      ∑ i : Fin k, molecularDemandRows t (Fin.castLE hk i.castSucc) * α i.castSucc :=
    Finset.sum_congr rfl fun i _ ↦ by simp [(Fin.castSucc_lt_last i).ne]
  simp only [hsum, ↓reduceIte, hcast, mul_add, mul_one]; ring

private lemma prefixWeight12_add_last {k : ℕ} (hk : k + 1 ≤ 19) (α : Fin (k + 1) → ℕ) :
    prefixWeight12 (k + 1) hk (fun i ↦ if i = Fin.last k then α i + 1 else α i) =
      prefixWeight12 (k + 1) hk α + weight12 ⟨k, hk⟩ := by
  simp only [prefixWeight12, Fin.sum_univ_castSucc]
  have hcast : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := Fin.ext rfl
  have hsum : (∑ i : Fin k, weight12 (Fin.castLE hk i.castSucc) *
      ((if i.castSucc = Fin.last k then α i.castSucc + 1 else α i.castSucc : ℕ) : ℤ)) =
      ∑ i : Fin k, weight12 (Fin.castLE hk i.castSucc) * (α i.castSucc : ℤ) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [(Fin.castSucc_lt_last i).ne]
  simp only [hsum, ↓reduceIte, hcast, Nat.cast_add, Nat.cast_one, mul_add, mul_one]; ring

private lemma neg_six_mul_sum_le_prefixWeight12 {k : ℕ} (hk : k ≤ 19) (α : Fin k → ℕ) :
    (-6 : ℤ) * (∑ i : Fin k, (α i : ℤ)) ≤ prefixWeight12 k hk α := by
  rw [prefixWeight12, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (neg_six_le_weight12 (Fin.castLE hk i)) (Nat.cast_nonneg _)

private lemma prefixWeight12_nonpos_of_le_ten {k : ℕ} (hk : k ≤ 10) (hk19 : k ≤ 19)
    (α : Fin k → ℕ) : prefixWeight12 k hk19 α ≤ 0 :=
  Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg
    (weight12_nonpos_of_lt_ten (Nat.lt_of_lt_of_le i.isLt hk)) (Nat.cast_nonneg _)

private noncomputable def exactBucketCount (k : ℕ) (hk : k ≤ 19) (s : ℕ)
    (c : Fin 4) (n : Fin 3) (o sO : Fin 2) (ℓ : Fin 133) : ℕ := by
  classical
  exact ((compSlice k s).filter fun α : Fin k → ℕ ↦
    prefixDeg k hk 0 α % 4 = c.1 ∧ prefixDeg k hk 1 α % 3 = n.1 ∧
    prefixDeg k hk 2 α % 2 = o.1 ∧ prefixDeg k hk 3 α % 2 = sO.1 ∧
    prefixWeight12 k hk α + 120 = (ℓ.1 : ℤ)).card

private lemma multichoose_lt_polyBase (k : ℕ) (hk : k ≤ 19) (s : ℕ) (hs : s ≤ 20) :
    Nat.multichoose k s < polyBase := by
  cases k with
  | zero =>
    cases s with
    | zero => simp [polyBase]
    | succ _ => simp [polyBase_pos]
  | succ k' =>
    calc
      Nat.multichoose (k' + 1) s
        = (k' + s).choose s := by rw [Nat.multichoose_eq]; congr 1; omega
      _ = (k' + s).choose k' := Nat.choose_symm_add.symm
      _ ≤ (k' + 20).choose k' := Nat.choose_le_choose k' (by omega)
      _ = (k' + 20).choose 20 := Nat.choose_symm_add
      _ ≤ (18 + 20).choose 20 := Nat.choose_le_choose 20 (by omega)
      _ < polyBase := by
        rw [← Nat.choose_symm_add, Nat.choose_eq_descFactorial_div_factorial]; decide

private lemma sum_exactBucketCount_le_card (k : ℕ) (hk : k ≤ 19) (s : ℕ) (c : Fin 4) (n : Fin 3)
    (o sO : Fin 2) :
    ∑ ℓ : Fin 133, exactBucketCount k hk s c n o sO ℓ ≤ (compSlice k s).card := by
  classical
  let P : Fin 133 → (Fin k → ℕ) → Prop := fun ℓ α ↦
    prefixDeg k hk 0 α % 4 = c.1 ∧ prefixDeg k hk 1 α % 3 = n.1 ∧
    prefixDeg k hk 2 α % 2 = o.1 ∧ prefixDeg k hk 3 α % 2 = sO.1 ∧
    prefixWeight12 k hk α + 120 = (ℓ.1 : ℤ)
  have hdisj : ∀ ℓ₁ ∈ (Finset.univ : Finset (Fin 133)),
      ∀ ℓ₂ ∈ (Finset.univ : Finset (Fin 133)), ℓ₁ ≠ ℓ₂ →
        Disjoint ((compSlice k s).filter (P ℓ₁)) ((compSlice k s).filter (P ℓ₂)) := by
    intro ℓ₁ _ ℓ₂ _ hne
    rw [Finset.disjoint_left]; intro α h1 h2
    have h1w := (Finset.mem_filter.mp h1).2.2.2.2.2
    have h2w := (Finset.mem_filter.mp h2).2.2.2.2.2
    exact hne (Fin.ext (by omega))
  have hunion : (Finset.univ : Finset (Fin 133)).biUnion
      (fun ℓ ↦ (compSlice k s).filter (P ℓ)) ⊆ compSlice k s := by
    intro α hα; rw [Finset.mem_biUnion] at hα
    rcases hα with ⟨_, _, hmem⟩; exact (Finset.mem_filter.mp hmem).1
  have hsum : ∑ ℓ : Fin 133, exactBucketCount k hk s c n o sO ℓ =
      ((Finset.univ : Finset (Fin 133)).biUnion (fun ℓ ↦ (compSlice k s).filter (P ℓ))).card := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by simp [exactBucketCount, P]
  exact hsum ▸ Finset.card_le_card hunion

private lemma sum_exactBucketCount_lt (k : ℕ) (hk : k ≤ 19) (s : ℕ) (hs : s ≤ 20)
    (c : Fin 4) (n : Fin 3) (o sO : Fin 2) :
    ∑ ℓ : Fin 133, exactBucketCount k hk s c n o sO ℓ < polyBase :=
  (sum_exactBucketCount_le_card k hk s c n o sO).trans_lt
    (by rw [card_compSlice_eq_multichoose]; exact multichoose_lt_polyBase k hk s hs)

private lemma exactBucketCount_lt (k : ℕ) (hk : k ≤ 19) (s : ℕ) (hs : s ≤ 20)
    (c : Fin 4) (n : Fin 3) (o sO : Fin 2) (ℓ : Fin 133) :
    exactBucketCount k hk s c n o sO ℓ < polyBase :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)).trans_lt
    (sum_exactBucketCount_lt k hk s hs c n o sO)

private lemma exactBucketCount_zero_of_s0 (k : ℕ) (hk : k ≤ 19)
    (c : Fin 4) (n : Fin 3) (o sO : Fin 2) (ℓ : Fin 133) :
    exactBucketCount k hk 0 c n o sO ℓ =
      if c = 0 ∧ n = 0 ∧ o = 0 ∧ sO = 0 ∧ ℓ.1 = 120 then 1 else 0 := by
  classical
  have hcomp : compSlice k 0 = {0} := by
    ext α; simp only [mem_compSlice, Finset.mem_singleton, Finset.sum_eq_zero_iff, Finset.mem_univ,
      true_implies]
    exact ⟨funext, fun h i ↦ by simp [h]⟩
  have h0 : prefixDeg k hk 0 (0 : Fin k → ℕ) = 0 ∧ prefixDeg k hk 1 (0 : Fin k → ℕ) = 0 ∧
      prefixDeg k hk 2 (0 : Fin k → ℕ) = 0 ∧ prefixDeg k hk 3 (0 : Fin k → ℕ) = 0 ∧
      prefixWeight12 k hk (0 : Fin k → ℕ) = 0 := by simp [prefixDeg, prefixWeight12]
  have hiff : (prefixDeg k hk 0 0 % 4 = c.1 ∧ prefixDeg k hk 1 0 % 3 = n.1 ∧
      prefixDeg k hk 2 0 % 2 = o.1 ∧ prefixDeg k hk 3 0 % 2 = sO.1 ∧
      prefixWeight12 k hk 0 + 120 = (ℓ.1 : ℤ)) ↔
      (c = 0 ∧ n = 0 ∧ o = 0 ∧ sO = 0 ∧ ℓ.1 = 120) := by
    simp only [h0, Nat.zero_mod, zero_add]
    exact ⟨fun ⟨hc, hn, ho, hsO, hℓ⟩ ↦ ⟨Fin.ext hc.symm, Fin.ext hn.symm, Fin.ext ho.symm,
      Fin.ext hsO.symm, (Int.ofNat.inj hℓ).symm⟩,
      fun ⟨hc, hn, ho, hsO, hℓ⟩ ↦ by subst hc hn ho hsO; simp [hℓ]⟩
  simp only [exactBucketCount, hcomp, Finset.filter_singleton, hiff]
  split_ifs <;> simp

private lemma exactBucketCount_k0 (hk : 0 ≤ 19) (s : ℕ) (c : Fin 4) (n : Fin 3) (o sO : Fin 2)
    (ℓ : Fin 133) :
    exactBucketCount 0 hk s c n o sO ℓ =
      if s = 0 ∧ c = 0 ∧ n = 0 ∧ o = 0 ∧ sO = 0 ∧ ℓ.1 = 120 then 1 else 0 := by
  cases s with
  | zero => simp [exactBucketCount_zero_of_s0]
  | succ m =>
    have hempty : compSlice 0 (m + 1) = ∅ := by ext α; simp [mem_compSlice]
    simp [exactBucketCount, hempty]

private lemma exactBucketCount_succ_step (k : ℕ) (hk : k + 1 ≤ 19) (s : ℕ) (_hs : s + 1 ≤ 20)
    (c : Fin 4) (n : Fin 3) (o sO : Fin 2) (ℓ : Fin 133) :
    let i : Fin 19 := ⟨k, hk⟩
    let Δc : Fin 4 := ⟨molecularDemandRows 0 i % 4, Nat.mod_lt _ (by decide)⟩
    let Δn : Fin 3 := ⟨molecularDemandRows 1 i % 3, Nat.mod_lt _ (by decide)⟩
    let Δo : Fin 2 := ⟨molecularDemandRows 2 i % 2, Nat.mod_lt _ (by decide)⟩
    let Δs : Fin 2 := ⟨molecularDemandRows 3 i % 2, Nat.mod_lt _ (by decide)⟩
    let w := weight12 i
    exactBucketCount (k + 1) hk (s + 1) c n o sO ℓ =
      exactBucketCount k (Nat.le_of_succ_le hk) (s + 1) c n o sO ℓ +
        if w < 0 then
          if h : ℓ.1 + w.natAbs < 133 then
            exactBucketCount (k + 1) hk s (c - Δc) (n - Δn) (o - Δo) (sO - Δs)
              ⟨ℓ.1 + w.natAbs, h⟩
          else 0
        else if w = 0 then
          exactBucketCount (k + 1) hk s (c - Δc) (n - Δn) (o - Δo) (sO - Δs) ℓ
        else
          if h : w.toNat ≤ ℓ.1 then
            exactBucketCount (k + 1) hk s (c - Δc) (n - Δn) (o - Δo) (sO - Δs)
              ⟨ℓ.1 - w.toNat, by omega⟩
          else 0 := by
  classical
  dsimp only
  let hk' : k ≤ 19 := Nat.le_of_succ_le hk
  let Δc : Fin 4 := ⟨molecularDemandRows 0 ⟨k, hk⟩ % 4, Nat.mod_lt _ (by decide)⟩
  let Δn : Fin 3 := ⟨molecularDemandRows 1 ⟨k, hk⟩ % 3, Nat.mod_lt _ (by decide)⟩
  let Δo : Fin 2 := ⟨molecularDemandRows 2 ⟨k, hk⟩ % 2, Nat.mod_lt _ (by decide)⟩
  let Δs : Fin 2 := ⟨molecularDemandRows 3 ⟨k, hk⟩ % 2, Nat.mod_lt _ (by decide)⟩
  let P : (Fin (k + 1) → ℕ) → Prop := fun α ↦
    prefixDeg (k + 1) hk 0 α % 4 = c.1 ∧ prefixDeg (k + 1) hk 1 α % 3 = n.1 ∧
    prefixDeg (k + 1) hk 2 α % 2 = o.1 ∧ prefixDeg (k + 1) hk 3 α % 2 = sO.1 ∧
    prefixWeight12 (k + 1) hk α + 120 = (ℓ.1 : ℤ)
  let A := (compSlice (k + 1) (s + 1)).filter P
  have hsplit : A.card =
      (A.filter fun α ↦ α (Fin.last k) = 0).card +
      (A.filter fun α ↦ α (Fin.last k) ≠ 0).card :=
    (Finset.card_filter_add_card_filter_not (fun α : Fin (k + 1) → ℕ ↦ α (Fin.last k) = 0)).symm
  have hA0 : (A.filter fun α ↦ α (Fin.last k) = 0).card =
      exactBucketCount k hk' (s + 1) c n o sO ℓ := by
    refine Finset.card_bij (fun α _ ↦ Fin.init α) ?_ ?_ ?_
    · intro α hα; simp only [A, Finset.mem_filter, mem_compSlice] at hα
      have hsnoc : α = Fin.snoc (Fin.init α) 0 := by
        simpa [hα.2] using (Fin.snoc_init_self α).symm
      have hsum : ∑ j : Fin k, Fin.init α j = s + 1 := by
        have hs' := hα.1.1; rw [Fin.sum_univ_castSucc, hα.2, add_zero] at hs'; exact hs'
      have hP := hα.1.2; rw [hsnoc] at hP
      simp only [P, prefixDeg_snoc_zero, prefixWeight12_snoc_zero] at hP
      exact Finset.mem_filter.mpr ⟨mem_compSlice.mpr hsum, hP⟩
    · intro α₁ hα₁ α₂ hα₂ heq
      have h1 := (Finset.mem_filter.mp hα₁).2; have h2 := (Finset.mem_filter.mp hα₂).2
      rw [← Fin.snoc_init_self α₁, ← Fin.snoc_init_self α₂, h1, h2, heq]
    · intro β hβ; simp only [Finset.mem_filter, mem_compSlice] at hβ
      refine ⟨Fin.snoc β 0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_compSlice.mpr ?_,
        ?_⟩, Fin.snoc_last _ _⟩, Fin.init_snoc _ _⟩
      · rw [Fin.sum_univ_castSucc, Fin.snoc_last, add_zero]
        simpa [Fin.snoc_castSucc] using hβ.1
      · simpa only [P, prefixDeg_snoc_zero, prefixWeight12_snoc_zero] using hβ.2
  have hres_iff : ∀ {a d b : ℕ} [NeZero b] (r : Fin b),
      (a + d) % b = r.1 ↔ a % b = (r - ⟨d % b, Nat.mod_lt d (NeZero.pos b)⟩).1 := by
    intro a d b _ r
    have hfin : (⟨(a + d) % b, Nat.mod_lt _ (NeZero.pos b)⟩ : Fin b) =
        ⟨a % b, Nat.mod_lt _ (NeZero.pos b)⟩ + ⟨d % b, Nat.mod_lt _ (NeZero.pos b)⟩ :=
      Fin.ext (by simp [Fin.val_add, Nat.add_mod])
    rw [← Fin.ext_iff (a := ⟨(a + d) % b, Nat.mod_lt _ (NeZero.pos b)⟩) (b := r), hfin,
      ← eq_sub_iff_add_eq, Fin.ext_iff]
  let Pshift : (Fin (k + 1) → ℕ) → Prop := fun β ↦
    prefixDeg (k + 1) hk 0 β % 4 = (c - Δc).1 ∧ prefixDeg (k + 1) hk 1 β % 3 = (n - Δn).1 ∧
    prefixDeg (k + 1) hk 2 β % 2 = (o - Δo).1 ∧ prefixDeg (k + 1) hk 3 β % 2 = (sO - Δs).1 ∧
    prefixWeight12 (k + 1) hk β + 120 + weight12 ⟨k, hk⟩ = (ℓ.1 : ℤ)
  have hApos : (A.filter fun α ↦ α (Fin.last k) ≠ 0).card =
      ((compSlice (k + 1) s).filter Pshift).card := by
    refine Finset.card_bij (fun α _ j ↦ if j = Fin.last k then α j - 1 else α j) ?_ ?_ ?_
    · intro α hα; simp only [A, Finset.mem_filter, mem_compSlice] at hα
      have hpos : 0 < α (Fin.last k) := Nat.pos_of_ne_zero hα.2
      have hα_eq : α = fun j ↦
          if j = Fin.last k then (if j = Fin.last k then α j - 1 else α j) + 1
          else (if j = Fin.last k then α j - 1 else α j) := by
        ext j; split_ifs with hj
        · subst hj; omega
        · rfl
      have hsum : ∑ j : Fin (k + 1), (if j = Fin.last k then α j - 1 else α j) = s := by
        have hs' := hα.1.1; rw [Fin.sum_univ_castSucc] at hs' ⊢
        have hcast : (∑ j : Fin k, if j.castSucc = Fin.last k then α j.castSucc - 1
            else α j.castSucc) = ∑ j : Fin k, α j.castSucc :=
          Finset.sum_congr rfl fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
            absurd h (Fin.castSucc_lt_last j).ne
        simp only [hcast, ↓reduceIte]; omega
      have hP : P α := hα.1.2; rw [hα_eq] at hP
      simp only [P, prefixDeg_add_last, prefixWeight12_add_last] at hP
      exact Finset.mem_filter.mpr ⟨mem_compSlice.mpr hsum, (hres_iff c).mp hP.1,
        (hres_iff n).mp hP.2.1, (hres_iff o).mp hP.2.2.1, (hres_iff sO).mp hP.2.2.2.1,
        by rw [add_right_comm]; exact hP.2.2.2.2⟩
    · intro α₁ hα₁ α₂ hα₂ heq
      have h1 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hα₁).2
      have h2 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hα₂).2
      ext j; have hj := congrFun heq j
      by_cases hjk : j = Fin.last k
      · subst hjk; simp only [↓reduceIte] at hj; omega
      · simpa [hjk] using hj
    · intro β hβ; simp only [Finset.mem_filter, mem_compSlice] at hβ
      let α : Fin (k + 1) → ℕ := fun j ↦ if j = Fin.last k then β j + 1 else β j
      refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_compSlice.mpr ?_, ?_⟩,
        by simp [α]⟩, funext fun j ↦ by by_cases hj : j = Fin.last k <;> simp [α, hj]⟩
      · rw [Fin.sum_univ_castSucc]
        have hcast : ∑ j : Fin k, α j.castSucc = ∑ j : Fin k, β j.castSucc :=
          Finset.sum_congr rfl fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
            absurd h (Fin.castSucc_lt_last j).ne
        have hs' := hβ.1; rw [Fin.sum_univ_castSucc] at hs'
        simp only [hcast, α, ↓reduceIte]; omega
      · simp only [P, α, prefixDeg_add_last, prefixWeight12_add_last]
        exact ⟨(hres_iff c).mpr hβ.2.1, (hres_iff n).mpr hβ.2.2.1, (hres_iff o).mpr hβ.2.2.2.1,
          (hres_iff sO).mpr hβ.2.2.2.2.1, by rw [add_right_comm]; exact hβ.2.2.2.2.2⟩
  dsimp only [exactBucketCount] at hsplit ⊢
  change A.card = _; rw [hsplit, hA0, hApos]; congr 1
  by_cases hw_neg : weight12 ⟨k, hk⟩ < 0
  · simp only [hw_neg, ↓reduceIte]
    have hk10 : k + 1 ≤ 10 := by
      by_contra hgt; push Not at hgt
      have := weight12_pos_of_ten_le (i := ⟨k, hk⟩) (by dsimp; omega); omega
    by_cases hlt : ℓ.1 + (weight12 ⟨k, hk⟩).natAbs < 133
    · simp only [hlt, ↓reduceDIte]
      refine congrArg Finset.card (Finset.filter_congr fun β _ ↦ ?_)
      dsimp only [Pshift]
      have hiff : prefixWeight12 (k + 1) hk β + 120 + weight12 ⟨k, hk⟩ = (ℓ.1 : ℤ) ↔
          prefixWeight12 (k + 1) hk β + 120 = ((ℓ.1 + (weight12 ⟨k, hk⟩).natAbs : ℕ) : ℤ) := by
        rw [Nat.cast_add]; omega
      rw [hiff]
    · simp only [hlt, ↓reduceDIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff, mem_compSlice]
      intro β _ hP
      have hnp := prefixWeight12_nonpos_of_le_ten hk10 hk β
      have h6 := neg_six_le_weight12 ⟨k, hk⟩
      have heq := hP.2.2.2.2; omega
  · simp only [hw_neg, ↓reduceIte]
    by_cases hw_zero : weight12 ⟨k, hk⟩ = 0
    · simp only [hw_zero, ↓reduceIte]
      refine congrArg Finset.card (Finset.filter_congr fun β _ ↦ ?_)
      dsimp only [Pshift]; rw [hw_zero, add_zero]
    · simp only [hw_zero, ↓reduceIte]
      have hw_nat : (weight12 ⟨k, hk⟩ : ℤ) = ((weight12 ⟨k, hk⟩).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega)).symm
      by_cases hle : (weight12 ⟨k, hk⟩).toNat ≤ ℓ.1
      · simp only [hle, ↓reduceDIte]
        refine congrArg Finset.card (Finset.filter_congr fun β _ ↦ ?_)
        dsimp only [Pshift]; rw [Int.ofNat_sub hle, hw_nat]
        exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          and_congr_right fun _ ↦ by omega
      · simp only [hle, ↓reduceDIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
          mem_compSlice]
        intro β hβ hP
        have hbd := neg_six_mul_sum_le_prefixWeight12 hk β
        have hsumβ : ∑ j : Fin (k + 1), (β j : ℤ) = (s : ℤ) := by exact_mod_cast hβ
        rw [hsumβ] at hbd
        have heq := hP.2.2.2.2; omega

private lemma stepRow_eq (Δc : Fin 4) (Δn : Fin 3) (Δo Δs : Fin 2) (w : ℤ) (prev : ℕ) :
    stepRow Δc Δn Δo Δs w prev =
      packCells fun c n o sO ↦
        shiftPoly w (getCell prev (c - Δc) (n - Δn) (o - Δo) (sO - Δs)) := rfl

private theorem runDPPrefix_spec (k : ℕ) (hk : k ≤ 19) :
    (runDPPrefix k).length = 21 ∧
    ∀ (s : ℕ), s < 21 →
      (runDPPrefix k).getD s 0 =
        packCells fun c n o sO ↦ encodePoly (exactBucketCount k hk s c n o sO) := by
  induction k with
  | zero =>
    have h0 : runDPPrefix 0 = unitRow :: List.replicate 20 0 := rfl
    refine ⟨by rw [h0, List.length_cons, List.length_replicate], fun s hs ↦ ?_⟩
    cases s with
    | zero =>
      rw [h0, List.getD_cons_zero, ← packCells_unit]
      refine congrArg packCells ?_
      ext c n o sO
      by_cases hc : c = 0 ∧ n = 0 ∧ o = 0 ∧ sO = 0
      · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [← encodePoly_unit120]
        refine congrArg encodePoly ?_
        ext ℓ; simp [exactBucketCount_k0 hk]
      · simp only [hc, ↓reduceIte]
        refine encodePoly_zero.symm.trans (congrArg encodePoly ?_)
        ext ℓ
        simp only [exactBucketCount_k0 hk]
        split_ifs with h <;> simp_all
    | succ m =>
      have hm20 : m < 20 := by omega
      have hget : (runDPPrefix 0).getD (m + 1) 0 = 0 := by
        rw [h0, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp [hm20]
      refine hget.trans (packCells_zero.symm.trans (congrArg packCells ?_))
      ext c n o sO
      refine encodePoly_zero.symm.trans (congrArg encodePoly ?_)
      ext ℓ; simp [exactBucketCount_k0 hk]
  | succ k ih =>
    have hk' : k ≤ 19 := Nat.le_of_succ_le hk
    have hk19 : k < 19 := hk
    have ihk := ih hk'
    have hne : runDPPrefix k ≠ [] := by intro h; rw [h] at ihk; simp at ihk
    let i : Fin 19 := ⟨k, hk19⟩
    let Δc : Fin 4 := ⟨molecularDemandRows 0 i % 4, Nat.mod_lt _ (by decide)⟩
    let Δn : Fin 3 := ⟨molecularDemandRows 1 i % 3, Nat.mod_lt _ (by decide)⟩
    let Δo : Fin 2 := ⟨molecularDemandRows 2 i % 2, Nat.mod_lt _ (by decide)⟩
    let Δs : Fin 2 := ⟨molecularDemandRows 3 i % 2, Nat.mod_lt _ (by decide)⟩
    have hdp_eq : runDPPrefix (k + 1) =
        addBond Δc Δn Δo Δs (weight12 i) (runDPPrefix k) := by
      dsimp only [runDPPrefix]
      split_ifs
      rfl
    have hadd := addBond_spec Δc Δn Δo Δs (weight12 i) (runDPPrefix k) hne
    rw [← hdp_eq] at hadd
    refine ⟨hadd.1.trans ihk.1, fun s hs21 ↦ ?_⟩
    induction s with
    | zero =>
      rw [hadd.2.1, ihk.2 0 (by omega)]
      refine congrArg packCells ?_
      ext c n o sO
      refine congrArg encodePoly ?_
      ext ℓ
      simp only [exactBucketCount_zero_of_s0]
    | succ m ih_s =>
      have hm_len : m + 1 < (runDPPrefix k).length := by omega
      have hs20 : m + 1 ≤ 20 := by omega
      rw [hadd.2.2 m hm_len, ihk.2 (m + 1) hs21, ih_s (by omega), stepRow_eq, packCells_add]
      refine congrArg packCells ?_
      ext c n o sO
      have hcell_lt : ∀ c' n' o' sO',
          encodePoly (exactBucketCount (k + 1) hk m c' n' o' sO') < cellBase :=
        fun c' n' o' sO' ↦
          encodePoly_lt_cellBase _ (exactBucketCount_lt (k + 1) hk m (by omega) c' n' o' sO')
      rw [getCell_packCells _ hcell_lt]
      have hlt :=
        exactBucketCount_lt (k + 1) hk m (by omega) (c - Δc) (n - Δn) (o - Δo) (sO - Δs)
      have hshift :
          shiftPoly (weight12 i)
            (encodePoly (exactBucketCount (k + 1) hk m (c - Δc) (n - Δn) (o - Δo) (sO - Δs))) =
          encodePoly (fun ℓ ↦
            if weight12 i < 0 then
              if h : ℓ.1 + (weight12 i).natAbs < 133 then
                exactBucketCount (k + 1) hk m (c - Δc) (n - Δn) (o - Δo) (sO - Δs)
                  ⟨ℓ.1 + (weight12 i).natAbs, h⟩
              else 0
            else if weight12 i = 0 then
              exactBucketCount (k + 1) hk m (c - Δc) (n - Δn) (o - Δo) (sO - Δs) ℓ
            else
              if h : (weight12 i).toNat ≤ ℓ.1 then
                exactBucketCount (k + 1) hk m (c - Δc) (n - Δn) (o - Δo) (sO - Δs)
                  ⟨ℓ.1 - (weight12 i).toNat, by omega⟩
              else 0) := by
        dsimp only [shiftPoly]; split_ifs
        · exact encodePoly_shiftRight _ hlt _
        · rfl
        · exact encodePoly_shiftLeft_and _ hlt _
      rw [hshift, encodePoly_add]
      refine congrArg encodePoly ?_
      ext ℓ
      exact (exactBucketCount_succ_step k hk19 m hs20 c n o sO ℓ).symm

private theorem feasibleCount_eq_extractRow (s : ℕ) (hs : s ≤ 20) :
    feasibleCount molecularSchema s = extractRow ((runDPPrefix 19).getD s 0) := by
  classical
  have hspec := runDPPrefix_spec 19 le_rfl
  rw [extractRow_eq_sum]
  have hcell_lt : ∀ c n o sO,
      encodePoly (exactBucketCount 19 le_rfl s c n o sO) < cellBase :=
    fun c n o sO ↦ encodePoly_lt_cellBase _ (exactBucketCount_lt 19 le_rfl s hs c n o sO)
  have hrow : ∀ c n o sO,
      sumUpTo (132 - resPenalty c n o sO) (getCell ((runDPPrefix 19).getD s 0) c n o sO) =
      ∑ ℓ : Fin 133 with ℓ.1 ≤ 132 - resPenalty c n o sO,
        exactBucketCount 19 le_rfl s c n o sO ℓ := fun c n o sO ↦ by
    rw [hspec.2 s (by omega), getCell_packCells _ hcell_lt]
    exact sumUpTo_encodePoly _ (sum_exactBucketCount_lt 19 le_rfl s hs c n o sO) _
  simp_rw [hrow]
  let Key := Fin 4 × Fin 3 × Fin 2 × Fin 2 × Fin 133
  let T : Finset Key :=
    Finset.univ.filter fun x : Key ↦ x.2.2.2.2.1 ≤ 132 - resPenalty x.1 x.2.1 x.2.2.1 x.2.2.2.1
  let bucket : Key → Finset (Fin 19 → ℕ) := fun x ↦
    (compSlice 19 s).filter fun α : Fin 19 → ℕ ↦
      prefixDeg 19 le_rfl 0 α % 4 = x.1.1 ∧ prefixDeg 19 le_rfl 1 α % 3 = x.2.1.1 ∧
      prefixDeg 19 le_rfl 2 α % 2 = x.2.2.1.1 ∧ prefixDeg 19 le_rfl 3 α % 2 = x.2.2.2.1.1 ∧
      prefixWeight12 19 le_rfl α + 120 = (x.2.2.2.2.1 : ℤ)
  have hdisj : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Disjoint (bucket x) (bucket y) := by
    intro x _ y _ hxy; rw [Finset.disjoint_left]; intro α hx hy
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hy).2
    exact hxy (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega))
      (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))))
  have hunion : T.biUnion bucket =
      (compSlice 19 s).filter fun α : Fin 19 → ℕ ↦ IsValenceFeasible molecularSchema α := by
    ext α
    simp only [Finset.mem_biUnion, Finset.mem_filter, T, bucket, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hxT, hcomp, hx⟩
      refine ⟨hcomp, (isValenceFeasible_molecularSchema_iff α).mpr ?_⟩
      rw [show (⟨degreeDemand molecularSchema α 0 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
            x.1 from Fin.ext hx.1,
          show (⟨degreeDemand molecularSchema α 1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) =
            x.2.1 from Fin.ext hx.2.1,
          show (⟨degreeDemand molecularSchema α 2 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
            x.2.2.1 from Fin.ext hx.2.2.1,
          show (⟨degreeDemand molecularSchema α 3 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
            x.2.2.2.1 from Fin.ext hx.2.2.2.1]
      have hpen := resPenalty_le_29 x.1 x.2.1 x.2.2.1 x.2.2.2.1
      have hw : ∑ i : Fin 19, weight12 i * (α i : ℤ) = prefixWeight12 19 le_rfl α := rfl
      rw [hw]; omega
    · rintro ⟨hcomp, hfeas⟩
      have hmod := (isValenceFeasible_molecularSchema_iff α).mp hfeas
      have hbd := neg_six_mul_sum_le_prefixWeight12 le_rfl α
      have hsumα : ∑ i : Fin 19, (α i : ℤ) = (s : ℤ) := by exact_mod_cast (mem_compSlice.mp hcomp)
      rw [hsumα] at hbd
      have h120 : 0 ≤ prefixWeight12 19 le_rfl α + 120 := by omega
      have hmod' : (resPenalty
          ⟨degreeDemand molecularSchema α 0 % 4, Nat.mod_lt _ (by decide)⟩
          ⟨degreeDemand molecularSchema α 1 % 3, Nat.mod_lt _ (by decide)⟩
          ⟨degreeDemand molecularSchema α 2 % 2, Nat.mod_lt _ (by decide)⟩
          ⟨degreeDemand molecularSchema α 3 % 2, Nat.mod_lt _ (by decide)⟩ : ℤ) +
          prefixWeight12 19 le_rfl α ≤ 12 := hmod
      have hx_lt : (prefixWeight12 19 le_rfl α + 120).toNat < 133 := by omega
      have hx_le : (prefixWeight12 19 le_rfl α + 120).toNat ≤ 132 -
          resPenalty
            ⟨degreeDemand molecularSchema α 0 % 4, Nat.mod_lt _ (by decide)⟩
            ⟨degreeDemand molecularSchema α 1 % 3, Nat.mod_lt _ (by decide)⟩
            ⟨degreeDemand molecularSchema α 2 % 2, Nat.mod_lt _ (by decide)⟩
            ⟨degreeDemand molecularSchema α 3 % 2, Nat.mod_lt _ (by decide)⟩ := by omega
      let x : Key :=
        (⟨degreeDemand molecularSchema α 0 % 4, Nat.mod_lt _ (by decide)⟩,
         ⟨degreeDemand molecularSchema α 1 % 3, Nat.mod_lt _ (by decide)⟩,
         ⟨degreeDemand molecularSchema α 2 % 2, Nat.mod_lt _ (by decide)⟩,
         ⟨degreeDemand molecularSchema α 3 % 2, Nat.mod_lt _ (by decide)⟩,
         ⟨(prefixWeight12 19 le_rfl α + 120).toNat, hx_lt⟩)
      exact ⟨x, hx_le, hcomp, rfl, rfl, rfl, rfl, (Int.toNat_of_nonneg h120).symm⟩
  have hcard : ((compSlice 19 s).filter fun α : Fin 19 → ℕ ↦
      IsValenceFeasible molecularSchema α).card = ∑ x ∈ T, (bucket x).card := by
    rw [← hunion, Finset.card_biUnion hdisj]
  rw [feasibleCount_def, feasibleSlice_def, hcard]
  have hnest : (∑ x ∈ T, (bucket x).card) =
      ∑ c : Fin 4, ∑ n : Fin 3, ∑ o : Fin 2, ∑ sO : Fin 2,
        ∑ ℓ : Fin 133 with ℓ.1 ≤ 132 - resPenalty c n o sO,
          exactBucketCount 19 le_rfl s c n o sO ℓ := by
    dsimp only [T]
    rw [Finset.sum_filter]; dsimp only [Key]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun sO _ ↦ ?_
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs with hle
    · exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
    · rfl
  exact hnest

end PackedDP

/-! ### Section 4: Exact Feasibility Counts, Zombie Counts, and Zombie Fraction Bounds -/

section ExactCountsAndBounds

private lemma getD_map_of_lt (f : ℕ → ℕ) (xs : List ℕ) (s : ℕ) (hlt : s < xs.length) :
    (xs.map f).getD s 0 = f (xs.getD s 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt]
  simp only [Option.map_some, Option.getD_some]

/-- Exact `feasibleCount molecularSchema s` for every `s ≤ 20`, verified via the packed DP. -/
theorem feasibleCount_molecularSchema_le_20 (s : ℕ) (hs : s ≤ 20) :
    feasibleCount molecularSchema s = table2ExactList.getD s 0 := by
  have hlen : (runDPPrefix 19).length = 21 := (runDPPrefix_spec 19 le_rfl).1
  have hlt : s < (runDPPrefix 19).length := by omega
  have hmap : table2DPCounts.getD s 0 = extractRow ((runDPPrefix 19).getD s 0) :=
    getD_map_of_lt extractRow (runDPPrefix 19) s hlt
  have hdp : table2DPCounts.getD s 0 = table2ExactList.getD s 0 :=
    congrArg (fun l : List ℕ ↦ l.getD s 0) table2DPCounts_eq
  exact (feasibleCount_eq_extractRow s hs).trans (hmap.symm.trans hdp)

private lemma table2_at (s v : ℕ) (hs : s ≤ 20) (hv : table2ExactList.getD s 0 = v) :
    feasibleCount molecularSchema s = v :=
  (feasibleCount_molecularSchema_le_20 s hs).trans hv

/-- Exact count of valence-feasible molecular compositions of size `0`: `1`. -/
theorem feasibleCount_molecularSchema_0 : feasibleCount molecularSchema 0 = 1 := by
  exact table2_at 0 1 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `1`: `19`. -/
theorem feasibleCount_molecularSchema_1 : feasibleCount molecularSchema 1 = 19 := by
  exact table2_at 1 19 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `2`: `129`. -/
theorem feasibleCount_molecularSchema_2 : feasibleCount molecularSchema 2 = 129 := by
  exact table2_at 2 129 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `3`: `711`. -/
theorem feasibleCount_molecularSchema_3 : feasibleCount molecularSchema 3 = 711 := by
  exact table2_at 3 711 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `4`: `3305`. -/
theorem feasibleCount_molecularSchema_4 : feasibleCount molecularSchema 4 = 3305 := by
  exact table2_at 4 3305 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `5`: `13292`. -/
theorem feasibleCount_molecularSchema_5 : feasibleCount molecularSchema 5 = 13292 := by
  exact table2_at 5 13292 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `6`: `47592`. -/
theorem feasibleCount_molecularSchema_6 : feasibleCount molecularSchema 6 = 47592 := by
  exact table2_at 6 47592 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `7`: `154658`. -/
theorem feasibleCount_molecularSchema_7 : feasibleCount molecularSchema 7 = 154658 := by
  exact table2_at 7 154658 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `8`: `462822`. -/
theorem feasibleCount_molecularSchema_8 : feasibleCount molecularSchema 8 = 462822 := by
  exact table2_at 8 462822 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `9`: `1290656`. -/
theorem feasibleCount_molecularSchema_9 : feasibleCount molecularSchema 9 = 1290656 := by
  exact table2_at 9 1290656 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `10`: `3384972`. -/
theorem feasibleCount_molecularSchema_10 : feasibleCount molecularSchema 10 = 3384972 := by
  exact table2_at 10 3384972 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `12`: `19922513`. -/
theorem feasibleCount_molecularSchema_12 : feasibleCount molecularSchema 12 = 19922513 := by
  exact table2_at 12 19922513 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `16`: `425357153`. -/
theorem feasibleCount_molecularSchema_16 : feasibleCount molecularSchema 16 = 425357153 := by
  exact table2_at 16 425357153 (by decide) (by decide)

/-- Exact count of valence-feasible molecular compositions of size `20`: `5669347602`. -/
theorem feasibleCount_molecularSchema_20 : feasibleCount molecularSchema 20 = 5669347602 := by
  exact table2_at 20 5669347602 (by decide) (by decide)

private lemma choose_s_add_18 (s v : ℕ)
    (hv : (s + 18).descFactorial s / s.factorial = v) :
    (s + 19 - 1).choose (19 - 1) = v := by
  have heq : s + 19 - 1 = s + 18 := by omega
  have h18 : (19 : ℕ) - 1 = 18 := rfl
  rw [heq, h18, ← Nat.choose_symm_add, Nat.choose_eq_descFactorial_div_factorial, hv]

/-- Exact zombie count at size `1`: `0` (`19 - 19`). -/
theorem zombieCount_molecularSchema_1 : zombieCount molecularSchema 1 = 0 := by
  rw [zombieCount_eq_choose_sub (by decide) molecularSchema 1, feasibleCount_molecularSchema_1,
    choose_s_add_18 1 19 (by decide)]

/-- Exact zombie count at size `2`: `61` (`190 - 129`). -/
theorem zombieCount_molecularSchema_2 : zombieCount molecularSchema 2 = 61 := by
  rw [zombieCount_eq_choose_sub (by decide) molecularSchema 2, feasibleCount_molecularSchema_2,
    choose_s_add_18 2 190 (by decide)]

/-- Exact zombie count at size `4`: `4010` (`7315 - 3305`). -/
theorem zombieCount_molecularSchema_4 : zombieCount molecularSchema 4 = 4010 := by
  rw [zombieCount_eq_choose_sub (by decide) molecularSchema 4, feasibleCount_molecularSchema_4,
    choose_s_add_18 4 7315 (by decide)]

/-- Exact zombie count at size `8`: `1099453` (`1562275 - 462822`). -/
theorem zombieCount_molecularSchema_8 : zombieCount molecularSchema 8 = 1099453 := by
  rw [zombieCount_eq_choose_sub (by decide) molecularSchema 8, feasibleCount_molecularSchema_8,
    choose_s_add_18 8 1562275 (by decide)]

/-- At size `1`, the zombie fraction is identically `0`. -/
theorem zombieFraction_molecularSchema_1 : zombieFraction molecularSchema 1 = 0 := by
  rw [zombieFraction_eq_choose (by decide) molecularSchema 1, feasibleCount_molecularSchema_1,
    choose_s_add_18 1 19 (by decide)]; norm_num

/-- Exact rational zombie fraction at size `2`: `61 / 190` (`≈ 32.1%`). -/
theorem zombieFraction_molecularSchema_2_eq :
    zombieFraction molecularSchema 2 = (61 : ℝ) / 190 := by
  rw [zombieFraction_eq_choose (by decide) molecularSchema 2, feasibleCount_molecularSchema_2,
    choose_s_add_18 2 190 (by decide)]; norm_num

/-- Two-sided interval at size `2`: `0.3210 < z(2) < 0.3211` (`≈ 32.1%`). -/
theorem zombieFraction_molecularSchema_2_bounds :
    (0.3210 : ℝ) < zombieFraction molecularSchema 2 ∧
      zombieFraction molecularSchema 2 < 0.3211 := by
  rw [zombieFraction_molecularSchema_2_eq]; constructor <;> norm_num

/-- At size `2`, the zombie fraction exceeds `0.32` (`61 / 190 ≈ 32.1%`). -/
theorem zombieFraction_molecularSchema_2_gt : (0.32 : ℝ) < zombieFraction molecularSchema 2 := by
  rw [zombieFraction_molecularSchema_2_eq]; norm_num

/-- Exact rational zombie fraction at size `4`: `802 / 1463` (`= 4010 / 7315 ≈ 54.8%`). -/
theorem zombieFraction_molecularSchema_4_eq :
    zombieFraction molecularSchema 4 = (802 : ℝ) / 1463 := by
  rw [zombieFraction_eq_choose (by decide) molecularSchema 4, feasibleCount_molecularSchema_4,
    choose_s_add_18 4 7315 (by decide)]; norm_num

/-- Two-sided interval at size `4`: `0.5481 < z(4) < 0.5482` (`≈ 54.8%`). -/
theorem zombieFraction_molecularSchema_4_bounds :
    (0.5481 : ℝ) < zombieFraction molecularSchema 4 ∧
      zombieFraction molecularSchema 4 < 0.5482 := by
  rw [zombieFraction_molecularSchema_4_eq]; constructor <;> norm_num

/-- At size `4`, the zombie fraction exceeds `0.54` (`4010 / 7315 ≈ 54.8%`). -/
theorem zombieFraction_molecularSchema_4_gt : (0.54 : ℝ) < zombieFraction molecularSchema 4 := by
  rw [zombieFraction_molecularSchema_4_eq]; norm_num

/-- Exact rational zombie fraction at size `8`: `1099453 / 1562275` (`≈ 70.4%`). -/
theorem zombieFraction_molecularSchema_8_eq :
    zombieFraction molecularSchema 8 = (1099453 : ℝ) / 1562275 := by
  rw [zombieFraction_eq_choose (by decide) molecularSchema 8, feasibleCount_molecularSchema_8,
    choose_s_add_18 8 1562275 (by decide)]; norm_num

/-- Two-sided interval at size `8`: `0.7037 < z(8) < 0.7038` (`≈ 70.4%`). -/
theorem zombieFraction_molecularSchema_8_bounds :
    (0.7037 : ℝ) < zombieFraction molecularSchema 8 ∧
      zombieFraction molecularSchema 8 < 0.7038 := by
  rw [zombieFraction_molecularSchema_8_eq]; constructor <;> norm_num

/-- At size `8`, the zombie fraction exceeds `0.70` (`1099453 / 1562275 ≈ 70.4%`). -/
theorem zombieFraction_molecularSchema_8_gt : (0.70 : ℝ) < zombieFraction molecularSchema 8 := by
  rw [zombieFraction_molecularSchema_8_eq]; norm_num

end ExactCountsAndBounds

end Papers.arxiv_2606_21363
