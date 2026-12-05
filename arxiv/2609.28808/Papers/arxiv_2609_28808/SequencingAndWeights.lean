module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madjid Mirzavaziri, Daniel Yaqubi, "Cyclic
   Latin Eulerian Numbers", arXiv:2609.28808, https://arxiv.org/abs/2609.28808. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Sequenceable.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2609_28808.CayleyPaths

import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-!
# Cyclic Group Sequencings and Monomial Transition Weights

This module analyzes the all-ones directed difference inventory $D_n(1, 1, \dots, 1)$ via Gordon's
even cyclic group sequencings of $\mathbb{Z}_n$, and establishes the monomial transition-weight
factorization and cyclic variable-shift invariance of $F_n^c$.

## Main declarations

- **All-ones directed inventory and cyclic group sequencings**:
  `Papers.arxiv_2609_28808.allOnesProfile`,
  `Papers.arxiv_2609_28808.sum_allOnesProfile`,
  `Papers.arxiv_2609_28808.directedInventory_allOnesProfile_eq_zero_of_odd`,
  `Papers.arxiv_2609_28808.odd_one_and_directedInventory_one_allOnesProfile_pos`,
  `Papers.arxiv_2609_28808.zigzagPerm`,
  `Papers.arxiv_2609_28808.cyclicDiff_zigzagPerm`,
  `Papers.arxiv_2609_28808.cyclicDiffProfile_zigzagPerm`,
  `Papers.arxiv_2609_28808.isAddSequencing_zmod_perm_iff`,
  `Papers.arxiv_2609_28808.isAddSequenceable_zmod_two_mul`,
  `Papers.arxiv_2609_28808.permAllOnesFixingZeroEquivAddSequencing`,
  `Papers.arxiv_2609_28808.normalizedCyclicSequencingCount`,
  `Papers.arxiv_2609_28808.normalizedCyclicSequencingCount_eq_card_filter`,
  `Papers.arxiv_2609_28808.directedInventory_two_mul_allOnesProfile`,
  `Papers.arxiv_2609_28808.directedInventory_allOnesProfile_pos_of_even`,
  `Papers.arxiv_2609_28808.directedInventory_allOnesProfile_pos_iff_even`,
  `Papers.arxiv_2609_28808.directedInventory_two_allOnesProfile`,
  `Papers.arxiv_2609_28808.directedInventory_four_allOnesProfile`,
  `Papers.arxiv_2609_28808.normalizedCyclicSequencingCount_one`,
  `Papers.arxiv_2609_28808.normalizedCyclicSequencingCount_two`.
- **Monomial transition weights and cyclic variable-shift invariance**:
  `Papers.arxiv_2609_28808.stepWeightMonomial`,
  `Papers.arxiv_2609_28808.cyclicColAscentPoly_eq_sum_prod_stepWeightMonomial`,
  `Papers.arxiv_2609_28808.rename_finRotate_cyclicColAscentPoly`,
  `Papers.arxiv_2609_28808.eval_comp_finRotate_cyclicColAscentPoly`,
  `Papers.arxiv_2609_28808.aeval_comp_finRotate_cyclicColAscentPoly`.

## Source correspondence

`CLEN.tex`, Section 4 (lines 405–466):
- `\label{BHR1}` and Eq. `(8)` (lines 405–439):
  `Papers.arxiv_2609_28808.allOnesProfile`,
  `Papers.arxiv_2609_28808.directedInventory_allOnesProfile_eq_zero_of_odd`,
  `Papers.arxiv_2609_28808.odd_one_and_directedInventory_one_allOnesProfile_pos`,
  `Papers.arxiv_2609_28808.zigzagPerm`,
  `Papers.arxiv_2609_28808.directedInventory_allOnesProfile_pos_of_even`,
  `Papers.arxiv_2609_28808.directedInventory_allOnesProfile_pos_iff_even`,
  `Papers.arxiv_2609_28808.isAddSequenceable_zmod_two_mul`,
  `Papers.arxiv_2609_28808.normalizedCyclicSequencingCount`,
  `Papers.arxiv_2609_28808.directedInventory_two_mul_allOnesProfile`,
  `Papers.arxiv_2609_28808.directedInventory_two_allOnesProfile`,
  `Papers.arxiv_2609_28808.directedInventory_four_allOnesProfile`,
  `Papers.arxiv_2609_28808.normalizedCyclicSequencingCount_one`,
  `Papers.arxiv_2609_28808.normalizedCyclicSequencingCount_two`.
- Transition monomial identity Eq. `(9)` and cyclic variable-shift invariance (lines 445–463):
  `Papers.arxiv_2609_28808.stepWeightMonomial`,
  `Papers.arxiv_2609_28808.cyclicColAscentPoly_eq_sum_prod_stepWeightMonomial`,
  `Papers.arxiv_2609_28808.rename_finRotate_cyclicColAscentPoly`,
  `Papers.arxiv_2609_28808.eval_comp_finRotate_cyclicColAscentPoly`,
  `Papers.arxiv_2609_28808.aeval_comp_finRotate_cyclicColAscentPoly`.

## Formalization Notes

In `CLEN.tex` Section 4 (`\label{BHR1}`, lines 405–413), the parity dichotomy for
$D_n(1, 1, \dots, 1)$ implicitly retains the section's standing assumption $n \ge 2$ (`\label{Cay}`,
line 357) so that $\{1, \dots, n - 1\}$ is nonempty and path endpoints are distinct; at the
degenerate order $n = 1$, the empty profile on `Fin 0` has $D_1() = 1$ (recorded explicitly in
`Papers.arxiv_2609_28808.odd_one_and_directedInventory_one_allOnesProfile_pos`). Accordingly,
`Papers.arxiv_2609_28808.directedInventory_allOnesProfile_eq_zero_of_odd`,
`Papers.arxiv_2609_28808.directedInventory_allOnesProfile_pos_of_even`, and
`Papers.arxiv_2609_28808.directedInventory_allOnesProfile_pos_iff_even` include `(hn : 2 ≤ n)`.
-/

public section

namespace Papers.arxiv_2609_28808

open LatinSquare
open scoped Papers.arxiv_2609_28808

/-! ### All-ones inventory and cyclic group sequencings -/

section AllOnesSequencing

/-- The uniform all-ones multiplicity profile `(1, 1, ..., 1)` on `Fin (n - 1)`, requiring every
nonzero directed difference in `{1, ..., n - 1}` to appear once. -/
@[expose] def allOnesProfile (n : ℕ) : Fin (n - 1) → ℕ := fun _ ↦ 1

/-- Definitional unfolding of `allOnesProfile`. -/
lemma allOnesProfile_def (n : ℕ) : allOnesProfile n = fun _ ↦ 1 := by rfl

/-- Every coordinate of `allOnesProfile n` equals `1`. -/
@[simp, grind =]
lemma allOnesProfile_apply {n : ℕ} (d : Fin (n - 1)) : allOnesProfile n d = 1 := by rfl

/-- The coordinates of `allOnesProfile n` sum to `n - 1`. -/
theorem sum_allOnesProfile (n : ℕ) : ∑ d : Fin (n - 1), allOnesProfile n d = n - 1 := by
  simp

private lemma two_mul_sum_range_add_one (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (i + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_fin_sub_telescope {G : Type*} [AddCommGroup G] :
    ∀ (m : ℕ) (f : ℕ → G),
      ∑ j : Fin m, (f (j.val + 1) - f j.val) = f m - f 0
  | 0, f => by simp
  | k + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_sub_telescope k f]
    abel

private lemma cast_sum_cyclicDiff_zmod {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    ((∑ j : Fin (n - 1), cyclicDiff π j : ℕ) : ZMod n) =
      ((π ⟨n - 1, by omega⟩).val : ZMod n) - ((π ⟨0, by omega⟩).val : ZMod n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  simp only [Nat.add_sub_cancel]
  rw [Nat.cast_sum]
  simp_rw [cast_cyclicDiff_zmod]
  let f : ℕ → ZMod (m + 1) := fun x ↦ ((π ⟨min x m, by omega⟩).val : ZMod (m + 1))
  have hcongr : ∀ j : Fin m,
      ((π ⟨j.val + 1, by omega⟩).val : ZMod (m + 1)) - ((π ⟨j.val, by omega⟩).val : ZMod (m + 1)) =
        f (j.val + 1) - f j.val := fun j ↦ by
    have h1 : min (j.val + 1) m = j.val + 1 := Nat.min_eq_left (by omega)
    have h0 : min j.val m = j.val := Nat.min_eq_left (by omega)
    dsimp [f]
    simp_rw [h1, h0]
  simp_rw [hcongr]
  exact (sum_fin_sub_telescope m f).trans (by simp [f])

/-- For every odd order `n ≥ 2`, the all-ones directed difference profile is unrealizable
(`directedInventory n (allOnesProfile n) = 0`), obstructed by endpoint congruence modulo `n`. -/
theorem directedInventory_allOnesProfile_eq_zero_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    directedInventory n (allOnesProfile n) = 0 := by
  have : NeZero n := ⟨by omega⟩
  rw [directedInventory_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ hprof
  obtain ⟨k, hk⟩ := hodd
  have hsum : ∑ j : Fin (n - 1), cyclicDiff π j = k * n := by
    rw [← sum_mul_cyclicDiffProfile π, hprof]
    simp only [allOnesProfile_apply, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) (n - 1)]
    have h2 := two_mul_sum_range_add_one (n - 1)
    have hprod : (n - 1) * (n - 1 + 1) = 2 * (k * n) := by
      rw [hk, show 2 * k + 1 - 1 = 2 * k from by rfl]
      ring
    exact Nat.mul_left_cancel zero_lt_two (h2.trans hprod)
  have hz : ((∑ j : Fin (n - 1), cyclicDiff π j : ℕ) : ZMod n) = 0 := by
    rw [hsum, Nat.cast_mul, CharP.cast_eq_zero (ZMod n) n, mul_zero]
  rw [cast_sum_cyclicDiff_zmod (by omega) π, sub_eq_zero] at hz
  have hv : (π ⟨n - 1, by omega⟩).val = (π ⟨0, by omega⟩).val := by
    simpa [Nat.mod_eq_of_lt (π _).isLt] using congrArg ZMod.val hz
  have hidx := congrArg Fin.val (π.injective (Fin.ext hv))
  dsimp at hidx
  omega

/-- Concrete `n = 1` counterexample showing why the odd-order vanishing of
`directedInventory n (allOnesProfile n)` requires `2 ≤ n`: `1` is odd yet
`0 < directedInventory 1 (allOnesProfile 1)` (the empty profile on `Fin 0` is realized by the
unique permutation on `Fin 1`). -/
theorem odd_one_and_directedInventory_one_allOnesProfile_pos :
    Odd 1 ∧ 0 < directedInventory 1 (allOnesProfile 1) :=
  ⟨⟨0, by omega⟩, by decide⟩

/-- Explicit zigzag permutation on `Fin (2 * r)` realizing Gordon's cyclic group sequencing:
`i ↦ i / 2` for even `i` and `i ↦ 2 * r - 1 - i / 2` for odd `i`. -/
def zigzagPerm (r : ℕ) : Equiv.Perm (Fin (2 * r)) where
  toFun i := ⟨if i.val % 2 = 0 then i.val / 2 else 2 * r - 1 - i.val / 2, by split_ifs <;> omega⟩
  invFun x :=
    ⟨if x.val < r then 2 * x.val else 2 * (2 * r - 1 - x.val) + 1, by split_ifs <;> omega⟩
  left_inv i := by apply Fin.ext; dsimp; split_ifs <;> omega
  right_inv x := by apply Fin.ext; dsimp; split_ifs <;> omega

/-- Underlying natural-number value of `zigzagPerm r i`. -/
@[simp, grind =]
lemma zigzagPerm_apply_val {r : ℕ} (i : Fin (2 * r)) :
    (zigzagPerm r i).val = if i.val % 2 = 0 then i.val / 2 else 2 * r - 1 - i.val / 2 := by rfl

/-- `zigzagPerm r` fixes the initial element `0` (`1 ≤ r`). -/
@[simp]
theorem zigzagPerm_zero {r : ℕ} (hr : 1 ≤ r) :
    zigzagPerm r ⟨0, by omega⟩ = ⟨0, by omega⟩ := by ext; simp

/-- Successive directed cyclic differences of `zigzagPerm r`: odd differences `2 * r - 1 - j` at
even indices `j` and even differences `j + 1` at odd indices `j`. -/
theorem cyclicDiff_zigzagPerm {r : ℕ} (j : Fin (2 * r - 1)) :
    cyclicDiff (zigzagPerm r) j = if j.val % 2 = 0 then 2 * r - 1 - j.val else j.val + 1 := by
  rw [cyclicDiff_eq_ite]
  have hj : j.val < 2 * r - 1 := j.isLt
  by_cases hpar : j.val % 2 = 0
  · have hlt : zigzagPerm r ⟨j.val, by omega⟩ < zigzagPerm r ⟨j.val + 1, by omega⟩ := by
      rw [Fin.lt_def, zigzagPerm_apply_val, zigzagPerm_apply_val]; dsimp; split_ifs <;> omega
    rw [ite_eq_left hlt, ite_eq_left hpar, zigzagPerm_apply_val, zigzagPerm_apply_val]
    dsimp; split_ifs <;> omega
  · have hnlt : ¬ zigzagPerm r ⟨j.val, by omega⟩ < zigzagPerm r ⟨j.val + 1, by omega⟩ := by
      rw [Fin.lt_def, zigzagPerm_apply_val, zigzagPerm_apply_val]; dsimp; split_ifs <;> omega
    rw [ite_eq_right hnlt, ite_eq_right hpar, zigzagPerm_apply_val, zigzagPerm_apply_val]
    dsimp; split_ifs <;> omega

/-- The zigzag permutation `zigzagPerm r` realizes `allOnesProfile (2 * r)`. -/
theorem cyclicDiffProfile_zigzagPerm (r : ℕ) :
    cyclicDiffProfile (zigzagPerm r) = allOnesProfile (2 * r) := by
  ext d
  rw [cyclicDiffProfile_def, allOnesProfile_apply]
  have hd : d.val < 2 * r - 1 := d.isLt
  let j₀ : Fin (2 * r - 1) :=
    ⟨if d.val % 2 = 0 then 2 * r - 2 - d.val else d.val, by split_ifs <;> omega⟩
  have hfilter :
      (Finset.univ.filter fun j : Fin (2 * r - 1) ↦
          cyclicDiff (zigzagPerm r) j = d.val + 1) = {j₀} := by
    ext j
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j), Finset.mem_singleton,
      cyclicDiff_zigzagPerm, Fin.ext_iff]
    have hj : j.val < 2 * r - 1 := j.isLt
    dsimp [j₀]
    split_ifs <;> omega
  rw [hfilter, Finset.card_singleton]

/-- For `1 ≤ n` and any permutation `π : Equiv.Perm (Fin n)`, the residue sequence
`i ↦ (π(i) : ZMod n)` is a normalized additive sequencing (`IsAddSequencing`) of `ZMod n` if and
only if `π` fixes `0` and has `cyclicDiffProfile π = allOnesProfile n`. -/
theorem isAddSequencing_zmod_perm_iff {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    IsAddSequencing (fun i : Fin n ↦ ((π i).val : ZMod n)) ↔
      π ⟨0, hn⟩ = ⟨0, hn⟩ ∧ cyclicDiffProfile π = allOnesProfile n := by
  have : NeZero n := ⟨by omega⟩
  set g : Fin n → ZMod n := fun i ↦ ((π i).val : ZMod n)
  have hg_bij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun i j hij ↦ ?_, by rw [Fintype.card_fin, ZMod.card]⟩
    have hv : (π i).val = (π j).val := by
      simpa [g, Nat.mod_eq_of_lt (π _).isLt] using congrArg ZMod.val hij
    exact π.injective (Fin.ext hv)
  have hdiff_succ : ∀ j : Fin (n - 1),
      addConsecutiveDiff g ⟨j.val + 1, by omega⟩ = ((cyclicDiff π j : ℕ) : ZMod n) := fun j ↦ by
    rw [addConsecutiveDiff_mk_succ, ← sub_eq_neg_add]
    exact (cast_cyclicDiff_zmod π j).symm
  rw [isAddSequencing_iff]
  constructor
  · rintro ⟨_, hg0, _, hq_bij⟩
    have hπ0 : π ⟨0, hn⟩ = ⟨0, hn⟩ := by
      change π 0 = 0
      apply Fin.ext
      simpa [g, Nat.mod_eq_of_lt (π 0).isLt] using congrArg ZMod.val hg0
    refine ⟨hπ0, ?_⟩
    ext d
    rw [cyclicDiffProfile_def, allOnesProfile_apply]
    have hn2 : 2 ≤ n := by have := d.isLt; omega
    let z : ZMod n := ((d.val + 1 : ℕ) : ZMod n)
    have hz_val : z.val = d.val + 1 := ZMod.val_natCast_of_lt (by omega)
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      have hv := congrArg ZMod.val h0
      simp [hz_val] at hv
    obtain ⟨i₀, hi₀⟩ := hq_bij.2 z
    have hi₀_ne : i₀.val ≠ 0 := by
      intro h0
      have hi₀_eq : i₀ = ⟨0, hn⟩ := Fin.ext h0
      rw [hi₀_eq, addConsecutiveDiff_mk_zero] at hi₀
      exact hz_ne hi₀.symm
    let j₀ : Fin (n - 1) := ⟨i₀.val - 1, by omega⟩
    have hj₀_succ : (⟨j₀.val + 1, by omega⟩ : Fin n) = i₀ := by ext; dsimp [j₀]; omega
    have hfilter :
        (Finset.univ.filter fun j : Fin (n - 1) ↦ cyclicDiff π j = d.val + 1) = {j₀} := by
      ext j
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j), Finset.mem_singleton]
      constructor
      · intro hjd
        have hqj : addConsecutiveDiff g ⟨j.val + 1, by omega⟩ = z := by
          rw [hdiff_succ j, hjd]
        have hinj := hq_bij.1 (hqj.trans hi₀.symm)
        ext
        have hv := congrArg Fin.val hinj
        dsimp [j₀] at hv ⊢
        omega
      · rintro rfl
        have hqj : ((cyclicDiff π j₀ : ℕ) : ZMod n) = z := by
          rw [← hdiff_succ j₀, hj₀_succ, hi₀]
        have hv := congrArg ZMod.val hqj
        rwa [ZMod.val_natCast_of_lt
          (Nat.lt_of_le_of_lt (cyclicDiff_le_pred π j₀) (by omega)), hz_val] at hv
    rw [hfilter, Finset.card_singleton]
  · rintro ⟨hπ0, hprof⟩
    have hπ0' : π 0 = 0 := hπ0
    refine ⟨hn, by simp [g, hπ0'], hg_bij, ?_⟩
    refine (Fintype.bijective_iff_surjective_and_card (addConsecutiveDiff g)).mpr
      ⟨fun z ↦ ?_, by rw [Fintype.card_fin, ZMod.card]⟩
    by_cases hz : z = 0
    · exact ⟨⟨0, hn⟩, by rw [addConsecutiveDiff_mk_zero, hz]⟩
    · have hz_pos : 0 < z.val := Nat.pos_of_ne_zero fun hv ↦
        hz (by rw [← ZMod.natCast_zmod_val z, hv, Nat.cast_zero])
      have hz_lt : z.val < n := ZMod.val_lt z
      let d : Fin (n - 1) := ⟨z.val - 1, by omega⟩
      have hcard : 0 < cyclicDiffProfile π d := by simp [hprof]
      rw [cyclicDiffProfile_def, Finset.card_pos] at hcard
      obtain ⟨j, hj⟩ := hcard
      have hjd : cyclicDiff π j = z.val := by
        have h := (Finset.mem_filter.mp hj).2
        dsimp [d] at h
        omega
      exact ⟨⟨j.val + 1, by omega⟩, by rw [hdiff_succ j, hjd, ZMod.natCast_zmod_val]⟩

/-- Gordon's theorem for cyclic groups of even order (`1 ≤ r`): `ZMod (2 * r)` is additively
sequenceable (`IsAddSequenceable (ZMod (2 * r))`). -/
theorem isAddSequenceable_zmod_two_mul {r : ℕ} (hr : 1 ≤ r) :
    IsAddSequenceable (ZMod (2 * r)) :=
  ⟨2 * r, fun i ↦ (((zigzagPerm r) i).val : ZMod (2 * r)),
    (isAddSequencing_zmod_perm_iff (by omega) (zigzagPerm r)).mpr
      ⟨zigzagPerm_zero hr, cyclicDiffProfile_zigzagPerm r⟩⟩

/-- Canonical equivalence (`1 ≤ n`) between permutations `π : Equiv.Perm (Fin n)` fixing `0` with
all-ones cyclic difference profile and normalized additive sequencings of `ZMod n`. -/
noncomputable def permAllOnesFixingZeroEquivAddSequencing {n : ℕ} (hn : 1 ≤ n) :
    {π : Equiv.Perm (Fin n) // π ⟨0, hn⟩ = ⟨0, hn⟩ ∧ cyclicDiffProfile π = allOnesProfile n} ≃
      {g : Fin n → ZMod n // IsAddSequencing g} :=
  have : NeZero n := ⟨by omega⟩
  { toFun := fun ⟨π, h0, hprof⟩ ↦
      ⟨fun i ↦ ((π i).val : ZMod n), (isAddSequencing_zmod_perm_iff hn π).mpr ⟨h0, hprof⟩⟩
    invFun := fun ⟨g, hg⟩ ↦
      let π : Equiv.Perm (Fin n) :=
        Equiv.ofBijective (fun i : Fin n ↦ ⟨(g i).val, ZMod.val_lt (g i)⟩)
          (Finite.injective_iff_bijective.mp fun i j hij ↦ by
            have hv : (g i).val = (g j).val := congrArg Fin.val hij
            have hgij : g i = g j := by
              rw [← ZMod.natCast_zmod_val (g i), hv, ZMod.natCast_zmod_val]
            exact hg.bijective.1 hgij)
      have hπg : (fun i : Fin n ↦ ((π i).val : ZMod n)) = g := by
        ext i; simp [π, Equiv.ofBijective_apply]
      ⟨π, (isAddSequencing_zmod_perm_iff hn π).mp (hπg.symm ▸ hg)⟩
    left_inv := fun ⟨π, _, _⟩ ↦ Subtype.ext <| by
      ext i; simp [Equiv.ofBijective_apply, Nat.mod_eq_of_lt (π i).isLt]
    right_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| by ext i; simp [Equiv.ofBijective_apply] }

/-- Number of normalized additive sequencings (`IsAddSequencing`) of the even cyclic group
`ZMod (2 * r)` (OEIS A141599). -/
noncomputable def normalizedCyclicSequencingCount (r : ℕ) : ℕ :=
  Nat.card {g : Fin (2 * r) → ZMod (2 * r) // IsAddSequencing g}

/-- Definitional unfolding of `normalizedCyclicSequencingCount`. -/
lemma normalizedCyclicSequencingCount_def (r : ℕ) :
    normalizedCyclicSequencingCount r =
      Nat.card {g : Fin (2 * r) → ZMod (2 * r) // IsAddSequencing g} := by rfl

/-- Filter-cardinality formula (`1 ≤ r`) for `normalizedCyclicSequencingCount r` over permutations
of `Fin (2 * r)` fixing `0` with `allOnesProfile (2 * r)`. -/
theorem normalizedCyclicSequencingCount_eq_card_filter {r : ℕ} (hr : 1 ≤ r) :
    normalizedCyclicSequencingCount r =
      (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * r)) ↦
        π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
          cyclicDiffProfile π = allOnesProfile (2 * r)).card := by
  rw [normalizedCyclicSequencingCount_def,
    ← Nat.card_congr (permAllOnesFixingZeroEquivAddSequencing (n := 2 * r) (by omega)),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma cyclicDiff_trans_addLeft {n : ℕ} [NeZero n] (t : Fin n) (π : Equiv.Perm (Fin n))
    (j : Fin (n - 1)) :
    cyclicDiff (π.trans (Equiv.addLeft t)) j = cyclicDiff π j := by
  have hn2 : 2 ≤ n := by have := j.isLt; omega
  have hz :
      ((cyclicDiff (π.trans (Equiv.addLeft t)) j : ℕ) : ZMod n) =
        ((cyclicDiff π j : ℕ) : ZMod n) := by
    rw [cast_cyclicDiff_zmod, cast_cyclicDiff_zmod]
    simp only [Equiv.trans_apply, Equiv.coe_addLeft, Fin.val_add, ZMod.natCast_mod,
      Nat.cast_add]
    ring
  have hlt₁ : cyclicDiff (π.trans (Equiv.addLeft t)) j < n :=
    Nat.lt_of_le_of_lt (cyclicDiff_le_pred (π.trans (Equiv.addLeft t)) j) (by omega)
  have hlt₂ : cyclicDiff π j < n :=
    Nat.lt_of_le_of_lt (cyclicDiff_le_pred π j) (by omega)
  simpa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] using congrArg ZMod.val hz

private lemma cyclicDiffProfile_trans_addLeft {n : ℕ} [NeZero n] (t : Fin n)
    (π : Equiv.Perm (Fin n)) :
    cyclicDiffProfile (π.trans (Equiv.addLeft t)) = cyclicDiffProfile π := by
  ext d; simp_rw [cyclicDiffProfile_def, cyclicDiff_trans_addLeft]

/-- Exact group-sequencing factorization (`1 ≤ r`, OEIS A141598 = `2r` · A141599): the all-ones
directed inventory on `Fin (2 * r)` equals `2 * r * normalizedCyclicSequencingCount r`. -/
theorem directedInventory_two_mul_allOnesProfile {r : ℕ} (hr : 1 ≤ r) :
    directedInventory (2 * r) (allOnesProfile (2 * r)) =
      2 * r * normalizedCyclicSequencingCount r := by
  have : NeZero (2 * r) := ⟨by omega⟩
  let z0 : Fin (2 * r) := ⟨0, by omega⟩
  have hz0 : z0 = (0 : Fin (2 * r)) := by rfl
  let e :
      {π : Equiv.Perm (Fin (2 * r)) // cyclicDiffProfile π = allOnesProfile (2 * r)} ≃
        Fin (2 * r) ×
          {π₀ : Equiv.Perm (Fin (2 * r)) //
            π₀ z0 = z0 ∧ cyclicDiffProfile π₀ = allOnesProfile (2 * r)} :=
    { toFun := fun ⟨π, hπ⟩ ↦
        (π z0, ⟨π.trans (Equiv.addLeft (-π z0)),
          by simp [hz0], (cyclicDiffProfile_trans_addLeft (-π z0) π).trans hπ⟩)
      invFun := fun ⟨t, ⟨π₀, _, hπ₀⟩⟩ ↦
        ⟨π₀.trans (Equiv.addLeft t), (cyclicDiffProfile_trans_addLeft t π₀).trans hπ₀⟩
      left_inv := fun ⟨π, _⟩ ↦ Subtype.ext <| by ext i; simp
      right_inv := fun ⟨t, ⟨π₀, h0, _⟩⟩ ↦ by
        have h0' : π₀ 0 = 0 := h0
        refine Prod.ext (by dsimp; rw [hz0, h0', add_zero]) (Subtype.ext ?_)
        apply Equiv.ext; intro i; dsimp; rw [hz0, h0']; abel }
  rw [directedInventory_def, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr e, Nat.card_prod, Nat.card_fin, normalizedCyclicSequencingCount_def,
    Nat.card_congr (permAllOnesFixingZeroEquivAddSequencing (n := 2 * r) (by omega))]

/-- For every even order `n ≥ 2`, the all-ones directed difference profile is realizable
(`0 < directedInventory n (allOnesProfile n)`). -/
theorem directedInventory_allOnesProfile_pos_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    0 < directedInventory n (allOnesProfile n) := by
  obtain ⟨r, hr⟩ := heven
  have h2r : n = 2 * r := by omega
  subst h2r
  have hr1 : 1 ≤ r := by omega
  rw [directedInventory_two_mul_allOnesProfile hr1,
    normalizedCyclicSequencingCount_eq_card_filter hr1]
  refine Nat.mul_pos (by omega) (Finset.card_pos.mpr ⟨zigzagPerm r, ?_⟩)
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, zigzagPerm_zero hr1, cyclicDiffProfile_zigzagPerm r⟩

/-- For `n ≥ 2`, the all-ones directed difference profile is realizable if and only if `n` is even.
-/
theorem directedInventory_allOnesProfile_pos_iff_even {n : ℕ} (hn : 2 ≤ n) :
    0 < directedInventory n (allOnesProfile n) ↔ Even n := by
  refine ⟨fun hpos ↦ ?_, directedInventory_allOnesProfile_pos_of_even hn⟩
  by_contra hneven
  have hodd : Odd n := Nat.not_even_iff_odd.mp hneven
  exact absurd (directedInventory_allOnesProfile_eq_zero_of_odd hn hodd) (Nat.ne_of_gt hpos)

/-- Concrete evaluation `D_2(1) = 2` (first term of OEIS A141598). -/
theorem directedInventory_two_allOnesProfile :
    directedInventory 2 (allOnesProfile 2) = 2 := by decide

/-- Concrete evaluation `D_4(1, 1, 1) = 8` (second term of OEIS A141598). -/
theorem directedInventory_four_allOnesProfile :
    directedInventory 4 (allOnesProfile 4) = 8 := by decide

/-- Concrete evaluation `normalizedCyclicSequencingCount 1 = 1` (first term of OEIS A141599). -/
theorem normalizedCyclicSequencingCount_one : normalizedCyclicSequencingCount 1 = 1 := by
  have h := directedInventory_two_mul_allOnesProfile (r := 1) (by omega)
  rw [show 2 * 1 = 2 from by rfl, directedInventory_two_allOnesProfile] at h
  omega

/-- Concrete evaluation `normalizedCyclicSequencingCount 2 = 2` (second term of OEIS A141599). -/
theorem normalizedCyclicSequencingCount_two : normalizedCyclicSequencingCount 2 = 2 := by
  have h := directedInventory_two_mul_allOnesProfile (r := 2) (by omega)
  rw [show 2 * 2 = 4 from by rfl, directedInventory_four_allOnesProfile] at h
  omega

end AllOnesSequencing

/-! ### Monomial transition weights and cyclic variable-shift invariance -/

section StepWeightMonomial

/-- The column-ascent monomial transition weight
$W_{a, \delta}(\mathbf{x}) = \prod_{r=0}^{n - \delta - 1} x_{[-a + r]_n}$ recording the columns
where an ascent occurs across a cyclic row transition from `a` to `a + δ`. -/
noncomputable def stepWeightMonomial {n : ℕ} (a : Fin n) (δ : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ r ∈ Finset.range (n - δ),
    MvPolynomial.X ⟨(n - a.val + r) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

/-- Definitional unfolding of `stepWeightMonomial`. -/
lemma stepWeightMonomial_def {n : ℕ} (a : Fin n) (δ : ℕ) :
    stepWeightMonomial a δ =
      ∏ r ∈ Finset.range (n - δ),
        MvPolynomial.X ⟨(n - a.val + r) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := by
  rfl

/-- Transition-weight expansion of the multivariate cyclic column-ascent polynomial:
$F_n^c(x_0, \dots, x_{n-1}) = \sum_{\pi \in S_n} \prod_{j=1}^{n-1} W_{\pi_j, \delta_j}(\mathbf{x})$.
-/
theorem cyclicColAscentPoly_eq_sum_prod_stepWeightMonomial (n : ℕ) :
    cyclicColAscentPoly n =
      ∑ π : Equiv.Perm (Fin n),
        ∏ j : Fin (n - 1), stepWeightMonomial (π ⟨j.val, by omega⟩) (cyclicDiff π j) := by
  rw [cyclicColAscentPoly_def]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hpow : ∀ c : Fin n,
      (MvPolynomial.X c : MvPolynomial (Fin n) ℤ) ^
          colAscentCount (cyclicLatinSquare π) c =
        ∏ j : Fin (n - 1),
          if cyclicLatinSquare π ⟨j.val, by omega⟩ c <
              cyclicLatinSquare π ⟨j.val + 1, by omega⟩ c then
            MvPolynomial.X c
          else 1 := fun c ↦ by
    rw [colAscentCount_eq_card_filter, ← Finset.prod_const, Finset.prod_filter]
  simp_rw [hpow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.prod_filter, filter_col_ascent_cyclicLatinSquare π j,
    Finset.prod_image (injOn_col_ascent_cyclicLatinSquare π j), stepWeightMonomial_def]

private lemma colAscentCount_trans_finRotate {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n))
    (c : Fin n) :
    colAscentCount (cyclicLatinSquare (π.trans (finRotate n))) ((finRotate n).symm c) =
      colAscentCount (cyclicLatinSquare π) c := by
  have hentry : ∀ i : Fin n,
      cyclicLatinSquare (π.trans (finRotate n)) i ((finRotate n).symm c) =
        cyclicLatinSquare π i c := fun i ↦ by
    have hc : finRotate n ((finRotate n).symm c) = c := (finRotate n).apply_symm_apply c
    rw [finRotate_apply] at hc
    rw [cyclicLatinSquare_apply, cyclicLatinSquare_apply, Equiv.trans_apply, finRotate_apply]
    calc
      (π i + 1) + (finRotate n).symm c = π i + ((finRotate n).symm c + 1) := by abel
      _ = π i + c := by rw [hc]
  rw [colAscentCount_eq_card_filter, colAscentCount_eq_card_filter]
  simp_rw [hentry]

/-- Cyclic variable-shift invariance of `cyclicColAscentPoly n` under `finRotate n`:
$F_n^c(x_1, \dots, x_{n-1}, x_0) = F_n^c(x_0, x_1, \dots, x_{n-1})$. -/
theorem rename_finRotate_cyclicColAscentPoly (n : ℕ) :
    MvPolynomial.rename (finRotate n) (cyclicColAscentPoly n) = cyclicColAscentPoly n := by
  rcases n with _ | m
  · simp [finRotate_zero]
  · rw [cyclicColAscentPoly_def, map_sum]
    have hterm : ∀ π : Equiv.Perm (Fin (m + 1)),
        (MvPolynomial.rename (finRotate (m + 1)))
            (∏ c : Fin (m + 1),
              (MvPolynomial.X c : MvPolynomial (Fin (m + 1)) ℤ) ^
                colAscentCount (cyclicLatinSquare π) c) =
          ∏ d : Fin (m + 1),
            (MvPolynomial.X d : MvPolynomial (Fin (m + 1)) ℤ) ^
              colAscentCount (cyclicLatinSquare π) ((finRotate (m + 1)).symm d) := fun π ↦ by
      rw [map_prod]
      simp_rw [map_pow, MvPolynomial.rename_X]
      exact Fintype.prod_equiv (finRotate (m + 1)) _ _ fun c ↦ by simp
    simp_rw [hterm]
    let erot : Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 1)) :=
      { toFun := fun π ↦ π.trans (finRotate (m + 1)).symm
        invFun := fun π ↦ π.trans (finRotate (m + 1))
        left_inv := fun π ↦ by apply Equiv.ext; intro i; simp
        right_inv := fun π ↦ by apply Equiv.ext; intro i; simp }
    refine Fintype.sum_equiv erot _ _ fun π ↦ ?_
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    have hperm : (erot π).trans (finRotate (m + 1)) = π := erot.left_inv π
    rw [← colAscentCount_trans_finRotate (erot π) d, hperm]

/-- Evaluating `cyclicColAscentPoly n` at cyclically shifted integer inputs `x ∘ finRotate n`
agrees with evaluating at `x`. -/
theorem eval_comp_finRotate_cyclicColAscentPoly (n : ℕ) (x : Fin n → ℤ) :
    MvPolynomial.eval (x ∘ finRotate n) (cyclicColAscentPoly n) =
      MvPolynomial.eval x (cyclicColAscentPoly n) := by
  rw [← MvPolynomial.eval_rename, rename_finRotate_cyclicColAscentPoly]

/-- Evaluating `cyclicColAscentPoly n` in any commutative ring `R` at cyclically shifted inputs
`x ∘ finRotate n` agrees with evaluating at `x`. -/
theorem aeval_comp_finRotate_cyclicColAscentPoly {R : Type*} [CommRing R] (n : ℕ)
    (x : Fin n → R) :
    MvPolynomial.aeval (x ∘ finRotate n) (cyclicColAscentPoly n) =
      MvPolynomial.aeval x (cyclicColAscentPoly n) := by
  rw [← MvPolynomial.aeval_rename, rename_finRotate_cyclicColAscentPoly]

end StepWeightMonomial

end Papers.arxiv_2609_28808
