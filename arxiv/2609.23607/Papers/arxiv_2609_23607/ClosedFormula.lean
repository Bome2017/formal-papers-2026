module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asma Recioui, Hacène Belbachir,
   Abdelhakim AitZai, "Circular s-choice parking functions: an exact closed formula via rotational
   symmetry", arXiv:2609.23607, https://arxiv.org/abs/2609.23607. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_23607/README.md.
-/

public import Papers.arxiv_2609_23607.CircularModel
public import PaperLib.Combinatorics.ParkingFunction.Basic

/-!
# Closed Formula for Circular $s$-Choice Parking Functions

Formalization of Section 3 of *Circular $s$-choice parking functions: an
exact closed formula via rotational symmetry* (`arXiv:2609.23607`), proving Pollak-style
rotational equivariance and the exact closed product formula for preferences leaving a prescribed
spot empty, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_23607.rotateSpot`, `Papers.arxiv_2609_23607.rotateTuple`,
  `Papers.arxiv_2609_23607.rotatePref`: clockwise unit rotation $\rho(x) = x + 1$ on `Fin m`,
  on `s`-tuples `Fin s → Fin m`, and coordinatewise on circular preferences.
* `Papers.arxiv_2609_23607.rotateTuple_circularGapTuple`,
  `Papers.arxiv_2609_23607.isCircularGapTuple_rotateTuple_iff`,
  `Papers.arxiv_2609_23607.rotatePref_mem_circularPreferences_iff`,
  `Papers.arxiv_2609_23607.emptySpot_rotatePref`: equivariance lemma,
  showing $\rho$ preserves admissibility and satisfies $E(\rho A) = \rho(E(A))$.
* `Papers.arxiv_2609_23607.card_filter_circularPreferences_emptySpot_eq_succ`,
  `Papers.arxiv_2609_23607.card_filter_circularPreferences_emptySpot_eq_const`,
  `Papers.arxiv_2609_23607.mul_card_filter_circularPreferences_emptySpot`: exact rotational
  equidistribution of the empty spot across `Fin m`.
* `Papers.arxiv_2609_23607.card_circularPreferences_emptySpot_eq`,
  `card_circularPreferences_emptySpot_eq_zero_of_lt`: closed formula and vanishing case when $m
  < s d$.
* `Papers.arxiv_2609_23607.card_circularPreferences_two_choices`,
  `Papers.arxiv_2609_23607.card_circularPreferences_two_choices_d1`,
  `Papers.arxiv_2609_23607.card_circularPreferences_two_choices_d1_eq_parkingFunctions`:
  two-choice specialization and factorization via `(parkingFunctions n).card`
  at $s = 2, d = 1$.

## Source correspondence

* Source preprint: `ARXIV_Papier3.tex` (`arXiv:2609.23607`),
  Section 3: `\label{lem:equiv}`,
  and the $s = 2, d = 1$ / $m < sd$ remark.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23607

open Combinatorics
open scoped Finset

/-! ### 1. Clockwise rotation maps -/

section RotationMaps

/-- Clockwise unit rotation $\rho(x) = x + 1$ on the circular spot set `Fin m`. -/
def rotateSpot {m : ℕ} [NeZero m] (x : Fin m) : Fin m :=
  x + 1

/-- Definitional unfolding of `rotateSpot`. -/
theorem rotateSpot_def {m : ℕ} [NeZero m] :
    (rotateSpot : Fin m → Fin m) = fun x ↦ x + 1 := by
  rfl

/-- Pointwise evaluation of `rotateSpot`. -/
@[simp, grind =]
theorem rotateSpot_apply {m : ℕ} [NeZero m] (x : Fin m) :
    rotateSpot x = x + 1 := by
  rfl

/-- `rotateSpot` is injective. -/
theorem rotateSpot_injective {m : ℕ} [NeZero m] :
    Function.Injective (rotateSpot : Fin m → Fin m) := by
  intro x y h
  simp only [rotateSpot_apply] at h
  exact add_right_cancel h

/-- `rotateSpot` is bijective. -/
theorem rotateSpot_bijective {m : ℕ} [NeZero m] :
    Function.Bijective (rotateSpot : Fin m → Fin m) :=
  ⟨rotateSpot_injective, fun y ↦ ⟨y - 1, by simp⟩⟩

/-- Coordinatewise clockwise unit rotation on `s`-tuples `Fin s → Fin m`. -/
def rotateTuple {m s : ℕ} [NeZero m] (t : Fin s → Fin m) : Fin s → Fin m :=
  fun i ↦ t i + 1

/-- Definitional unfolding of `rotateTuple`. -/
theorem rotateTuple_def {m s : ℕ} [NeZero m] (t : Fin s → Fin m) :
    rotateTuple t = fun i ↦ t i + 1 := by
  rfl

/-- Coordinatewise evaluation of `rotateTuple`. -/
@[simp, grind =]
theorem rotateTuple_apply {m s : ℕ} [NeZero m] (t : Fin s → Fin m) (i : Fin s) :
    rotateTuple t i = t i + 1 := by
  rfl

/-- `rotateTuple` is injective. -/
theorem rotateTuple_injective {m s : ℕ} [NeZero m] :
    Function.Injective (rotateTuple : (Fin s → Fin m) → Fin s → Fin m) := by
  intro t₁ t₂ h
  funext i
  have hi := congrFun h i
  simp only [rotateTuple_apply] at hi
  exact add_right_cancel hi

/-- `rotateTuple` is bijective. -/
theorem rotateTuple_bijective {m s : ℕ} [NeZero m] :
    Function.Bijective (rotateTuple : (Fin s → Fin m) → Fin s → Fin m) :=
  ⟨rotateTuple_injective, fun u ↦ ⟨fun i ↦ u i - 1, funext fun i ↦ by simp⟩⟩

/-- Coordinatewise clockwise unit rotation on circular preferences `Fin n → Fin s → Fin m`. -/
def rotatePref {m n s : ℕ} [NeZero m] (A : Fin n → Fin s → Fin m) :
    Fin n → Fin s → Fin m :=
  fun c ↦ rotateTuple (A c)

/-- Definitional unfolding of `rotatePref`. -/
theorem rotatePref_def {m n s : ℕ} [NeZero m] (A : Fin n → Fin s → Fin m) :
    rotatePref A = fun c ↦ rotateTuple (A c) := by
  rfl

/-- Per-car evaluation of `rotatePref`. -/
@[simp, grind =]
theorem rotatePref_apply {m n s : ℕ} [NeZero m] (A : Fin n → Fin s → Fin m) (c : Fin n) :
    rotatePref A c = rotateTuple (A c) := by
  rfl

/-- `rotatePref` is injective. -/
theorem rotatePref_injective {m n s : ℕ} [NeZero m] :
    Function.Injective (rotatePref : (Fin n → Fin s → Fin m) → Fin n → Fin s → Fin m) := by
  intro A₁ A₂ h
  funext c
  exact rotateTuple_injective (by simpa [rotatePref_apply] using congrFun h c)

/-- `rotatePref` is bijective. -/
theorem rotatePref_bijective {m n s : ℕ} [NeZero m] :
    Function.Bijective (rotatePref : (Fin n → Fin s → Fin m) → Fin n → Fin s → Fin m) :=
  ⟨rotatePref_injective,
    fun B ↦ ⟨fun c i ↦ B c i - 1, funext fun c ↦ funext fun i ↦ by simp⟩⟩

end RotationMaps

/-! ### 2. Equivariance lemma -/

section Equivariance

/-- Rotating a `circularGapTuple` shifts its anchor by `1` and fixes its increment vector. -/
theorem rotateTuple_circularGapTuple {m s : ℕ} [NeZero m] (a : Fin m)
    (κ : Fin (s - 1) → ℕ) :
    rotateTuple (circularGapTuple a κ) = circularGapTuple (a + 1) κ := by
  funext j
  simp only [rotateTuple_apply, circularGapTuple_def]
  exact add_right_comm _ _ _

/-- Clockwise rotation preserves the `IsCircularGapTuple` predicate. -/
theorem isCircularGapTuple_rotateTuple_iff {m s d : ℕ} [NeZero m] {t : Fin s → Fin m} :
    IsCircularGapTuple m s d (rotateTuple t) ↔ IsCircularGapTuple m s d t := by
  rw [isCircularGapTuple_def, isCircularGapTuple_def]
  constructor
  · rintro ⟨a, κ, hκ, ht⟩
    refine ⟨a - 1, κ, hκ, rotateTuple_injective ?_⟩
    rw [ht, rotateTuple_circularGapTuple, sub_add_cancel]
  · rintro ⟨a, κ, hκ, rfl⟩
    exact ⟨a + 1, κ, hκ, rotateTuple_circularGapTuple a κ⟩

/-- Clockwise rotation preserves membership in `circularGapTuples m s d`. -/
theorem mem_circularGapTuples_rotateTuple_iff {m s d : ℕ} [NeZero m] {t : Fin s → Fin m} :
    rotateTuple t ∈ circularGapTuples m s d ↔ t ∈ circularGapTuples m s d := by
  rw [mem_circularGapTuples_iff, mem_circularGapTuples_iff]
  exact isCircularGapTuple_rotateTuple_iff

/-- Clockwise rotation preserves `IsCircularPreference`. -/
theorem isCircularPreference_rotatePref_iff {m n s d : ℕ} [NeZero m]
    {A : Fin n → Fin s → Fin m} :
    IsCircularPreference m n s d (rotatePref A) ↔ IsCircularPreference m n s d A := by
  simp only [isCircularPreference_def, rotatePref_apply, isCircularGapTuple_rotateTuple_iff]

/-- Clockwise rotation preserves membership in $\mathcal{C}_m^{s,d}$. -/
theorem rotatePref_mem_circularPreferences_iff {m n s d : ℕ} [NeZero m]
    {A : Fin n → Fin s → Fin m} :
    rotatePref A ∈ circularPreferences m n s d ↔ A ∈ circularPreferences m n s d := by
  rw [mem_circularPreferences_iff, mem_circularPreferences_iff]
  exact isCircularPreference_rotatePref_iff

/-- Equivariance of the empty spot $E(\rho A) = \rho(E(A))$ when `n = m - 1`. -/
theorem emptySpot_rotatePref {m n s : ℕ} [NeZero m] (hs : 1 ≤ s)
    (A : Fin n → Fin s → Fin m) (hn : n = m - 1) :
    emptySpot hs (rotatePref A) = rotateSpot (emptySpot hs A) := by
  rw [emptySpot_eq_iff hs (rotatePref A) hn]
  have hrot : rotatePref A = fun c i ↦ A c i + 1 := by
    funext c i
    simp
  intro hmem
  rw [hrot, occupiedSet_rotate, rotateSpot_apply, Finset.mem_image] at hmem
  obtain ⟨x, hx, hxeq⟩ := hmem
  have hx_eq : x = emptySpot hs A := add_right_cancel hxeq
  have hnm : n < m := by
    have hm_pos : 0 < m := NeZero.pos m
    omega
  exact emptySpot_notMem_occupiedSet hs A hnm (hx_eq ▸ hx)

end Equivariance

/-! ### 3. Rotational equidistribution -/

section Equidistribution

/-- Rotating preferences bijectively maps the fiber `{E = j}` to `{E = rotateSpot j}`. -/
theorem card_filter_circularPreferences_emptySpot_eq_succ {m n s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hn : n = m - 1) (j : Fin m) :
    ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = j).card =
      ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = rotateSpot j).card := by
  refine Finset.card_bij (fun A _ ↦ rotatePref A) (fun A hA ↦ ?_)
    (fun _ _ _ _ h ↦ rotatePref_injective h) (fun B hB ↦ ?_)
  · simp only [Finset.mem_filter] at hA ⊢
    exact ⟨rotatePref_mem_circularPreferences_iff.mpr hA.1,
      by rw [emptySpot_rotatePref hs A hn, hA.2]⟩
  · simp only [Finset.mem_filter] at hB
    obtain ⟨A, rfl⟩ := rotatePref_bijective.surjective B
    refine ⟨A, Finset.mem_filter.mpr ⟨rotatePref_mem_circularPreferences_iff.mp hB.1, ?_⟩, rfl⟩
    exact rotateSpot_injective (by rw [← emptySpot_rotatePref hs A hn, hB.2])

/-- All spots `j₁, j₂ : Fin m` have the same number of preferences in $\mathcal{C}_m^{s,d}$
leaving them empty when `n = m - 1`. -/
theorem card_filter_circularPreferences_emptySpot_eq_const {m n s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hn : n = m - 1) (j₁ j₂ : Fin m) :
    ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = j₁).card =
      ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = j₂).card := by
  have hshift : ∀ (k : ℕ) (j : Fin m),
      ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = j).card =
        ((circularPreferences m n s d).filter fun A ↦
          emptySpot hs A = j + Fin.ofNat m k).card := by
    intro k
    induction k with
    | zero =>
      intro j
      have h0 : Fin.ofNat m 0 = 0 := by
        ext
        simp
      rw [h0, add_zero]
    | succ k ih =>
      intro j
      rw [ih j, card_filter_circularPreferences_emptySpot_eq_succ hs hn (j + Fin.ofNat m k)]
      have hsucc : rotateSpot (j + Fin.ofNat m k) = j + Fin.ofNat m (k + 1) := by
        rw [rotateSpot_apply, add_assoc]
        congr 1
        ext
        simp only [Fin.val_add, Fin.val_one', Fin.val_ofNat]
        rw [Nat.mod_add_mod, Nat.add_mod_mod]
      rw [hsucc]
  have hcast : Fin.ofNat m (j₂ - j₁).val = j₂ - j₁ := by
    ext
    simp
  have hres := hshift (j₂ - j₁).val j₁
  rw [hcast, add_sub_cancel] at hres
  exact hres

/-- Partitioning $\mathcal{C}_m^{s,d}$ by `emptySpot hs A` yields
`m * #{A ∈ C | E(A) = j} = |C|` when `n = m - 1`. -/
theorem mul_card_filter_circularPreferences_emptySpot {m n s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hn : n = m - 1) (j : Fin m) :
    m * ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = j).card =
      (circularPreferences m n s d).card := by
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := emptySpot hs) (s := circularPreferences m n s d)
    (t := (Finset.univ : Finset (Fin m))) (fun A _ ↦ Finset.mem_univ _)
  have hconst : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = k).card =
        ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = j).card :=
    fun k _ ↦ card_filter_circularPreferences_emptySpot_eq_const hs hn k j
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  exact hsum.symm

end Equidistribution

/-! ### 4. Closed formula and two-choice corollaries -/

section ClosedFormulaTheorems

/-- **Closed formula**: for `1 ≤ s`, `1 ≤ d`, `s * d ≤ m`, and `n = m - 1`, every spot
`j : Fin m` is left empty by exactly
`m ^ (n - 1) * ((m - s * d + s - 1).choose (s - 1)) ^ n` preferences in $\mathcal{C}_m^{s,d}$. -/
theorem card_circularPreferences_emptySpot_eq {m n s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hmsd : s * d ≤ m) (hn : n = m - 1) (j : Fin m) :
    ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = j).card =
      m ^ (n - 1) * ((m - s * d + s - 1).choose (s - 1)) ^ n := by
  have hmul := mul_card_filter_circularPreferences_emptySpot (d := d) hs hn j
  rw [card_circularPreferences_of_le hs hd hmsd] at hmul
  have hm_pos : 0 < m := NeZero.pos m
  have hrhs : (m * (m - s * d + s - 1).choose (s - 1)) ^ n =
      m * (m ^ (n - 1) * ((m - s * d + s - 1).choose (s - 1)) ^ n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hm1 : m = 1 := by
        have hsd1 : 1 ≤ s * d := Nat.mul_pos hs hd
        omega
      simp [hm1]
    · rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn_pos]
  rw [hrhs] at hmul
  exact Nat.eq_of_mul_eq_mul_left hm_pos hmul

/-- Vanishing case: when `m < s * d` and `1 ≤ n`, no circular preferences exist, so every
empty-spot fiber has cardinality `0`. -/
theorem card_circularPreferences_emptySpot_eq_zero_of_lt {m n s d : ℕ} [NeZero m]
    (hs : 1 ≤ s) (hd : 1 ≤ d) (hmsd : m < s * d) (hn_pos : 1 ≤ n) (j : Fin m) :
    ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = j).card = 0 := by
  have hle : ((circularPreferences m n s d).filter fun A ↦ emptySpot hs A = j).card ≤
      (circularPreferences m n s d).card :=
    Finset.card_filter_le _ _
  rw [card_circularPreferences m n s d hs hd,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hmsd h)),
    zero_pow (Nat.ne_of_gt hn_pos)] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- **Two-choice specialization**: for `s = 2`, `m = n + 1`, `1 ≤ d`, and `2 * d ≤ n + 1`,
every spot `j : Fin (n + 1)` is left empty by `(n + 1) ^ (n - 1) * (n + 2 - 2 * d) ^ n`
preferences.

Note: over `ℕ`, `n + 2 - 2 * d` faithfully guards the truncated subtraction in `(n - 2 * d) + 2`
at the boundary case `2 * d = n + 1` (e.g., `n = 1, d = 1` or `n = 3, d = 2`). -/
theorem card_circularPreferences_two_choices {n d : ℕ} (hd : 1 ≤ d)
    (hnd : 2 * d ≤ n + 1) (j : Fin (n + 1)) :
    ((circularPreferences (n + 1) n 2 d).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card =
      (n + 1) ^ (n - 1) * (n + 2 - 2 * d) ^ n := by
  rw [card_circularPreferences_emptySpot_eq (by decide : 1 ≤ 2) hd hnd
    (Nat.add_sub_cancel n 1).symm j]
  have hchoose : (n + 1 - 2 * d + 2 - 1).choose (2 - 1) = n + 2 - 2 * d := by
    rw [show 2 - 1 = 1 by decide, Nat.choose_one_right]
    omega
  rw [hchoose]

/-- Two-choice formula written with `(n - 2 * d + 2) ^ n` under the stricter bound `2 * d ≤ n`. -/
theorem card_circularPreferences_two_choices_of_le {n d : ℕ} (hd : 1 ≤ d)
    (hnd : 2 * d ≤ n) (j : Fin (n + 1)) :
    ((circularPreferences (n + 1) n 2 d).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card =
      (n + 1) ^ (n - 1) * (n - 2 * d + 2) ^ n := by
  rw [card_circularPreferences_two_choices hd (by omega) j,
    show n + 2 - 2 * d = n - 2 * d + 2 by omega]

/-- At `s = 2` and `d = 1` (`1 ≤ n`), every spot is left empty by `(n + 1) ^ (n - 1) * n ^ n`
circular preferences. -/
theorem card_circularPreferences_two_choices_d1 (n : ℕ) (hn : 1 ≤ n)
    (j : Fin (n + 1)) :
    ((circularPreferences (n + 1) n 2 1).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card =
      (n + 1) ^ (n - 1) * n ^ n := by
  rw [card_circularPreferences_two_choices (by decide : 1 ≤ 1) (by omega) j,
    show n + 2 - 2 * 1 = n by omega]

/-- Factorization at `s = 2`, `d = 1` via classical parking functions: the number of circular
preferences leaving `j` empty equals `(parkingFunctions n).card * n ^ n`. -/
theorem card_circularPreferences_two_choices_d1_eq_parkingFunctions (n : ℕ) (hn : 1 ≤ n)
    (j : Fin (n + 1)) :
    ((circularPreferences (n + 1) n 2 1).filter
        fun A ↦ emptySpot (by decide : 1 ≤ 2) A = j).card =
      (parkingFunctions n).card * n ^ n := by
  rw [card_circularPreferences_two_choices_d1 n hn j, card_parkingFunctions]

end ClosedFormulaTheorems

end Papers.arxiv_2609_23607
