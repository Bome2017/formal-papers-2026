module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Menezes, "Sharp Bounds for Discrete
   Cube Skeletons", arXiv:2607.15502v2, https://arxiv.org/abs/2607.15502. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Base-`h` Digit Sets and Simultaneous Radius Matching

This module formalizes the corrected Thornton base-`h` digit-set construction in Lean with
standard axioms. For dimension `n ≥ 1` and base `h ≥ 2`, the finite set `digitSet n h ⊂ ℤ`
consists of all integer linear combinations `∑_{q < 2n} a_q h^q` with digits bounded in
`[-2(h - 1), 2(h - 1)]` and at least one vanishing coefficient (`∏_{q < 2n} a_q = 0`).

We establish the exact polynomial difference bound `(4h - 3)^{2n} - (4h - 4)^{2n}` and the
resulting `O_n(h^{2n - 1})` cardinality bound on `digitSet n h`, together with simultaneous
radius matching: for every tuple `x ∈ {1, …, h^{2n} - 1}^n`, choosing a bijection from the `n`
coordinates to the `n` adjacent even-odd digit pairs produces an integer radius
`1 ≤ r < h^{2n}` such that both `x_j - r` and `x_j + r` belong to `digitSet n h` for all `j`.

## Main declarations

* `Papers.«arxiv-2607.15502».digitSet`: the finite set `D_h ⊂ ℤ` of zero-digit base-`h` linear
  combinations with coefficients in `[-2(h - 1), 2(h - 1)]`.
* `Papers.«arxiv-2607.15502».digitSet_def`: definitional unfolding lemma for `digitSet`.
* `Papers.«arxiv-2607.15502».mem_digitSet`: characterization of membership in `digitSet n h`.
* `Papers.«arxiv-2607.15502».card_digitSet_le_sub_pow`: explicit bound
  `(digitSet n h).card ≤ (4 * h - 3) ^ (2 * n) - (4 * h - 4) ^ (2 * n)` for `2 ≤ h`.
* `Papers.«arxiv-2607.15502».card_digitSet_le_mul_pow`: monomial bound
  `(digitSet n h).card ≤ (2 * n * 4 ^ (2 * n - 1)) * h ^ (2 * n - 1)` for `1 ≤ n` and `2 ≤ h`.
* `Papers.«arxiv-2607.15502».exists_radius_mem_digitSet`: existence of a positive radius
  `1 ≤ r < h ^ (2 * n)` placing `x j - r` and `x j + r` inside `digitSet n h` for every `j`.
* `Papers.«arxiv-2607.15502».exists_digit_set_bound`: existential formulation of the `O_n(h^{2n-1})`
  digit-set construction and simultaneous radius matching.

## Source correspondence

In `main.tex` (`arXiv:2607.15502v2`), Section 5:
* `\label{lem:digits}` (Lemma 5.1, digit construction): `digitSet`, `card_digitSet_le_sub_pow`,
  `card_digitSet_le_mul_pow`, `exists_radius_mem_digitSet`, `exists_digit_set_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2607_15502

/-- For dimension parameter `n` and base `h`, the finite subset `D_h ⊂ ℤ` of integer linear
combinations `∑_{q < 2n} a_q h^q` whose coefficients satisfy `-2(h - 1) ≤ a_q ≤ 2(h - 1)` for
every `q` and `∏_{q < 2n} a_q = 0`. -/
def digitSet (n h : ℕ) : Finset ℤ :=
  ((Fintype.piFinset fun _ : Fin (2 * n) ↦
      Finset.Icc (-2 * ((h : ℤ) - 1)) (2 * ((h : ℤ) - 1))).filter
    fun a ↦ (∏ q : Fin (2 * n), a q) = 0).image
    fun a ↦ ∑ q : Fin (2 * n), a q * (h : ℤ) ^ q.val

/-- Unfolding equation for `digitSet`. -/
theorem digitSet_def (n h : ℕ) :
    digitSet n h =
      ((Fintype.piFinset fun _ : Fin (2 * n) ↦
          Finset.Icc (-2 * ((h : ℤ) - 1)) (2 * ((h : ℤ) - 1))).filter
        fun a ↦ (∏ q : Fin (2 * n), a q) = 0).image
        fun a ↦ ∑ q : Fin (2 * n), a q * (h : ℤ) ^ q.val :=
  rfl

/-- An integer belongs to `digitSet n h` if and only if it can be written as
`∑_{q < 2n} a_q h^q` with every coefficient in `[-2(h - 1), 2(h - 1)]` and vanishing product
`∏_{q < 2n} a_q = 0`. -/
@[simp, grind =]
theorem mem_digitSet {n h : ℕ} {z : ℤ} :
    z ∈ digitSet n h ↔
      ∃ a : Fin (2 * n) → ℤ,
        (∀ q : Fin (2 * n), -2 * ((h : ℤ) - 1) ≤ a q ∧ a q ≤ 2 * ((h : ℤ) - 1)) ∧
          (∏ q : Fin (2 * n), a q) = 0 ∧
          z = ∑ q : Fin (2 * n), a q * (h : ℤ) ^ q.val := by
  simp only [digitSet, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ⟨ha, hprod⟩, rfl⟩
    exact ⟨a, ha, hprod, rfl⟩
  · rintro ⟨a, ha, hprod, rfl⟩
    exact ⟨a, ⟨ha, hprod⟩, rfl⟩

/-- For any `n : ℕ` and base `h ≥ 2`, the cardinality of `digitSet n h` is at most the number
`(4h - 3)^{2n} - (4h - 4)^{2n}` of coefficient tuples in `[-2(h - 1), 2(h - 1)]^{2n}` having at
least one zero entry. -/
theorem card_digitSet_le_sub_pow (n : ℕ) {h : ℕ} (hh : 2 ≤ h) :
    (digitSet n h).card ≤ (4 * h - 3) ^ (2 * n) - (4 * h - 4) ^ (2 * n) := by
  let I : Finset ℤ := Finset.Icc (-2 * ((h : ℤ) - 1)) (2 * ((h : ℤ) - 1))
  let P : Finset (Fin (2 * n) → ℤ) := Fintype.piFinset fun _ : Fin (2 * n) ↦ I
  let Z : Finset (Fin (2 * n) → ℤ) := P.filter fun a ↦ (∏ q : Fin (2 * n), a q) = 0
  let NZ : Finset (Fin (2 * n) → ℤ) := Fintype.piFinset fun _ : Fin (2 * n) ↦ I.erase 0
  have hI_card : I.card = 4 * h - 3 := by
    rw [Int.card_Icc]
    omega
  have h0_mem : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hI0_card : (I.erase 0).card = 4 * h - 4 := by
    rw [Finset.card_erase_of_mem h0_mem, hI_card]
    omega
  have hP_card : P.card = (4 * h - 3) ^ (2 * n) := by
    rw [Fintype.card_piFinset_const, hI_card]
  have hNZ_card : NZ.card = (4 * h - 4) ^ (2 * n) := by
    rw [Fintype.card_piFinset_const, hI0_card]
  have hdisj : Disjoint Z NZ := by
    refine Finset.disjoint_left.mpr fun a haZ haNZ ↦ ?_
    have hprod : (∏ q : Fin (2 * n), a q) = 0 := (Finset.mem_filter.mp haZ).2
    obtain ⟨q, _, hq0⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact (Finset.mem_erase.mp (Fintype.mem_piFinset.mp haNZ q)).1 hq0
  have hunion_sub : Z ∪ NZ ⊆ P :=
    Finset.union_subset (Finset.filter_subset _ _)
      (Fintype.piFinset_subset _ _ fun _ ↦ Finset.erase_subset _ _)
  have hsum_le : Z.card + NZ.card ≤ P.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion_sub
  have himg_le : (digitSet n h).card ≤ Z.card := Finset.card_image_le
  omega

private lemma succ_pow_le_pow_add_mul (v : ℕ) :
    ∀ k : ℕ, (v + 1) ^ (k + 1) ≤ v ^ (k + 1) + (k + 1) * (v + 1) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := succ_pow_le_pow_add_mul v k
    calc (v + 1) ^ (k + 2)
        = (v + 1) ^ (k + 1) * v + (v + 1) ^ (k + 1) := by ring
      _ ≤ (v ^ (k + 1) + (k + 1) * (v + 1) ^ k) * v + (v + 1) ^ (k + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right v ih) _
      _ = v ^ (k + 2) + (k + 1) * (v + 1) ^ k * v + (v + 1) ^ (k + 1) := by ring
      _ ≤ v ^ (k + 2) + (k + 1) * (v + 1) ^ k * (v + 1) + (v + 1) ^ (k + 1) := by
          have hv : (k + 1) * (v + 1) ^ k * v ≤ (k + 1) * (v + 1) ^ k * (v + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ v)
          omega
      _ = v ^ (k + 2) + (k + 2) * (v + 1) ^ (k + 1) := by ring

private lemma succ_pow_sub_pow_le_succ (v k : ℕ) :
    (v + 1) ^ (k + 1) - v ^ (k + 1) ≤ (k + 1) * (v + 1) ^ k := by
  have h := succ_pow_le_pow_add_mul v k
  omega

/-- Explicit polynomial cardinality bound on `digitSet n h`: for `n ≥ 1` and `h ≥ 2`,
`(digitSet n h).card ≤ (2 * n * 4 ^ (2 * n - 1)) * h ^ (2 * n - 1)`. -/
theorem card_digitSet_le_mul_pow {n : ℕ} (hn : 1 ≤ n) {h : ℕ} (hh : 2 ≤ h) :
    (digitSet n h).card ≤ (2 * n * 4 ^ (2 * n - 1)) * h ^ (2 * n - 1) := by
  have hm : 2 * n - 1 + 1 = 2 * n := by omega
  have hv : 4 * h - 4 + 1 = 4 * h - 3 := by omega
  calc (digitSet n h).card
      ≤ (4 * h - 3) ^ (2 * n) - (4 * h - 4) ^ (2 * n) := card_digitSet_le_sub_pow n hh
    _ = (4 * h - 4 + 1) ^ (2 * n - 1 + 1) - (4 * h - 4) ^ (2 * n - 1 + 1) := by rw [hm, hv]
    _ ≤ (2 * n - 1 + 1) * (4 * h - 4 + 1) ^ (2 * n - 1) :=
        succ_pow_sub_pow_le_succ (4 * h - 4) (2 * n - 1)
    _ = 2 * n * (4 * h - 3) ^ (2 * n - 1) := by rw [hm, hv]
    _ ≤ 2 * n * (4 * h) ^ (2 * n - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (2 * n * 4 ^ (2 * n - 1)) * h ^ (2 * n - 1) := by
        rw [Nat.mul_pow, ← Nat.mul_assoc]

private def baseDigit (h t q : ℕ) : ℕ :=
  (t / h ^ q) % h

private lemma baseDigit_lt {h : ℕ} (hh : 0 < h) (t q : ℕ) : baseDigit h t q < h :=
  Nat.mod_lt _ hh

private lemma sum_baseDigit {h : ℕ} (hh : 0 < h) :
    ∀ (m t : ℕ), t < h ^ m → ∑ q : Fin m, baseDigit h t q.val * h ^ q.val = t
  | 0, t, ht => by
    simp only [Nat.pow_zero, Nat.lt_one_iff] at ht
    simp [ht]
  | m + 1, t, ht => by
    rw [Fin.sum_univ_succ]
    have h0 : baseDigit h t (0 : Fin (m + 1)).val * h ^ (0 : Fin (m + 1)).val = t % h := by
      simp [baseDigit]
    have hstep : ∀ q : Fin m,
        baseDigit h t q.succ.val * h ^ q.succ.val =
          (baseDigit h (t / h) q.val * h ^ q.val) * h := by
      intro q
      simp only [baseDigit, Fin.val_succ, Nat.pow_succ]
      rw [Nat.mul_comm (h ^ q.val) h, ← Nat.div_div_eq_div_mul]
      ring
    simp_rw [h0, hstep, ← Finset.sum_mul]
    have hdiv_lt : t / h < h ^ m := by
      rw [Nat.pow_succ'] at ht
      exact Nat.div_lt_of_lt_mul ht
    rw [sum_baseDigit hh m (t / h) hdiv_lt]
    exact Nat.mod_add_div' t h

private lemma int_eq_sum_baseDigit {h m : ℕ} (hh : 0 < h) {z : ℤ}
    (hz0 : 0 ≤ z) (hzm : z < (h : ℤ) ^ m) :
    ∑ q : Fin m, (baseDigit h z.toNat q.val : ℤ) * (h : ℤ) ^ q.val = z := by
  have hz_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  have hlt : z.toNat < h ^ m := by
    have hcast : (z.toNat : ℤ) < ((h ^ m : ℕ) : ℤ) := by
      rw [hz_eq, Nat.cast_pow]
      exact hzm
    exact Nat.cast_lt.mp hcast
  have hnat := congrArg (Nat.cast (R := ℤ)) (sum_baseDigit hh m z.toNat hlt)
  push_cast at hnat
  exact hnat.trans hz_eq

private lemma abs_sum_mul_pow_le {H : ℤ} (hH : 0 ≤ H) :
    ∀ {m : ℕ} {c : Fin m → ℤ}, (∀ q : Fin m, |c q| ≤ H - 1) →
      |∑ q : Fin m, c q * H ^ q.val| ≤ H ^ m - 1
  | 0, _, _ => by simp
  | k + 1, c, hc => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih := abs_sum_mul_pow_le hH (m := k) (c := fun i ↦ c i.castSucc)
      (fun i ↦ hc i.castSucc)
    have hpow : 0 ≤ H ^ k := pow_nonneg hH k
    have hlast : |c (Fin.last k) * H ^ k| ≤ (H - 1) * H ^ k := by
      rw [abs_mul, abs_of_nonneg hpow]
      exact mul_le_mul_of_nonneg_right (hc (Fin.last k)) hpow
    calc |(∑ i : Fin k, c i.castSucc * H ^ i.val) + c (Fin.last k) * H ^ k|
        ≤ |∑ i : Fin k, c i.castSucc * H ^ i.val| + |c (Fin.last k) * H ^ k| :=
          abs_add_le _ _
      _ ≤ (H ^ k - 1) + (H - 1) * H ^ k := add_le_add ih hlast
      _ = H ^ (k + 1) - 1 := by ring

private lemma sum_mul_pow_ne_zero {H : ℤ} (hH : 1 ≤ H) :
    ∀ {m : ℕ} {c : Fin m → ℤ}, (∀ q : Fin m, |c q| ≤ H - 1) →
      (∃ q : Fin m, c q ≠ 0) → ∑ q : Fin m, c q * H ^ q.val ≠ 0
  | 0, _, _, ⟨q, _⟩ => Fin.elim0 q
  | k + 1, c, hc, ⟨q, hq⟩ => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hlast : c (Fin.last k) = 0
    · rw [hlast, zero_mul, add_zero]
      have hvk : q.val ≠ k := by
        intro hvk
        apply hq
        have hq_eq : q = Fin.last k := Fin.ext hvk
        rw [hq_eq, hlast]
      have hqk : q.val < k := by omega
      let q' : Fin k := ⟨q.val, hqk⟩
      have hq' : c q'.castSucc ≠ 0 := by
        have hcast : q'.castSucc = q := Fin.ext rfl
        rw [hcast]
        exact hq
      exact sum_mul_pow_ne_zero hH (fun i ↦ hc i.castSucc) ⟨q', hq'⟩
    · intro hsum
      have hH0 : 0 ≤ H := by omega
      have hS_le : |∑ i : Fin k, c i.castSucc * H ^ i.val| ≤ H ^ k - 1 :=
        abs_sum_mul_pow_le hH0 (fun i ↦ hc i.castSucc)
      have hpow_pos : 0 < H ^ k := pow_pos (by omega) k
      have h1 : 1 ≤ |c (Fin.last k)| := Int.one_le_abs hlast
      have hL_ge : H ^ k ≤ |c (Fin.last k) * H ^ k| := by
        rw [abs_mul, abs_of_nonneg (le_of_lt hpow_pos)]
        calc H ^ k = 1 * H ^ k := (one_mul _).symm
          _ ≤ |c (Fin.last k)| * H ^ k :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hpow_pos)
      have hL_eq : c (Fin.last k) * H ^ k = -(∑ i : Fin k, c i.castSucc * H ^ i.val) :=
        eq_neg_of_add_eq_zero_right hsum
      have habs_eq : |c (Fin.last k) * H ^ k| = |∑ i : Fin k, c i.castSucc * H ^ i.val| := by
        rw [hL_eq, abs_neg]
      omega

/-- For `n ≥ 1`, `h ≥ 2`, and any tuple `x : Fin n → ℤ` with `1 ≤ x j < h ^ (2 * n)` for all `j`,
there exists an integer radius `1 ≤ r < h ^ (2 * n)` such that both `x j - r` and `x j + r`
belong to `digitSet n h` for every coordinate `j`. -/
theorem exists_radius_mem_digitSet {n : ℕ} (hn : 1 ≤ n) {h : ℕ} (hh : 2 ≤ h) {x : Fin n → ℤ}
    (hx : ∀ j : Fin n, 1 ≤ x j ∧ x j < (h : ℤ) ^ (2 * n)) :
    ∃ r : ℕ, 1 ≤ r ∧ r < h ^ (2 * n) ∧
      ∀ j : Fin n, x j - (r : ℤ) ∈ digitSet n h ∧ x j + (r : ℤ) ∈ digitSet n h := by
  classical
  have hh_pos : 0 < h := by omega
  let d : Fin n → Fin (2 * n) → ℤ := fun j q ↦ (baseDigit h (x j).toNat q.val : ℤ)
  have hd_nonneg : ∀ j q, 0 ≤ d j q := fun j q ↦ Nat.cast_nonneg _
  have hd_le : ∀ j q, d j q ≤ (h : ℤ) - 1 := by
    intro j q
    dsimp only [d]
    have hlt : baseDigit h (x j).toNat q.val < h := baseDigit_lt hh_pos (x j).toNat q.val
    omega
  have hd_sum : ∀ j, ∑ q : Fin (2 * n), d j q * (h : ℤ) ^ q.val = x j := by
    intro j
    exact int_eq_sum_baseDigit hh_pos (by have := (hx j).1; omega) (hx j).2
  let j₀ : Fin n := ⟨0, hn⟩
  have hex_q₀ : ∃ q₀ : Fin (2 * n), d j₀ q₀ ≠ 0 := by
    by_contra! hall
    have hsum0 : x j₀ = 0 := by
      rw [← hd_sum j₀]
      simp [hall]
    have hx1 := (hx j₀).1
    omega
  obtain ⟨q₀, hq₀⟩ := hex_q₀
  let k₀ : Fin n := ⟨q₀.val / 2, by omega⟩
  let π : Fin n ≃ Fin n := Equiv.swap j₀ k₀
  let selCoeff : Fin (2 * n) → ℤ := fun q ↦
    let j := π.symm ⟨q.val / 2, by omega⟩
    if q.val % 2 = 0 then d j q else -d j q
  have hsel_abs : ∀ q : Fin (2 * n), |selCoeff q| ≤ (h : ℤ) - 1 := by
    intro q
    dsimp only [selCoeff]
    split_ifs
    · rw [abs_of_nonneg (hd_nonneg _ _)]
      exact hd_le _ _
    · rw [abs_neg, abs_of_nonneg (hd_nonneg _ _)]
      exact hd_le _ _
  have hsel_q₀ : selCoeff q₀ ≠ 0 := by
    dsimp only [selCoeff]
    have hk₀ : (⟨q₀.val / 2, by omega⟩ : Fin n) = π j₀ := by
      change k₀ = Equiv.swap j₀ k₀ j₀
      exact (Equiv.swap_apply_left j₀ k₀).symm
    rw [hk₀, π.symm_apply_apply]
    split_ifs
    · exact hq₀
    · exact neg_ne_zero.mpr hq₀
  let r₀ : ℤ := ∑ q : Fin (2 * n), selCoeff q * (h : ℤ) ^ q.val
  have hr₀_abs : |r₀| ≤ (h : ℤ) ^ (2 * n) - 1 :=
    abs_sum_mul_pow_le (by omega) hsel_abs
  have hr₀_ne : r₀ ≠ 0 :=
    sum_mul_pow_ne_zero (by omega) hsel_abs ⟨q₀, hsel_q₀⟩
  have hmem_sub : ∀ j : Fin n, x j - r₀ ∈ digitSet n h := by
    intro j
    rw [mem_digitSet]
    refine ⟨fun q ↦ d j q - selCoeff q, ?_, ?_, ?_⟩
    · intro q
      dsimp only
      have hsq := abs_le.mp (hsel_abs q)
      have hd0 := hd_nonneg j q
      have hdh := hd_le j q
      omega
    · let q_even : Fin (2 * n) := ⟨2 * (π j).val, by omega⟩
      refine Finset.prod_eq_zero (Finset.mem_univ q_even) ?_
      have hdiv : (⟨q_even.val / 2, by omega⟩ : Fin n) = π j := by
        ext
        dsimp [q_even]
        omega
      have hmod : q_even.val % 2 = 0 := by
        dsimp [q_even]
        omega
      dsimp only [selCoeff]
      rw [hdiv, π.symm_apply_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
      exact sub_self _
    · simp_rw [sub_mul, Finset.sum_sub_distrib, hd_sum j]
      rfl
  have hmem_add : ∀ j : Fin n, x j + r₀ ∈ digitSet n h := by
    intro j
    rw [mem_digitSet]
    refine ⟨fun q ↦ d j q + selCoeff q, ?_, ?_, ?_⟩
    · intro q
      dsimp only
      have hsq := abs_le.mp (hsel_abs q)
      have hd0 := hd_nonneg j q
      have hdh := hd_le j q
      omega
    · let q_odd : Fin (2 * n) := ⟨2 * (π j).val + 1, by omega⟩
      refine Finset.prod_eq_zero (Finset.mem_univ q_odd) ?_
      have hdiv : (⟨q_odd.val / 2, by omega⟩ : Fin n) = π j := by
        ext
        dsimp [q_odd]
        omega
      have hmod : q_odd.val % 2 ≠ 0 := by
        dsimp [q_odd]
        omega
      dsimp only [selCoeff]
      rw [hdiv, π.symm_apply_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
      exact add_neg_cancel _
    · simp_rw [add_mul, Finset.sum_add_distrib, hd_sum j]
      rfl
  refine ⟨r₀.natAbs, ?_, ?_, ?_⟩
  · have hpos : 0 < r₀.natAbs := Int.natAbs_pos.mpr hr₀_ne
    omega
  · have hcast : ((r₀.natAbs : ℕ) : ℤ) < ((h ^ (2 * n) : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, Nat.cast_pow]
      omega
    exact Nat.cast_lt.mp hcast
  · intro j
    have habs_cast : ((r₀.natAbs : ℕ) : ℤ) = |r₀| := Int.natCast_natAbs r₀
    rcases abs_choice r₀ with hr | hr
    · rw [habs_cast, hr]
      exact ⟨hmem_sub j, hmem_add j⟩
    · rw [habs_cast, hr, sub_neg_eq_add, ← sub_eq_add_neg]
      exact ⟨hmem_add j, hmem_sub j⟩

/-- For every dimension `n ≥ 1`, there exists a constant `C > 0` such that for every base `h ≥ 2`,
one can find a finite set `D ⊂ ℤ` of cardinality at most `C * h ^ (2 * n - 1)` with the property
that every tuple `x ∈ {1, …, h ^ (2 * n) - 1} ^ n` admits a radius `1 ≤ r < h ^ (2 * n)` satisfying
`x j - r ∈ D` and `x j + r ∈ D` for all `j`. -/
theorem exists_digit_set_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h →
      ∃ D : Finset ℤ, (D.card : ℝ) ≤ C * (h : ℝ) ^ (2 * n - 1) ∧
        ∀ x : Fin n → ℤ, (∀ j : Fin n, 1 ≤ x j ∧ x j < (h : ℤ) ^ (2 * n)) →
          ∃ r : ℕ, 1 ≤ r ∧ r < h ^ (2 * n) ∧
            ∀ j : Fin n, x j - (r : ℤ) ∈ D ∧ x j + (r : ℤ) ∈ D := by
  refine ⟨((2 * n * 4 ^ (2 * n - 1) : ℕ) : ℝ), ?_, ?_⟩
  · exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  · intro h hh
    refine ⟨digitSet n h, ?_, fun x hx ↦ exists_radius_mem_digitSet hn hh hx⟩
    calc ((digitSet n h).card : ℝ)
        ≤ (((2 * n * 4 ^ (2 * n - 1)) * h ^ (2 * n - 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (card_digitSet_le_mul_pow hn hh)
      _ = ((2 * n * 4 ^ (2 * n - 1) : ℕ) : ℝ) * (h : ℝ) ^ (2 * n - 1) := by
          rw [Nat.cast_mul, Nat.cast_pow]

end Papers.arxiv_2607_15502
