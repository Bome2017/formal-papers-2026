module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjil P. Saikia, Abhishek Sarma, "On the
   positivity of truncated pentagonal number series and some conjectures of Merca",
   arXiv:2609.25739 (v1), https://arxiv.org/abs/2609.25739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_25739/README.md.
-/

public import Papers.arxiv_2609_25739.CubicDefs
public import Papers.arxiv_2609_25739.Section2
public import Papers.arxiv_2609_25739.Section3

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4: Difference Identities and Theorems 2 and 4 (`overlineSeriesC`, `hatSeriesC`)

Formalization of Section 4, Theorem 2, and Theorem 4 of Saikia and Sarma (`arXiv:2609.25739v1`):

- **Positivity of restricted partition functions**: binary decomposition of every natural number
  into distinct powers of `2` implies `0 < pNu n` and `0 < aDdot n` for every `n : ℕ`.
- **Difference identities**: for every `k ≥ 1`,
  `overlineSeriesC R k = seriesC R (k + 1) + X ^ (genPentagonal k + (2 * k + 1)) * pNuSeries R` and
  `hatSeriesC R k = cubicSeriesC R (k + 1) + X ^ (genPentagonal k + (2 * k + 1)) * aDdotSeries R`.
- **Theorem 2**: nonnegativity `coeff_overlineSeriesC_nonneg`, canonical
  `ℕ⟦X⟧` lift `overlineSeriesC_eq_mk_natCast`, vanishing below `genPentagonal k + (2 * k + 1)`,
  and exact positivity support `coeff_overlineSeriesC_pos_iff`.
- **Theorem 4**: nonnegativity `coeff_hatSeriesC_nonneg`, canonical `ℕ⟦X⟧`
  lift `hatSeriesC_eq_mk_natCast`, vanishing below `genPentagonal k + (2 * k + 1)`, and exact
  positivity support `coeff_hatSeriesC_pos_iff`.

## Main declarations

- `Papers.arxiv_2609_25739.pNu_pos`, `Papers.arxiv_2609_25739.aDdot_pos`.
- `Papers.arxiv_2609_25739.overlineSeriesC_eq_seriesC_succ_add`,
  `Papers.arxiv_2609_25739.hatSeriesC_eq_cubicSeriesC_succ_add`.
- `Papers.arxiv_2609_25739.coeff_overlineSeriesC_nonneg`,
  `Papers.arxiv_2609_25739.overlineSeriesC_eq_mk_natCast`,
  `Papers.arxiv_2609_25739.coeff_overlineSeriesC_eq_zero_of_lt`,
  `Papers.arxiv_2609_25739.coeff_overlineSeriesC_pos_iff`.
- `Papers.arxiv_2609_25739.coeff_hatSeriesC_nonneg`,
  `Papers.arxiv_2609_25739.hatSeriesC_eq_mk_natCast`,
  `Papers.arxiv_2609_25739.coeff_hatSeriesC_eq_zero_of_lt`,
  `Papers.arxiv_2609_25739.coeff_hatSeriesC_pos_iff`.

## Source correspondence

Corresponds to Section 4 (`\label{sec:new}`, `edit.tex:1041–1074`),
Theorem 2 (`\label{thm:main2}`, `edit.tex:187–199`), and Theorem 4 (`\label{thm:main4}`,
`edit.tex:272–284`) in `arXiv:2609.25739v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25739

open PowerSeries Nat.Partition
open scoped Finset

/-! ### Positivity of `p_ν(n)` and `\ddot{a}(n)` -/

private lemma exists_finset_sum_two_pow (n : ℕ) :
    ∃ s : Finset ℕ, (∑ i ∈ s, 2 ^ i) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨∅, by simp⟩
    · have hm : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      obtain ⟨s, hs⟩ := ih (n / 2) hm
      let s' : Finset ℕ := s.image Nat.succ
      have hs' : (∑ j ∈ s', 2 ^ j) = 2 * (n / 2) := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
        have hpow : (∑ a ∈ s, 2 ^ Nat.succ a) = ∑ a ∈ s, 2 * 2 ^ a :=
          Finset.sum_congr rfl fun a _ ↦ by rw [pow_succ']
        rw [hpow, ← Finset.mul_sum, hs]
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · exact ⟨s', by omega⟩
      · have h0 : 0 ∉ s' := by simp [s']
        exact ⟨insert 0 s', by rw [Finset.sum_insert h0, pow_zero, hs']; omega⟩

private lemma boundedRestrictedCount_pos_of_two_le_bound {bound : ℕ → ℕ}
    (hb : ∀ m, 1 ≤ m → 2 ≤ bound m) (n : ℕ) :
    0 < boundedRestrictedCount (fun _ ↦ True) bound n := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_sum_two_pow n
  let l : Multiset ℕ := s.val.map (fun i ↦ 2 ^ i)
  have hl : l.sum = n := hs
  have hnodup : l.Nodup := s.nodup.map (Nat.pow_right_injective (by decide : 1 < 2))
  rw [boundedRestrictedCount_def, Nat.card_pos_iff]
  refine ⟨⟨Nat.Partition.ofSums n l hl, fun m hm ↦ ?_⟩, Finite.of_fintype _⟩
  have hm1 : 1 ≤ m := (Nat.Partition.ofSums n l hl).parts_pos hm
  have hcnt : (Nat.Partition.ofSums n l hl).parts.count m = l.count m :=
    Nat.Partition.count_ofSums_of_ne_zero hl (by omega)
  have hle1 : l.count m ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup m
  have hb2 : 2 ≤ bound m := hb m hm1
  exact ⟨trivial, by omega⟩

/-- Strict positivity $p_\nu(n) > 0$ for every $n \in \mathbb{N}$. -/
theorem pNu_pos (n : ℕ) : 0 < pNu n := by
  rw [pNu_def]
  exact boundedRestrictedCount_pos_of_two_le_bound
    (fun m hm ↦ by rw [valTwo_two_mul (by omega)]; omega) n

/-- Strict positivity $\ddot{a}(n) > 0$ for every $n \in \mathbb{N}$. -/
theorem aDdot_pos (n : ℕ) : 0 < aDdot n := by
  rw [aDdot_def]
  exact boundedRestrictedCount_pos_of_two_le_bound (fun _ _ ↦ by omega) n

/-! ### Difference Identities for `\overline{C}_k` and `\hat{C}_k` -/

private lemma pentagonal_natCast_add_one (k : ℕ) :
    pentagonal ((k : ℤ) + 1) = genPentagonal k + (2 * k + 1) := by
  have h1 := two_mul_natCast_pentagonal ((k : ℤ) + 1)
  have h2 : (2 : ℤ) * (genPentagonal k : ℤ) = (k : ℤ) * (3 * (k : ℤ) + 1) := by
    exact_mod_cast two_mul_genPentagonal k
  zify
  linarith

private lemma add_two_mul_add_one_lt_genPentagonal_succ (k : ℕ) :
    genPentagonal k + (2 * k + 1) < genPentagonal (k + 1) := by
  have h1 := two_mul_genPentagonal k
  have h2 := two_mul_genPentagonal (k + 1)
  nlinarith

private lemma overline_sub_succ_factor (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (P : R⟦X⟧) :
    (-1 : R⟦X⟧) ^ (k - 1) *
        (1 - invPentagonalSeries R *
          ∑ r ∈ Finset.Icc (-(k : ℤ)) k,
            ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) * P =
      (-1 : R⟦X⟧) ^ (k + 1) *
        (1 - invPentagonalSeries R *
          ∑ r ∈ Finset.Icc (1 - ((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ),
            ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r) * P +
      (X : R⟦X⟧) ^ (genPentagonal k + (2 * k + 1)) * (P * invPentagonalSeries R) := by
  have hIcc : Finset.Icc (1 - ((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ) =
      insert ((k : ℤ) + 1) (Finset.Icc (-(k : ℤ)) k) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnot : (k : ℤ) + 1 ∉ Finset.Icc (-(k : ℤ)) k := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnot]
  have hpow_eq : (-1 : R⟦X⟧) ^ (k - 1) = (-1 : R⟦X⟧) ^ (k + 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
    simp
  have hsgn : (-1 : R⟦X⟧) ^ (k + 1) * ((((k : ℤ) + 1).negOnePow : ℤ) : R⟦X⟧) = 1 := by
    rw [Int.coe_negOnePow]
    have hnat : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hnat, ← mul_pow]
    simp
  rw [hpow_eq, pentagonal_natCast_add_one]
  set S₁ : R⟦X⟧ :=
    ∑ r ∈ Finset.Icc (-(k : ℤ)) k, ((r.negOnePow : ℤ) : R⟦X⟧) * (X : R⟦X⟧) ^ pentagonal r
  set E : ℕ := genPentagonal k + (2 * k + 1)
  set c : R⟦X⟧ := ((((k : ℤ) + 1).negOnePow : ℤ) : R⟦X⟧)
  calc
    (-1 : R⟦X⟧) ^ (k + 1) * (1 - invPentagonalSeries R * S₁) * P
        = (-1 : R⟦X⟧) ^ (k + 1) * (1 - invPentagonalSeries R * (c * (X : R⟦X⟧) ^ E + S₁)) * P +
            ((-1 : R⟦X⟧) ^ (k + 1) * c) * (X : R⟦X⟧) ^ E * (P * invPentagonalSeries R) := by
          ring
    _ = (-1 : R⟦X⟧) ^ (k + 1) * (1 - invPentagonalSeries R * (c * (X : R⟦X⟧) ^ E + S₁)) * P +
          (X : R⟦X⟧) ^ E * (P * invPentagonalSeries R) := by
        rw [hsgn, one_mul]

/-- Difference identity
$\overline{C}_k(q) = C_{k+1}(q) + q^{g_k + (2k + 1)} \sum_{n \ge 0} p_\nu(n) q^n$
for every `k ≥ 1`. -/
theorem overlineSeriesC_eq_seriesC_succ_add (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    overlineSeriesC R k =
      seriesC R (k + 1) + (X : R⟦X⟧) ^ (genPentagonal k + (2 * k + 1)) * pNuSeries R := by
  rw [overlineSeriesC_def, seriesC_def, pNuSeries_eq_prodOneSubPow_mul_inv]
  exact overline_sub_succ_factor R hk _

/-- Difference identity
$\hat{C}_k(q) = \tilde{C}_{k+1}(q) + q^{g_k + (2k + 1)} \sum_{n \ge 0} \ddot{a}(n) q^n$
for every `k ≥ 1`. -/
theorem hatSeriesC_eq_cubicSeriesC_succ_add (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    hatSeriesC R k =
      cubicSeriesC R (k + 1) + (X : R⟦X⟧) ^ (genPentagonal k + (2 * k + 1)) * aDdotSeries R := by
  rw [hatSeriesC_def, cubicSeriesC_def, aDdotSeries_eq_cubicP_mul_inv]
  exact overline_sub_succ_factor R hk _

/-! ### Theorem 2: Nonnegativity and Positivity of `\overline{C}_k` -/

/-- Nonnegativity of all coefficients of `overlineSeriesC ℤ k`:
for every $k \ge 1$ and $n \ge 0$, `0 ≤ (overlineSeriesC ℤ k).coeff n`. -/
theorem coeff_overlineSeriesC_nonneg {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 ≤ (overlineSeriesC ℤ k).coeff n := by
  rw [overlineSeriesC_eq_seriesC_succ_add ℤ hk, map_add, PowerSeries.coeff_X_pow_mul']
  refine add_nonneg (coeff_seriesC_nonneg (by omega : 1 ≤ k + 1) n) ?_
  split_ifs
  · rw [coeff_pNuSeries]
    exact Int.natCast_nonneg _
  · exact le_rfl

/-- Canonical `ℕ⟦X⟧` coefficient lift of `overlineSeriesC R k`:
for every commutative ring `R` and every `k ≥ 1`, `overlineSeriesC R k` is the image of a power
series with nonnegative integer coefficients. -/
theorem overlineSeriesC_eq_mk_natCast (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    overlineSeriesC R k =
      PowerSeries.mk fun n ↦ (((overlineSeriesC ℤ k).coeff n).toNat : R) := by
  have hcast :
      overlineSeriesC R k = PowerSeries.map (Int.castRingHom R) (overlineSeriesC ℤ k) := by
    rw [map_overlineSeriesC]
  rw [hcast]
  ext n
  rw [coeff_map, coeff_mk]
  have htoNat :
      (((overlineSeriesC ℤ k).coeff n).toNat : ℤ) = (overlineSeriesC ℤ k).coeff n :=
    Int.toNat_of_nonneg (coeff_overlineSeriesC_nonneg hk n)
  have hcast_eq := congrArg (Int.castRingHom R) htoNat
  simpa only [map_natCast] using hcast_eq.symm

/-- All coefficients of `overlineSeriesC R k` (`k ≥ 1`) of degree `< genPentagonal k + (2 * k + 1)`
vanish. -/
theorem coeff_overlineSeriesC_eq_zero_of_lt (R : Type*) [CommRing R] {k n : ℕ} (hk : 1 ≤ k)
    (hn : n < genPentagonal k + (2 * k + 1)) :
    (overlineSeriesC R k).coeff n = 0 := by
  rw [overlineSeriesC_eq_seriesC_succ_add R hk, map_add, PowerSeries.coeff_X_pow_mul']
  have hn' : n < genPentagonal (k + 1) :=
    lt_trans hn (add_two_mul_add_one_lt_genPentagonal_succ k)
  rw [coeff_seriesC_eq_zero_of_lt R hn', ite_eq_right (Nat.not_le.mpr hn), add_zero]

/-- Exact positivity characterization for `overlineSeriesC ℤ k`:
for every $k \ge 1$ and $n \ge 0$,
`0 < (overlineSeriesC ℤ k).coeff n ↔ genPentagonal k + (2 * k + 1) ≤ n`. -/
theorem coeff_overlineSeriesC_pos_iff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 < (overlineSeriesC ℤ k).coeff n ↔ genPentagonal k + (2 * k + 1) ≤ n := by
  constructor
  · intro hpos
    by_contra hlt
    rw [not_le] at hlt
    rw [coeff_overlineSeriesC_eq_zero_of_lt ℤ hk hlt] at hpos
    exact lt_irrefl 0 hpos
  · intro hge
    rw [overlineSeriesC_eq_seriesC_succ_add ℤ hk, map_add, PowerSeries.coeff_X_pow_mul',
      ite_eq_left hge, coeff_pNuSeries]
    have h1 : 0 ≤ (seriesC ℤ (k + 1)).coeff n := coeff_seriesC_nonneg (by omega : 1 ≤ k + 1) n
    have h2 : (0 : ℤ) < (pNu (n - (genPentagonal k + (2 * k + 1))) : ℤ) :=
      Int.natCast_pos.mpr (pNu_pos _)
    linarith

/-! ### Theorem 4: Nonnegativity and Positivity of `\hat{C}_k` -/

/-- Nonnegativity of all coefficients of `hatSeriesC ℤ k`:
for every $k \ge 1$ and $n \ge 0$, `0 ≤ (hatSeriesC ℤ k).coeff n`. -/
theorem coeff_hatSeriesC_nonneg {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 ≤ (hatSeriesC ℤ k).coeff n := by
  rw [hatSeriesC_eq_cubicSeriesC_succ_add ℤ hk, map_add, PowerSeries.coeff_X_pow_mul']
  refine add_nonneg (coeff_cubicSeriesC_nonneg (by omega : 1 ≤ k + 1) n) ?_
  split_ifs
  · rw [coeff_aDdotSeries]
    exact Int.natCast_nonneg _
  · exact le_rfl

/-- Canonical `ℕ⟦X⟧` coefficient lift of `hatSeriesC R k`:
for every commutative ring `R` and every `k ≥ 1`, `hatSeriesC R k` is the image of a power series
with nonnegative integer coefficients. -/
theorem hatSeriesC_eq_mk_natCast (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    hatSeriesC R k =
      PowerSeries.mk fun n ↦ (((hatSeriesC ℤ k).coeff n).toNat : R) := by
  have hcast :
      hatSeriesC R k = PowerSeries.map (Int.castRingHom R) (hatSeriesC ℤ k) := by
    rw [map_hatSeriesC]
  rw [hcast]
  ext n
  rw [coeff_map, coeff_mk]
  have htoNat :
      (((hatSeriesC ℤ k).coeff n).toNat : ℤ) = (hatSeriesC ℤ k).coeff n :=
    Int.toNat_of_nonneg (coeff_hatSeriesC_nonneg hk n)
  have hcast_eq := congrArg (Int.castRingHom R) htoNat
  simpa only [map_natCast] using hcast_eq.symm

/-- All coefficients of `hatSeriesC R k` (`k ≥ 1`) of degree `< genPentagonal k + (2 * k + 1)`
vanish. -/
theorem coeff_hatSeriesC_eq_zero_of_lt (R : Type*) [CommRing R] {k n : ℕ} (hk : 1 ≤ k)
    (hn : n < genPentagonal k + (2 * k + 1)) :
    (hatSeriesC R k).coeff n = 0 := by
  rw [hatSeriesC_eq_cubicSeriesC_succ_add R hk, map_add, PowerSeries.coeff_X_pow_mul']
  have hn' : n < genPentagonal (k + 1) :=
    lt_trans hn (add_two_mul_add_one_lt_genPentagonal_succ k)
  rw [coeff_cubicSeriesC_eq_zero_of_lt R hn', ite_eq_right (Nat.not_le.mpr hn), add_zero]

/-- Exact positivity characterization for `hatSeriesC ℤ k`:
for every $k \ge 1$ and $n \ge 0$,
`0 < (hatSeriesC ℤ k).coeff n ↔ genPentagonal k + (2 * k + 1) ≤ n`. -/
theorem coeff_hatSeriesC_pos_iff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    0 < (hatSeriesC ℤ k).coeff n ↔ genPentagonal k + (2 * k + 1) ≤ n := by
  constructor
  · intro hpos
    by_contra hlt
    rw [not_le] at hlt
    rw [coeff_hatSeriesC_eq_zero_of_lt ℤ hk hlt] at hpos
    exact lt_irrefl 0 hpos
  · intro hge
    rw [hatSeriesC_eq_cubicSeriesC_succ_add ℤ hk, map_add, PowerSeries.coeff_X_pow_mul',
      ite_eq_left hge, coeff_aDdotSeries]
    have h1 : 0 ≤ (cubicSeriesC ℤ (k + 1)).coeff n :=
      coeff_cubicSeriesC_nonneg (by omega : 1 ≤ k + 1) n
    have h2 : (0 : ℤ) < (aDdot (n - (genPentagonal k + (2 * k + 1))) : ℤ) :=
      Int.natCast_pos.mpr (aDdot_pos _)
    linarith

end Papers.arxiv_2609_25739
