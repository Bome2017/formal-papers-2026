module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20135.Defs

import Papers.arxiv_2610_20135.QuadraticPrelims
import Papers.arxiv_2610_20135.SquareClassSets

/-!
# Generating-Series and Combinatorial Setup for `c_ψ(n) (mod 2)`

Series definitions (`geomSeriesZ2`, `rhsZ2`, `divPsiSeriesZ2`), coefficient formulas,
involution parity lemma (`even_card_of_involutive`), quadratic identities, and finite index
sets (`uPosSet`, `uNegSet`) used across the `CPsiParity` proof pipeline.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `geomSeriesZ2`, `rhsZ2`, `divPsiSeriesZ2`: `(ZMod 2)⟦X⟧` power series in Wang's identity.
* `coeff_rhsZ2_pos`, `coeff_zero_rhsZ2`: explicit divisor and quadratic-pair coefficients of
  `rhsZ2`.
* `even_card_of_involutive`, `coeff_mul_zmod2_card_filter`: modulo-`2` counting helpers.
* `uPosSet`, `uNegSet`, `pos_identity_2N`, `neg_identity_2N`: finite index sets and identities.

## Source correspondence

Supporting definitions and setup for Section 2 (`\label{thm:d}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue
open scoped PowerSeries.WithPiTopology

private lemma two_mul_pent_right_nat (r : ℕ) : 2 * (r * (3 * r + 1) / 2) = r * (3 * r + 1) := by
  refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

/-- Geometric series `∑_{k ≥ 0} X^{mk}` in `(ZMod 2)⟦X⟧`. -/
@[expose] noncomputable def geomSeriesZ2 (m : ℕ) (hm : 1 ≤ m := by omega) : (ZMod 2)⟦X⟧ :=
  expand m (by omega) (mk fun _ ↦ (1 : ZMod 2))

/-- Coefficient of `geomSeriesZ2 m hm` at `n`: `1` iff `m ∣ n`. -/
lemma coeff_geomSeriesZ2 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    coeff n (geomSeriesZ2 m hm) = if m ∣ n then 1 else 0 := by
  by_cases hd : m ∣ n
  · obtain ⟨q, rfl⟩ := hd
    simp [geomSeriesZ2, coeff_expand_mul]
  · simp [geomSeriesZ2, coeff_expand_of_not_dvd m (by omega) (mk fun _ ↦ (1 : ZMod 2)) hd, hd]

/-- Coefficient of `X^a * geomSeriesZ2 m hm` at `n`. -/
lemma coeff_X_pow_mul_geomSeriesZ2 (a : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    coeff n ((X : (ZMod 2)⟦X⟧) ^ a * geomSeriesZ2 m hm) = if a ≤ n ∧ m ∣ n - a then 1 else 0 := by
  rw [coeff_X_pow_mul']
  by_cases ha : a ≤ n <;> simp [ha, coeff_geomSeriesZ2 hm]

/-- Right-hand side of the modulo-`2` pentagonal–mock theta identity in `(ZMod 2)⟦X⟧`. -/
@[expose] noncomputable def rhsZ2 : (ZMod 2)⟦X⟧ :=
  let _ : TopologicalSpace (ZMod 2) := ⊥
  (∑' r : ℕ, (X : (ZMod 2)⟦X⟧) ^ (2 * r + 1) * geomSeriesZ2 (2 * r + 1)) +
    (∑' r : ℕ, if hr : r = 0 then 0 else
      (X : (ZMod 2)⟦X⟧) ^ (r * (3 * r + 1) / 2) * geomSeriesZ2 r (Nat.pos_of_ne_zero hr))

/-- Modulo-`2` divisor-count power series `∑_{n ≥ 1} d_{1 mod 3}(24n - 1) q^n` in `(ZMod 2)⟦X⟧`. -/
@[expose] noncomputable def divPsiSeriesZ2 : (ZMod 2)⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else
    (((24 * n - 1).divisors.filter (fun d ↦ d % 3 = 1)).card : ZMod 2)

/-- Coefficient of `divPsiSeriesZ2` at `n`. -/
lemma coeff_divPsiSeriesZ2 (n : ℕ) :
    coeff n divPsiSeriesZ2 =
      if n = 0 then 0 else (((24 * n - 1).divisors.filter (fun d ↦ d % 3 = 1)).card : ZMod 2) := by
  rw [divPsiSeriesZ2, coeff_mk]

section ZMod2Top

/-- Discrete topology on `ZMod 2` for formal power-series summation. -/
local instance instTopologicalSpaceZMod2Setup : TopologicalSpace (ZMod 2) := ⊥

/-- Witness that the discrete topology on `ZMod 2` is discrete. -/
local instance instDiscreteTopologyZMod2Setup : DiscreteTopology (ZMod 2) := ⟨rfl⟩

private lemma coeff_tsum_odd_geomSeriesZ2 {N : ℕ} (hN : 1 ≤ N) :
    coeff N (∑' r : ℕ, (X : (ZMod 2)⟦X⟧) ^ (2 * r + 1) * geomSeriesZ2 (2 * r + 1)) =
      (((N.divisors.filter Odd).card : ZMod 2)) := by
  have hhas : HasSum
      (fun r : ℕ ↦ (X : (ZMod 2)⟦X⟧) ^ (2 * r + 1) * geomSeriesZ2 (2 * r + 1))
      (mk fun n ↦ ∑ r ∈ Finset.range n,
        coeff n ((X : (ZMod 2)⟦X⟧) ^ (2 * r + 1) * geomSeriesZ2 (2 * r + 1))) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro n
    rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
    rw [Finset.mem_range, not_lt] at hr
    rw [coeff_X_pow_mul_geomSeriesZ2, ite_eq_right_iff.mpr (by omega)]
  rw [hhas.tsum_eq, coeff_mk]
  simp_rw [coeff_X_pow_mul_geomSeriesZ2]
  have hsum_card : (∑ r ∈ Finset.range N,
      (if 2 * r + 1 ≤ N ∧ 2 * r + 1 ∣ N - (2 * r + 1) then (1 : ZMod 2) else 0)) =
      (((Finset.range N).filter fun r ↦ 2 * r + 1 ≤ N ∧ 2 * r + 1 ∣ N - (2 * r + 1)).card :
        ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_card]
  congr 1
  refine Finset.card_nbij' (fun r ↦ 2 * r + 1) (fun d ↦ d / 2) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨_, hle, hdvd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
    have hdvdN : 2 * r + 1 ∣ N := by
      have hsub : N - (2 * r + 1) + (2 * r + 1) = N := Nat.sub_add_cancel hle
      rw [← hsub]
      exact dvd_add hdvd (dvd_refl _)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdvdN, by omega⟩, ⟨r, rfl⟩⟩)
  · intro d hd
    obtain ⟨hd_mem, hd_odd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
    obtain ⟨hdvdN, _⟩ := Nat.mem_divisors.mp hd_mem
    obtain ⟨r, rfl⟩ := hd_odd
    have hd2 : (2 * r + 1) / 2 = r := by omega
    have hle : 2 * ((2 * r + 1) / 2) + 1 ≤ N := by
      rw [hd2]
      exact Nat.le_of_dvd (by omega) hdvdN
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hle, ?_⟩)
    · dsimp only; omega
    · dsimp only; rw [hd2]; exact Nat.dvd_sub hdvdN (dvd_refl _)
  · intro r _; dsimp only; omega
  · intro d hd
    obtain ⟨_, hd_odd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
    obtain ⟨r, rfl⟩ := hd_odd
    dsimp only; omega

private lemma coeff_tsum_pent_geomSeriesZ2 {N : ℕ} (hN : 1 ≤ N) :
    coeff N (∑' r : ℕ, if hr : r = 0 then 0 else
      (X : (ZMod 2)⟦X⟧) ^ (r * (3 * r + 1) / 2) * geomSeriesZ2 r (Nat.pos_of_ne_zero hr)) =
      (((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
        3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) = 2 * N).card : ZMod 2) := by
  have hhas : HasSum
      (fun r : ℕ ↦ if hr : r = 0 then 0 else
        (X : (ZMod 2)⟦X⟧) ^ (r * (3 * r + 1) / 2) * geomSeriesZ2 r (Nat.pos_of_ne_zero hr))
      (mk fun n ↦ ∑ r ∈ Finset.range (n + 1),
        coeff n (if hr : r = 0 then (0 : (ZMod 2)⟦X⟧) else
          (X : (ZMod 2)⟦X⟧) ^ (r * (3 * r + 1) / 2) * geomSeriesZ2 r (Nat.pos_of_ne_zero hr))) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro n
    rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (n + 1)) fun r hr ↦ ?_
    rw [Finset.mem_range, not_lt] at hr
    split_ifs with hr0
    · simp
    · have htri_le : r ≤ r * (3 * r + 1) / 2 := by
        have h2 := two_mul_pent_right_nat r
        nlinarith
      rw [coeff_X_pow_mul_geomSeriesZ2, ite_eq_right_iff.mpr (by omega)]
  rw [hhas.tsum_eq, coeff_mk]
  have hsum_Icc : (∑ r ∈ Finset.range (N + 1),
      coeff N (if hr : r = 0 then (0 : (ZMod 2)⟦X⟧) else
        (X : (ZMod 2)⟦X⟧) ^ (r * (3 * r + 1) / 2) * geomSeriesZ2 r (Nat.pos_of_ne_zero hr))) =
      ∑ r ∈ Finset.Icc 1 N,
        (if r * (3 * r + 1) / 2 ≤ N ∧ r ∣ N - r * (3 * r + 1) / 2 then (1 : ZMod 2) else 0) := by
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    have h0 : coeff N (if hr : (0 : ℕ) = 0 then (0 : (ZMod 2)⟦X⟧) else
        (X : (ZMod 2)⟦X⟧) ^ (0 * (3 * 0 + 1) / 2) *
          geomSeriesZ2 0 (Nat.pos_of_ne_zero hr)) = 0 := by
      simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr0 : r ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
    simp only [hr0, ↓reduceDIte]
    rw [coeff_X_pow_mul_geomSeriesZ2]
  rw [hsum_Icc]
  have hsum_card : (∑ r ∈ Finset.Icc 1 N,
      (if r * (3 * r + 1) / 2 ≤ N ∧ r ∣ N - r * (3 * r + 1) / 2 then (1 : ZMod 2) else 0)) =
      (((Finset.Icc 1 N).filter fun r ↦
        r * (3 * r + 1) / 2 ≤ N ∧ r ∣ N - r * (3 * r + 1) / 2).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_card]
  congr 1
  refine Finset.card_nbij'
    (fun r ↦ (r, (N - r * (3 * r + 1) / 2) / r))
    (fun p ↦ p.1) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr_mem, hle, hdvd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
    obtain ⟨hr1, hrN⟩ := Finset.mem_Icc.mp hr_mem
    set j := (N - r * (3 * r + 1) / 2) / r
    have hj_mul : r * j = N - r * (3 * r + 1) / 2 := Nat.mul_div_cancel' hdvd
    have h2 := two_mul_pent_right_nat r
    have htri1 : 1 ≤ r * (3 * r + 1) / 2 := by
      have : 2 ≤ r * (3 * r + 1) := by nlinarith
      omega
    have hj_lt : j < N := by
      have h1 : r * j ≤ N - 1 := by omega
      have h2' : 1 * j ≤ r * j := Nat.mul_le_mul_right j hr1
      omega
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hr_mem, Finset.mem_range.mpr hj_lt⟩, ?_⟩)
    dsimp only
    change 3 * r ^ 2 + r * (2 * j + 1) = 2 * N
    have halg : 3 * r ^ 2 + r * (2 * j + 1) = r * (3 * r + 1) + 2 * (r * j) := by ring
    omega
  · intro p hp
    obtain ⟨hp_mem, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    change 3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) = 2 * N at heq
    obtain ⟨hr_mem, _⟩ := Finset.mem_product.mp hp_mem
    obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr_mem
    have h2 := two_mul_pent_right_nat p.1
    have halg : p.1 * (3 * p.1 + 1) + 2 * (p.1 * p.2) =
        3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) := by ring
    have hsum : p.1 * (3 * p.1 + 1) / 2 + p.1 * p.2 = N := by omega
    have hle : p.1 * (3 * p.1 + 1) / 2 ≤ N := by omega
    have hsub : N - p.1 * (3 * p.1 + 1) / 2 = p.1 * p.2 := by omega
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hr_mem, hle, ⟨p.2, hsub⟩⟩)
  · intro _ _; rfl
  · intro p hp
    obtain ⟨hp_mem, heq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    change 3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) = 2 * N at heq
    obtain ⟨hr_mem, _⟩ := Finset.mem_product.mp hp_mem
    obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr_mem
    have h2 := two_mul_pent_right_nat p.1
    have halg : p.1 * (3 * p.1 + 1) + 2 * (p.1 * p.2) =
        3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) := by ring
    have hsum : p.1 * (3 * p.1 + 1) / 2 + p.1 * p.2 = N := by omega
    ext
    · rfl
    · dsimp only
      rw [show N - p.1 * (3 * p.1 + 1) / 2 = p.1 * p.2 by omega,
        Nat.mul_div_cancel_left _ (by omega)]

/-- Coefficient of `rhsZ2` at `N ≥ 1` in `(ZMod 2)`. -/
lemma coeff_rhsZ2_pos {N : ℕ} (hN : 1 ≤ N) :
    coeff N rhsZ2 =
      (((N.divisors.filter Odd).card : ZMod 2)) +
        (((Finset.Icc 1 N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
          3 * p.1 ^ 2 + p.1 * (2 * p.2 + 1) = 2 * N).card : ZMod 2) := by
  rw [rhsZ2, map_add, coeff_tsum_odd_geomSeriesZ2 hN, coeff_tsum_pent_geomSeriesZ2 hN]

end ZMod2Top

/-- Constant coefficient of `rhsZ2` is `0`. -/
lemma coeff_zero_rhsZ2 : coeff 0 rhsZ2 = 0 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : HasSum
      (fun r : ℕ ↦ (X : (ZMod 2)⟦X⟧) ^ (2 * r + 1) * geomSeriesZ2 (2 * r + 1))
      (mk fun n ↦ ∑ r ∈ Finset.range n,
        coeff n ((X : (ZMod 2)⟦X⟧) ^ (2 * r + 1) * geomSeriesZ2 (2 * r + 1))) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro n
    rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
    rw [Finset.mem_range, not_lt] at hr
    rw [coeff_X_pow_mul_geomSeriesZ2, ite_eq_right_iff.mpr (by omega)]
  have h2 : HasSum
      (fun r : ℕ ↦ if hr : r = 0 then (0 : (ZMod 2)⟦X⟧) else
        (X : (ZMod 2)⟦X⟧) ^ (r * (3 * r + 1) / 2) * geomSeriesZ2 r (Nat.pos_of_ne_zero hr))
      (mk fun n ↦ ∑ r ∈ Finset.range (n + 1),
        coeff n (if hr : r = 0 then (0 : (ZMod 2)⟦X⟧) else
          (X : (ZMod 2)⟦X⟧) ^ (r * (3 * r + 1) / 2) *
            geomSeriesZ2 r (Nat.pos_of_ne_zero hr))) := by
    rw [WithPiTopology.hasSum_iff_hasSum_coeff]
    intro n
    rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range (n + 1)) fun r hr ↦ ?_
    rw [Finset.mem_range, not_lt] at hr
    split_ifs with hr0
    · simp
    · have htri_le : r ≤ r * (3 * r + 1) / 2 := by
        have := two_mul_pent_right_nat r
        nlinarith
      rw [coeff_X_pow_mul_geomSeriesZ2, ite_eq_right_iff.mpr (by omega)]
  rw [rhsZ2, map_add, h1.tsum_eq, h2.tsum_eq, coeff_mk, coeff_mk, Finset.range_zero,
    Finset.sum_empty, Finset.range_one, Finset.sum_singleton]
  simp

/-- Involution parity principle: cardinality of `S` matches its fixed-point set modulo `2`. -/
lemma even_card_of_involutive {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) :
    S.card ≡ (S.filter fun x ↦ f x = x).card [MOD 2] := by
  set Sfix := S.filter fun x ↦ f x = x
  set Smov := S.filter fun x ↦ f x ≠ x
  have hunion : S = Sfix ∪ Smov := by
    ext x
    simp only [Sfix, Smov, Finset.mem_union, Finset.mem_filter]
    by_cases hx : f x = x <;> simp [hx]
  have hdisj : Disjoint Sfix Smov := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Sfix, Smov, Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have heven : Even Smov.card := by
    have haux : ∀ k : ℕ, ∀ T : Finset α, T.card = k →
        (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f (f x) = x) → (∀ x ∈ T, f x ≠ x) → Even T.card := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro T hk hTmem hTinv hTne
        rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · simp
        · have hfx_mem : f x ∈ T := hTmem x hx
          have hfx_ne : f x ≠ x := hTne x hx
          set T' := (T.erase x).erase (f x)
          have hfx_er : f x ∈ T.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx_mem⟩
          have hcard' : T'.card + 2 = T.card := by
            have h1 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one hfx_er
            have h2 := Finset.card_erase_add_one hx
            omega
          have hT'mem : ∀ y ∈ T', f y ∈ T' := by
            intro y hy
            obtain ⟨hy_ne_fx, hy_er⟩ := Finset.mem_erase.mp hy
            obtain ⟨hy_ne_x, hyT⟩ := Finset.mem_erase.mp hy_er
            refine Finset.mem_erase.mpr ⟨fun hfy_fx ↦ hy_ne_x ?_,
              Finset.mem_erase.mpr ⟨fun hfy_x ↦ hy_ne_fx ?_, hTmem y hyT⟩⟩
            · have := congrArg f hfy_fx
              rwa [hTinv y hyT, hTinv x hx] at this
            · have := congrArg f hfy_x
              rwa [hTinv y hyT] at this
          obtain ⟨m, hm⟩ := ih T'.card (by omega) T' rfl hT'mem
            (fun y hy ↦ hTinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
            (fun y hy ↦ hTne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
          exact ⟨m + 1, by omega⟩
    refine haux Smov.card Smov rfl (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨hxS, hfx⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hmem x hxS, fun hffx ↦ hfx ?_⟩
      rw [hinv x hxS] at hffx
      exact hffx.symm
    · exact hinv x (Finset.mem_filter.mp hx).1
    · exact (Finset.mem_filter.mp hx).2
  obtain ⟨m, hm⟩ := heven
  rw [hunion, Finset.card_union_of_disjoint hdisj, hm, Nat.ModEq]
  omega

/-- Convolution coefficient formula in `(ZMod 2)⟦X⟧` via weighted finite filters. -/
lemma coeff_mul_zmod2_card_filter {α β : Type*}
    (I₁ : Finset α) (I₂ : Finset β) (w₁ : α → ℕ) (w₂ : β → ℕ)
    (f g : (ZMod 2)⟦X⟧) (N : ℕ)
    (hf : ∀ m ≤ N, coeff m f = ((I₁.filter fun a ↦ w₁ a = m).card : ZMod 2))
    (hg : ∀ m ≤ N, coeff m g = ((I₂.filter fun b ↦ w₂ b = m).card : ZMod 2)) :
    coeff N (f * g) = (((I₁ ×ˢ I₂).filter fun ab ↦ w₁ ab.1 + w₂ ab.2 = N).card : ZMod 2) := by
  classical
  rw [coeff_mul]
  have hcard : ((I₁ ×ˢ I₂).filter fun ab ↦ w₁ ab.1 + w₂ ab.2 = N).card =
      ∑ ij ∈ Finset.antidiagonal N,
        (I₁.filter fun a ↦ w₁ a = ij.1).card * (I₂.filter fun b ↦ w₂ b = ij.2).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun ab : α × β ↦ (w₁ ab.1, w₂ ab.2))
      (t := Finset.antidiagonal N)
      (fun ab hab ↦ by
        rw [Finset.mem_coe, Finset.mem_antidiagonal]
        exact (Finset.mem_filter.mp hab).2)]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hij_eq := Finset.mem_antidiagonal.mp hij
    have hset : (((I₁ ×ˢ I₂).filter fun ab ↦ w₁ ab.1 + w₂ ab.2 = N).filter
        fun ab ↦ (w₁ ab.1, w₂ ab.2) = ij) =
        (I₁.filter fun a ↦ w₁ a = ij.1) ×ˢ (I₂.filter fun b ↦ w₂ b = ij.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨⟨hmem, _⟩, h12⟩ ↦ ⟨⟨hmem.1, congrArg Prod.fst h12⟩,
          ⟨hmem.2, congrArg Prod.snd h12⟩⟩,
        fun ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ ↦ ⟨⟨⟨ha1, hb1⟩, by omega⟩, Prod.ext ha2 hb2⟩⟩
    rw [hset, Finset.card_product]
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij_eq := Finset.mem_antidiagonal.mp hij
  rw [Nat.cast_mul, hf ij.1 (by omega), hg ij.2 (by omega)]

/-- Factor identity `24 * (6 * s^2 - pentagonal k) - 1 = (12s - (6k-1)) * (12s + (6k-1))`. -/
lemma twenty_four_mul_six_sq_sub_pentagonal (s : ℕ) (k : ℤ) :
    24 * (6 * (s : ℤ) ^ 2 - (pentagonal k : ℤ)) - 1 =
      (12 * (s : ℤ) - (6 * k - 1)) * (12 * (s : ℤ) + (6 * k - 1)) := by
  have hid := twenty_four_mul_pentagonal_add_one k
  linarith [show (12 * (s : ℤ) - (6 * k - 1)) * (12 * (s : ℤ) + (6 * k - 1)) =
    144 * (s : ℤ) ^ 2 - (6 * k - 1) ^ 2 by ring]

/-- Strict inequality `pentagonal k < 6 * s^2` for `s ≥ 1` and `-2s + 1 ≤ k ≤ 2s`. -/
lemma pentagonal_lt_six_mul_sq {s : ℕ} {k : ℤ} (hs : 1 ≤ s)
    (hk1 : -2 * (s : ℤ) + 1 ≤ k) (hk2 : k ≤ 2 * (s : ℤ)) :
    pentagonal k < 6 * s ^ 2 := by
  have hid := twenty_four_mul_six_sq_sub_pentagonal s k
  have h1 : 1 ≤ 12 * (s : ℤ) - (6 * k - 1) := by omega
  have h2 : 1 ≤ 12 * (s : ℤ) + (6 * k - 1) := by omega
  have hprod : 1 ≤ (12 * (s : ℤ) - (6 * k - 1)) * (12 * (s : ℤ) + (6 * k - 1)) := by nlinarith
  zify
  omega

/-- Shift identity for pentagonal numbers:
`pentagonal (k + t) - pentagonal k = 3 * t * k + pentagonal t`. -/
lemma pentagonal_add_sub_pentagonal (k t : ℤ) :
    (pentagonal (k + t) : ℤ) - (pentagonal k : ℤ) = 3 * t * k + (pentagonal t : ℤ) := by
  have h1 := two_mul_natCast_pentagonal (k + t)
  have h2 := two_mul_natCast_pentagonal k
  have h3 := two_mul_natCast_pentagonal t
  linarith [show (k + t) * (3 * (k + t) - 1) - k * (3 * k - 1) =
    6 * t * k + t * (3 * t - 1) by ring]

/-- Positive-shift algebraic identity relating `uPosSet` equations to `2 * N`. -/
lemma pos_identity_2N (t s : ℕ) (k : ℤ) :
    3 * (2 * (s : ℤ) - (t : ℤ)) ^ 2 + 6 * (t : ℤ) * (k + 2 * (s : ℤ) - 1) + 5 * (t : ℤ) =
      2 * (6 * (s : ℤ) ^ 2 + 3 * (t : ℤ) * k + (pentagonal (t : ℤ) : ℤ)) := by
  have ht := two_mul_natCast_pentagonal (t : ℤ)
  linarith [show 3 * (2 * (s : ℤ) - (t : ℤ)) ^ 2 + 6 * (t : ℤ) * (k + 2 * (s : ℤ) - 1) +
    5 * (t : ℤ) = 12 * (s : ℤ) ^ 2 + 6 * (t : ℤ) * k + (t : ℤ) * (3 * (t : ℤ) - 1) by ring]

/-- Negative-shift algebraic identity relating `uNegSet` equations to `2 * N`. -/
lemma neg_identity_2N (u s : ℕ) (k : ℤ) :
    3 * (2 * (s : ℤ) - (u : ℤ)) ^ 2 + 6 * (u : ℤ) * (2 * (s : ℤ) - k) + (u : ℤ) =
      2 * (6 * (s : ℤ) ^ 2 - 3 * (u : ℤ) * k + (pentagonal (-(u : ℤ)) : ℤ)) := by
  have hu := two_mul_natCast_pentagonal (-(u : ℤ))
  linarith [show 3 * (2 * (s : ℤ) - (u : ℤ)) ^ 2 + 6 * (u : ℤ) * (2 * (s : ℤ) - k) +
    (u : ℤ) = 12 * (s : ℤ) ^ 2 - 6 * (u : ℤ) * k + (-(u : ℤ)) * (3 * (-(u : ℤ)) - 1) by ring]

/-- Box bounds for solutions of the positive-shift equation in `uPosSet N`. -/
lemma pos_box_bounds {N t s : ℕ} {k : ℤ} (ht1 : 1 ≤ t) (hs1 : 1 ≤ s)
    (hk_lo : -2 * (s : ℤ) + 1 ≤ k)
    (heq : 6 * (s : ℤ) ^ 2 + 3 * (t : ℤ) * k + (pentagonal (t : ℤ) : ℤ) = (N : ℤ)) :
    t ≤ N ∧ s ≤ N ∧ -2 * (N : ℤ) + 1 ≤ k ∧ k ≤ (N : ℤ) := by
  have hid := pos_identity_2N t s k
  rw [heq] at hid
  have h0 : 0 ≤ 3 * (2 * (s : ℤ) - (t : ℤ)) ^ 2 := by positivity
  have h1 : 0 ≤ 6 * (t : ℤ) * (k + 2 * (s : ℤ) - 1) :=
    mul_nonneg (by omega) (by omega)
  have htN : t ≤ N := by omega
  have hsq_le : 3 * (2 * (s : ℤ) - (t : ℤ)) ^ 2 ≤ 2 * (N : ℤ) := by omega
  have h2st : 2 * (s : ℤ) - (t : ℤ) ≤ (N : ℤ) := by
    by_contra hgt
    have : (N : ℤ) + 1 ≤ 2 * (s : ℤ) - (t : ℤ) := by omega
    have : 3 * ((N : ℤ) + 1) ^ 2 ≤ 3 * (2 * (s : ℤ) - (t : ℤ)) ^ 2 := by nlinarith
    nlinarith
  have hsN : s ≤ N := by omega
  have hpent1 : 1 ≤ (pentagonal (t : ℤ) : ℤ) := by
    have := two_mul_natCast_pentagonal (t : ℤ)
    have : 2 ≤ (t : ℤ) * (3 * (t : ℤ) - 1) := by nlinarith
    omega
  have hk_hi : k ≤ (N : ℤ) := by
    by_cases hk0 : 0 ≤ k
    · have : 3 * k ≤ 3 * (t : ℤ) * k := by nlinarith
      nlinarith
    · omega
  exact ⟨htN, hsN, by omega, hk_hi⟩

/-- Box bounds for solutions of the negative-shift equation in `uNegSet N`. -/
lemma neg_box_bounds {N u s : ℕ} {k : ℤ} (hu1 : 1 ≤ u) (hs1 : 1 ≤ s)
    (hk_hi : k ≤ 2 * (s : ℤ))
    (heq : 6 * (s : ℤ) ^ 2 - 3 * (u : ℤ) * k + (pentagonal (-(u : ℤ)) : ℤ) = (N : ℤ)) :
    u ≤ 2 * N ∧ s ≤ 2 * N ∧ -(N : ℤ) ≤ k ∧ k ≤ 4 * (N : ℤ) := by
  have hid := neg_identity_2N u s k
  rw [heq] at hid
  have h0 : 0 ≤ 3 * (2 * (s : ℤ) - (u : ℤ)) ^ 2 := by positivity
  have h1 : 0 ≤ 6 * (u : ℤ) * (2 * (s : ℤ) - k) :=
    mul_nonneg (by omega) (by omega)
  have hu2N : u ≤ 2 * N := by omega
  have hsq_le : 3 * (2 * (s : ℤ) - (u : ℤ)) ^ 2 ≤ 2 * (N : ℤ) := by omega
  have h2su : 2 * (s : ℤ) - (u : ℤ) ≤ (N : ℤ) := by
    by_contra hgt
    have : (N : ℤ) + 1 ≤ 2 * (s : ℤ) - (u : ℤ) := by omega
    have : 3 * ((N : ℤ) + 1) ^ 2 ≤ 3 * (2 * (s : ℤ) - (u : ℤ)) ^ 2 := by nlinarith
    nlinarith
  have hs2N : s ≤ 2 * N := by omega
  have hk_lo : -(N : ℤ) ≤ k := by
    by_cases hk0 : k ≤ 0
    · have : 3 * (u : ℤ) * k ≤ 3 * k := by nlinarith
      have hs2 : 0 ≤ 6 * (s : ℤ) ^ 2 := by positivity
      omega
    · omega
  exact ⟨hu2N, hs2N, hk_lo, by omega⟩

/-- Finite positive-shift triple set `((t, s), k)` for `coeff N (pentagonal * divPsiSeriesZ2)`. -/
@[expose] def uPosSet (N : ℕ) : Finset ((ℕ × ℕ) × ℤ) :=
  ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ Finset.Icc (-2 * (N : ℤ) + 1) (N : ℤ)).filter
    fun x ↦ -2 * (x.1.2 : ℤ) + 1 ≤ x.2 ∧
      6 * (x.1.2 : ℤ) ^ 2 + 3 * (x.1.1 : ℤ) * x.2 + (pentagonal (x.1.1 : ℤ) : ℤ) = (N : ℤ)

/-- Finite negative-shift triple set `((u, s), k)` for `coeff N (pentagonal * divPsiSeriesZ2)`. -/
@[expose] def uNegSet (N : ℕ) : Finset ((ℕ × ℕ) × ℤ) :=
  ((Finset.Icc 1 (2 * N) ×ˢ Finset.Icc 1 (2 * N)) ×ˢ
    Finset.Icc (-(N : ℤ)) (4 * (N : ℤ))).filter
    fun x ↦ x.2 ≤ 2 * (x.1.2 : ℤ) ∧
      6 * (x.1.2 : ℤ) ^ 2 - 3 * (x.1.1 : ℤ) * x.2 + (pentagonal (-(x.1.1 : ℤ)) : ℤ) = (N : ℤ)

end Papers.arxiv_2610_20135
