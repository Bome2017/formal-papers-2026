module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Lewko, "A Fourier-Free
   Density-Increment Proof of Roth's Theorem", arXiv:2605.19310,
   https://arxiv.org/abs/2605.19310v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2605_19310.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular Density Increment from Correlation Energy (arXiv:2605.19310)

This module proves that large correlation energy of the balanced function `balancedFn N m A`
yields a modular arithmetic progression of length `ℓ` on which `balancedFn N m A` has large
positive sum, under standard Lean axioms.

## Main declarations

* `progSecondMoment_eq_sum_corrFn`: expresses `progSecondMoment g ℓ d` in terms of `corrFn`.
* `sum_progSecondMoment_le`: first moment upper bound `∑ d, V_d ≤ α * ℓ * m ^ 2`.
* `sum_nonzero_progSecondMoment_sq_ge`: second moment lower bound over nonzero steps `d ≠ 0`.
* `exists_large_progSum_mod`: extracts `d ≠ 0` and `x` with large
  `progSum (balancedFn N m A) ℓ d x`.

## Source correspondence

* `main_3.tex:248-351`, `lem:v-identity` (`eq:v-identity`, `eq:v-first-moment`,
  `eq:v-second-moment-nonzero`), and `lem:modular` (`eq:modular-increment`) of `arXiv:2605.19310`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_19310

open Finset
open scoped BigOperators

section MomentIdentities

private theorem intCast_zmod_ne_zero_of_mem_Ioo {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    {h : ℤ} (hh_mem : h ∈ Finset.Ioo (-(ℓ : ℤ)) (ℓ : ℤ)) (hh0 : h ≠ 0) :
    (h : ZMod m) ≠ 0 := by
  rw [Finset.mem_Ioo] at hh_mem
  have hpos : 0 < h.natAbs := Int.natAbs_pos.mpr hh0
  have hlt : h.natAbs < m := by omega
  intro hzero
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.ofNat_dvd_left] at hzero
  exact Nat.not_dvd_of_pos_of_lt hpos hlt hzero

private theorem card_diff_filter_eq (ℓ : ℕ) {h : ℤ}
    (hh : h ∈ Finset.Ioo (-(ℓ : ℤ)) (ℓ : ℤ)) :
    ((range ℓ ×ˢ range ℓ).filter (fun p ↦ (p.2 : ℤ) - (p.1 : ℤ) = h)).card =
      ℓ - h.natAbs := by
  rw [Finset.mem_Ioo] at hh
  symm
  rw [← Finset.card_range (ℓ - h.natAbs)]
  refine Finset.card_nbij'
    (fun u ↦ if 0 ≤ h then (u, u + h.natAbs) else (u + h.natAbs, u))
    (fun p ↦ min p.1 p.2) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hu ⊢
    split_ifs <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  · intro u _
    dsimp only
    split_ifs <;> omega
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    dsimp only
    split_ifs <;> ext <;> dsimp only <;> omega

/-- Identity expressing `progSecondMoment g ℓ d` as a weighted sum of correlations
`corrFn g ((h : ZMod m) * d)` over `h ∈ Finset.Ioo (-ℓ) ℓ`. -/
theorem progSecondMoment_eq_sum_corrFn {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (ℓ : ℕ)
    (d : ZMod m) :
    progSecondMoment g ℓ d =
      ∑ h ∈ Finset.Ioo (-(ℓ : ℤ)) (ℓ : ℤ),
        ((ℓ : ℝ) - |(h : ℝ)|) * corrFn g ((h : ZMod m) * d) := by
  rw [progSecondMoment_apply]
  simp_rw [progSum_apply, sq, Finset.sum_mul, Finset.mul_sum]
  calc ∑ x : ZMod m, ∑ i ∈ range ℓ, ∑ j ∈ range ℓ,
        g (x + (i : ZMod m) * d) * g (x + (j : ZMod m) * d)
      = ∑ i ∈ range ℓ, ∑ x : ZMod m, ∑ j ∈ range ℓ,
          g (x + (i : ZMod m) * d) * g (x + (j : ZMod m) * d) := Finset.sum_comm
    _ = ∑ i ∈ range ℓ, ∑ j ∈ range ℓ, ∑ x : ZMod m,
          g (x + (i : ZMod m) * d) * g (x + (j : ZMod m) * d) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i ∈ range ℓ, ∑ j ∈ range ℓ,
          corrFn g ((Int.cast ((j : ℤ) - (i : ℤ)) : ZMod m) * d) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [corrFn_apply]
        refine Fintype.sum_equiv (Equiv.addRight ((i : ZMod m) * d)) _ _ fun x ↦ ?_
        simp only [Equiv.coe_addRight]
        congr 2
        push_cast
        ring
    _ = ∑ p ∈ range ℓ ×ˢ range ℓ,
          corrFn g ((Int.cast ((p.2 : ℤ) - (p.1 : ℤ)) : ZMod m) * d) :=
        (Finset.sum_product' (range ℓ) (range ℓ) _).symm
    _ = ∑ h ∈ Finset.Ioo (-(ℓ : ℤ)) (ℓ : ℤ),
          ∑ p ∈ (range ℓ ×ˢ range ℓ).filter (fun p ↦ (p.2 : ℤ) - (p.1 : ℤ) = h),
            corrFn g ((Int.cast ((p.2 : ℤ) - (p.1 : ℤ)) : ZMod m) * d) := by
        refine (Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) _).symm
        simp only [Finset.mem_product, Finset.mem_range] at hp
        rw [Finset.mem_Ioo]
        omega
    _ = ∑ h ∈ Finset.Ioo (-(ℓ : ℤ)) (ℓ : ℤ),
          ((ℓ : ℝ) - |(h : ℝ)|) * corrFn g ((h : ZMod m) * d) := by
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hconst : ∑ p ∈ (range ℓ ×ˢ range ℓ).filter (fun p ↦ (p.2 : ℤ) - (p.1 : ℤ) = h),
            corrFn g ((Int.cast ((p.2 : ℤ) - (p.1 : ℤ)) : ZMod m) * d) =
            ∑ _p ∈ (range ℓ ×ˢ range ℓ).filter (fun p ↦ (p.2 : ℤ) - (p.1 : ℤ) = h),
              corrFn g ((h : ZMod m) * d) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul, card_diff_filter_eq ℓ hh]
        congr 1
        rw [Finset.mem_Ioo] at hh
        have hle : h.natAbs ≤ ℓ := by omega
        rw [Nat.cast_sub hle]
        have habs : (h.natAbs : ℝ) = |(h : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [habs]

private theorem sum_corrFn_mul_eq_zero {m : ℕ} [NeZero m] (hm : m.Prime)
    {g : ZMod m → ℝ} (hg : ∑ x : ZMod m, g x = 0) {c : ZMod m} (hc : c ≠ 0) :
    ∑ d : ZMod m, corrFn g (c * d) = 0 := by
  have : Fact m.Prime := ⟨hm⟩
  calc ∑ d : ZMod m, corrFn g (c * d)
      = ∑ t : ZMod m, corrFn g t := Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ fun _ ↦ rfl
    _ = (∑ x : ZMod m, g x) ^ 2 := sum_corrFn g
    _ = 0 := by rw [hg, zero_pow two_ne_zero]

private theorem sum_corrFn_mul_sq {m : ℕ} [NeZero m] (hm : m.Prime)
    (g : ZMod m → ℝ) {c : ZMod m} (hc : c ≠ 0) :
    ∑ d : ZMod m, corrFn g (c * d) ^ 2 = corrEnergy g := by
  have : Fact m.Prime := ⟨hm⟩
  rw [corrEnergy_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ fun _ ↦ rfl

/-- First moment upper bound `∑ d, progSecondMoment (balancedFn N m A) ℓ d ≤ α * ℓ * m ^ 2`. -/
theorem sum_progSecondMoment_le {N m ℓ : ℕ} [NeZero m] (hm : m.Prime) (hN : 0 < N)
    (hNm : N ≤ m) (hℓ₁ : 1 ≤ ℓ) (hℓm : ℓ < m / 2) {A : Finset ℕ} (hAN : A ⊆ Finset.range N) :
    ∑ d : ZMod m, progSecondMoment (balancedFn N m A) ℓ d ≤
      ((A.card : ℝ) / (N : ℝ)) * (ℓ : ℝ) * (m : ℝ) ^ 2 := by
  let f : ZMod m → ℝ := balancedFn N m A
  have hf_sum : ∑ x : ZMod m, f x = 0 := sum_balancedFn hN hNm hAN
  have hℓ_le_m : ℓ ≤ m := by omega
  have h_eq : ∑ d : ZMod m, progSecondMoment f ℓ d = (ℓ : ℝ) * (m : ℝ) * corrFn f 0 := by
    calc ∑ d : ZMod m, progSecondMoment f ℓ d
        = ∑ d : ZMod m, ∑ h ∈ Finset.Ioo (-(ℓ : ℤ)) (ℓ : ℤ),
            ((ℓ : ℝ) - |(h : ℝ)|) * corrFn f ((h : ZMod m) * d) := by
          refine Finset.sum_congr rfl fun d _ ↦ progSecondMoment_eq_sum_corrFn f ℓ d
      _ = ∑ h ∈ Finset.Ioo (-(ℓ : ℤ)) (ℓ : ℤ),
            ((ℓ : ℝ) - |(h : ℝ)|) * ∑ d : ZMod m, corrFn f ((h : ZMod m) * d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ((ℓ : ℝ) - |((0 : ℤ) : ℝ)|) * ∑ d : ZMod m, corrFn f (((0 : ℤ) : ZMod m) * d) := by
          refine Finset.sum_eq_single (0 : ℤ) ?_ ?_
          · intro h hh_mem hh0
            have hc : (h : ZMod m) ≠ 0 :=
              intCast_zmod_ne_zero_of_mem_Ioo hℓ_le_m hh_mem hh0
            rw [sum_corrFn_mul_eq_zero hm hf_sum hc, mul_zero]
          · intro h0
            exfalso
            exact h0 (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
      _ = (ℓ : ℝ) * (m : ℝ) * corrFn f 0 := by
          simp only [Int.cast_zero, abs_zero, sub_zero, zero_mul, Finset.sum_const,
            Finset.card_univ, ZMod.card, nsmul_eq_mul]
          ring
  rw [h_eq, corrFn_zero]
  have hsq : ∑ x : ZMod m, f x ^ 2 ≤ ((A.card : ℝ) / (N : ℝ)) * (m : ℝ) :=
    sum_sq_balancedFn_le hN hNm hAN
  have hℓm_nn : 0 ≤ (ℓ : ℝ) * (m : ℝ) := by positivity
  calc (ℓ : ℝ) * (m : ℝ) * ∑ x : ZMod m, f x ^ 2
      ≤ (ℓ : ℝ) * (m : ℝ) * (((A.card : ℝ) / (N : ℝ)) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq hℓm_nn
    _ = ((A.card : ℝ) / (N : ℝ)) * (ℓ : ℝ) * (m : ℝ) ^ 2 := by ring

private theorem cube_le_four_mul_sq_add_two_sum_sq :
    ∀ ℓ : ℕ, ℓ ^ 3 ≤ 4 * (ℓ ^ 2 + 2 * ∑ j ∈ range ℓ, j ^ 2)
  | 0 => by simp
  | ℓ + 1 => by
    have ih := cube_le_four_mul_sq_add_two_sum_sq ℓ
    rw [Finset.sum_range_succ]
    nlinarith

private theorem sum_Ioo_sub_abs_sq_eq {ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) :
    ∑ h ∈ Finset.Ioo (-(ℓ : ℤ)) (ℓ : ℤ), ((ℓ : ℝ) - |(h : ℝ)|) ^ 2 =
      (ℓ : ℝ) ^ 2 + 2 * ∑ j ∈ range ℓ, (j : ℝ) ^ 2 := by
  let P : Finset ℤ := (Finset.Ico 1 ℓ).image (Nat.cast : ℕ → ℤ)
  let Q : Finset ℤ := (Finset.Ico 1 ℓ).image (fun k : ℕ ↦ -(k : ℤ))
  have h_decomp : Finset.Ioo (-(ℓ : ℤ)) (ℓ : ℤ) = insert 0 (P ∪ Q) := by
    ext h
    simp only [P, Q, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ioo, Finset.mem_Ico]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy h 0 with hlt | rfl | hgt
      · right; right; refine ⟨(-h).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left; refine ⟨h.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
  have h0_not_mem : (0 : ℤ) ∉ P ∪ Q := by
    simp only [P, Q, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
    rintro (⟨k, hk, hk0⟩ | ⟨k, hk, hk0⟩) <;> omega
  have h_disj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    simp only [P, Q, Finset.mem_image, Finset.mem_Ico]
    rintro h ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, hk12⟩
    omega
  have h_pos : ∑ h ∈ P, ((ℓ : ℝ) - |(h : ℝ)|) ^ 2 =
      ∑ k ∈ Finset.Ico 1 ℓ, ((ℓ : ℝ) - (k : ℝ)) ^ 2 := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
    · intro a _ b _ hab
      exact Int.ofNat.inj hab
  have h_neg : ∑ h ∈ Q, ((ℓ : ℝ) - |(h : ℝ)|) ^ 2 =
      ∑ k ∈ Finset.Ico 1 ℓ, ((ℓ : ℝ) - (k : ℝ)) ^ 2 := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
    · intro a _ b _ hab
      exact Int.ofNat.inj (neg_inj.mp hab)
  have h_refl : ∑ k ∈ Finset.Ico 1 ℓ, ((ℓ : ℝ) - (k : ℝ)) ^ 2 =
      ∑ j ∈ Finset.Ico 1 ℓ, (j : ℝ) ^ 2 := by
    refine Finset.sum_bij (fun k _ ↦ ℓ - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact ⟨ℓ - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Nat.cast_sub (by omega : k ≤ ℓ)]
  have h_ico_range : ∑ j ∈ Finset.Ico 1 ℓ, (j : ℝ) ^ 2 = ∑ j ∈ range ℓ, (j : ℝ) ^ 2 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hℓ₁]
    simp
  rw [h_decomp, Finset.sum_insert h0_not_mem, Finset.sum_union h_disj, h_pos, h_neg,
    h_refl, h_ico_range]
  simp only [Int.cast_zero, abs_zero, sub_zero]
  ring

private theorem sum_Ioo_sub_abs_sq_ge {ℓ : ℕ} (hℓ₁ : 1 ≤ ℓ) :
    (1 / 4 : ℝ) * (ℓ : ℝ) ^ 3 ≤
      ∑ h ∈ Finset.Ioo (-(ℓ : ℤ)) (ℓ : ℤ), ((ℓ : ℝ) - |(h : ℝ)|) ^ 2 := by
  rw [sum_Ioo_sub_abs_sq_eq hℓ₁]
  have h_nat : ℓ ^ 3 ≤ 4 * (ℓ ^ 2 + 2 * ∑ j ∈ range ℓ, j ^ 2) :=
    cube_le_four_mul_sq_add_two_sum_sq ℓ
  have h_real : (ℓ : ℝ) ^ 3 ≤ 4 * ((ℓ : ℝ) ^ 2 + 2 * ∑ j ∈ range ℓ, (j : ℝ) ^ 2) := by
    exact_mod_cast h_nat
  linarith

/-- Second moment lower bound over nonzero steps `d ≠ 0` (`eq:v-second-moment-nonzero`). -/
theorem sum_nonzero_progSecondMoment_sq_ge {N m ℓ : ℕ} [NeZero m] (hm : m.Prime) (hN : 0 < N)
    (hNm : N ≤ m) (hℓ₁ : 1 ≤ ℓ) (hℓm : ℓ < m / 2) {A : Finset ℕ} (hAN : A ⊆ Finset.range N)
    {β : ℝ} (hβ : 0 < β) (hE : β * (m : ℝ) ^ 3 ≤ corrEnergy (balancedFn N m A))
    (hℓ_ub : (ℓ : ℝ) * ((A.card : ℝ) / (N : ℝ)) ^ 2 ≤ β * (m : ℝ) / 8) :
    (1 / 8 : ℝ) * β * (ℓ : ℝ) ^ 3 * (m : ℝ) ^ 3 ≤
      ∑ d ∈ Finset.univ.filter (fun d : ZMod m ↦ d ≠ 0),
        progSecondMoment (balancedFn N m A) ℓ d ^ 2 := by
  let f : ZMod m → ℝ := balancedFn N m A
  let I : Finset ℤ := Finset.Ioo (-(ℓ : ℤ)) (ℓ : ℤ)
  have hℓ_le_m : ℓ ≤ m := by omega
  have : Fact m.Prime := ⟨hm⟩
  let T : ℤ → ℤ → ℝ := fun h k ↦
    ((ℓ : ℝ) - |(h : ℝ)|) * ((ℓ : ℝ) - |(k : ℝ)|) *
      ∑ d : ZMod m, corrFn f ((h : ZMod m) * d) * corrFn f ((k : ZMod m) * d)
  have h_expand : ∑ d : ZMod m, progSecondMoment f ℓ d ^ 2 = ∑ p ∈ I ×ˢ I, T p.1 p.2 := by
    calc ∑ d : ZMod m, progSecondMoment f ℓ d ^ 2
        = ∑ d : ZMod m, (∑ h ∈ I, ((ℓ : ℝ) - |(h : ℝ)|) * corrFn f ((h : ZMod m) * d)) ^ 2 := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [progSecondMoment_eq_sum_corrFn]
      _ = ∑ d : ZMod m, ∑ h ∈ I, ∑ k ∈ I,
            ((ℓ : ℝ) - |(h : ℝ)|) * ((ℓ : ℝ) - |(k : ℝ)|) *
              (corrFn f ((h : ZMod m) * d) * corrFn f ((k : ZMod m) * d)) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ h ∈ I, ∑ d : ZMod m, ∑ k ∈ I,
            ((ℓ : ℝ) - |(h : ℝ)|) * ((ℓ : ℝ) - |(k : ℝ)|) *
              (corrFn f ((h : ZMod m) * d) * corrFn f ((k : ZMod m) * d)) := Finset.sum_comm
      _ = ∑ h ∈ I, ∑ k ∈ I, T h k := by
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [T]
          rw [Finset.mul_sum]
      _ = ∑ p ∈ I ×ˢ I, T p.1 p.2 := (Finset.sum_product' I I _).symm
  have hT_nn : ∀ p ∈ I ×ˢ I, 0 ≤ T p.1 p.2 := by
    rintro ⟨h, k⟩ hp
    rw [Finset.mem_product] at hp
    have hh_mem := hp.1
    have hk_mem := hp.2
    have hh_abs : |(h : ℝ)| ≤ (ℓ : ℝ) := by
      rw [Finset.mem_Ioo] at hh_mem
      have : |h| ≤ (ℓ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast this
    have hk_abs : |(k : ℝ)| ≤ (ℓ : ℝ) := by
      rw [Finset.mem_Ioo] at hk_mem
      have : |k| ≤ (ℓ : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      exact_mod_cast this
    dsimp only [T]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hh_abs) (sub_nonneg.mpr hk_abs))
      (sum_corrFn_mul_nonneg f (h : ZMod m) (k : ZMod m))
  let D : Finset (ℤ × ℤ) := I.image fun h ↦ (h, h)
  have hD_sub : D ⊆ I ×ˢ I := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨h, hh, rfl⟩ := hp
    exact Finset.mem_product.mpr ⟨hh, hh⟩
  have h_diag_le : ∑ h ∈ I, ((ℓ : ℝ) - |(h : ℝ)|) ^ 2 * corrEnergy f ≤ ∑ p ∈ D, T p.1 p.2 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ (Prod.ext_iff.mp hab).1)]
    refine Finset.sum_le_sum fun h hh ↦ ?_
    dsimp only [T]
    rw [← sq]
    by_cases hh0 : h = 0
    · subst hh0
      have hcard : ∑ d : ZMod m, corrFn f (((0 : ℤ) : ZMod m) * d) *
          corrFn f (((0 : ℤ) : ZMod m) * d) = (m : ℝ) * corrFn f 0 ^ 2 := by
        simp [sq]
      rw [hcard]
      exact mul_le_mul_of_nonneg_left (corrEnergy_le_card_mul_corrFn_zero_sq f) (sq_nonneg _)
    · have hh_ne := intCast_zmod_ne_zero_of_mem_Ioo hℓ_le_m hh hh0
      have hsq_eq : ∑ d : ZMod m, corrFn f ((h : ZMod m) * d) * corrFn f ((h : ZMod m) * d) =
          corrEnergy f := by
        simp_rw [← sq]
        exact sum_corrFn_mul_sq hm f hh_ne
      rw [hsq_eq]
  have h_total_ge : (1 / 4 : ℝ) * β * (ℓ : ℝ) ^ 3 * (m : ℝ) ^ 3 ≤
      ∑ d : ZMod m, progSecondMoment f ℓ d ^ 2 := by
    calc (1 / 4 : ℝ) * β * (ℓ : ℝ) ^ 3 * (m : ℝ) ^ 3
        = ((1 / 4 : ℝ) * (ℓ : ℝ) ^ 3) * (β * (m : ℝ) ^ 3) := by ring
      _ ≤ (∑ h ∈ I, ((ℓ : ℝ) - |(h : ℝ)|) ^ 2) * corrEnergy f :=
          mul_le_mul (sum_Ioo_sub_abs_sq_ge hℓ₁) hE (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = ∑ h ∈ I, ((ℓ : ℝ) - |(h : ℝ)|) ^ 2 * corrEnergy f := Finset.sum_mul _ _ _
      _ ≤ ∑ p ∈ D, T p.1 p.2 := h_diag_le
      _ ≤ ∑ p ∈ I ×ˢ I, T p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hD_sub fun p hp _ ↦ hT_nn p hp
      _ = ∑ d : ZMod m, progSecondMoment f ℓ d ^ 2 := h_expand.symm
  have h_split : ∑ d : ZMod m, progSecondMoment f ℓ d ^ 2 =
      progSecondMoment f ℓ 0 ^ 2 +
        ∑ d ∈ Finset.univ.filter (fun d : ZMod m ↦ d ≠ 0), progSecondMoment f ℓ d ^ 2 := by
    have h_filt : Finset.univ.filter (fun d : ZMod m ↦ d ≠ 0) = Finset.univ.erase 0 :=
      Finset.filter_ne' Finset.univ 0
    rw [h_filt, ← Finset.add_sum_erase Finset.univ (fun d ↦ progSecondMoment f ℓ d ^ 2)
      (Finset.mem_univ 0)]
  have h_v0_ub : progSecondMoment f ℓ 0 ^ 2 ≤ (1 / 8 : ℝ) * β * (ℓ : ℝ) ^ 3 * (m : ℝ) ^ 3 := by
    have h_v0_le : progSecondMoment f ℓ 0 ≤
        (ℓ : ℝ) ^ 2 * (((A.card : ℝ) / (N : ℝ)) * (m : ℝ)) := by
      rw [progSecondMoment_zero, corrFn_zero]
      exact mul_le_mul_of_nonneg_left (sum_sq_balancedFn_le hN hNm hAN) (sq_nonneg _)
    have h_v0_sq : progSecondMoment f ℓ 0 ^ 2 ≤
        ((ℓ : ℝ) ^ 2 * (((A.card : ℝ) / (N : ℝ)) * (m : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (progSecondMoment_nonneg f ℓ 0) h_v0_le 2
    have h_ℓm_nn : 0 ≤ (ℓ : ℝ) ^ 3 * (m : ℝ) ^ 2 := by positivity
    calc progSecondMoment f ℓ 0 ^ 2
        ≤ ((ℓ : ℝ) ^ 2 * (((A.card : ℝ) / (N : ℝ)) * (m : ℝ))) ^ 2 := h_v0_sq
      _ = ((ℓ : ℝ) ^ 3 * (m : ℝ) ^ 2) * ((ℓ : ℝ) * ((A.card : ℝ) / (N : ℝ)) ^ 2) := by ring
      _ ≤ ((ℓ : ℝ) ^ 3 * (m : ℝ) ^ 2) * (β * (m : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left hℓ_ub h_ℓm_nn
      _ = (1 / 8 : ℝ) * β * (ℓ : ℝ) ^ 3 * (m : ℝ) ^ 3 := by ring
  linarith

end MomentIdentities

section ModularDensityIncrement

/-- Existence of a nonzero modular step `d ≠ 0` and base `x` with large progression sum
`progSum (balancedFn N m A) ℓ d x` (`lem:modular`, `eq:modular-increment`). -/
theorem exists_large_progSum_mod {N m ℓ : ℕ} [NeZero m] (hm : m.Prime) (hN : 0 < N)
    (hNm : N ≤ m) {A : Finset ℕ} (hAN : A ⊆ Finset.range N) {β : ℝ}
    (hα : 0 < (A.card : ℝ) / (N : ℝ)) (hβ : 0 < β) (hβα : β ≤ ((A.card : ℝ) / (N : ℝ)) ^ 2)
    (hE : β * (m : ℝ) ^ 3 ≤ corrEnergy (balancedFn N m A)) (hℓ₁ : 1 ≤ ℓ) (hℓm : ℓ < m / 2)
    (hℓ_ub : (ℓ : ℝ) ≤ β * (m : ℝ) / (8 * ((A.card : ℝ) / (N : ℝ)) ^ 2)) :
    ∃ d : ZMod m, d ≠ 0 ∧ ∃ x : ZMod m,
      (1 / 16 : ℝ) * (β / ((A.card : ℝ) / (N : ℝ))) * (ℓ : ℝ) ≤
        progSum (balancedFn N m A) ℓ d x := by
  let f : ZMod m → ℝ := balancedFn N m A
  let α : ℝ := (A.card : ℝ) / (N : ℝ)
  have hα_pos : 0 < α := hα
  have hα_ne : α ≠ 0 := hα_pos.ne'
  let S : Finset (ZMod m) := Finset.univ.filter (fun d : ZMod m ↦ d ≠ 0)
  have hℓ_ub' : (ℓ : ℝ) * α ^ 2 ≤ β * (m : ℝ) / 8 := by
    have hα2 : 0 < α ^ 2 := lt_of_lt_of_le hβ hβα
    calc (ℓ : ℝ) * α ^ 2
        ≤ (β * (m : ℝ) / (8 * α ^ 2)) * α ^ 2 := mul_le_mul_of_nonneg_right hℓ_ub hα2.le
      _ = β * (m : ℝ) / 8 := by field_simp [hα_ne]
  have hS_sq : (1 / 8 : ℝ) * β * (ℓ : ℝ) ^ 3 * (m : ℝ) ^ 3 ≤
      ∑ d ∈ S, progSecondMoment f ℓ d ^ 2 :=
    sum_nonzero_progSecondMoment_sq_ge hm hN hNm hℓ₁ hℓm hAN hβ hE hℓ_ub'
  have hm_gt : 1 < m := by omega
  have h1_ne : (1 : ZMod m) ≠ 0 := by
    intro h10
    have hval := congrArg ZMod.val h10
    have : (1 : ZMod m).val = 1 := by
      rw [ZMod.val_one'' (Nat.ne_of_gt hm_gt)]
    rw [ZMod.val_zero] at hval
    omega
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, h1_ne⟩⟩
  obtain ⟨d, hdS, hd_max⟩ := Finset.exists_max_image S (fun d ↦ progSecondMoment f ℓ d) hS_ne
  have hd_ne : d ≠ 0 := (Finset.mem_filter.mp hdS).2
  have hM_nn : 0 ≤ progSecondMoment f ℓ d := progSecondMoment_nonneg f ℓ d
  have h_sum_le : ∑ d' ∈ S, progSecondMoment f ℓ d' ^ 2 ≤
      progSecondMoment f ℓ d * (α * (ℓ : ℝ) * (m : ℝ) ^ 2) := by
    calc ∑ d' ∈ S, progSecondMoment f ℓ d' ^ 2
        ≤ ∑ d' ∈ S, progSecondMoment f ℓ d * progSecondMoment f ℓ d' := by
          refine Finset.sum_le_sum fun d' hd' ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hd_max d' hd') (progSecondMoment_nonneg f ℓ d')
      _ = progSecondMoment f ℓ d * ∑ d' ∈ S, progSecondMoment f ℓ d' := by
          rw [← Finset.mul_sum]
      _ ≤ progSecondMoment f ℓ d * ∑ d' : ZMod m, progSecondMoment f ℓ d' := by
          refine mul_le_mul_of_nonneg_left ?_ hM_nn
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun d' _ _ ↦ progSecondMoment_nonneg f ℓ d'
      _ ≤ progSecondMoment f ℓ d * (α * (ℓ : ℝ) * (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_progSecondMoment_le hm hN hNm hℓ₁ hℓm hAN) hM_nn
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ₁
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hN hNm)
  have h_den_pos : 0 < α * (ℓ : ℝ) * (m : ℝ) ^ 2 := by positivity
  have hVd_ge : (1 / 8 : ℝ) * (β / α) * (ℓ : ℝ) ^ 2 * (m : ℝ) ≤ progSecondMoment f ℓ d := by
    have hmul : ((1 / 8 : ℝ) * (β / α) * (ℓ : ℝ) ^ 2 * (m : ℝ)) * (α * (ℓ : ℝ) * (m : ℝ) ^ 2) ≤
        progSecondMoment f ℓ d * (α * (ℓ : ℝ) * (m : ℝ) ^ 2) := by
      calc ((1 / 8 : ℝ) * (β / α) * (ℓ : ℝ) ^ 2 * (m : ℝ)) * (α * (ℓ : ℝ) * (m : ℝ) ^ 2)
          = (1 / 8 : ℝ) * β * (ℓ : ℝ) ^ 3 * (m : ℝ) ^ 3 := by field_simp [hα_ne]
        _ ≤ ∑ d' ∈ S, progSecondMoment f ℓ d' ^ 2 := hS_sq
        _ ≤ progSecondMoment f ℓ d * (α * (ℓ : ℝ) * (m : ℝ) ^ 2) := h_sum_le
    exact le_of_mul_le_mul_right hmul h_den_pos
  have h_abs_ub : ∀ x : ZMod m, |progSum f ℓ d x| ≤ (ℓ : ℝ) := by
    intro x
    simpa only [mul_one] using abs_progSum_le (abs_balancedFn_le_one hN hAN) ℓ d x
  have h_vd_abs : progSecondMoment f ℓ d ≤ (ℓ : ℝ) * ∑ x : ZMod m, |progSum f ℓ d x| := by
    rw [progSecondMoment_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← sq_abs (progSum f ℓ d x), sq]
    exact mul_le_mul_of_nonneg_right (h_abs_ub x) (abs_nonneg _)
  have h_sum_abs : (1 / 8 : ℝ) * (β / α) * (ℓ : ℝ) * (m : ℝ) ≤
      ∑ x : ZMod m, |progSum f ℓ d x| := by
    have hmul : (ℓ : ℝ) * ((1 / 8 : ℝ) * (β / α) * (ℓ : ℝ) * (m : ℝ)) ≤
        (ℓ : ℝ) * ∑ x : ZMod m, |progSum f ℓ d x| := by
      calc (ℓ : ℝ) * ((1 / 8 : ℝ) * (β / α) * (ℓ : ℝ) * (m : ℝ))
          = (1 / 8 : ℝ) * (β / α) * (ℓ : ℝ) ^ 2 * (m : ℝ) := by ring
        _ ≤ progSecondMoment f ℓ d := hVd_ge
        _ ≤ (ℓ : ℝ) * ∑ x : ZMod m, |progSum f ℓ d x| := h_vd_abs
    exact le_of_mul_le_mul_left hmul hℓ_pos
  have h_sum_zero : ∑ x : ZMod m, progSum f ℓ d x = 0 := by
    rw [sum_progSum_eq, sum_balancedFn hN hNm hAN, mul_zero]
  let c : ℝ := (1 / 16 : ℝ) * (β / α) * (ℓ : ℝ)
  have hc_pos : 0 < c := by positivity
  refine ⟨d, hd_ne, ?_⟩
  by_contra h_none
  push Not at h_none
  have h_max_lt : ∀ x : ZMod m, max (progSum f ℓ d x) 0 < c := fun x ↦
    max_lt (h_none x) hc_pos
  have h_sum_max_lt : ∑ x : ZMod m, max (progSum f ℓ d x) 0 < ∑ _x : ZMod m, c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ h_max_lt x
  have h_max_eq : ∀ x : ZMod m, max (progSum f ℓ d x) 0 =
      (|progSum f ℓ d x| + progSum f ℓ d x) / 2 := fun x ↦ by
    rcases le_total (progSum f ℓ d x) 0 with hx | hx
    · rw [max_eq_right hx, abs_of_nonpos hx]
      ring
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
  have h_sum_max_ge : (m : ℝ) * c ≤ ∑ x : ZMod m, max (progSum f ℓ d x) 0 := by
    simp_rw [h_max_eq, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
      h_sum_zero, add_zero]
    have hmc : (m : ℝ) * c = ((1 / 8 : ℝ) * (β / α) * (ℓ : ℝ) * (m : ℝ)) * (2 : ℝ)⁻¹ := by
      dsimp only [c]
      ring
    rw [hmc]
    exact mul_le_mul_of_nonneg_right h_sum_abs (by norm_num)
  have h_sum_c : ∑ _x : ZMod m, c = (m : ℝ) * c := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  linarith

end ModularDensityIncrement

end Papers.arxiv_2605_19310
