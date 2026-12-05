module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On the size
   of $h$-fold sumsets", arXiv:2607.29535, https://arxiv.org/abs/2607.29535. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29535.PrefixPoly

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Functions and Sumset Formulas for $\{0, 1, \ldots, s, a, b\}$

This module formalizes Section 3 (generating functions and the proof of Theorem 2) together with
the statements of Theorem 2, Corollary 1, and the Remark in Section 1 of
*On the size of $h$-fold sumsets*:

1. **Regular union `Finset.regularUnion`**: For `1 ≤ s < a < b` and `B = {0, 1, ..., s, a}`,
   `U_h = ⋃_{v=0}^{b-1} {t * b + v : 0 ≤ t ≤ h - ℓ_B(v)}` is defined on `Finset ℕ` and its
   exact cardinality is computed via `PowerSeries ℤ` generating functions
   (`Finset.card_regularUnion_eq`, Lemma 8 / `\label{lema35}`).
2. **Sharp characterization for `{0, 1, ..., s, a, b}`**: Writing `b = q * a + r`
   with `0 ≤ r < a`, we prove sufficiency of `r = 0 ∨ q * s + r ≥ a` for all `h : ℕ`
   (`Finset.card_nsmul_interval_pair_of_regular`) and the complete equivalence over all positive
   integers `h ≥ 1` (`Finset.card_nsmul_interval_pair_iff`).
3. **Four-element specialization and Nathanson's family**: Specializing `s = 1`
   gives the six-term formula for `h • {0, 1, a, b}` (`Finset.card_nsmul_zero_one_pair_iff`),
   which recovers Nathanson's tetrahedral family (`Finset.card_nsmul_nathanson_family`) at
   `a = h + 1`, `r = 0`, `q = h + 1 - i_0`, together with regular and non-regular concrete
   witnesses (`Finset.card_nsmul_interval_pair_witness`).

## Main declarations

* `Finset.regularUnion`, `Finset.regularUnion_def`, `Finset.mem_regularUnion_iff`:
  the explicit union `U_h` and its membership characterization.
* `Finset.card_regularUnion_eq`: generating-function formula for `|U_h|`.
* `Finset.card_nsmul_interval_pair_of_regular`, `Finset.card_nsmul_interval_pair_iff`:
  Theorem 2 for `A = {0, 1, ..., s, a, b}`.
* `Finset.card_nsmul_zero_one_pair_of_regular`, `Finset.card_nsmul_zero_one_pair_iff`:
  Corollary 1 for `A = {0, 1, a, b}`.
* `Finset.card_nsmul_nathanson_family`: Nathanson's four-element family (`Theorem C` / Remark).
* `Finset.card_nsmul_interval_pair_witness`: regular and non-regular separation witnesses.

## Source correspondence

* Section 3 and Section 1 (`arXiv:2607.29535`, 2026-07-31):
  `\label{lema35}` (`Finset.card_regularUnion_eq`),
  `\label{thm2}` (`Finset.card_nsmul_interval_pair_of_regular`,
  `Finset.card_nsmul_interval_pair_iff`),
  `\label{coro1}` (`Finset.card_nsmul_zero_one_pair_of_regular`,
  `Finset.card_nsmul_zero_one_pair_iff`),
  Section 1 `Theorem C` & Remark (`Finset.card_nsmul_nathanson_family`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Finset

/-! ### Regular union `U_h` and generating-function counting -/

/-- The candidate regular subset
`U_h = ⋃_{v=0}^{b-1} {t * b + v : t ∈ ℕ, t ≤ h - ℓ_B(v)}` for `B = {0, ..., s, a}`,
returning `∅` outside `1 ≤ s`. -/
def regularUnion (s a b h : ℕ) : Finset ℕ :=
  if hs : 1 ≤ s then
    let B := insert a (Finset.Icc 0 s)
    let h1 : 1 ∈ B := Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hs⟩)
    (Finset.range b).biUnion fun v ↦
      (Finset.range (h + 1 - B.finiteRepLen h1 v)).image fun t ↦ t * b + v
  else ∅

theorem regularUnion_def {s a b h : ℕ} (hs : 1 ≤ s) :
    regularUnion s a b h =
      (Finset.range b).biUnion fun v ↦
        (Finset.range (h + 1 - (insert a (Finset.Icc 0 s)).finiteRepLen
          (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hs⟩)) v)).image
          fun t ↦ t * b + v :=
  dite_eq_left hs

theorem mem_regularUnion_iff {s a b h n : ℕ} (hs : 1 ≤ s) :
    n ∈ regularUnion s a b h ↔
      ∃ v < b, ∃ t : ℕ,
        t + (insert a (Finset.Icc 0 s)).finiteRepLen
          (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hs⟩)) v ≤ h ∧
        n = t * b + v := by
  rw [regularUnion_def hs, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, hn⟩
    rw [Finset.mem_image] at hn
    obtain ⟨t, ht, rfl⟩ := hn
    rw [Finset.mem_range] at hv ht
    exact ⟨v, hv, t, by omega, rfl⟩
  · rintro ⟨v, hv, t, htle, rfl⟩
    refine ⟨v, Finset.mem_range.mpr hv, Finset.mem_image.mpr ?_⟩
    exact ⟨t, Finset.mem_range.mpr (by omega), rfl⟩

private lemma regularUnion_card_eq_sum {s a b h : ℕ} (hs : 1 ≤ s) :
    (regularUnion s a b h).card =
      ∑ v ∈ Finset.range b,
        (h + 1 - (insert a (Finset.Icc 0 s)).finiteRepLen
          (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hs⟩)) v) := by
  rw [regularUnion_def hs, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro t₁ t₂ heq
      have hb : 0 < b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        subst hb0
        simp at *
      exact Nat.eq_of_mul_eq_mul_right hb (add_right_cancel heq)
  · intro v₁ hv₁ v₂ hv₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    rw [Finset.mem_image] at hn₁ hn₂
    obtain ⟨t₁, _, rfl⟩ := hn₁
    obtain ⟨t₂, _, h_eq⟩ := hn₂
    have hv₁_lt : v₁ < b := Finset.mem_range.mp hv₁
    have hv₂_lt : v₂ < b := Finset.mem_range.mp hv₂
    have hmod : (t₁ * b + v₁) % b = (t₂ * b + v₂) % b := congrArg (· % b) h_eq.symm
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hv₁_lt, Nat.mod_eq_of_lt hv₂_lt] at hmod
    exact hne hmod

private lemma stepPoly_mul_invOneSubPow_coeff (p : Polynomial ℤ) (α j h : ℕ) :
    (((p : Polynomial ℤ) : PowerSeries ℤ) *
        ((PowerSeries.X : PowerSeries ℤ) ^ α *
          (PowerSeries.invOneSubPow ℤ (j + 1)).val)).coeff h =
      ∑ e ∈ p.support, p.coeff e * (Int.truncChoose ((h : ℤ) - α - e + j) j : ℤ) := by
  let S : PowerSeries ℤ :=
    (PowerSeries.X : PowerSeries ℤ) ^ α * (PowerSeries.invOneSubPow ℤ (j + 1)).val
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l ↦ ((p : Polynomial ℤ) : PowerSeries ℤ).coeff k * S.coeff l)]
  have hsub1 : ∀ e ∈ Finset.range (h + 1) \ p.support,
      ((p : Polynomial ℤ) : PowerSeries ℤ).coeff e * S.coeff (h - e) = 0 := by
    intro e he
    have hnot : e ∉ p.support := (Finset.mem_sdiff.mp he).2
    rw [Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hnot, zero_mul]
  have hsub2 : ∀ e ∈ p.support \ Finset.range (h + 1),
      p.coeff e * (Int.truncChoose ((h : ℤ) - α - e + j) j : ℤ) = 0 := by
    intro e he
    have hlt : h < e := by
      have := (Finset.mem_sdiff.mp he).2
      rw [Finset.mem_range] at this
      omega
    have hneg : (h : ℤ) - α - e + j < j := by omega
    rw [Int.truncChoose_of_lt hneg, Int.ofNat_zero, mul_zero]
  have hinter1 :
      ∑ e ∈ Finset.range (h + 1),
          ((p : Polynomial ℤ) : PowerSeries ℤ).coeff e * S.coeff (h - e) =
        ∑ e ∈ Finset.range (h + 1) ∩ p.support,
          ((p : Polynomial ℤ) : PowerSeries ℤ).coeff e * S.coeff (h - e) :=
    (Finset.sum_subset Finset.inter_subset_left fun e he hnot ↦
      hsub1 e (Finset.mem_sdiff.mpr ⟨he, fun hs ↦ hnot (Finset.mem_inter.mpr ⟨he, hs⟩)⟩)).symm
  have hinter2 :
      ∑ e ∈ p.support, p.coeff e * (Int.truncChoose ((h : ℤ) - α - e + j) j : ℤ) =
        ∑ e ∈ Finset.range (h + 1) ∩ p.support,
          p.coeff e * (Int.truncChoose ((h : ℤ) - α - e + j) j : ℤ) := by
    rw [Finset.inter_comm]
    exact (Finset.sum_subset Finset.inter_subset_left fun e he hnot ↦
      hsub2 e (Finset.mem_sdiff.mpr ⟨he, fun hr ↦ hnot (Finset.mem_inter.mpr ⟨he, hr⟩)⟩)).symm
  rw [hinter1, hinter2]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he_le : e ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_inter.mp he).1)
  rw [Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul_invOneSubPow α j (h - e)]
  have hcast : ((h - e : ℕ) : ℤ) - α + j = (h : ℤ) - α - e + j := by omega
  rw [hcast]

private lemma coe_sum_powerSeries {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    ((∑ x ∈ s, f x : Polynomial ℤ) : PowerSeries ℤ) = ∑ x ∈ s, (f x : PowerSeries ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, Polynomial.coe_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, Polynomial.coe_add, ih]

private lemma sum_range_b_pow_repLen {s a b : ℕ} (hs : 1 ≤ s) (hsa : s < a) :
    let B := insert a (Finset.Icc 0 s)
    let h1 : 1 ∈ B := Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hs⟩)
    (∑ v ∈ Finset.range b, (PowerSeries.X : PowerSeries ℤ) ^ B.finiteRepLen h1 v) =
      (∑ u ∈ Finset.range (b / a), (PowerSeries.X : PowerSeries ℤ) ^ u) *
        (Polynomial.prefixSumPoly s a : PowerSeries ℤ) +
      (PowerSeries.X : PowerSeries ℤ) ^ (b / a) *
        (Polynomial.prefixSumPoly s (b % a) : PowerSeries ℤ) := by
  intro B h1
  set q := b / a
  set r := b % a
  have ha_pos : 0 < a := lt_trans (by omega) hsa
  have hqr : q * a + r = b := by rw [mul_comm]; exact Nat.div_add_mod b a
  have hr_lt : r < a := Nat.mod_lt b ha_pos
  have hsplit : Finset.range b =
      (Finset.range (q * a)) ∪ ((Finset.range r).image fun x ↦ q * a + x) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hv
      rcases lt_or_ge v (q * a) with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr ⟨v - q * a, by omega, by omega⟩
    · rintro (hlt | ⟨x, hx, rfl⟩)
      · omega
      · omega
  have hdisj : Disjoint (Finset.range (q * a)) ((Finset.range r).image fun x ↦ q * a + x) := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [Finset.mem_range] at hv₁
    rw [Finset.mem_image] at hv₂
    obtain ⟨x, _, rfl⟩ := hv₂
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hsum_qa :
      ∑ v ∈ Finset.range (q * a), (PowerSeries.X : PowerSeries ℤ) ^ B.finiteRepLen h1 v =
        (∑ u ∈ Finset.range q, (PowerSeries.X : PowerSeries ℤ) ^ u) *
          (Polynomial.prefixSumPoly s a : PowerSeries ℤ) := by
    have hbij :
        ∑ v ∈ Finset.range (q * a), (PowerSeries.X : PowerSeries ℤ) ^ B.finiteRepLen h1 v =
          ∑ p ∈ Finset.range q ×ˢ Finset.range a,
            (PowerSeries.X : PowerSeries ℤ) ^ (p.1 + Nat.ceil ((p.2 : ℚ) / s)) := by
      refine Finset.sum_bij (fun v hv ↦ (v / a, v % a)) ?_ ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        have hv_lt : v < q * a := Finset.mem_range.mp hv
        exact ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hv_lt), Nat.mod_lt v ha_pos⟩
      · intro v₁ _ v₂ _ heq
        have h1d : v₁ / a = v₂ / a := congrArg Prod.fst heq
        have h2d : v₁ % a = v₂ % a := congrArg Prod.snd heq
        calc v₁ = a * (v₁ / a) + v₁ % a := (Nat.div_add_mod v₁ a).symm
          _ = a * (v₂ / a) + v₂ % a := by rw [h1d, h2d]
          _ = v₂ := Nat.div_add_mod v₂ a
      · rintro ⟨u, x⟩ hux
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hux
        refine ⟨u * a + x, Finset.mem_range.mpr ?_, ?_⟩
        · nlinarith
        · simp only [Prod.ext_iff]
          rw [mul_comm u a, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt hux.2, add_zero,
            Nat.mul_add_mod, Nat.mod_eq_of_lt hux.2]
          exact ⟨rfl, rfl⟩
      · intro v hv
        have hv_eq : (v / a) * a + v % a = v := by rw [mul_comm]; exact Nat.div_add_mod v a
        have hlt_v : v % a < a := Nat.mod_lt v ha_pos
        have hrep : B.finiteRepLen h1 v = v / a + Nat.ceil (((v % a : ℕ) : ℚ) / s) := by
          conv_lhs => rw [← hv_eq]
          rw [finiteRepLen_insert_Icc_zero hs hsa hlt_v, natCeil_div_eq_sub_div hs]
        rw [hrep]
    rw [hbij, Finset.sum_product, Polynomial.prefixSumPoly_def, coe_sum_powerSeries]
    simp_rw [Polynomial.coe_pow, Polynomial.coe_X]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pow_add]
  have hsum_r :
      ∑ v ∈ (Finset.range r).image (fun x ↦ q * a + x),
          (PowerSeries.X : PowerSeries ℤ) ^ B.finiteRepLen h1 v =
        (PowerSeries.X : PowerSeries ℤ) ^ q *
          (Polynomial.prefixSumPoly s r : PowerSeries ℤ) := by
    rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ add_left_cancel h), Polynomial.prefixSumPoly_def,
      coe_sum_powerSeries]
    simp_rw [Polynomial.coe_pow, Polynomial.coe_X]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx_lt : x < a := lt_trans (Finset.mem_range.mp hx) hr_lt
    rw [finiteRepLen_insert_Icc_zero hs hsa hx_lt, natCeil_div_eq_sub_div hs, pow_add]
  rw [hsum_qa, hsum_r]

private lemma powerSeries_regularUnion_eq {s a : ℕ} (hs : 1 ≤ s) (hsa : s < a) (b : ℕ) :
    (PowerSeries.mk fun h : ℕ ↦ ((regularUnion s a b h).card : ℤ)) =
      (((Polynomial.stepPoly s a : Polynomial ℤ) : PowerSeries ℤ) *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (b / a)) *
          (PowerSeries.invOneSubPow ℤ 4).val) +
        (((Polynomial.stepPoly s (b % a) : Polynomial ℤ) : PowerSeries ℤ) *
          (PowerSeries.X : PowerSeries ℤ) ^ (b / a) *
          (PowerSeries.invOneSubPow ℤ 3).val) := by
  let B := insert a (Finset.Icc 0 s)
  let h1 : 1 ∈ B := Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hs⟩)
  have hgf :
      (PowerSeries.mk fun h : ℕ ↦ ((regularUnion s a b h).card : ℤ)) =
        (∑ v ∈ Finset.range b, (PowerSeries.X : PowerSeries ℤ) ^ B.finiteRepLen h1 v) *
          (PowerSeries.invOneSubPow ℤ 2).val := by
    ext h
    rw [PowerSeries.coeff_mk, regularUnion_card_eq_sum hs, Nat.cast_sum, Finset.sum_mul,
      map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [PowerSeries.coeff_X_pow_mul_invOneSubPow _ 1 h, Int.coe_truncChoose_one]
    simp only [Nat.cast_one]
    omega
  have hgeom :
      (∑ u ∈ Finset.range (b / a), (PowerSeries.X : PowerSeries ℤ) ^ u) =
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (b / a)) *
          (PowerSeries.invOneSubPow ℤ 1).val := by
    have hmul :
        (∑ u ∈ Finset.range (b / a), (PowerSeries.X : PowerSeries ℤ) ^ u) *
          (1 - PowerSeries.X) = 1 - (PowerSeries.X : PowerSeries ℤ) ^ (b / a) := by
      rw [Finset.sum_mul]
      have hterm : ∀ u, (PowerSeries.X : PowerSeries ℤ) ^ u * (1 - PowerSeries.X) =
          PowerSeries.X ^ u - PowerSeries.X ^ (u + 1) := fun u ↦ by rw [pow_succ]; ring
      simp_rw [hterm]
      induction (b / a) with
      | zero => simp
      | succ q ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    calc (∑ u ∈ Finset.range (b / a), (PowerSeries.X : PowerSeries ℤ) ^ u)
        = (∑ u ∈ Finset.range (b / a), (PowerSeries.X : PowerSeries ℤ) ^ u) *
            ((PowerSeries.invOneSubPow ℤ 1).inv * (PowerSeries.invOneSubPow ℤ 1).val) := by
          rw [(PowerSeries.invOneSubPow ℤ 1).inv_val, mul_one]
      _ = ((∑ u ∈ Finset.range (b / a), (PowerSeries.X : PowerSeries ℤ) ^ u) *
              (1 - PowerSeries.X)) * (PowerSeries.invOneSubPow ℤ 1).val := by
          rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one, mul_assoc]
      _ = (1 - (PowerSeries.X : PowerSeries ℤ) ^ (b / a)) *
            (PowerSeries.invOneSubPow ℤ 1).val := by rw [hmul]
  have hinv3 : (PowerSeries.invOneSubPow ℤ 3).val =
      (PowerSeries.invOneSubPow ℤ 1).val * (PowerSeries.invOneSubPow ℤ 2).val := by
    rw [show (3 : ℕ) = 1 + 2 by decide, PowerSeries.invOneSubPow_add, Units.val_mul]
  have hinv4 : (PowerSeries.invOneSubPow ℤ 4).val =
      (PowerSeries.invOneSubPow ℤ 1).val * (PowerSeries.invOneSubPow ℤ 1).val *
        (PowerSeries.invOneSubPow ℤ 2).val := by
    rw [show (4 : ℕ) = 1 + 3 by decide, PowerSeries.invOneSubPow_add, Units.val_mul, hinv3,
      mul_assoc]
  rw [hgf, sum_range_b_pow_repLen hs hsa, hgeom,
    Polynomial.coe_prefixSumPoly_powerSeries hs, Polynomial.coe_prefixSumPoly_powerSeries hs,
    hinv3, hinv4]
  ring

/-- For `1 ≤ s < a` and `b h : ℕ` (`q = b / a`, `r = b % a`), the cardinality of
`regularUnion s a b h` equals the explicit generating-function truncated-binomial sum. -/
theorem card_regularUnion_eq {s a : ℕ} (hs : 1 ≤ s) (hsa : s < a) (b h : ℕ) :
    ((regularUnion s a b h).card : ℤ) =
      (∑ e ∈ (Polynomial.stepPoly s a).support,
          (Polynomial.stepPoly s a).coeff e *
            ((Int.truncChoose ((h : ℤ) - e + 3) 3 : ℤ) -
              (Int.truncChoose ((h : ℤ) - (b / a : ℕ) - e + 3) 3 : ℤ))) +
        ∑ e ∈ (Polynomial.stepPoly s (b % a)).support,
          (Polynomial.stepPoly s (b % a)).coeff e *
            (Int.truncChoose ((h : ℤ) - (b / a : ℕ) - e + 2) 2 : ℤ) := by
  have hcoeff := congrArg (PowerSeries.coeff h) (powerSeries_regularUnion_eq hs hsa b)
  rw [PowerSeries.coeff_mk, map_add] at hcoeff
  have h1 :
      (((Polynomial.stepPoly s a : Polynomial ℤ) : PowerSeries ℤ) *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (b / a)) *
          (PowerSeries.invOneSubPow ℤ 4).val).coeff h =
        ∑ e ∈ (Polynomial.stepPoly s a).support,
          (Polynomial.stepPoly s a).coeff e *
            ((Int.truncChoose ((h : ℤ) - e + 3) 3 : ℤ) -
              (Int.truncChoose ((h : ℤ) - (b / a : ℕ) - e + 3) 3 : ℤ)) := by
    have hrew :
        ((Polynomial.stepPoly s a : Polynomial ℤ) : PowerSeries ℤ) *
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ (b / a)) *
            (PowerSeries.invOneSubPow ℤ 4).val =
          ((Polynomial.stepPoly s a : Polynomial ℤ) : PowerSeries ℤ) *
              ((PowerSeries.X : PowerSeries ℤ) ^ 0 * (PowerSeries.invOneSubPow ℤ (3 + 1)).val) -
            ((Polynomial.stepPoly s a : Polynomial ℤ) : PowerSeries ℤ) *
              ((PowerSeries.X : PowerSeries ℤ) ^ (b / a) *
                (PowerSeries.invOneSubPow ℤ (3 + 1)).val) := by
      rw [pow_zero, one_mul]
      ring
    rw [hrew, map_sub,
      stepPoly_mul_invOneSubPow_coeff (Polynomial.stepPoly s a) 0 3 h,
      stepPoly_mul_invOneSubPow_coeff (Polynomial.stepPoly s a) (b / a) 3 h,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Nat.cast_zero, sub_zero, mul_sub, Nat.cast_ofNat]
  have h2 :
      (((Polynomial.stepPoly s (b % a) : Polynomial ℤ) : PowerSeries ℤ) *
          (PowerSeries.X : PowerSeries ℤ) ^ (b / a) *
          (PowerSeries.invOneSubPow ℤ 3).val).coeff h =
        ∑ e ∈ (Polynomial.stepPoly s (b % a)).support,
          (Polynomial.stepPoly s (b % a)).coeff e *
            (Int.truncChoose ((h : ℤ) - (b / a : ℕ) - e + 2) 2 : ℤ) := by
    rw [mul_assoc]
    exact stepPoly_mul_invOneSubPow_coeff (Polynomial.stepPoly s (b % a)) (b / a) 2 h
  rw [hcoeff, h1, h2]

/-! ### Theorem 2: Exact characterization for `{0, 1, ..., s, a, b}` -/

private lemma ceil_sub_div_add_le {s : ℕ} (hs : 1 ≤ s) (m n : ℕ) :
    (m + n + s - 1) / s ≤ (m + s - 1) / s + (n + s - 1) / s := by
  let k₁ := (m + s - 1) / s
  let k₂ := (n + s - 1) / s
  have hk₁ : m ≤ k₁ * s := by
    have hdiv : k₁ * s + (m + s - 1) % s = m + s - 1 := by
      rw [mul_comm]
      exact Nat.div_add_mod (m + s - 1) s
    have hmod := Nat.mod_lt (m + s - 1) hs
    omega
  have hk₂ : n ≤ k₂ * s := by
    have hdiv : k₂ * s + (n + s - 1) % s = n + s - 1 := by
      rw [mul_comm]
      exact Nat.div_add_mod (n + s - 1) s
    have hmod := Nat.mod_lt (n + s - 1) hs
    omega
  have hle : m + n + s - 1 ≤ s * (k₁ + k₂) + (s - 1) := by
    have hsum : m + n ≤ (k₁ + k₂) * s := by
      calc m + n ≤ k₁ * s + k₂ * s := add_le_add hk₁ hk₂
        _ = (k₁ + k₂) * s := (add_mul k₁ k₂ s).symm
    rw [mul_comm s (k₁ + k₂)]
    omega
  calc (m + n + s - 1) / s ≤ (s * (k₁ + k₂) + (s - 1)) / s := Nat.div_le_div_right hle
    _ = k₁ + k₂ := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs,
        Nat.div_eq_of_lt (by omega : s - 1 < s), zero_add]

private lemma finiteRepLen_insert_Icc_zero_add_step {s a b : ℕ} (hs : 1 ≤ s) (hsa : s < a)
    (hab : a < b) (hreg : b % a = 0 ∨ (b / a) * s + b % a ≥ a) (n : ℕ) :
    let B := insert a (Finset.Icc 0 s)
    let h1 : 1 ∈ B := Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hs⟩)
    B.finiteRepLen h1 n + 1 ≤ B.finiteRepLen h1 (n + b) := by
  intro B h1
  have ha_pos : 0 < a := lt_trans (by omega) hsa
  set u := n / a
  set x := n % a
  set q := b / a
  set r := b % a
  have hux : u * a + x = n := by rw [mul_comm]; exact Nat.div_add_mod n a
  have hx_lt : x < a := Nat.mod_lt n ha_pos
  have hqr : q * a + r = b := by rw [mul_comm]; exact Nat.div_add_mod b a
  have hr_lt : r < a := Nat.mod_lt b ha_pos
  have hnb_eq : n + b = (u + q + (x + r) / a) * a + (x + r) % a := by
    have hxr : (x + r) / a * a + (x + r) % a = x + r := by
      rw [mul_comm]; exact Nat.div_add_mod (x + r) a
    calc n + b = u * a + x + (q * a + r) := by rw [hux, hqr]
      _ = u * a + q * a + ((x + r) / a * a + (x + r) % a) := by rw [hxr]; ring
      _ = (u + q + (x + r) / a) * a + (x + r) % a := by ring
  have hrep_n : B.finiteRepLen h1 n = u + (x + s - 1) / s := by
    conv_lhs => rw [← hux]
    exact finiteRepLen_insert_Icc_zero hs hsa hx_lt u
  have hrep_nb : B.finiteRepLen h1 (n + b) =
      u + q + (x + r) / a + ((x + r) % a + s - 1) / s := by
    conv_lhs => rw [hnb_eq]
    exact finiteRepLen_insert_Icc_zero hs hsa (Nat.mod_lt (x + r) ha_pos) _
  rw [hrep_n, hrep_nb]
  have hq_pos : 1 ≤ q := Nat.div_pos hab.le ha_pos
  rcases hreg with hr0 | hqs
  · have hdiv0 : (x + r) / a = 0 := by rw [hr0, add_zero]; exact Nat.div_eq_of_lt hx_lt
    have hmodx : (x + r) % a = x := by rw [hr0, add_zero]; exact Nat.mod_eq_of_lt hx_lt
    rw [hdiv0, hmodx]
    omega
  · have hq_ge : (a - r + s - 1) / s ≤ q := by
      have hle : a - r + s - 1 ≤ s * q + (s - 1) := by rw [mul_comm s q]; omega
      calc (a - r + s - 1) / s ≤ (s * q + (s - 1)) / s := Nat.div_le_div_right hle
        _ = q := by
          rw [Nat.add_comm, Nat.add_mul_div_left _ _ hs,
            Nat.div_eq_of_lt (by omega : s - 1 < s), zero_add]
    have hceil_pos : 1 ≤ (a - r + s - 1) / s :=
      Nat.div_pos (by omega : s ≤ a - r + s - 1) hs
    rcases lt_or_ge x (a - r) with hxr_lt | hxr_ge
    · have hdiv0 : (x + r) / a = 0 := Nat.div_eq_of_lt (by omega)
      have hmod_eq : (x + r) % a = x + r := Nat.mod_eq_of_lt (by omega)
      have hmono : (x + s - 1) / s ≤ (x + r + s - 1) / s := Nat.div_le_div_right (by omega)
      rw [hdiv0, hmod_eq]
      omega
    · have hdiv1 : (x + r) / a = 1 := by
        have hsum : x + r = (x - (a - r)) + 1 * a := by omega
        rw [hsum, Nat.add_mul_div_right _ _ ha_pos, Nat.div_eq_of_lt (by omega : x - (a - r) < a),
          zero_add]
      have hmod_eq : (x + r) % a = x - (a - r) := by
        have hsum : x + r = (x - (a - r)) + 1 * a := by omega
        rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hsubadd : (x + s - 1) / s ≤ (a - r + s - 1) / s + (x - (a - r) + s - 1) / s := by
        have hx_split : x = (a - r) + (x - (a - r)) := by omega
        conv_lhs => rw [hx_split]
        exact ceil_sub_div_add_le hs (a - r) (x - (a - r))
      rw [hdiv1, hmod_eq]
      omega

private lemma finiteRepLen_insert_Icc_zero_mul_add_le {s a b : ℕ} (hs : 1 ≤ s) (hsa : s < a)
    (hab : a < b) (hreg : b % a = 0 ∨ (b / a) * s + b % a ≥ a) (v t : ℕ) :
    let B := insert a (Finset.Icc 0 s)
    let h1 : 1 ∈ B := Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hs⟩)
    t + B.finiteRepLen h1 v ≤ B.finiteRepLen h1 (t * b + v) := by
  intro B h1
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := finiteRepLen_insert_Icc_zero_add_step hs hsa hab hreg (t * b + v)
    have hmul : (t + 1) * b + v = t * b + v + b := by ring
    rw [hmul]
    omega

private lemma nsmul_insert_Icc_zero_pair_eq_regularUnion {s a b : ℕ} (hs : 1 ≤ s) (hsa : s < a)
    (hab : a < b) (hreg : b % a = 0 ∨ (b / a) * s + b % a ≥ a) (h : ℕ) :
    h • insert b (insert a (Finset.Icc 0 s)) = regularUnion s a b h := by
  let B := insert a (Finset.Icc 0 s)
  let A := insert b B
  have hB0 : 0 ∈ B := Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le s⟩)
  have hB1 : 1 ∈ B := Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hs⟩)
  have hA0 : 0 ∈ A := Finset.mem_insert_of_mem hB0
  have hA1 : 1 ∈ A := Finset.mem_insert_of_mem hB1
  have hmax : ∀ x ∈ B, x < b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx_icc
    · exact hab
    · exact lt_trans (lt_of_le_of_lt (Finset.mem_Icc.mp hx_icc).2 hsa) hab
  have hb_pos : 0 < b := lt_trans (by omega) hab
  have hstep : ∀ v < b, ∀ t, t + B.finiteRepLen hB1 v ≤ B.finiteRepLen hB1 (t * b + v) :=
    fun v _ t ↦ finiteRepLen_insert_Icc_zero_mul_add_le hs hsa hab hreg v t
  ext n
  rw [← finiteRepLen_le_iff hA0 hA1, mem_regularUnion_iff hs]
  have hdiv : n = (n / b) * b + n % b := by rw [mul_comm]; exact (Nat.div_add_mod n b).symm
  have hmod_lt : n % b < b := Nat.mod_lt n hb_pos
  have hrep_n : A.finiteRepLen hA1 n = n / b + B.finiteRepLen hB1 (n % b) := by
    conv_lhs => rw [hdiv]
    exact finiteRepLen_insert_eq_add hB0 hB1 hmax hstep hmod_lt (n / b)
  rw [hrep_n]
  constructor
  · intro hle
    exact ⟨n % b, hmod_lt, n / b, hle, hdiv⟩
  · rintro ⟨v, hv, t, htle, hnv⟩
    have huniq : n / b = t ∧ n % b = v := by
      have h1d : (t * b + v) / b = t := by
        rw [mul_comm t b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hv, add_zero]
      have h1m : (t * b + v) % b = v := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
      rw [hnv, h1d, h1m]
      exact ⟨rfl, rfl⟩
    rw [huniq.1, huniq.2]
    exact htle

/-- When `1 ≤ s < a < b` and `b % a = 0 ∨ (b / a) * s + b % a ≥ a`, the explicit
truncated-binomial formula for `#(h • {0, 1, ..., s, a, b})` holds for every `h : ℕ`. -/
theorem card_nsmul_interval_pair_of_regular {s a b : ℕ} (hs : 1 ≤ s) (hsa : s < a) (hab : a < b)
    (hreg : b % a = 0 ∨ (b / a) * s + b % a ≥ a) (h : ℕ) :
    ((h • insert b (insert a (Finset.Icc 0 s))).card : ℤ) =
      (∑ e ∈ (Polynomial.stepPoly s a).support,
          (Polynomial.stepPoly s a).coeff e *
            ((Int.truncChoose ((h : ℤ) - e + 3) 3 : ℤ) -
              (Int.truncChoose ((h : ℤ) - (b / a : ℕ) - e + 3) 3 : ℤ))) +
        ∑ e ∈ (Polynomial.stepPoly s (b % a)).support,
          (Polynomial.stepPoly s (b % a)).coeff e *
            (Int.truncChoose ((h : ℤ) - (b / a : ℕ) - e + 2) 2 : ℤ) := by
  rw [nsmul_insert_Icc_zero_pair_eq_regularUnion hs hsa hab hreg h]
  exact card_regularUnion_eq hs hsa b h

/-- For `1 ≤ s < a < b`, the explicit truncated-binomial formula for
`#(h • {0, 1, ..., s, a, b})` holds for every positive integer `h ≥ 1` if and only if
`b % a = 0` or `(b / a) * s + b % a ≥ a`. -/
theorem card_nsmul_interval_pair_iff {s a b : ℕ} (hs : 1 ≤ s) (hsa : s < a) (hab : a < b) :
    (∀ h : ℕ, 1 ≤ h →
      ((h • insert b (insert a (Finset.Icc 0 s))).card : ℤ) =
        (∑ e ∈ (Polynomial.stepPoly s a).support,
            (Polynomial.stepPoly s a).coeff e *
              ((Int.truncChoose ((h : ℤ) - e + 3) 3 : ℤ) -
                (Int.truncChoose ((h : ℤ) - (b / a : ℕ) - e + 3) 3 : ℤ))) +
          ∑ e ∈ (Polynomial.stepPoly s (b % a)).support,
            (Polynomial.stepPoly s (b % a)).coeff e *
              (Int.truncChoose ((h : ℤ) - (b / a : ℕ) - e + 2) 2 : ℤ)) ↔
      b % a = 0 ∨ (b / a) * s + b % a ≥ a := by
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨hr_ne, hqs_lt⟩ := hnot
    let q := b / a
    let r := b % a
    have ha_pos : 0 < a := lt_trans (by omega) hsa
    have hqr : q * a + r = b := by rw [mul_comm]; exact Nat.div_add_mod b a
    have hr_lt : r < a := Nat.mod_lt b ha_pos
    let B := insert a (Finset.Icc 0 s)
    let A := insert b B
    have hB0 : 0 ∈ B := Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le s⟩)
    have hB1 : 1 ∈ B := Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, hs⟩)
    have hA0 : 0 ∈ A := Finset.mem_insert_of_mem hB0
    have hA1 : 1 ∈ A := Finset.mem_insert_of_mem hB1
    have hmax : ∀ y ∈ B, y < b := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy_icc
      · exact hab
      · exact lt_trans (lt_of_le_of_lt (Finset.mem_Icc.mp hy_icc).2 hsa) hab
    let h₀ := q + 1
    have hsub : regularUnion s a b h₀ ⊆ h₀ • A := by
      intro y hy
      rw [mem_regularUnion_iff hs] at hy
      obtain ⟨v, hv, t, htle, rfl⟩ := hy
      rw [← finiteRepLen_le_iff hA0 hA1, finiteRepLen_insert_mul_add hB0 hB1 hmax hv t]
      have h0_mem : B.finiteRepLen hB1 v ∈
          (Finset.range (t + 1)).image fun j ↦ B.finiteRepLen hB1 (v + j * b) - j :=
        Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos t), by simp⟩
      have hmin := Finset.min'_le _ _ h0_mem
      omega
    let x := a - r
    have hx_pos : 0 < x := Nat.sub_pos_of_lt hr_lt
    have hx_lt_b : x < b := by omega
    have hbx_mem : b + x ∈ h₀ • A := by
      have haA : a ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self a _)
      have heq : b + x = h₀ * a := by
        have hq_mul : (q + 1) * a = q * a + a := Nat.succ_mul q a
        dsimp only [x, h₀]
        rw [hq_mul, ← hqr]
        omega
      rw [heq]
      simpa only [smul_eq_mul] using Finset.nsmul_mem_nsmul (n := h₀) haA
    have hbx_not : b + x ∉ regularUnion s a b h₀ := by
      rw [mem_regularUnion_iff hs]
      rintro ⟨v, hv, t, htle, heq⟩
      have hdiv : (b + x) / b = 1 := by
        have h1 : b + x = x + 1 * b := by ring
        rw [h1, Nat.add_mul_div_right _ _ (lt_trans (by omega) hab),
          Nat.div_eq_of_lt hx_lt_b, zero_add]
      have hmod : (b + x) % b = x := by
        have h1 : b + x = x + 1 * b := by ring
        rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx_lt_b]
      have ht_eq : t = 1 := by
        rw [← hdiv, heq, mul_comm t b, Nat.mul_add_div (lt_trans (by omega) hab),
          Nat.div_eq_of_lt hv, add_zero]
      have hv_eq : v = x := by
        rw [← hmod, heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
      rw [ht_eq, hv_eq] at htle
      have hrep_x : B.finiteRepLen hB1 x = (x + s - 1) / s := by
        have hx0 : x = 0 * a + x := by ring
        conv_lhs => rw [hx0]
        rw [finiteRepLen_insert_Icc_zero hs hsa (by omega : x < a), zero_add]
      have hq1_le : q + 1 ≤ (x + s - 1) / s := by
        have hle : (q + 1) * s ≤ x + s - 1 := by
          rw [Nat.succ_mul]
          dsimp only [q, r, x] at *
          omega
        calc q + 1 = ((q + 1) * s) / s := (Nat.mul_div_left (q + 1) hs).symm
          _ ≤ (x + s - 1) / s := Nat.div_le_div_right hle
      rw [hrep_x] at htle
      omega
    have hlt_card : (regularUnion s a b h₀).card < (h₀ • A).card :=
      Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hbx_not (heq ▸ hbx_mem)⟩)
    have hEq1 := hall h₀ (Nat.succ_pos q)
    have hEq2 := card_regularUnion_eq hs hsa b h₀
    have hltZ : ((regularUnion s a b h₀).card : ℤ) < ((h₀ • A).card : ℤ) :=
      Int.ofNat_lt.mpr hlt_card
    rw [hEq1, hEq2] at hltZ
    exact lt_irrefl _ hltZ
  · intro hreg h _
    exact card_nsmul_interval_pair_of_regular hs hsa hab hreg h

/-! ### Corollary 1 and Nathanson's family (`Theorem C`) -/

private lemma stepPoly_one_sum_eq (N : ℕ) (f : ℕ → ℤ) :
    (∑ e ∈ (Polynomial.stepPoly 1 N).support, (Polynomial.stepPoly 1 N).coeff e * f e) =
      f 0 - f N := by
  rw [Polynomial.stepPoly_one]
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp
  · have hsupp : ((1 - (Polynomial.X : Polynomial ℤ) ^ N).support) = {0, N} := by
      ext e
      rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]
      constructor
      · intro hne
        by_contra hboth
        push Not at hboth
        simp [hboth.1, hboth.2] at hne
      · rintro (rfl | rfl)
        · simp [hN_pos.ne'.symm]
        · simp [hN_pos.ne']
    rw [hsupp, Finset.sum_pair hN_pos.ne'.symm]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
      ↓reduceIte, hN_pos.ne', hN_pos.ne'.symm, sub_zero, zero_sub, one_mul, neg_mul]
    ring

/-- For `1 < a < b` (`b = q * a + r`, `0 ≤ r < a`) satisfying `r = 0 ∨ q + r ≥ a`,
`#(h • {0, 1, a, b})` matches the explicit six-term truncated-binomial formula for all
`h : ℕ`. -/
theorem card_nsmul_zero_one_pair_of_regular {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hreg : b % a = 0 ∨ b / a + b % a ≥ a) (h : ℕ) :
    ((h • ({0, 1, a, b} : Finset ℕ)).card : ℤ) =
      (Int.truncChoose ((h : ℤ) + 3) 3 : ℤ) -
        (Int.truncChoose ((h : ℤ) - (b / a : ℕ) + 3) 3 : ℤ) -
        (Int.truncChoose ((h : ℤ) - a + 3) 3 : ℤ) +
        (Int.truncChoose ((h : ℤ) - a - (b / a : ℕ) + 3) 3 : ℤ) +
        (Int.truncChoose ((h : ℤ) - (b / a : ℕ) + 2) 2 : ℤ) -
        (Int.truncChoose ((h : ℤ) - (b / a : ℕ) - (b % a : ℕ) + 2) 2 : ℤ) := by
  have hset : insert b (insert a (Finset.Icc 0 1)) = ({0, 1, a, b} : Finset ℕ) := by
    have hicc : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
    rw [hicc]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hthm := card_nsmul_interval_pair_of_regular le_rfl ha hab
    (by simpa only [mul_one] using hreg) h
  rw [hset] at hthm
  rw [hthm, stepPoly_one_sum_eq a, stepPoly_one_sum_eq (b % a)]
  simp only [Nat.cast_zero, sub_zero]
  rw [show (h : ℤ) - (b / a : ℕ) - (a : ℕ) + 3 = (h : ℤ) - a - (b / a : ℕ) + 3 by ring]
  ring

/-- For `1 < a < b` (`b = q * a + r`, `0 ≤ r < a`), the six-term truncated-binomial formula for
`#(h • {0, 1, a, b})` holds for all positive integers `h ≥ 1` if and only if `r = 0` or
`q + r ≥ a`. -/
theorem card_nsmul_zero_one_pair_iff {a b : ℕ} (ha : 1 < a) (hab : a < b) :
    (∀ h : ℕ, 1 ≤ h →
      ((h • ({0, 1, a, b} : Finset ℕ)).card : ℤ) =
        (Int.truncChoose ((h : ℤ) + 3) 3 : ℤ) -
          (Int.truncChoose ((h : ℤ) - (b / a : ℕ) + 3) 3 : ℤ) -
          (Int.truncChoose ((h : ℤ) - a + 3) 3 : ℤ) +
          (Int.truncChoose ((h : ℤ) - a - (b / a : ℕ) + 3) 3 : ℤ) +
          (Int.truncChoose ((h : ℤ) - (b / a : ℕ) + 2) 2 : ℤ) -
          (Int.truncChoose ((h : ℤ) - (b / a : ℕ) - (b % a : ℕ) + 2) 2 : ℤ)) ↔
      b % a = 0 ∨ b / a + b % a ≥ a := by
  have hset : insert b (insert a (Finset.Icc 0 1)) = ({0, 1, a, b} : Finset ℕ) := by
    have hicc : Finset.Icc 0 1 = ({0, 1} : Finset ℕ) := by decide
    rw [hicc]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  constructor
  · intro hall
    have hiff := card_nsmul_interval_pair_iff le_rfl ha hab
    rw [mul_one] at hiff
    rw [← hiff]
    intro h hh
    have heq := hall h hh
    rw [hset, heq, stepPoly_one_sum_eq a, stepPoly_one_sum_eq (b % a)]
    simp only [Nat.cast_zero, sub_zero]
    rw [show (h : ℤ) - (b / a : ℕ) - (a : ℕ) + 3 = (h : ℤ) - a - (b / a : ℕ) + 3 by ring]
    ring
  · intro hreg h _
    exact card_nsmul_zero_one_pair_of_regular ha hab hreg h

/-- Nathanson's tetrahedral-difference family: for `h ≥ 1`, `0 ≤ i₀ ≤ h - 1`,
`p = 1 + (i₀ - 1)(h + 1)`, and `c = (h + 1 - i₀)(h + 1)`, the set `A = {0, 1, h + 1, c}` has
cardinality `4` and `#(h • A) = Nat.choose (h + 3) 3 - Nat.choose (i₀ + 2) 3`. -/
theorem card_nsmul_nathanson_family {h i₀ : ℕ} (hh : 1 ≤ h) (hi₀ : i₀ ≤ h - 1) :
    let p : ℤ := 1 + ((i₀ : ℤ) - 1) * ((h : ℤ) + 1)
    let c : ℕ := (h + 1 - i₀) * (h + 1)
    (c : ℤ) = (h : ℤ) ^ 2 + (h : ℤ) + 1 - p ∧
      ({0, 1, h + 1, c} : Finset ℕ).card = 4 ∧
      (h • ({0, 1, h + 1, c} : Finset ℕ)).card =
        Nat.choose (h + 3) 3 - Nat.choose (i₀ + 2) 3 := by
  intro p c
  have h1_lt_a : 1 < h + 1 := by omega
  have ha_lt_c : h + 1 < c := by
    have hq_ge : 2 ≤ h + 1 - i₀ := by omega
    calc h + 1 = 1 * (h + 1) := (one_mul _).symm
      _ < (h + 1 - i₀) * (h + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hp_eq : (c : ℤ) = (h : ℤ) ^ 2 + (h : ℤ) + 1 - p := by
    have hi_le : i₀ ≤ h + 1 := by omega
    dsimp only [c, p]
    rw [Nat.cast_mul, Nat.cast_sub hi_le]
    push_cast
    ring
  have hcard4 : ({0, 1, h + 1, c} : Finset ℕ).card = 4 := by
    have hn0 : (0 : ℕ) ∉ ({1, h + 1, c} : Finset ℕ) := by simp; omega
    have hn1 : (1 : ℕ) ∉ ({h + 1, c} : Finset ℕ) := by simp; omega
    have hnh : h + 1 ∉ ({c} : Finset ℕ) := by simp; omega
    rw [Finset.card_insert_of_notMem hn0, Finset.card_insert_of_notMem hn1,
      Finset.card_insert_of_notMem hnh, Finset.card_singleton]
  refine ⟨hp_eq, hcard4, ?_⟩
  have hq : c / (h + 1) = h + 1 - i₀ := Nat.mul_div_left (h + 1 - i₀) (by omega)
  have hr : c % (h + 1) = 0 := Nat.mul_mod_left (h + 1 - i₀) (h + 1)
  have hcor := card_nsmul_zero_one_pair_of_regular h1_lt_a ha_lt_c (Or.inl hr) h
  rw [hq, hr] at hcor
  have ht1 : (Int.truncChoose ((h : ℤ) + 3) 3 : ℤ) = (Nat.choose (h + 3) 3 : ℤ) := by
    norm_cast
    exact Int.truncChoose_natCast (h + 3) 3
  have ht2 : (Int.truncChoose ((h : ℤ) - ((h + 1 - i₀ : ℕ) : ℕ) + 3) 3 : ℤ) =
      (Nat.choose (i₀ + 2) 3 : ℤ) := by
    have heq : (h : ℤ) - ((h + 1 - i₀ : ℕ) : ℕ) + 3 = ((i₀ + 2 : ℕ) : ℤ) := by omega
    rw [heq, Int.truncChoose_natCast]
  have ht3 : Int.truncChoose ((h : ℤ) - ((h + 1 : ℕ) : ℕ) + 3) 3 = 0 :=
    Int.truncChoose_of_lt (by omega)
  have ht4 : Int.truncChoose ((h : ℤ) - ((h + 1 : ℕ) : ℕ) - ((h + 1 - i₀ : ℕ) : ℕ) + 3) 3 =
      0 :=
    Int.truncChoose_of_lt (by omega)
  rw [ht1, ht2, ht3, ht4] at hcor
  simp only [Nat.cast_zero, sub_zero, add_zero] at hcor
  have hle_choose : Nat.choose (i₀ + 2) 3 ≤ Nat.choose (h + 3) 3 :=
    Nat.choose_le_choose 3 (by omega)
  omega

/-- Concrete regular and non-regular intended-domain witnesses: `A = {0, 1, 2, 5, 8}`
(`s = 2, a = 5, b = 8`, `q = 1, r = 3`, regular) gives `#(2 • A) = 13`, whereas
`A' = {0, 1, 2, 5, 7}` (`s = 2, a = 5, b = 7`, `q = 1, r = 2`, non-regular since
`1 * 2 + 2 < 5`) has `U_2 = regularUnion 2 5 7 2 ⊊ 2 • A'` (`12 < 13`), and Nathanson's
family at `h = 3, i₀ = 1` gives `A'' = {0, 1, 4, 12}` with `#(3 • A'') = 19`. -/
theorem card_nsmul_interval_pair_witness :
    let regFormula : ℕ → ℕ → ℕ → ℕ → ℤ := fun s a b h ↦
      (∑ e ∈ (Polynomial.stepPoly s a).support,
          (Polynomial.stepPoly s a).coeff e *
            ((Int.truncChoose ((h : ℤ) - e + 3) 3 : ℤ) -
              (Int.truncChoose ((h : ℤ) - (b / a : ℕ) - e + 3) 3 : ℤ))) +
        ∑ e ∈ (Polynomial.stepPoly s (b % a)).support,
          (Polynomial.stepPoly s (b % a)).coeff e *
            (Int.truncChoose ((h : ℤ) - (b / a : ℕ) - e + 2) 2 : ℤ)
    ((2 • ({0, 1, 2, 5, 8} : Finset ℕ)).card : ℤ) = 13 ∧
      regFormula 2 5 8 2 = 13 ∧
      (regularUnion 2 5 7 2).card = 12 ∧
      (2 • ({0, 1, 2, 5, 7} : Finset ℕ)).card = 13 ∧
      ((2 • ({0, 1, 2, 5, 7} : Finset ℕ)).card : ℤ) ≠ regFormula 2 5 7 2 ∧
      (3 • ({0, 1, 4, 12} : Finset ℕ)).card = 19 := by
  have hreg1 : ((2 • ({0, 1, 2, 5, 8} : Finset ℕ)).card : ℤ) = 13 := by decide
  have hreg2 :
      (∑ e ∈ (Polynomial.stepPoly 2 5).support,
          (Polynomial.stepPoly 2 5).coeff e *
            ((Int.truncChoose ((2 : ℤ) - e + 3) 3 : ℤ) -
              (Int.truncChoose ((2 : ℤ) - (8 / 5 : ℕ) - e + 3) 3 : ℤ))) +
        ∑ e ∈ (Polynomial.stepPoly 2 (8 % 5)).support,
          (Polynomial.stepPoly 2 (8 % 5)).coeff e *
            (Int.truncChoose ((2 : ℤ) - (8 / 5 : ℕ) - e + 2) 2 : ℤ) = 13 := by
    have hset : insert 8 (insert 5 (Finset.Icc 0 2)) = ({0, 1, 2, 5, 8} : Finset ℕ) := by decide
    have hthm := card_nsmul_interval_pair_of_regular (s := 2) (a := 5) (b := 8)
      (by omega) (by omega) (by omega) (Or.inr (by omega)) 2
    rw [hset, hreg1] at hthm
    exact hthm.symm
  have hnonreg_card : (2 • ({0, 1, 2, 5, 7} : Finset ℕ)).card = 13 := by decide
  have hnonreg_U : (regularUnion 2 5 7 2).card = 12 := by
    rw [regularUnion_card_eq_sum (s := 2) (a := 5) (b := 7) (h := 2) (by omega)]
    have hfin : ∀ v < 7,
        (insert 5 (Finset.Icc 0 2)).finiteRepLen
          (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) v =
          v / 5 + (v % 5 + 1) / 2 := by
      intro v _
      have hv_eq : (v / 5) * 5 + v % 5 = v := by rw [mul_comm]; exact Nat.div_add_mod v 5
      conv_lhs => rw [← hv_eq]
      rw [finiteRepLen_insert_Icc_zero (s := 2) (a := 5) (by omega) (by omega)
        (Nat.mod_lt v (by omega)) (v / 5)]
      omega
    have hsum : (∑ v ∈ Finset.range 7,
        (3 - (insert 5 (Finset.Icc 0 2)).finiteRepLen
          (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) v)) =
        ∑ v ∈ Finset.range 7, (3 - (v / 5 + (v % 5 + 1) / 2)) :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hfin v (Finset.mem_range.mp hv)]
    rw [hsum]
    decide
  have hnonreg_neq :
      ((2 • ({0, 1, 2, 5, 7} : Finset ℕ)).card : ℤ) ≠
        (∑ e ∈ (Polynomial.stepPoly 2 5).support,
            (Polynomial.stepPoly 2 5).coeff e *
              ((Int.truncChoose ((2 : ℤ) - e + 3) 3 : ℤ) -
                (Int.truncChoose ((2 : ℤ) - (7 / 5 : ℕ) - e + 3) 3 : ℤ))) +
          ∑ e ∈ (Polynomial.stepPoly 2 (7 % 5)).support,
            (Polynomial.stepPoly 2 (7 % 5)).coeff e *
              (Int.truncChoose ((2 : ℤ) - (7 / 5 : ℕ) - e + 2) 2 : ℤ) := by
    have hU := card_regularUnion_eq (s := 2) (a := 5) (by omega) (by omega) 7 2
    simp only [Nat.cast_ofNat] at hU
    rw [← hU, hnonreg_U, hnonreg_card]
    decide
  have hnath : (3 • ({0, 1, 4, 12} : Finset ℕ)).card = 19 := by
    have hthm := (card_nsmul_nathanson_family (h := 3) (i₀ := 1) (by omega) (by omega)).2.2
    rw [hthm]
    decide
  exact ⟨hreg1, hreg2, hnonreg_U, hnonreg_card, hnonreg_neq, hnath⟩

end Finset
