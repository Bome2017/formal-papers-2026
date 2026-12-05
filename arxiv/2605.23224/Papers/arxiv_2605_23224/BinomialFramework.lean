module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Namhun Koo, Soonhak Kwon, Minwoo Ko,
   Byunguk Kim, "On APN Exponents and the Differential and Boomerang Properties of Binomials in
   Characteristic 3", arXiv:2605.23224 (v1), https://arxiv.org/abs/2605.23224v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23224.Defs

import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Differential and Boomerang Framework for Binomials $F_r(x) = x^r(1 + \chi(x))$

This module formalizes the general differential, boomerang, and spectral framework from
Section 2.3 and Section 5 of `arXiv:2605.23224v1` over finite fields $F$ with
$|F| \equiv 3 \pmod{4}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_23224.sum_differentialSpectrum_eq_card`,
  `Papers.arxiv_2605_23224.sum_mul_differentialSpectrum_eq_card`,
  `Papers.arxiv_2605_23224.sum_boomerangSpectrum_eq_card_sub_one`: general differential and
  boomerang spectrum identities.
* `Papers.arxiv_2605_23224.diffPairCount_true_true_zero`,
  `Papers.arxiv_2605_23224.diffPairCount_false_false_zero`,
  `Papers.arxiv_2605_23224.diffPairCount_false_true_add_true_false_le_one`,
  `Papers.arxiv_2605_23224.differentialCount_unitBinomialMap_zero`,
  `Papers.arxiv_2605_23224.differentialCount_unitBinomialMap_two`,
  `Papers.arxiv_2605_23224.differentialUniformity_unitBinomialMap`,
  `Papers.arxiv_2605_23224.isLocallyAPN_unitBinomialMap`: differential properties of $F_r$.
* `Papers.arxiv_2605_23224.boomerangQuadCount_eq_zero_disj`,
  `Papers.arxiv_2605_23224.boomerangCount_unitBinomialMap_neg_two_mul_pow`,
  `Papers.arxiv_2605_23224.boomerangCount_unitBinomialMap_two_mul_pow`,
  `Papers.arxiv_2605_23224.boomerangCount_unitBinomialMap_of_ne`,
  `Papers.arxiv_2605_23224.boomerangUniformity_unitBinomialMap_le_two`: boomerang properties
  of $F_r$ including both exact $\pm 2\alpha^r$ cases.
* `Papers.arxiv_2605_23224.isLocallyPN_of_diffPairCount`,
  `Papers.arxiv_2605_23224.differentialSpectrum_of_locallyPN`: general criterion for $F_r$ to
  be locally-PN and its three-valued differential spectrum when $|F| > 3$.
* `Papers.arxiv_2605_23224.boomerangUniformity_eq_zero_iff`: equivalence between $\beta_{F_r} = 0$
  and $\delta_{F_r}(1, b) \le 1$ for all $b \in F^\times$.

## Source correspondence

`OnAPNexponentsArxiv.tex` (`arXiv:2605.23224v1`):
* Sec 2.3, Thm 2.7 (`\label{KKKK25 DU_thm}`, `OnAPNexponentsArxiv.tex:533-545`).
* Sec 2.3, Thm 2.8 (`\label{KKKK25 BU_thm}`, `OnAPNexponentsArxiv.tex:557-565`).
* Sec 2.3, Eq. `\eqref{DS_identity}` (`OnAPNexponentsArxiv.tex:575-577`).
* Sec 2.3, Prop 2.9 (`\label{Locally-PN_prop}`, `OnAPNexponentsArxiv.tex:583-593`).
* Sec 2.3, Prop 2.10 (`\label{BU0_prop}`, `OnAPNexponentsArxiv.tex:608-610`).
* Sec 5, Eq. `\eqref{BS_identity}` (`OnAPNexponentsArxiv.tex:1312-1314`).

## Formalization notes

* In Thm 2.8(3), `boomerangCount_unitBinomialMap_neg_two_mul_pow` proves the stated vanishing
  `B_{0001}(b) = B_{0010}(b) = B_{1000}(b) = 0` and `\beta_{F_r}(1, b) = 1 + B_{0100}(b) \le 2`
  at `b = -2\alpha^r`, while `boomerangCount_unitBinomialMap_two_mul_pow` proves the matching
  symmetric formula `B_{0100}(2\alpha^r) = B_{0010}(2\alpha^r) = B_{1000}(2\alpha^r) = 0` and
  `\beta_{F_r}(1, 2\alpha^r) = 1 + B_{0001}(2\alpha^r) = 1 + B_{0100}(-2\alpha^r) \le 2`.
* In Prop 2.9, the 3-value differential spectrum formula requires `3 < Fintype.card F` because at
  `|F| = 3` the index `(3 + 1) / 4 = 1` collides with `i = 1`.
-/

public section

namespace Papers.arxiv_2605_23224

open Finset FiniteField

section SpectrumIdentities

variable {F : Type*} [Field F] [Fintype F]

/-- Every differential count $\delta_f(1, b)$ vanishes strictly above the differential uniformity,
so `differentialSpectrum f i = 0` for `differentialUniformity f < i`. -/
theorem differentialSpectrum_eq_zero_of_lt (f : F → F) {i : ℕ}
    (hi : differentialUniformity f < i) : differentialSpectrum f i = 0 := by
  classical
  rw [differentialSpectrum_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
  intro b hb; rw [mem_filter] at hb
  have hle : differentialCount f 1 b ≤ differentialUniformity f :=
    differentialCount_le_differentialUniformity one_ne_zero
  omega

/-- The differential spectrum multiplicities of any function $f : F \to F$ sum to $|F|$:
$\sum_{i=0}^{\delta_f} \omega_i = |F|$. -/
theorem sum_differentialSpectrum_eq_card (f : F → F) :
    ∑ i ∈ range (differentialUniformity f + 1), differentialSpectrum f i = Fintype.card F := by
  classical
  simp_rw [differentialSpectrum_eq_card]
  have hmaps : ∀ b ∈ (univ : Finset F),
      differentialCount f 1 b ∈ range (differentialUniformity f + 1) := fun b _ ↦
    mem_range.mpr (Nat.lt_succ_of_le (differentialCount_le_differentialUniformity one_ne_zero))
  simpa [card_univ] using
    (card_eq_sum_card_fiberwise (f := fun b : F ↦ differentialCount f 1 b) hmaps).symm

/-- The weighted sum of the differential spectrum of any function $f : F \to F$ equals $|F|$:
$\sum_{i=0}^{\delta_f} i \cdot \omega_i = |F|$. -/
theorem sum_mul_differentialSpectrum_eq_card (f : F → F) :
    ∑ i ∈ range (differentialUniformity f + 1), i * differentialSpectrum f i = Fintype.card F := by
  classical
  have hmaps : ∀ b ∈ (univ : Finset F),
      differentialCount f 1 b ∈ range (differentialUniformity f + 1) := fun b _ ↦
    mem_range.mpr (Nat.lt_succ_of_le (differentialCount_le_differentialUniformity one_ne_zero))
  have hfib :
      ∑ i ∈ range (differentialUniformity f + 1), i * differentialSpectrum f i =
        ∑ b : F, differentialCount f 1 b := by
    rw [← sum_fiberwise_of_maps_to hmaps (fun b ↦ differentialCount f 1 b)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [differentialSpectrum_eq_card, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun b hb ↦ (mem_filter.mp hb).2.symm
  rw [hfib]
  simp_rw [differentialCount_eq_card, card_eq_sum_ones]
  have hswap :
      (∑ b : F, ∑ _x ∈ univ.filter (fun x : F ↦ f (x + 1) - f x = b), 1) = ∑ _x : F, 1 :=
    sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _
  rw [hswap, sum_const, card_univ, smul_eq_mul, mul_one]

/-- Every boomerang count $\beta_f(1, b)$ ($b \neq 0$) is bounded by the boomerang uniformity, so
`boomerangSpectrum f i = 0` for `boomerangUniformity f < i`. -/
theorem boomerangSpectrum_eq_zero_of_lt (f : F → F) {i : ℕ}
    (hi : boomerangUniformity f < i) : boomerangSpectrum f i = 0 := by
  classical
  rw [boomerangSpectrum_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
  intro b hb; rw [mem_filter, mem_erase] at hb
  have hle : boomerangCount f 1 b ≤ boomerangUniformity f :=
    boomerangCount_le_boomerangUniformity one_ne_zero hb.1.1
  omega

/-- The boomerang spectrum multiplicities of any function $f : F \to F$ sum to $|F| - 1$:
$\sum_{i=0}^{\beta_f} \nu_i = |F| - 1$. -/
theorem sum_boomerangSpectrum_eq_card_sub_one (f : F → F) :
    ∑ i ∈ range (boomerangUniformity f + 1), boomerangSpectrum f i = Fintype.card F - 1 := by
  classical
  simp_rw [boomerangSpectrum_eq_card]
  have hmaps : ∀ b ∈ (univ.erase (0 : F)),
      boomerangCount f 1 b ∈ range (boomerangUniformity f + 1) := by
    intro b hb; rw [mem_erase] at hb
    exact mem_range.mpr (Nat.lt_succ_of_le (boomerangCount_le_boomerangUniformity one_ne_zero hb.1))
  have hsum := (card_eq_sum_card_fiberwise (f := fun b : F ↦ boomerangCount f 1 b) hmaps).symm
  rwa [card_erase_of_mem (mem_univ (0 : F)), card_univ] at hsum

end SpectrumIdentities

section BinomialHelpers

variable {F : Type*} [Field F] [Fintype F]

private lemma ringChar_ne_two_of_card_mod_four_eq_three (hcard4 : Fintype.card F % 4 = 3) :
    ringChar F ≠ 2 := by
  intro hrc; rcases FiniteField.card' (K := F) with ⟨p, hp, n, _, hcard⟩
  have hp2 : p = 2 := CharP.eq F hp (hrc ▸ ringChar.charP F); subst hp2
  have hdvd : 2 ∣ Fintype.card F := hcard ▸ dvd_pow_self 2 n.ne_zero; omega

private lemma two_ne_zero_of_card_mod_four_eq_three (hcard4 : Fintype.card F % 4 = 3) :
    (2 : F) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_card_mod_four_eq_three hcard4)

omit [Fintype F] in
private lemma zero_ne_neg_one' : (0 : F) ≠ -1 := ne_comm.mp (neg_ne_zero.mpr one_ne_zero)

private lemma quadPairSet_disjoint {i₁ j₁ i₂ j₂ : Bool} (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (quadPairSet F i₁ j₁) (quadPairSet F i₂ j₂) := by
  classical
  rw [disjoint_left]; intro x hx₁ hx₂; rw [mem_quadPairSet] at hx₁ hx₂; apply hne
  have hi : i₁ = i₂ := by by_contra h; cases i₁ <;> cases i₂ <;> simp_all
  have hj : j₁ = j₂ := by by_contra h; cases j₁ <;> cases j₂ <;> simp_all
  exact Prod.ext hi hj

private lemma neg_one_notMem_quadPairSet (i j : Bool) : (-1 : F) ∉ quadPairSet F i j := by
  classical
  rw [mem_quadPairSet]; intro h; have h1 := h.2
  rw [neg_add_cancel, quadraticChar_zero] at h1; cases j <;> simp at h1

private lemma zero_notMem_quadPairSet (i j : Bool) : (0 : F) ∉ quadPairSet F i j := by
  classical
  rw [mem_quadPairSet]; intro h; have h1 := h.1
  rw [quadraticChar_zero] at h1; cases i <;> simp at h1

private lemma mem_quadPairSet_or_eq_zero_or_eq_neg_one (x : F) :
    x = 0 ∨ x = -1 ∨
      x ∈ quadPairSet F false false ∨ x ∈ quadPairSet F false true ∨
      x ∈ quadPairSet F true false ∨ x ∈ quadPairSet F true true := by
  classical
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  by_cases hx1 : x = -1
  · exact Or.inr (Or.inl hx1)
  have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
  rcases quadraticChar_dichotomy hx0 with hχx | hχx <;>
    rcases quadraticChar_dichotomy hx1' with hχx1 | hχx1 <;>
    simp [mem_quadPairSet, hχx, hχx1]

private lemma card_quadPairSet_true_true (hcard4 : Fintype.card F % 4 = 3) :
    (quadPairSet F true true).card = (Fintype.card F - 3) / 4 := by
  classical
  have hF : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_three hcard4
  have hneg1_chi : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_three hcard4
  have hlhs :
      (∑ x : F, (1 - quadraticChar F x) * (1 - quadraticChar F (x + 1))) =
        (Fintype.card F : ℤ) - 1 := by
    have hexp : ∀ x : F,
        (1 - quadraticChar F x) * (1 - quadraticChar F (x + 1)) =
          1 - quadraticChar F x - quadraticChar F (x + 1) +
            quadraticChar F (-1) * quadraticChar F (x * ((-1 : F) - x)) := fun x ↦ by
      rw [← map_mul, show (-1 : F) * (x * ((-1 : F) - x)) = x * (x + 1) by ring, map_mul]; ring
    have hshift : ∑ x : F, quadraticChar F (x + 1) = 0 := by
      have h : (∑ x : F, quadraticChar F (x + 1)) =
          ∑ x : F, quadraticChar F (Equiv.addRight (1 : F) x) := rfl
      rw [h, Equiv.sum_comp (Equiv.addRight (1 : F)), quadraticChar_sum_zero hF]
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
      quadraticChar_sum_zero hF, ← mul_sum, TauCeti.sum_quadraticChar_mul_sub hF (-1 : F),
      ite_eq_right_iff.mpr (fun h ↦ (neg_ne_zero.mpr (one_ne_zero (α := F)) h).elim),
      hshift, hneg1_chi]; ring
  have hrhs :
      (∑ x : F, (1 - quadraticChar F x) * (1 - quadraticChar F (x + 1))) =
        4 * ((quadPairSet F true true).card : ℤ) + 2 := by
    have hpt : ∀ x : F,
        (1 - quadraticChar F x) * (1 - quadraticChar F (x + 1)) =
          (if x ∈ quadPairSet F true true then (4 : ℤ) else 0) +
            (if x = -1 then (2 : ℤ) else 0) := fun x ↦ by
      by_cases hx0 : x = 0
      · subst hx0; simp [zero_notMem_quadPairSet (F := F) true true, zero_ne_neg_one' (F := F)]
      by_cases hx1 : x = -1
      · subst hx1; simp [neg_one_notMem_quadPairSet (F := F) true true, hneg1_chi]
      have hx1' : x + 1 ≠ 0 := fun h ↦ hx1 (eq_neg_of_add_eq_zero_left h)
      rw [ite_eq_right_iff.mpr (fun h ↦ (hx1 h).elim), add_zero]
      rcases quadraticChar_dichotomy hx0 with hχx | hχx <;>
        rcases quadraticChar_dichotomy hx1' with hχx1 | hχx1 <;>
        simp [mem_quadPairSet, quadSign_true, hχx, hχx1]
    simp_rw [hpt, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
      sum_ite_eq', mem_univ, ite_true]; ring
  rw [hlhs] at hrhs; omega

private lemma injOn_pow_of_gcd_dvd_two (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) {x y : F}
    [DecidableEq F] (hx : quadraticChar F x = 1) (hy : quadraticChar F y = 1)
    (hpow : x ^ r = y ^ r) : x = y := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
  rcases (quadraticChar_one_iff_isSquare hx0).mp hx with ⟨a, ha⟩
  rcases (quadraticChar_one_iff_isSquare hy0).mp hy with ⟨b, hb⟩
  have hb0 : b ≠ 0 := fun h ↦ hy0 (by simp [hb, h])
  let z : F := x / y; have hzsq : z = (a / b) ^ 2 := by dsimp [z]; rw [ha, hb]; field_simp
  have hab0 : a / b ≠ 0 := div_ne_zero (fun h ↦ hx0 (by simp [ha, h])) hb0
  let m : ℕ := (Fintype.card F - 1) / 2; have hm2 : 2 * m = Fintype.card F - 1 := by omega
  have hzm : z ^ m = 1 := by
    rw [hzsq, ← pow_mul, hm2]; exact FiniteField.pow_card_sub_one_eq_one (a / b) hab0
  have hzr : z ^ r = 1 := by dsimp [z]; rw [div_pow, hpow, div_self (pow_ne_zero r hy0)]
  have hord : orderOf z ∣ Nat.gcd r m :=
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hzr) (orderOf_dvd_iff_pow_eq_one.mpr hzm)
  have hgcd_dvd2 : Nat.gcd r m ∣ 2 :=
    dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_left r m)
      ((Nat.gcd_dvd_right r m).trans (hm2 ▸ dvd_mul_left m 2))) hgcd
  have hgcd_one : Nat.gcd r m = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hgcd_dvd2 with h1 | h2
    · exact h1
    · exfalso; have hdvd : 2 ∣ m := h2 ▸ Nat.gcd_dvd_right r m; omega
  rw [hgcd_one, Nat.dvd_one, orderOf_eq_one_iff] at hord; exact eq_of_div_eq_one hord

private lemma binomialMap_mul_of_quadraticChar_eq_one [DecidableEq F]
    {a : F} (ha : quadraticChar F a = 1) (r : ℕ) (u x : F) :
    binomialMap F r u (a * x) = a ^ r * binomialMap F r u x := by
  rw [binomialMap_apply, binomialMap_apply, mul_pow, map_mul, ha, one_mul]; ring

private lemma hasDiffEquivOne_unitBinomialMap (hcard4 : Fintype.card F % 4 = 3) (r : ℕ) :
    HasDiffEquivOne (unitBinomialMap F r) := by
  classical
  rw [hasDiffEquivOne_def]
  intro a ha
  rcases quadraticChar_dichotomy ha with hχa | hχa
  · refine ⟨(Equiv.mulLeft₀ (a ^ r) (pow_ne_zero r ha)).symm, fun b ↦ ?_⟩
    rw [differentialCount_eq_card, differentialCount_eq_card]
    refine (Finset.card_bij (fun y _ ↦ a * y) ?_ ?_ ?_).symm
    · intro y hy; rw [mem_filter] at hy ⊢; refine ⟨mem_univ _, ?_⟩
      have hy' := (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero r ha)).mp
        (hy.2.trans (congrFun (Equiv.mulLeft₀_symm_apply (a ^ r) (pow_ne_zero r ha)) b))
      simp only [unitBinomialMap_def] at hy' ⊢
      rw [show a * y + a = a * (y + 1) by ring, binomialMap_mul_of_quadraticChar_eq_one hχa,
        binomialMap_mul_of_quadraticChar_eq_one hχa, ← mul_sub, hy']
    · intro y₁ _ y₂ _ h; exact mul_left_cancel₀ ha h
    · intro x hx; rw [mem_filter] at hx
      refine ⟨a⁻¹ * x, mem_filter.mpr ⟨mem_univ _, ?_⟩, mul_inv_cancel_left₀ ha x⟩
      rw [congrFun (Equiv.mulLeft₀_symm_apply (a ^ r) (pow_ne_zero r ha)) b]
      refine (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero r ha)).mpr ?_
      simp only [unitBinomialMap_def]
      rw [mul_sub, ← binomialMap_mul_of_quadraticChar_eq_one hχa,
        ← binomialMap_mul_of_quadraticChar_eq_one hχa,
        show a * (a⁻¹ * x + 1) = x + a by field_simp,
        show a * (a⁻¹ * x) = x by field_simp]; exact hx.2
  · have hna : quadraticChar F (-a) = 1 := by
      rw [show -a = (-1) * a by ring, map_mul,
        quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, hχa]; ring
    have hna0 : -a ≠ 0 := neg_ne_zero.mpr ha
    let c : F := -((-a) ^ r); have hc : c ≠ 0 := neg_ne_zero.mpr (pow_ne_zero r hna0)
    refine ⟨(Equiv.mulLeft₀ c hc).symm, fun b ↦ ?_⟩
    rw [differentialCount_eq_card, differentialCount_eq_card]
    refine (Finset.card_bij (fun y _ ↦ (-a) * (y + 1)) ?_ ?_ ?_).symm
    · intro y hy; rw [mem_filter] at hy ⊢; refine ⟨mem_univ _, ?_⟩
      have hy' := (eq_inv_mul_iff_mul_eq₀ hc).mp
        (hy.2.trans (congrFun (Equiv.mulLeft₀_symm_apply c hc) b))
      simp only [unitBinomialMap_def, c] at hy' ⊢
      rw [show (-a) * (y + 1) + a = (-a) * y by ring,
        binomialMap_mul_of_quadraticChar_eq_one hna, binomialMap_mul_of_quadraticChar_eq_one hna]
      linear_combination hy'
    · intro y₁ _ y₂ _ h; exact add_right_cancel (mul_left_cancel₀ hna0 h)
    · intro x hx; rw [mem_filter] at hx
      have h2 : (-a) * ((-a)⁻¹ * (x + a) + 1) = x := by field_simp; ring
      refine ⟨(-a)⁻¹ * (x + a), mem_filter.mpr ⟨mem_univ _, ?_⟩, h2⟩
      rw [congrFun (Equiv.mulLeft₀_symm_apply c hc) b]
      refine (eq_inv_mul_iff_mul_eq₀ hc).mpr ?_
      simp only [unitBinomialMap_def, c]
      rw [show -((-a) ^ r) * (binomialMap F r 1 ((-a)⁻¹ * (x + a) + 1) -
            binomialMap F r 1 ((-a)⁻¹ * (x + a))) =
          (-a) ^ r * binomialMap F r 1 ((-a)⁻¹ * (x + a)) -
          (-a) ^ r * binomialMap F r 1 ((-a)⁻¹ * (x + a) + 1) by ring,
        ← binomialMap_mul_of_quadraticChar_eq_one hna,
        ← binomialMap_mul_of_quadraticChar_eq_one hna,
        show (-a) * ((-a)⁻¹ * (x + a)) = x + a by field_simp, h2]; exact hx.2

private lemma boomerangCount_unitBinomialMap (hcard4 : Fintype.card F % 4 = 3) (r : ℕ)
    {a : F} (ha : a ≠ 0) (b : F) :
    ∃ b' : F, (b ≠ 0 → b' ≠ 0) ∧
      boomerangCount (unitBinomialMap F r) a b = boomerangCount (unitBinomialMap F r) 1 b' := by
  classical
  rcases quadraticChar_dichotomy ha with hχa | hχa
  · refine ⟨(a ^ r)⁻¹ * b, fun hb ↦ mul_ne_zero (inv_ne_zero (pow_ne_zero r ha)) hb, ?_⟩
    rw [boomerangCount_eq_card, boomerangCount_eq_card]
    refine (Finset.card_bij (fun uv _ ↦ (a * uv.1, a * uv.2)) ?_ ?_ ?_).symm
    · intro ⟨u, v⟩ huv; rw [mem_filter] at huv ⊢
      have h1 := (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero r ha)).mp huv.2.1
      have h2 := (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero r ha)).mp huv.2.2
      simp only [unitBinomialMap_def] at h1 h2 ⊢
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [binomialMap_mul_of_quadraticChar_eq_one hχa,
          binomialMap_mul_of_quadraticChar_eq_one hχa, ← mul_sub, h1]
      · rw [show a * u + a = a * (u + 1) by ring, show a * v + a = a * (v + 1) by ring,
          binomialMap_mul_of_quadraticChar_eq_one hχa,
          binomialMap_mul_of_quadraticChar_eq_one hχa, ← mul_sub, h2]
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      have h' := Prod.ext_iff.mp h
      exact Prod.ext (mul_left_cancel₀ ha h'.1) (mul_left_cancel₀ ha h'.2)
    · intro ⟨x, y⟩ hxy; rw [mem_filter] at hxy
      refine ⟨(a⁻¹ * x, a⁻¹ * y), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩,
        Prod.ext (mul_inv_cancel_left₀ ha x) (mul_inv_cancel_left₀ ha y)⟩
      · refine (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero r ha)).mpr ?_
        simp only [unitBinomialMap_def]
        rw [mul_sub, ← binomialMap_mul_of_quadraticChar_eq_one hχa,
          ← binomialMap_mul_of_quadraticChar_eq_one hχa,
          show a * (a⁻¹ * x) = x by field_simp, show a * (a⁻¹ * y) = y by field_simp]; exact hxy.2.1
      · refine (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero r ha)).mpr ?_
        simp only [unitBinomialMap_def]
        rw [mul_sub, ← binomialMap_mul_of_quadraticChar_eq_one hχa,
          ← binomialMap_mul_of_quadraticChar_eq_one hχa,
          show a * (a⁻¹ * x + 1) = x + a by field_simp,
          show a * (a⁻¹ * y + 1) = y + a by field_simp]; exact hxy.2.2
  · have hna : quadraticChar F (-a) = 1 := by
      rw [show -a = (-1) * a by ring, map_mul,
        quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, hχa]; ring
    have hna0 : -a ≠ 0 := neg_ne_zero.mpr ha
    refine ⟨((-a) ^ r)⁻¹ * b, fun hb ↦ mul_ne_zero (inv_ne_zero (pow_ne_zero r hna0)) hb, ?_⟩
    rw [boomerangCount_eq_card, boomerangCount_eq_card]
    refine (Finset.card_bij (fun uv _ ↦ ((-a) * (uv.1 + 1), (-a) * (uv.2 + 1))) ?_ ?_ ?_).symm
    · intro ⟨u, v⟩ huv; rw [mem_filter] at huv ⊢
      have h1 := (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero r hna0)).mp huv.2.1
      have h2 := (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero r hna0)).mp huv.2.2
      simp only [unitBinomialMap_def] at h1 h2 ⊢
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [binomialMap_mul_of_quadraticChar_eq_one hna,
          binomialMap_mul_of_quadraticChar_eq_one hna, ← mul_sub, h2]
      · rw [show (-a) * (u + 1) + a = (-a) * u by ring,
          show (-a) * (v + 1) + a = (-a) * v by ring,
          binomialMap_mul_of_quadraticChar_eq_one hna,
          binomialMap_mul_of_quadraticChar_eq_one hna, ← mul_sub, h1]
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      have h' := Prod.ext_iff.mp h
      exact Prod.ext (add_right_cancel (mul_left_cancel₀ hna0 h'.1))
        (add_right_cancel (mul_left_cancel₀ hna0 h'.2))
    · intro ⟨x, y⟩ hxy; rw [mem_filter] at hxy
      have h1x : (-a) * ((-a)⁻¹ * (x + a) + 1) = x := by field_simp; ring
      have h1y : (-a) * ((-a)⁻¹ * (y + a) + 1) = y := by field_simp; ring
      refine ⟨((-a)⁻¹ * (x + a), (-a)⁻¹ * (y + a)),
        mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, Prod.ext h1x h1y⟩
      · refine (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero r hna0)).mpr ?_
        simp only [unitBinomialMap_def]
        rw [mul_sub, ← binomialMap_mul_of_quadraticChar_eq_one hna,
          ← binomialMap_mul_of_quadraticChar_eq_one hna,
          show (-a) * ((-a)⁻¹ * (x + a)) = x + a by field_simp,
          show (-a) * ((-a)⁻¹ * (y + a)) = y + a by field_simp]; exact hxy.2.2
      · refine (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero r hna0)).mpr ?_
        simp only [unitBinomialMap_def]
        rw [mul_sub, ← binomialMap_mul_of_quadraticChar_eq_one hna,
          ← binomialMap_mul_of_quadraticChar_eq_one hna, h1x, h1y]; exact hxy.2.1

private lemma unitBinomialMap_zero {r : ℕ} (hr : 0 < r) : unitBinomialMap F r 0 = 0 := by
  classical
  rw [unitBinomialMap_apply, zero_pow hr.ne', zero_mul]

private lemma unitBinomialMap_one (r : ℕ) : unitBinomialMap F r 1 = 2 := by
  classical
  rw [unitBinomialMap_apply, one_pow, one_mul, map_one, Int.cast_one]; ring

private lemma unitBinomialMap_neg_one (hcard4 : Fintype.card F % 4 = 3) (r : ℕ) :
    unitBinomialMap F r (-1) = 0 := by
  classical
  rw [unitBinomialMap_apply, quadraticChar_neg_one_of_card_mod_four_eq_three hcard4]; simp

private lemma unitBinomialMap_of_quadraticChar_eq_one [DecidableEq F] {r : ℕ} {x : F}
    (hx : quadraticChar F x = 1) : unitBinomialMap F r x = 2 * x ^ r := by
  rw [unitBinomialMap_apply, hx, Int.cast_one]; ring

private lemma unitBinomialMap_of_quadraticChar_eq_neg_one [DecidableEq F] {r : ℕ} {x : F}
    (hx : quadraticChar F x = -1) : unitBinomialMap F r x = 0 := by
  rw [unitBinomialMap_apply, hx]; simp

private lemma quadraticChar_eq_one_of_unitBinomialMap_ne_zero [DecidableEq F] {r : ℕ}
    (hr : 0 < r) {x : F} (hx : unitBinomialMap F r x ≠ 0) : quadraticChar F x = 1 := by
  by_cases hx0 : x = 0
  · subst hx0; exact absurd (unitBinomialMap_zero hr) hx
  rcases quadraticChar_dichotomy hx0 with hχ | hχ
  · exact hχ
  · exact absurd (unitBinomialMap_of_quadraticChar_eq_neg_one hχ) hx

private lemma card_three_elems_props (hcard4 : Fintype.card F % 4 = 3)
    (hcard3 : Fintype.card F = 3) :
    (3 : F) = 0 ∧ ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  have huniv : ({0, 1, -1} : Finset F) = univ := by
    refine eq_univ_of_card _ ?_
    have h1ne : (1 : F) ≠ -1 := fun h ↦ h2 (by linear_combination h)
    rw [card_insert_of_notMem (by simp [zero_ne_neg_one' (F := F)]),
      card_insert_of_notMem (by simp [h1ne]), card_singleton, hcard3]
  have hx3 : ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 := fun x ↦ by
    have hmem : x ∈ ({0, 1, -1} : Finset F) := huniv ▸ mem_univ x; simpa using hmem
  refine ⟨?_, hx3⟩
  rcases hx3 (2 : F) with h | h | h
  · exact absurd h h2
  · exact absurd (by linear_combination h : (1 : F) = 0) one_ne_zero
  · linear_combination h

end BinomialHelpers

section DifferentialProperties

variable {F : Type*} [Field F] [Fintype F]

/-- When $|F| \equiv 3 \pmod{4}$, the number of differential solutions in $S_{11}$ at $b = 0$ is
$D_{11}(0) = \frac{|F| - 3}{4}$. -/
theorem diffPairCount_true_true_zero (hcard4 : Fintype.card F % 4 = 3) (r : ℕ) :
    diffPairCount F r true true 0 = (Fintype.card F - 3) / 4 := by
  classical
  rw [diffPairCount_eq_card]
  have hsub : (quadPairSet F true true).filter
      (fun x : F ↦ unitBinomialMap F r (x + 1) - unitBinomialMap F r x = 0) =
      quadPairSet F true true := by
    rw [filter_eq_self]; intro x hx; rw [mem_quadPairSet, quadSign_true] at hx
    rw [unitBinomialMap_of_quadraticChar_eq_neg_one hx.1,
      unitBinomialMap_of_quadraticChar_eq_neg_one hx.2, sub_zero]
  rw [hsub, card_quadPairSet_true_true hcard4]

/-- On $S_{11}$, $F_r(x + 1) - F_r(x) = 0$, so $D_{11}(b) = 0$ for all $b \neq 0$. -/
theorem diffPairCount_true_true_of_ne_zero (r : ℕ) {b : F} (hb : b ≠ 0) :
    diffPairCount F r true true b = 0 := by
  classical
  rw [diffPairCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
  intro x hx; rw [mem_filter, mem_quadPairSet, quadSign_true] at hx
  rw [unitBinomialMap_of_quadraticChar_eq_neg_one hx.1.1,
    unitBinomialMap_of_quadraticChar_eq_neg_one hx.1.2, sub_self] at hx
  exact hb hx.2.symm

/-- Under $|F| \equiv 3 \pmod{4}$ and $\gcd(r, |F| - 1) \mid 2$, $D_{00}(0) = 0$. -/
theorem diffPairCount_false_false_zero (hcard4 : Fintype.card F % 4 = 3) {r : ℕ}
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) :
    diffPairCount F r false false 0 = 0 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  rw [diffPairCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
  intro x hx; rw [mem_filter, mem_quadPairSet, quadSign_false] at hx
  rw [unitBinomialMap_of_quadraticChar_eq_one hx.1.1,
    unitBinomialMap_of_quadraticChar_eq_one hx.1.2, sub_eq_zero] at hx
  have heq : x + 1 = x :=
    injOn_pow_of_gcd_dvd_two hcard4 hgcd hx.1.2 hx.1.1 (mul_left_cancel₀ h2 hx.2)
  exact one_ne_zero (by linear_combination heq)

/-- If $(x + 1)^r - x^r = b$ has at most one solution in $S_{00}$ for every $b \neq 0$ and
$|F| \equiv 3 \pmod{4}$, then $D_{00}(b) \le 1$ for all $b \neq 0$. -/
theorem diffPairCount_false_false_le_one (hcard4 : Fintype.card F % 4 = 3) {r : ℕ}
    (hdiff : ∀ b : F, b ≠ 0 →
      Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b})
    {b : F} (hb : b ≠ 0) : diffPairCount F r false false b ≤ 1 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  have hmem : ∀ {x : F}, x ∈ (quadPairSet F false false).filter
      (fun x : F ↦ unitBinomialMap F r (x + 1) - unitBinomialMap F r x = b) →
      x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b / 2 := by
    intro x hx; rw [mem_filter] at hx; have hx00 := (mem_quadPairSet F).mp hx.1
    rw [unitBinomialMap_of_quadraticChar_eq_one hx00.1,
      unitBinomialMap_of_quadraticChar_eq_one hx00.2, ← mul_sub] at hx
    exact ⟨hx.1, (eq_div_iff h2).mpr (by rw [mul_comm]; exact hx.2)⟩
  rw [diffPairCount_eq_card, card_le_one]
  exact fun _ hx _ hy ↦ hdiff (b / 2) (div_ne_zero hb h2) (hmem hx) (hmem hy)

/-- Under $|F| \equiv 3 \pmod{4}$ and $\gcd(r, |F| - 1) \mid 2$, $D_{01}(0) + D_{10}(0) = 0$. -/
theorem diffPairCount_false_true_add_true_false_zero (hcard4 : Fintype.card F % 4 = 3)
    (r : ℕ) : diffPairCount F r false true 0 + diffPairCount F r true false 0 = 0 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  have h01 : diffPairCount F r false true 0 = 0 := by
    rw [diffPairCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx; rw [mem_filter, mem_quadPairSet, quadSign_false, quadSign_true] at hx
    rw [unitBinomialMap_of_quadraticChar_eq_neg_one hx.1.2,
      unitBinomialMap_of_quadraticChar_eq_one hx.1.1, zero_sub, neg_eq_zero, mul_eq_zero] at hx
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
    rcases hx.2 with h20 | hxr
    · exact h2 h20
    · exact hx0 (eq_zero_of_pow_eq_zero hxr)
  have h10 : diffPairCount F r true false 0 = 0 := by
    rw [diffPairCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx; rw [mem_filter, mem_quadPairSet, quadSign_true, quadSign_false] at hx
    rw [unitBinomialMap_of_quadraticChar_eq_one hx.1.2,
      unitBinomialMap_of_quadraticChar_eq_neg_one hx.1.1, sub_zero, mul_eq_zero] at hx
    have hx1 : x + 1 ≠ 0 := fun h ↦ by simp [h] at hx
    rcases hx.2 with h20 | hxr
    · exact h2 h20
    · exact hx1 (eq_zero_of_pow_eq_zero hxr)
  omega

/-- Under $|F| \equiv 3 \pmod{4}$ and $\gcd(r, |F| - 1) \mid 2$, $D_{01}(2) + D_{10}(2) = 0$. -/
theorem diffPairCount_false_true_add_true_false_two (hcard4 : Fintype.card F % 4 = 3) {r : ℕ}
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) :
    diffPairCount F r false true 2 + diffPairCount F r true false 2 = 0 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  have hneg1 : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_three hcard4
  have h01 : diffPairCount F r false true 2 = 0 := by
    rw [diffPairCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx; rw [mem_filter, mem_quadPairSet, quadSign_false, quadSign_true] at hx
    rw [unitBinomialMap_of_quadraticChar_eq_neg_one hx.1.2,
      unitBinomialMap_of_quadraticChar_eq_one hx.1.1, zero_sub] at hx
    have hxr : x ^ r = -1 := mul_left_cancel₀ h2 (by linear_combination -hx.2)
    have hχ : quadraticChar F (x ^ r) = -1 := by rw [hxr, hneg1]
    rw [map_pow, hx.1.1, one_pow] at hχ; exact absurd hχ (by decide)
  have h10 : diffPairCount F r true false 2 = 0 := by
    rw [diffPairCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx; rw [mem_filter, mem_quadPairSet, quadSign_true, quadSign_false] at hx
    rw [unitBinomialMap_of_quadraticChar_eq_one hx.1.2,
      unitBinomialMap_of_quadraticChar_eq_neg_one hx.1.1, sub_zero] at hx
    have hxr : (x + 1) ^ r = 1 ^ r := by
      rw [one_pow]; exact mul_left_cancel₀ h2 (by simpa [mul_one] using hx.2)
    have hx1 : x + 1 = 1 := injOn_pow_of_gcd_dvd_two hcard4 hgcd hx.1.2 (by simp) hxr
    have hx0 : x = 0 := by simpa using hx1
    subst hx0; simp at hx
  omega

/-- Under $|F| \equiv 3 \pmod{4}$ and $\gcd(r, |F| - 1) \mid 2$,
$D_{01}(b) + D_{10}(b) \le 1$ for all $b \in F$. -/
theorem diffPairCount_false_true_add_true_false_le_one (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) (b : F) :
    diffPairCount F r false true b + diffPairCount F r true false b ≤ 1 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  have h01_mem : ∀ {x : F}, x ∈ (quadPairSet F false true).filter
      (fun x : F ↦ unitBinomialMap F r (x + 1) - unitBinomialMap F r x = b) →
      quadraticChar F x = 1 ∧ -(2 * x ^ r) = b := by
    intro x hx; rw [mem_filter, mem_quadPairSet, quadSign_false, quadSign_true] at hx
    rw [unitBinomialMap_of_quadraticChar_eq_neg_one hx.1.2,
      unitBinomialMap_of_quadraticChar_eq_one hx.1.1, zero_sub] at hx
    exact ⟨hx.1.1, hx.2⟩
  have h10_mem : ∀ {x : F}, x ∈ (quadPairSet F true false).filter
      (fun x : F ↦ unitBinomialMap F r (x + 1) - unitBinomialMap F r x = b) →
      quadraticChar F (x + 1) = 1 ∧ 2 * (x + 1) ^ r = b := by
    intro x hx; rw [mem_filter, mem_quadPairSet, quadSign_true, quadSign_false] at hx
    rw [unitBinomialMap_of_quadraticChar_eq_one hx.1.2,
      unitBinomialMap_of_quadraticChar_eq_neg_one hx.1.1, sub_zero] at hx
    exact ⟨hx.1.2, hx.2⟩
  have h01 : diffPairCount F r false true b ≤ 1 := by
    rw [diffPairCount_eq_card, card_le_one]; intro x hx y hy
    obtain ⟨hx1, hx2⟩ := h01_mem hx; obtain ⟨hy1, hy2⟩ := h01_mem hy
    exact injOn_pow_of_gcd_dvd_two hcard4 hgcd hx1 hy1
      (mul_left_cancel₀ h2 (by linear_combination -hx2 + hy2))
  have h10 : diffPairCount F r true false b ≤ 1 := by
    rw [diffPairCount_eq_card, card_le_one]; intro x hx y hy
    obtain ⟨hx1, hx2⟩ := h10_mem hx; obtain ⟨hy1, hy2⟩ := h10_mem hy
    exact add_right_cancel (injOn_pow_of_gcd_dvd_two hcard4 hgcd hx1 hy1
      (mul_left_cancel₀ h2 (hx2.trans hy2.symm)))
  by_cases hne01 : diffPairCount F r false true b = 0
  · omega
  by_cases hne10 : diffPairCount F r true false b = 0
  · omega
  exfalso; rw [diffPairCount_eq_card] at hne01 hne10
  rcases card_pos.mp (Nat.pos_of_ne_zero hne01) with ⟨x, hx⟩
  rcases card_pos.mp (Nat.pos_of_ne_zero hne10) with ⟨y, hy⟩
  obtain ⟨hx1, hx2⟩ := h01_mem hx; obtain ⟨hy1, hy2⟩ := h10_mem hy
  have hpow : -(x ^ r) = (y + 1) ^ r := mul_left_cancel₀ h2 (by linear_combination hx2 - hy2)
  have hχ : quadraticChar F (-(x ^ r)) = quadraticChar F ((y + 1) ^ r) := by rw [hpow]
  rw [show -(x ^ r) = (-1) * x ^ r by ring, map_mul, map_pow, map_pow,
    quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, hx1, hy1, one_pow, mul_one] at hχ
  exact absurd hχ (by decide)

private lemma differentialCount_unitBinomialMap_decomp [DecidableEq F]
    (hcard4 : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r) (b : F) :
    differentialCount (unitBinomialMap F r) 1 b =
      (if b = 2 then 1 else 0) + (if b = 0 then 1 else 0) +
      diffPairCount F r false false b + diffPairCount F r false true b +
      diffPairCount F r true false b + diffPairCount F r true true b := by
  rw [differentialCount_eq_card, diffPairCount_eq_card, diffPairCount_eq_card,
    diffPairCount_eq_card, diffPairCount_eq_card]
  simp_rw [card_filter]
  let P : F → ℕ := fun x ↦
    if unitBinomialMap F r (x + 1) - unitBinomialMap F r x = b then 1 else 0
  have hsub : ∀ i j : Bool, (∑ x ∈ quadPairSet F i j, P x) =
      ∑ x : F, if x ∈ quadPairSet F i j then P x else 0 := fun i j ↦ by
    rw [← sum_subset (subset_univ _) (fun x _ hnot ↦ ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim))]
    exact sum_congr rfl fun x hx ↦ (ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)).symm
  have h0s : (if b = 2 then 1 else 0) = ∑ x : F, if x = 0 then (if b = 2 then 1 else 0) else 0 :=
    by simp
  have hn1s : (if b = 0 then 1 else 0) =
      ∑ x : F, if x = -1 then (if b = 0 then 1 else 0) else 0 := by simp
  rw [hsub, hsub, hsub, hsub, h0s, hn1s,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  have hdisj : ∀ {i₁ j₁ i₂ j₂ : Bool},
      (i₁, j₁) ≠ (i₂, j₂) → x ∈ quadPairSet F i₁ j₁ → x ∉ quadPairSet F i₂ j₂ :=
    fun hne hx ↦ disjoint_left.mp (quadPairSet_disjoint hne) hx
  rcases mem_quadPairSet_or_eq_zero_or_eq_neg_one x with rfl | rfl | hx | hx | hx | hx
  · change P 0 = _
    have h0 : P 0 = if b = 2 then 1 else 0 := by
      dsimp [P]; rw [zero_add, unitBinomialMap_one, unitBinomialMap_zero hr, sub_zero]
      by_cases hb2 : b = 2 <;> simp [hb2, eq_comm]
    simp only [h0, zero_ne_neg_one', ↓reduceIte, zero_notMem_quadPairSet, add_zero]
  · change P (-1) = _
    have hn1 : P (-1) = if b = 0 then 1 else 0 := by
      dsimp [P]; rw [neg_add_cancel, unitBinomialMap_zero hr, unitBinomialMap_neg_one hcard4 r,
        sub_zero]
      by_cases hb0 : b = 0 <;> simp [hb0, eq_comm]
    simp only [hn1, zero_ne_neg_one'.symm, ↓reduceIte, neg_one_notMem_quadPairSet,
      add_zero, zero_add]
  · have h0 : x ≠ 0 := fun h ↦ zero_notMem_quadPairSet false false (h ▸ hx)
    have hn1 : x ≠ -1 := fun h ↦ neg_one_notMem_quadPairSet false false (h ▸ hx)
    change P x = _
    simp only [h0, hn1, ↓reduceIte, hx,
      hdisj (by decide : (false, false) ≠ (false, true)) hx,
      hdisj (by decide : (false, false) ≠ (true, false)) hx,
      hdisj (by decide : (false, false) ≠ (true, true)) hx, add_zero, zero_add]
  · have h0 : x ≠ 0 := fun h ↦ zero_notMem_quadPairSet false true (h ▸ hx)
    have hn1 : x ≠ -1 := fun h ↦ neg_one_notMem_quadPairSet false true (h ▸ hx)
    change P x = _
    simp only [h0, hn1, ↓reduceIte, hx,
      hdisj (by decide : (false, true) ≠ (false, false)) hx,
      hdisj (by decide : (false, true) ≠ (true, false)) hx,
      hdisj (by decide : (false, true) ≠ (true, true)) hx, add_zero, zero_add]
  · have h0 : x ≠ 0 := fun h ↦ zero_notMem_quadPairSet true false (h ▸ hx)
    have hn1 : x ≠ -1 := fun h ↦ neg_one_notMem_quadPairSet true false (h ▸ hx)
    change P x = _
    simp only [h0, hn1, ↓reduceIte, hx,
      hdisj (by decide : (true, false) ≠ (false, false)) hx,
      hdisj (by decide : (true, false) ≠ (false, true)) hx,
      hdisj (by decide : (true, false) ≠ (true, true)) hx, add_zero, zero_add]
  · have h0 : x ≠ 0 := fun h ↦ zero_notMem_quadPairSet true true (h ▸ hx)
    have hn1 : x ≠ -1 := fun h ↦ neg_one_notMem_quadPairSet true true (h ▸ hx)
    change P x = _
    simp only [h0, hn1, ↓reduceIte, hx,
      hdisj (by decide : (true, true) ≠ (false, false)) hx,
      hdisj (by decide : (true, true) ≠ (false, true)) hx,
      hdisj (by decide : (true, true) ≠ (true, false)) hx, add_zero, zero_add]

/-- Under $|F| \equiv 3 \pmod{4}$, $r > 1$, and $\gcd(r, |F| - 1) \mid 2$,
$\delta_{F_r}(1, 0) = \frac{|F| + 1}{4}$. -/
theorem differentialCount_unitBinomialMap_zero (hcard4 : Fintype.card F % 4 = 3) {r : ℕ}
    (hr : 1 < r) (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) :
    differentialCount (unitBinomialMap F r) 1 0 = (Fintype.card F + 1) / 4 := by
  classical
  have h02 : (0 : F) ≠ 2 := (two_ne_zero_of_card_mod_four_eq_three hcard4).symm
  rw [differentialCount_unitBinomialMap_decomp hcard4 (lt_trans zero_lt_one hr) 0,
    ite_eq_right_iff.mpr (fun h ↦ (h02 h).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    diffPairCount_false_false_zero hcard4 hgcd, diffPairCount_true_true_zero hcard4 r]
  have h0110 := diffPairCount_false_true_add_true_false_zero hcard4 r; omega

/-- Under $|F| \equiv 3 \pmod{4}$, $r > 1$, and $\gcd(r, |F| - 1) \mid 2$,
$\delta_{F_r}(1, 2) = 1 + D_{00}(2)$. -/
theorem differentialCount_unitBinomialMap_two (hcard4 : Fintype.card F % 4 = 3) {r : ℕ}
    (hr : 1 < r) (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) :
    differentialCount (unitBinomialMap F r) 1 2 = 1 + diffPairCount F r false false 2 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  rw [differentialCount_unitBinomialMap_decomp hcard4 (lt_trans zero_lt_one hr) 2,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
    diffPairCount_true_true_of_ne_zero r h2]
  have h0110 := diffPairCount_false_true_add_true_false_two hcard4 hgcd; omega

/-- Under $|F| \equiv 3 \pmod{4}$ and $r > 1$, for all $b \notin \{0, 2\}$,
$\delta_{F_r}(1, b) = D_{00}(b) + D_{01}(b) + D_{10}(b)$. -/
theorem differentialCount_unitBinomialMap_of_ne_zero_ne_two (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hr : 1 < r) {b : F} (hb0 : b ≠ 0) (hb2 : b ≠ 2) :
    differentialCount (unitBinomialMap F r) 1 b =
      diffPairCount F r false false b + diffPairCount F r false true b +
        diffPairCount F r true false b := by
  classical
  rw [differentialCount_unitBinomialMap_decomp hcard4 (lt_trans zero_lt_one hr) b,
    ite_eq_right_iff.mpr (fun h ↦ (hb2 h).elim), ite_eq_right_iff.mpr (fun h ↦ (hb0 h).elim),
    diffPairCount_true_true_of_ne_zero r hb0]
  omega

/-- Combining the partition counts gives $\delta_{F_r}(1, b) \le 2$ for all $b \in F^\times$. -/
theorem differentialCount_unitBinomialMap_le_two (hcard4 : Fintype.card F % 4 = 3) {r : ℕ}
    (hr : 1 < r) (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hdiff : ∀ b : F, b ≠ 0 →
      Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b})
    {b : F} (hb : b ≠ 0) : differentialCount (unitBinomialMap F r) 1 b ≤ 2 := by
  by_cases hb2 : b = 2
  · subst hb2; rw [differentialCount_unitBinomialMap_two hcard4 hr hgcd]
    have h00 := diffPairCount_false_false_le_one hcard4 hdiff hb; omega
  · rw [differentialCount_unitBinomialMap_of_ne_zero_ne_two hcard4 hr hb hb2]
    have h00 := diffPairCount_false_false_le_one hcard4 hdiff hb
    have h0110 := diffPairCount_false_true_add_true_false_le_one hcard4 hgcd b; omega

/-- When $|F| \equiv 3 \pmod 4$, $1 < r$, $\gcd(r, |F| - 1) \mid 2$, and every
$(x + 1)^r - x^r = b$ ($b \ne 0$) has at most one solution in $S_{00}$, the differential
uniformity of $F_r$ is $\delta_{F_r} = \delta_{F_r}(1, 0) = \frac{|F| + 1}{4}$. -/
theorem differentialUniformity_unitBinomialMap (hcard4 : Fintype.card F % 4 = 3) {r : ℕ}
    (hr : 1 < r) (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hdiff : ∀ b : F, b ≠ 0 →
      Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b}) :
    differentialUniformity (unitBinomialMap F r) = (Fintype.card F + 1) / 4 := by
  apply le_antisymm
  · rw [differentialUniformity_le_iff]
    intro a ha b
    rcases (hasDiffEquivOne_def (unitBinomialMap F r)).mp
      (hasDiffEquivOne_unitBinomialMap hcard4 r) a ha with ⟨g, hg⟩
    rw [hg b]
    by_cases hgb : g b = 0
    · rw [hgb, differentialCount_unitBinomialMap_zero hcard4 hr hgcd]
    · by_cases hcard3 : Fintype.card F = 3
      · classical
        obtain ⟨h30, hx3⟩ := card_three_elems_props hcard4 hcard3
        have hS00 : quadPairSet F false false = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro x hx; rw [mem_quadPairSet, quadSign_false] at hx
          rcases hx3 x with rfl | rfl | rfl
          · simp at hx
          · have h11 : (1 : F) + 1 = -1 := by linear_combination h30
            rw [h11, quadraticChar_neg_one_of_card_mod_four_eq_three hcard4] at hx
            exact absurd hx.2 (by decide)
          · rw [neg_add_cancel] at hx; simp at hx
        have h00_zero : ∀ c : F, diffPairCount F r false false c = 0 := fun c ↦ by
          rw [diffPairCount_eq_card, hS00, filter_empty, card_empty]
        rw [hcard3]
        by_cases hgb2 : g b = 2
        · rw [hgb2, differentialCount_unitBinomialMap_two hcard4 hr hgcd, h00_zero]
        · rw [differentialCount_unitBinomialMap_of_ne_zero_ne_two hcard4 hr hgb hgb2, h00_zero]
          have h0110 := diffPairCount_false_true_add_true_false_le_one hcard4 hgcd (g b); omega
      · have h7 : 7 ≤ Fintype.card F := by omega
        exact (differentialCount_unitBinomialMap_le_two hcard4 hr hgcd hdiff hgb).trans (by omega)
  · rw [← differentialCount_unitBinomialMap_zero hcard4 hr hgcd]
    exact differentialCount_le_differentialUniformity one_ne_zero

/-- When $|F| \equiv 3 \pmod 4$, $1 < r$, $\gcd(r, |F| - 1) \mid 2$, and every
$(x + 1)^r - x^r = b$ ($b \ne 0$) has at most one solution in $S_{00}$, $F_r$ is locally-APN. -/
theorem isLocallyAPN_unitBinomialMap (hcard4 : Fintype.card F % 4 = 3) {r : ℕ}
    (hr : 1 < r) (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hdiff : ∀ b : F, b ≠ 0 →
      Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b}) :
    IsLocallyAPN (unitBinomialMap F r) := by
  rw [isLocallyAPN_iff]
  refine ⟨hasDiffEquivOne_unitBinomialMap hcard4 r, fun b hb ↦ ?_⟩
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ (⊥ : Subfield F).zero_mem)
  exact differentialCount_unitBinomialMap_le_two hcard4 hr hgcd hdiff hb0

end DifferentialProperties

section BoomerangProperties

variable {F : Type*} [Field F] [Fintype F]

private lemma boomerangQuadCount_symm (r : ℕ) (i j k l : Bool) (b : F) :
    boomerangQuadCount F r k l i j b = boomerangQuadCount F r i j k l (-b) := by
  classical
  rw [boomerangQuadCount_eq_card, boomerangQuadCount_eq_card]
  refine Finset.card_bij (fun xy _ ↦ (xy.2, xy.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy; rw [mem_filter, mem_product] at hxy ⊢
    exact ⟨⟨hxy.1.2, hxy.1.1⟩, by linear_combination -hxy.2.1, by linear_combination -hxy.2.2⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; have h' := Prod.ext_iff.mp h; exact Prod.ext h'.2 h'.1
  · intro ⟨y, x⟩ hyx; rw [mem_filter, mem_product] at hyx
    refine ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hyx.1.2, hyx.1.1⟩,
      by linear_combination -hyx.2.1, by linear_combination -hyx.2.2⟩, rfl⟩

private lemma boomerangQuadCount_false_false_eq_zero_of_chi_ne [DecidableEq F]
    {r : ℕ} {b : F} (hχb : quadraticChar F b ≠ quadraticChar F (2 : F)) :
    boomerangQuadCount F r false false false true b = 0 ∧
      boomerangQuadCount F r false false true false b = 0 := by
  refine ⟨?_, ?_⟩
  · rw [boomerangQuadCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
    intro ⟨x, y⟩ hxy
    rw [mem_filter, mem_product, mem_quadPairSet, mem_quadPairSet,
      quadSign_false, quadSign_true] at hxy
    rw [unitBinomialMap_of_quadraticChar_eq_one hxy.1.1.2,
      unitBinomialMap_of_quadraticChar_eq_neg_one hxy.1.2.2, sub_zero] at hxy
    apply hχb; rw [← hxy.2.2, map_mul, map_pow, hxy.1.1.2, one_pow, mul_one]
  · rw [boomerangQuadCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
    intro ⟨x, y⟩ hxy
    rw [mem_filter, mem_product, mem_quadPairSet, mem_quadPairSet,
      quadSign_false, quadSign_true] at hxy
    rw [unitBinomialMap_of_quadraticChar_eq_one hxy.1.1.1,
      unitBinomialMap_of_quadraticChar_eq_neg_one hxy.1.2.1, sub_zero] at hxy
    apply hχb; rw [← hxy.2.1, map_mul, map_pow, hxy.1.1.1, one_pow, mul_one]

/-- When $|F| \equiv 3 \pmod{4}$, either $B_{0001}(b) = B_{0010}(b) = 0$ or
$B_{0100}(b) = B_{1000}(b) = 0$ for every $b \in F$. -/
theorem boomerangQuadCount_eq_zero_disj (hcard4 : Fintype.card F % 4 = 3) (r : ℕ) (b : F) :
    (boomerangQuadCount F r false false false true b = 0 ∧
      boomerangQuadCount F r false false true false b = 0) ∨
    (boomerangQuadCount F r false true false false b = 0 ∧
      boomerangQuadCount F r true false false false b = 0) := by
  classical
  by_cases hχb : quadraticChar F b = quadraticChar F (2 : F)
  · right
    have hχneg : quadraticChar F (-b) ≠ quadraticChar F (2 : F) := by
      rw [show -b = (-1) * b by ring, map_mul,
        quadraticChar_neg_one_of_card_mod_four_eq_three hcard4, hχb]
      intro h; have hχ2 : quadraticChar F (2 : F) = 0 := by omega
      exact two_ne_zero_of_card_mod_four_eq_three hcard4 (quadraticChar_eq_zero_iff.mp hχ2)
    rw [boomerangQuadCount_symm (k := false) (l := true),
      boomerangQuadCount_symm (k := true) (l := false)]
    exact boomerangQuadCount_false_false_eq_zero_of_chi_ne hχneg
  · exact Or.inl (boomerangQuadCount_false_false_eq_zero_of_chi_ne hχb)

/-- Under $|F| \equiv 3 \pmod{4}$ and $\gcd(r, |F| - 1) \mid 2$, $B_{0001}(b) \le 1$. -/
theorem boomerangQuadCount_false_false_false_true_le_one (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) (b : F) :
    boomerangQuadCount F r false false false true b ≤ 1 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  rw [boomerangQuadCount_eq_card, card_le_one]
  intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂
  rw [mem_filter, mem_product, mem_quadPairSet, mem_quadPairSet,
    quadSign_false, quadSign_true] at h₁ h₂
  have h1x1 : 2 * (x₁ + 1) ^ r = b := by
    rw [unitBinomialMap_of_quadraticChar_eq_one h₁.1.1.2,
      unitBinomialMap_of_quadraticChar_eq_neg_one h₁.1.2.2, sub_zero] at h₁; exact h₁.2.2
  have h2x1 : 2 * (x₂ + 1) ^ r = b := by
    rw [unitBinomialMap_of_quadraticChar_eq_one h₂.1.1.2,
      unitBinomialMap_of_quadraticChar_eq_neg_one h₂.1.2.2, sub_zero] at h₂; exact h₂.2.2
  have hx : x₁ = x₂ := add_right_cancel (injOn_pow_of_gcd_dvd_two hcard4 hgcd h₁.1.1.2 h₂.1.1.2
    (mul_left_cancel₀ h2 (h1x1.trans h2x1.symm)))
  subst hx; have h1y : 2 * x₁ ^ r - 2 * y₁ ^ r = b := by
    rw [unitBinomialMap_of_quadraticChar_eq_one h₁.1.1.1,
      unitBinomialMap_of_quadraticChar_eq_one h₁.1.2.1] at h₁; exact h₁.2.1
  have h2y : 2 * x₁ ^ r - 2 * y₂ ^ r = b := by
    rw [unitBinomialMap_of_quadraticChar_eq_one h₂.1.1.1,
      unitBinomialMap_of_quadraticChar_eq_one h₂.1.2.1] at h₂; exact h₂.2.1
  exact Prod.ext rfl (injOn_pow_of_gcd_dvd_two hcard4 hgcd h₁.1.2.1 h₂.1.2.1
    (mul_left_cancel₀ h2 (by linear_combination -h1y + h2y)))

/-- Under $|F| \equiv 3 \pmod{4}$ and $\gcd(r, |F| - 1) \mid 2$, $B_{0010}(b) \le 1$. -/
theorem boomerangQuadCount_false_false_true_false_le_one (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) (b : F) :
    boomerangQuadCount F r false false true false b ≤ 1 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  rw [boomerangQuadCount_eq_card, card_le_one]
  intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂
  rw [mem_filter, mem_product, mem_quadPairSet, mem_quadPairSet,
    quadSign_false, quadSign_true] at h₁ h₂
  have h1x : 2 * x₁ ^ r = b := by
    rw [unitBinomialMap_of_quadraticChar_eq_one h₁.1.1.1,
      unitBinomialMap_of_quadraticChar_eq_neg_one h₁.1.2.1, sub_zero] at h₁; exact h₁.2.1
  have h2x : 2 * x₂ ^ r = b := by
    rw [unitBinomialMap_of_quadraticChar_eq_one h₂.1.1.1,
      unitBinomialMap_of_quadraticChar_eq_neg_one h₂.1.2.1, sub_zero] at h₂; exact h₂.2.1
  have hx : x₁ = x₂ := injOn_pow_of_gcd_dvd_two hcard4 hgcd h₁.1.1.1 h₂.1.1.1
    (mul_left_cancel₀ h2 (h1x.trans h2x.symm))
  subst hx; have h1y : 2 * (x₁ + 1) ^ r - 2 * (y₁ + 1) ^ r = b := by
    rw [unitBinomialMap_of_quadraticChar_eq_one h₁.1.1.2,
      unitBinomialMap_of_quadraticChar_eq_one h₁.1.2.2] at h₁; exact h₁.2.2
  have h2y : 2 * (x₁ + 1) ^ r - 2 * (y₂ + 1) ^ r = b := by
    rw [unitBinomialMap_of_quadraticChar_eq_one h₂.1.1.2,
      unitBinomialMap_of_quadraticChar_eq_one h₂.1.2.2] at h₂; exact h₂.2.2
  exact Prod.ext rfl (add_right_cancel (injOn_pow_of_gcd_dvd_two hcard4 hgcd h₁.1.2.2 h₂.1.2.2
    (mul_left_cancel₀ h2 (by linear_combination -h1y + h2y))))

/-- Under $|F| \equiv 3 \pmod{4}$ and $\gcd(r, |F| - 1) \mid 2$, $B_{0100}(b) \le 1$. -/
theorem boomerangQuadCount_false_true_false_false_le_one (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) (b : F) :
    boomerangQuadCount F r false true false false b ≤ 1 := by
  rw [boomerangQuadCount_symm]
  exact boomerangQuadCount_false_false_false_true_le_one hcard4 hgcd (-b)

/-- Under $|F| \equiv 3 \pmod{4}$ and $\gcd(r, |F| - 1) \mid 2$, $B_{1000}(b) \le 1$. -/
theorem boomerangQuadCount_true_false_false_false_le_one (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) (b : F) :
    boomerangQuadCount F r true false false false b ≤ 1 := by
  rw [boomerangQuadCount_symm]
  exact boomerangQuadCount_false_false_true_false_le_one hcard4 hgcd (-b)

private lemma boomerang_eq_zero_impossible_of_ne_zero
    (hcard4 : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2) {x y : F} {b : F} (hb : b ≠ 0)
    (hx : x = -1 ∨ x ∈ quadPairSet F true true)
    (h1 : unitBinomialMap F r x - unitBinomialMap F r y = b)
    (h2 : unitBinomialMap F r (x + 1) - unitBinomialMap F r (y + 1) = b) : False := by
  classical
  have hc2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  have hx0 : unitBinomialMap F r x = 0 := by
    rcases hx with rfl | hx11
    · exact unitBinomialMap_neg_one hcard4 r
    · rw [mem_quadPairSet, quadSign_true] at hx11
      exact unitBinomialMap_of_quadraticChar_eq_neg_one hx11.1
  have hx1 : unitBinomialMap F r (x + 1) = 0 := by
    rcases hx with rfl | hx11
    · rw [neg_add_cancel]; exact unitBinomialMap_zero hr
    · rw [mem_quadPairSet, quadSign_true] at hx11
      exact unitBinomialMap_of_quadraticChar_eq_neg_one hx11.2
  rw [hx0, zero_sub] at h1; rw [hx1, zero_sub] at h2
  have hχy := quadraticChar_eq_one_of_unitBinomialMap_ne_zero hr
    (fun h ↦ hb (by rw [← h1, h, neg_zero]))
  have hχy1 := quadraticChar_eq_one_of_unitBinomialMap_ne_zero hr
    (fun h ↦ hb (by rw [← h2, h, neg_zero]))
  rw [unitBinomialMap_of_quadraticChar_eq_one hχy] at h1
  rw [unitBinomialMap_of_quadraticChar_eq_one hχy1] at h2
  have heq : y + 1 = y := injOn_pow_of_gcd_dvd_two hcard4 hgcd hχy1 hχy
    (mul_left_cancel₀ hc2 (by linear_combination h1 - h2))
  exact one_ne_zero (by linear_combination heq)

private lemma boomerang_zero_left_eq
    (hcard4 : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r) {y b : F} (hb : b ≠ 0)
    (h1 : unitBinomialMap F r 0 - unitBinomialMap F r y = b)
    (h2 : unitBinomialMap F r (0 + 1) - unitBinomialMap F r (y + 1) = b) :
    y ∈ quadPairSet F false false ∧ (y + 1) ^ r - y ^ r = 1 ∧ b = -2 * y ^ r := by
  classical
  have hc2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  have hneg1 : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_three hcard4
  rw [unitBinomialMap_zero hr, zero_sub] at h1; rw [zero_add, unitBinomialMap_one] at h2
  have hχy := quadraticChar_eq_one_of_unitBinomialMap_ne_zero hr
    (fun h ↦ hb (by rw [← h1, h, neg_zero]))
  rw [unitBinomialMap_of_quadraticChar_eq_one hχy] at h1
  have hy1_ne : unitBinomialMap F r (y + 1) ≠ 0 := by
    intro h0; rw [h0, sub_zero] at h2
    have hpow : y ^ r = -1 := mul_left_cancel₀ hc2 (by linear_combination -h1 + h2)
    have hχ : quadraticChar F (y ^ r) = -1 := by rw [hpow, hneg1]
    rw [map_pow, hχy, one_pow] at hχ; exact absurd hχ (by decide)
  have hχy1 := quadraticChar_eq_one_of_unitBinomialMap_ne_zero hr hy1_ne
  rw [unitBinomialMap_of_quadraticChar_eq_one hχy1] at h2
  refine ⟨(mem_quadPairSet F).mpr ⟨hχy, hχy1⟩, ?_, by linear_combination -h1⟩
  exact mul_left_cancel₀ hc2 (by linear_combination h1 - h2)

private lemma boomerang_pair_mem_four_blocks
    (hcard4 : Fintype.card F % 4 = 3) {r : ℕ} (hr : 0 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hdiff : ∀ b : F, b ≠ 0 →
      Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b})
    {x y b : F} (hb : b ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (h1 : unitBinomialMap F r x - unitBinomialMap F r y = b)
    (h2 : unitBinomialMap F r (x + 1) - unitBinomialMap F r (y + 1) = b) :
    (x ∈ quadPairSet F false false ∧ y ∈ quadPairSet F false true) ∨
    (x ∈ quadPairSet F false false ∧ y ∈ quadPairSet F true false) ∨
    (x ∈ quadPairSet F false true ∧ y ∈ quadPairSet F false false) ∨
    (x ∈ quadPairSet F true false ∧ y ∈ quadPairSet F false false) := by
  classical
  have hc2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  have hneg1 : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_three hcard4
  have hcontra : ∀ {u v : F}, quadraticChar F u = 1 → quadraticChar F (v + 1) = 1 →
      -(u ^ r) = (v + 1) ^ r → False := fun {u v} hu hv hpow ↦ by
    have hχ : quadraticChar F (-(u ^ r)) = quadraticChar F ((v + 1) ^ r) := by rw [hpow]
    rw [show -(u ^ r) = (-1) * u ^ r by ring, map_mul, map_pow, map_pow, hneg1,
      hu, hv, one_pow, mul_one] at hχ; exact absurd hχ (by decide)
  have hmem3 : ∀ {u v : F} (c : F), c ≠ 0 → u ≠ 0 →
      unitBinomialMap F r u - unitBinomialMap F r v = c →
      unitBinomialMap F r (u + 1) - unitBinomialMap F r (v + 1) = c →
      u ∈ quadPairSet F false false ∨ u ∈ quadPairSet F false true ∨
        u ∈ quadPairSet F true false := by
    intro u v c hc hu0 h1' h2'
    rcases mem_quadPairSet_or_eq_zero_or_eq_neg_one u with rfl | rfl | hu | hu | hu | hu
    · exact absurd rfl hu0
    · exact False.elim (boomerang_eq_zero_impossible_of_ne_zero hcard4 hr hgcd hc (Or.inl rfl)
        h1' h2')
    · exact Or.inl hu
    · exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr hu)
    · exact False.elim (boomerang_eq_zero_impossible_of_ne_zero hcard4 hr hgcd hc (Or.inr hu)
        h1' h2')
  have hxs := hmem3 b hb hx0 h1 h2
  have hys := hmem3 (-b) (neg_ne_zero.mpr hb) hy0
    ((neg_sub _ _).symm.trans (congrArg Neg.neg h1))
    ((neg_sub _ _).symm.trans (congrArg Neg.neg h2))
  rcases hxs with hx00 | hx01 | hx10 <;> rcases hys with hy00 | hy01 | hy10
  · exfalso
    have hx00' := (mem_quadPairSet F).mp hx00; have hy00' := (mem_quadPairSet F).mp hy00
    simp only [quadSign_false] at hx00' hy00'
    rw [unitBinomialMap_of_quadraticChar_eq_one hx00'.1,
      unitBinomialMap_of_quadraticChar_eq_one hy00'.1] at h1
    rw [unitBinomialMap_of_quadraticChar_eq_one hx00'.2,
      unitBinomialMap_of_quadraticChar_eq_one hy00'.2] at h2
    have hdiff_eq : (x + 1) ^ r - x ^ r = (y + 1) ^ r - y ^ r :=
      mul_left_cancel₀ hc2 (by linear_combination h2 - h1)
    have hne : (x + 1) ^ r - x ^ r ≠ 0 := fun hc ↦ one_ne_zero (by
      have heq := injOn_pow_of_gcd_dvd_two hcard4 hgcd hx00'.2 hx00'.1 (sub_eq_zero.mp hc)
      linear_combination heq)
    have hxy := hdiff ((x + 1) ^ r - x ^ r) hne ⟨hx00, rfl⟩ ⟨hy00, hdiff_eq.symm⟩
    subst hxy; exact hb (by linear_combination -h1)
  · exact Or.inl ⟨hx00, hy01⟩
  · exact Or.inr (Or.inl ⟨hx00, hy10⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx01, hy00⟩))
  · exfalso
    have hx01' := (mem_quadPairSet F).mp hx01; have hy01' := (mem_quadPairSet F).mp hy01
    simp only [quadSign_true] at hx01' hy01'
    rw [unitBinomialMap_of_quadraticChar_eq_neg_one hx01'.2,
      unitBinomialMap_of_quadraticChar_eq_neg_one hy01'.2, sub_self] at h2
    exact hb h2.symm
  · exfalso
    have hx01' := (mem_quadPairSet F).mp hx01; have hy10' := (mem_quadPairSet F).mp hy10
    simp only [quadSign_false, quadSign_true] at hx01' hy10'
    rw [unitBinomialMap_of_quadraticChar_eq_one hx01'.1,
      unitBinomialMap_of_quadraticChar_eq_neg_one hy10'.1, sub_zero] at h1
    rw [unitBinomialMap_of_quadraticChar_eq_neg_one hx01'.2,
      unitBinomialMap_of_quadraticChar_eq_one hy10'.2, zero_sub] at h2
    exact hcontra hx01'.1 hy10'.2 (mul_left_cancel₀ hc2 (by linear_combination -h1 + h2))
  · exact Or.inr (Or.inr (Or.inr ⟨hx10, hy00⟩))
  · exfalso
    have hx10' := (mem_quadPairSet F).mp hx10; have hy01' := (mem_quadPairSet F).mp hy01
    simp only [quadSign_false, quadSign_true] at hx10' hy01'
    rw [unitBinomialMap_of_quadraticChar_eq_neg_one hx10'.1,
      unitBinomialMap_of_quadraticChar_eq_one hy01'.1, zero_sub] at h1
    rw [unitBinomialMap_of_quadraticChar_eq_one hx10'.2,
      unitBinomialMap_of_quadraticChar_eq_neg_one hy01'.2, sub_zero] at h2
    exact hcontra hy01'.1 hx10'.2 (mul_left_cancel₀ hc2 (by linear_combination h1 - h2))
  · exfalso
    have hx10' := (mem_quadPairSet F).mp hx10; have hy10' := (mem_quadPairSet F).mp hy10
    simp only [quadSign_true] at hx10' hy10'
    rw [unitBinomialMap_of_quadraticChar_eq_neg_one hx10'.1,
      unitBinomialMap_of_quadraticChar_eq_neg_one hy10'.1, sub_self] at h1
    exact hb h1.symm

/-- Exact boomerang evaluation at $b = -2\alpha^r$ when $\alpha \in S_{00}$ satisfies
$(\alpha + 1)^r - \alpha^r = 1$: $B_{0001}(b) = B_{0010}(b) = B_{1000}(b) = 0$ and
$\beta_{F_r}(1, -2\alpha^r) = 1 + B_{0100}(-2\alpha^r) \le 2$. -/
theorem boomerangCount_unitBinomialMap_neg_two_mul_pow (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hr : 1 < r) (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hdiff : ∀ b : F, b ≠ 0 →
      Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b})
    {α : F} (hα : α ∈ quadPairSet F false false) (hαeq : (α + 1) ^ r - α ^ r = 1) :
    boomerangQuadCount F r false false false true (-2 * α ^ r) = 0 ∧
    boomerangQuadCount F r false false true false (-2 * α ^ r) = 0 ∧
    boomerangQuadCount F r true false false false (-2 * α ^ r) = 0 ∧
    boomerangCount (unitBinomialMap F r) 1 (-2 * α ^ r) =
      1 + boomerangQuadCount F r false true false false (-2 * α ^ r) ∧
    boomerangCount (unitBinomialMap F r) 1 (-2 * α ^ r) ≤ 2 := by
  classical
  have hc2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  have hneg1 : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_of_card_mod_four_eq_three hcard4
  have hα' := (mem_quadPairSet F).mp hα; simp only [quadSign_false] at hα'
  have hα0 : α ≠ 0 := fun h ↦ zero_notMem_quadPairSet false false (h ▸ hα)
  have hb0 : (-2 * α ^ r : F) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc2) (pow_ne_zero r hα0)
  have hχb : quadraticChar F (-2 * α ^ r) = -quadraticChar F (2 : F) := by
    rw [show (-2 * α ^ r : F) = (-1) * (2 * α ^ r) by ring, map_mul, map_mul, map_pow,
      hneg1, hα'.1, one_pow, mul_one, neg_one_mul]
  have hχne : quadraticChar F (-2 * α ^ r) ≠ quadraticChar F (2 : F) := by
    rw [hχb]; intro h; have hχ2 : quadraticChar F (2 : F) = 0 := by omega
    exact hc2 (quadraticChar_eq_zero_iff.mp hχ2)
  obtain ⟨h0001, h0010⟩ := boomerangQuadCount_false_false_eq_zero_of_chi_ne (r := r) hχne
  have h1000 : boomerangQuadCount F r true false false false (-2 * α ^ r) = 0 := by
    rw [boomerangQuadCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
    intro ⟨x, y⟩ hxy
    rw [mem_filter, mem_product, mem_quadPairSet, mem_quadPairSet,
      quadSign_true, quadSign_false] at hxy
    rw [unitBinomialMap_of_quadraticChar_eq_neg_one hxy.1.1.1,
      unitBinomialMap_of_quadraticChar_eq_one hxy.1.2.1, zero_sub] at hxy
    have hyα : y = α := injOn_pow_of_gcd_dvd_two hcard4 hgcd hxy.1.2.1 hα'.1
      (mul_left_cancel₀ hc2 (by linear_combination -hxy.2.1))
    subst hyα
    rw [unitBinomialMap_of_quadraticChar_eq_one hxy.1.1.2,
      unitBinomialMap_of_quadraticChar_eq_one hα'.2] at hxy
    have hxpow : (x + 1) ^ r = 1 ^ r := by
      rw [one_pow]; exact mul_left_cancel₀ hc2 (by linear_combination hxy.2.2 + 2 * hαeq)
    have hx0 : x = 0 := by
      have hx1 := injOn_pow_of_gcd_dvd_two hcard4 hgcd hxy.1.1.2 (by simp) hxpow
      simpa using hx1
    subst hx0; exact zero_notMem_quadPairSet true false ((mem_quadPairSet F).mpr hxy.1.1)
  have hbeta :
      boomerangCount (unitBinomialMap F r) 1 (-2 * α ^ r) =
        1 + boomerangQuadCount F r false true false false (-2 * α ^ r) := by
    rw [boomerangCount_eq_card, boomerangQuadCount_eq_card]
    let Q : F × F → Prop := fun xy ↦
      unitBinomialMap F r xy.1 - unitBinomialMap F r xy.2 = -2 * α ^ r ∧
        unitBinomialMap F r (xy.1 + 1) - unitBinomialMap F r (xy.2 + 1) = -2 * α ^ r
    have hnot_mem : ∀ {i j k l : Bool} {x y : F},
        boomerangQuadCount F r i j k l (-2 * α ^ r) = 0 →
        x ∈ quadPairSet F i j → y ∈ quadPairSet F k l → Q (x, y) → False :=
      fun {i j k l} {x y} hzero hx hy hQ ↦ by
      have he := card_eq_zero.mp (boomerangQuadCount_eq_card F r i j k l (-2 * α ^ r) ▸ hzero)
      have hm : (x, y) ∈ (quadPairSet F i j ×ˢ quadPairSet F k l).filter Q :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hQ⟩
      rw [he] at hm; exact notMem_empty _ hm
    have hset : univ.filter Q =
        insert (0, α) ((quadPairSet F false true ×ˢ quadPairSet F false false).filter Q) := by
      ext ⟨x, y⟩; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_product, Prod.ext_iff]
      refine ⟨fun hQ ↦ ?_, ?_⟩
      · by_cases hx0 : x = 0
        · subst hx0
          obtain ⟨hy00, _, hby⟩ :=
            boomerang_zero_left_eq hcard4 (lt_trans zero_lt_one hr) hb0 hQ.1 hQ.2
          dsimp only at hy00 hby
          have hχy := (mem_quadPairSet F).mp hy00; simp only [quadSign_false] at hχy
          exact Or.inl ⟨rfl, injOn_pow_of_gcd_dvd_two hcard4 hgcd hχy.1 hα'.1
            (mul_left_cancel₀ hc2 (by linear_combination hby))⟩
        · by_cases hy0 : y = 0
          · subst hy0; exfalso
            obtain ⟨hx00, _, hbx⟩ := boomerang_zero_left_eq (b := -(-2 * α ^ r)) hcard4
              (lt_trans zero_lt_one hr) (neg_ne_zero.mpr hb0)
              ((neg_sub _ _).symm.trans (congrArg Neg.neg hQ.1))
              ((neg_sub _ _).symm.trans (congrArg Neg.neg hQ.2))
            dsimp only at hx00 hbx
            have hχx := (mem_quadPairSet F).mp hx00; simp only [quadSign_false] at hχx
            apply hχne
            rw [neg_inj.mp (hbx.trans (neg_mul (2 : F) (x ^ r))),
              map_mul, map_pow, hχx.1, one_pow, mul_one]
          · rcases boomerang_pair_mem_four_blocks hcard4 (lt_trans zero_lt_one hr) hgcd hdiff
                hb0 hx0 hy0 hQ.1 hQ.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
            · exact False.elim (hnot_mem h0001 hx hy hQ)
            · exact False.elim (hnot_mem h0010 hx hy hQ)
            · exact Or.inr ⟨⟨hx, hy⟩, hQ⟩
            · exact False.elim (hnot_mem h1000 hx hy hQ)
      · rintro (⟨rfl, rfl⟩ | ⟨_, hQ⟩)
        · exact ⟨by rw [unitBinomialMap_zero (lt_trans zero_lt_one hr),
              unitBinomialMap_of_quadraticChar_eq_one hα'.1]; ring,
            by rw [zero_add, unitBinomialMap_one, unitBinomialMap_of_quadraticChar_eq_one hα'.2]
               linear_combination -2 * hαeq⟩
        · exact hQ
    have hnot : (0, α) ∉ (quadPairSet F false true ×ˢ quadPairSet F false false).filter Q := by
      intro h; rw [mem_filter, mem_product] at h; exact zero_notMem_quadPairSet false true h.1.1
    rw [hset, card_insert_of_notMem hnot, add_comm]
  have hle : boomerangCount (unitBinomialMap F r) 1 (-2 * α ^ r) ≤ 2 := by
    rw [hbeta]; have := boomerangQuadCount_false_true_false_false_le_one hcard4 hgcd (-2 * α ^ r)
    omega
  exact ⟨h0001, h0010, h1000, hbeta, hle⟩

/-- Exact boomerang evaluation at $b = 2\alpha^r$ when $\alpha \in S_{00}$ satisfies
$(\alpha + 1)^r - \alpha^r = 1$: $B_{0100}(b) = B_{0010}(b) = B_{1000}(b) = 0$ and
$\beta_{F_r}(1, 2\alpha^r) = 1 + B_{0001}(2\alpha^r) = 1 + B_{0100}(-2\alpha^r) \le 2$. -/
theorem boomerangCount_unitBinomialMap_two_mul_pow (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hr : 1 < r) (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hdiff : ∀ b : F, b ≠ 0 →
      Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b})
    {α : F} (hα : α ∈ quadPairSet F false false) (hαeq : (α + 1) ^ r - α ^ r = 1) :
    boomerangQuadCount F r false true false false (2 * α ^ r) = 0 ∧
    boomerangQuadCount F r false false true false (2 * α ^ r) = 0 ∧
    boomerangQuadCount F r true false false false (2 * α ^ r) = 0 ∧
    boomerangCount (unitBinomialMap F r) 1 (2 * α ^ r) =
      1 + boomerangQuadCount F r false false false true (2 * α ^ r) ∧
    boomerangCount (unitBinomialMap F r) 1 (2 * α ^ r) =
      1 + boomerangQuadCount F r false true false false (-2 * α ^ r) ∧
    boomerangCount (unitBinomialMap F r) 1 (2 * α ^ r) ≤ 2 := by
  classical
  have hneg := boomerangCount_unitBinomialMap_neg_two_mul_pow hcard4 hr hgcd hdiff hα hαeq
  have hsymm_count : boomerangCount (unitBinomialMap F r) 1 (2 * α ^ r) =
      boomerangCount (unitBinomialMap F r) 1 (-2 * α ^ r) := by
    rw [boomerangCount_eq_card, boomerangCount_eq_card]
    refine Finset.card_bij (fun xy _ ↦ (xy.2, xy.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hxy; simp only [mem_filter, mem_univ, true_and] at hxy ⊢
      exact ⟨by linear_combination -hxy.1, by linear_combination -hxy.2⟩
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h; have h' := Prod.ext_iff.mp h; exact Prod.ext h'.2 h'.1
    · intro ⟨y, x⟩ hyx; simp only [mem_filter, mem_univ, true_and] at hyx
      exact ⟨(x, y), mem_filter.mpr ⟨mem_univ _,
        by linear_combination -hyx.1, by linear_combination -hyx.2⟩, rfl⟩
  have hneg2 : -(2 * α ^ r) = -2 * α ^ r := by ring
  refine ⟨by rw [boomerangQuadCount_symm, hneg2]; exact hneg.1,
    by rw [boomerangQuadCount_symm, hneg2]; exact hneg.2.2.1,
    by rw [boomerangQuadCount_symm, hneg2]; exact hneg.2.1,
    by rw [hsymm_count, hneg.2.2.2.1, boomerangQuadCount_symm (b := 2 * α ^ r), hneg2],
    by rw [hsymm_count, hneg.2.2.2.1], by rw [hsymm_count]; exact hneg.2.2.2.2⟩

/-- When $b \in F^\times$ is not of the form $\pm 2\alpha^r$ for $\alpha \in S_{00}$ with
$(\alpha + 1)^r - \alpha^r = 1$,
$\beta_{F_r}(1, b) = B_{0001}(b) + B_{0010}(b) + B_{0100}(b) + B_{1000}(b) \le 2$. -/
theorem boomerangCount_unitBinomialMap_of_ne (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hr : 1 < r) (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hdiff : ∀ b : F, b ≠ 0 →
      Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b})
    {b : F} (hb : b ≠ 0)
    (hbα : ∀ α ∈ quadPairSet F false false, (α + 1) ^ r - α ^ r = 1 →
      b ≠ 2 * α ^ r ∧ b ≠ -2 * α ^ r) :
    boomerangCount (unitBinomialMap F r) 1 b =
      boomerangQuadCount F r false false false true b +
        boomerangQuadCount F r false false true false b +
        boomerangQuadCount F r false true false false b +
        boomerangQuadCount F r true false false false b ∧
    boomerangCount (unitBinomialMap F r) 1 b ≤ 2 := by
  classical
  rw [boomerangCount_eq_card, boomerangQuadCount_eq_card, boomerangQuadCount_eq_card,
    boomerangQuadCount_eq_card, boomerangQuadCount_eq_card]
  let Q : F × F → Prop := fun xy ↦
    unitBinomialMap F r xy.1 - unitBinomialMap F r xy.2 = b ∧
      unitBinomialMap F r (xy.1 + 1) - unitBinomialMap F r (xy.2 + 1) = b
  simp_rw [card_filter]
  have hprod_sum : ∀ {i j k l : Bool},
      (∑ xy ∈ quadPairSet F i j ×ˢ quadPairSet F k l, if Q xy then 1 else 0) =
        ∑ xy ∈ (univ : Finset (F × F)),
          if xy.1 ∈ quadPairSet F i j ∧ xy.2 ∈ quadPairSet F k l ∧ Q xy then 1 else 0 := by
    intro i j k l
    rw [← sum_subset (subset_univ _) (fun xy _ hnot ↦ ?_)]
    · refine sum_congr rfl fun xy hxy ↦ ?_
      rw [mem_product] at hxy; simp [hxy.1, hxy.2]
    · rw [mem_product] at hnot
      by_cases h1 : xy.1 ∈ quadPairSet F i j
      · have h2 : xy.2 ∉ quadPairSet F k l := fun h2 ↦ hnot ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
  rw [hprod_sum, hprod_sum, hprod_sum, hprod_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  have hsum :
      (∑ xy ∈ (univ : Finset (F × F)), if Q xy then 1 else 0) =
        ∑ xy ∈ (univ : Finset (F × F)),
          ((if xy.1 ∈ quadPairSet F false false ∧ xy.2 ∈ quadPairSet F false true ∧ Q xy
              then 1 else 0) +
           (if xy.1 ∈ quadPairSet F false false ∧ xy.2 ∈ quadPairSet F true false ∧ Q xy
              then 1 else 0) +
           (if xy.1 ∈ quadPairSet F false true ∧ xy.2 ∈ quadPairSet F false false ∧ Q xy
              then 1 else 0) +
           (if xy.1 ∈ quadPairSet F true false ∧ xy.2 ∈ quadPairSet F false false ∧ Q xy
              then 1 else 0)) := by
    refine sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
    by_cases hQ : Q (x, y)
    · have hx0 : x ≠ 0 := by
        intro h; subst h
        obtain ⟨hy00, hy1, hby⟩ := boomerang_zero_left_eq hcard4 (lt_trans zero_lt_one hr) hb
          hQ.1 hQ.2
        exact (hbα y hy00 hy1).2 hby
      have hy0 : y ≠ 0 := by
        intro h; subst h
        obtain ⟨hx00, hx1, hbx⟩ := boomerang_zero_left_eq (b := -b) hcard4
          (lt_trans zero_lt_one hr) (neg_ne_zero.mpr hb)
          ((neg_sub _ _).symm.trans (congrArg Neg.neg hQ.1))
          ((neg_sub _ _).symm.trans (congrArg Neg.neg hQ.2))
        dsimp only at hx00 hx1 hbx
        exact (hbα x hx00 hx1).1 (neg_inj.mp (hbx.trans (neg_mul (2 : F) (x ^ r))))
      have hdisj : ∀ {i₁ j₁ i₂ j₂ : Bool}, (i₁, j₁) ≠ (i₂, j₂) →
          ∀ {z : F}, z ∈ quadPairSet F i₁ j₁ → z ∉ quadPairSet F i₂ j₂ :=
        fun {i₁ j₁ i₂ j₂} hne {z} hz ↦ disjoint_left.mp (quadPairSet_disjoint hne) hz
      rcases boomerang_pair_mem_four_blocks hcard4 (lt_trans zero_lt_one hr) hgcd hdiff hb
          hx0 hy0 hQ.1 hQ.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · simp [hQ, hx, hy, hdisj (by decide : (false, true) ≠ (true, false)) hy,
          hdisj (by decide : (false, false) ≠ (false, true)) hx,
          hdisj (by decide : (false, false) ≠ (true, false)) hx]
      · simp [hQ, hx, hy, hdisj (by decide : (true, false) ≠ (false, true)) hy,
          hdisj (by decide : (false, false) ≠ (false, true)) hx,
          hdisj (by decide : (false, false) ≠ (true, false)) hx]
      · simp [hQ, hx, hy, hdisj (by decide : (false, true) ≠ (false, false)) hx,
          hdisj (by decide : (false, true) ≠ (true, false)) hx]
      · simp [hQ, hx, hy, hdisj (by decide : (true, false) ≠ (false, false)) hx,
          hdisj (by decide : (true, false) ≠ (false, true)) hx]
    · simp [hQ]
  refine ⟨hsum, ?_⟩
  have hadd : ∀ f g : F × F → ℕ,
      (∑ xy : F × F, f xy) + (∑ xy : F × F, g xy) = ∑ xy : F × F, (f xy + g xy) :=
    fun f g ↦ sum_add_distrib.symm
  change (∑ xy ∈ (univ : Finset (F × F)), if Q xy then 1 else 0) ≤ 2
  rw [hsum, ← hadd, ← hadd, ← hadd, ← hprod_sum, ← hprod_sum, ← hprod_sum, ← hprod_sum]
  dsimp only [Q]; simp_rw [← card_filter, ← boomerangQuadCount_eq_card]
  have hdisj := boomerangQuadCount_eq_zero_disj hcard4 r b
  have h1 := boomerangQuadCount_false_false_false_true_le_one hcard4 hgcd b
  have h2 := boomerangQuadCount_false_false_true_false_le_one hcard4 hgcd b
  have h3 := boomerangQuadCount_false_true_false_false_le_one hcard4 hgcd b
  have h4 := boomerangQuadCount_true_false_false_false_le_one hcard4 hgcd b; omega

/-- When $|F| \equiv 3 \pmod 4$, $1 < r$, $\gcd(r, |F| - 1) \mid 2$, and every
$(x + 1)^r - x^r = b$ ($b \ne 0$) has at most one solution in $S_{00}$, the boomerang uniformity
of $F_r$ satisfies $\beta_{F_r} \le 2$. -/
theorem boomerangUniformity_unitBinomialMap_le_two (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hr : 1 < r) (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hdiff : ∀ b : F, b ≠ 0 →
      Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b}) :
    boomerangUniformity (unitBinomialMap F r) ≤ 2 := by
  rw [boomerangUniformity_le_iff]; intro a b ha hb
  obtain ⟨b', hb', hbc⟩ := boomerangCount_unitBinomialMap hcard4 r ha b
  rw [hbc]; have hb'0 : b' ≠ 0 := hb' hb
  by_cases hex : ∃ α ∈ quadPairSet F false false,
      (α + 1) ^ r - α ^ r = 1 ∧ (b' = 2 * α ^ r ∨ b' = -2 * α ^ r)
  · rcases hex with ⟨α, hα, hαeq, rfl | rfl⟩
    · exact (boomerangCount_unitBinomialMap_two_mul_pow hcard4 hr hgcd hdiff hα hαeq).2.2.2.2.2
    · exact (boomerangCount_unitBinomialMap_neg_two_mul_pow hcard4 hr hgcd hdiff hα hαeq).2.2.2.2
  · refine (boomerangCount_unitBinomialMap_of_ne hcard4 hr hgcd hdiff hb'0 ?_).2
    intro α hα hαeq
    exact ⟨fun heq ↦ hex ⟨α, hα, hαeq, Or.inl heq⟩, fun heq ↦ hex ⟨α, hα, hαeq, Or.inr heq⟩⟩

end BoomerangProperties

section LocallyPNAndZeroBoomerang

variable {F : Type*} [Field F] [Fintype F]

private lemma differentialSpectrum_eq_zero_of_locallyPN_ne
    (hcard4 : Fintype.card F % 4 = 3) {r : ℕ} (hr : 1 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hle1 : ∀ b : F, b ≠ 0 → differentialCount (unitBinomialMap F r) 1 b ≤ 1)
    {i : ℕ} (hi0 : i ≠ 0) (hi1 : i ≠ 1) (him : i ≠ (Fintype.card F + 1) / 4) :
    differentialSpectrum (unitBinomialMap F r) i = 0 := by
  classical
  rw [differentialSpectrum_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
  intro b hb; simp only [mem_filter, mem_univ, true_and] at hb
  by_cases hb0 : b = 0
  · subst hb0; rw [differentialCount_unitBinomialMap_zero hcard4 hr hgcd] at hb; exact him hb.symm
  · have := hle1 b hb0; omega

private lemma differentialSpectrum_three_vals_of_locallyPN
    (hcard4 : Fintype.card F % 4 = 3) (h7 : 7 ≤ Fintype.card F) {r : ℕ} (hr : 1 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hle1 : ∀ b : F, b ≠ 0 → differentialCount (unitBinomialMap F r) 1 b ≤ 1)
    (hdu : differentialUniformity (unitBinomialMap F r) = (Fintype.card F + 1) / 4) :
    differentialSpectrum (unitBinomialMap F r) 0 = (Fintype.card F - 3) / 4 ∧
    differentialSpectrum (unitBinomialMap F r) 1 = (3 * Fintype.card F - 1) / 4 ∧
    differentialSpectrum (unitBinomialMap F r) ((Fintype.card F + 1) / 4) = 1 := by
  classical
  set m : ℕ := (Fintype.card F + 1) / 4; have hm2 : 2 ≤ m := by omega
  have hwm : differentialSpectrum (unitBinomialMap F r) m = 1 := by
    rw [differentialSpectrum_eq_card]
    have hf : univ.filter (fun b : F ↦ differentialCount (unitBinomialMap F r) 1 b = m) = {0} := by
      ext b; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hb ↦ by by_contra hb0; have := hle1 b hb0; omega,
        fun h ↦ h ▸ differentialCount_unitBinomialMap_zero hcard4 hr hgcd⟩
    rw [hf, card_singleton]
  have h0 : ∀ i ∈ Ico 2 m, differentialSpectrum (unitBinomialMap F r) i = 0 := fun i hi ↦ by
    rw [mem_Ico] at hi
    exact differentialSpectrum_eq_zero_of_locallyPN_ne hcard4 hr hgcd hle1
      (by omega) (by omega) (by omega)
  have hsum1 := sum_differentialSpectrum_eq_card (unitBinomialMap F r)
  have hsum2 := sum_mul_differentialSpectrum_eq_card (unitBinomialMap F r)
  have hrange : range m = insert 0 (insert 1 (Ico 2 m)) := by
    ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hdu, sum_range_succ, hrange, sum_insert (by simp), sum_insert (by simp),
    sum_eq_zero h0, hwm] at hsum1
  rw [hdu, sum_range_succ, hrange, sum_insert (by simp), sum_insert (by simp),
    sum_eq_zero fun i hi ↦ by rw [h0 i hi, mul_zero], hwm] at hsum2
  exact ⟨by omega, by omega, hwm⟩

/-- General sufficient condition for $F_r$ to be locally-PN with
$\delta_{F_r} = \frac{|F| + 1}{4}$ and $\omega_0 = \frac{|F| - 3}{4}$. -/
theorem isLocallyPN_of_diffPairCount (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hr : 1 < r) (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hdiff : ∀ b : F, b ≠ 0 →
      Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b})
    (hD00_two : diffPairCount F r false false 2 = 0)
    (hdisj : ∀ b : F, b ≠ 0 →
      ¬ (diffPairCount F r false false b = 1 ∧
        diffPairCount F r false true b + diffPairCount F r true false b = 1)) :
    IsLocallyPN (unitBinomialMap F r) ∧
    (∀ b : F, b ≠ 0 → differentialCount (unitBinomialMap F r) 1 b ≤ 1) ∧
    differentialUniformity (unitBinomialMap F r) = (Fintype.card F + 1) / 4 ∧
    differentialSpectrum (unitBinomialMap F r) 0 = (Fintype.card F - 3) / 4 := by
  have hle1 : ∀ b : F, b ≠ 0 → differentialCount (unitBinomialMap F r) 1 b ≤ 1 := fun b hb ↦ by
    by_cases hb2 : b = 2
    · subst hb2; rw [differentialCount_unitBinomialMap_two hcard4 hr hgcd, hD00_two]
    · rw [differentialCount_unitBinomialMap_of_ne_zero_ne_two hcard4 hr hb hb2]
      have h00 := diffPairCount_false_false_le_one hcard4 hdiff hb
      have h0110 := diffPairCount_false_true_add_true_false_le_one hcard4 hgcd b
      have hnot := hdisj b hb; omega
  have hloc : IsLocallyPN (unitBinomialMap F r) := by
    rw [isLocallyPN_iff]; refine ⟨hasDiffEquivOne_unitBinomialMap hcard4 r, fun b hb ↦ ?_⟩
    exact hle1 b (fun h ↦ hb (h ▸ (⊥ : Subfield F).zero_mem))
  have hdu := differentialUniformity_unitBinomialMap hcard4 hr hgcd hdiff
  have hw0 : differentialSpectrum (unitBinomialMap F r) 0 = (Fintype.card F - 3) / 4 := by
    by_cases hcard3 : Fintype.card F = 3
    · have hsum1 := sum_differentialSpectrum_eq_card (unitBinomialMap F r)
      have hsum2 := sum_mul_differentialSpectrum_eq_card (unitBinomialMap F r)
      rw [hdu, show (Fintype.card F + 1) / 4 = 1 by omega, sum_range_succ, sum_range_one]
        at hsum1 hsum2; omega
    · exact (differentialSpectrum_three_vals_of_locallyPN hcard4 (by omega) hr hgcd hle1 hdu).1
  exact ⟨hloc, hle1, hdu, hw0⟩

/-- Differential spectrum of the locally-PN binomial $F_r$ when $|F| > 3$ ($|F| \ge 7$):
$\omega_0 = \frac{|F| - 3}{4}$, $\omega_1 = \frac{3|F| - 1}{4}$,
$\omega_{\frac{|F|+1}{4}} = 1$, and $\omega_i = 0$ otherwise. -/
theorem differentialSpectrum_of_locallyPN (hcard4 : Fintype.card F % 4 = 3)
    (hcard3 : 3 < Fintype.card F) {r : ℕ} (hr : 1 < r)
    (hgcd : Nat.gcd r (Fintype.card F - 1) ∣ 2)
    (hdiff : ∀ b : F, b ≠ 0 →
      Set.Subsingleton {x : F | x ∈ quadPairSet F false false ∧ (x + 1) ^ r - x ^ r = b})
    (hD00_two : diffPairCount F r false false 2 = 0)
    (hdisj : ∀ b : F, b ≠ 0 →
      ¬ (diffPairCount F r false false b = 1 ∧
        diffPairCount F r false true b + diffPairCount F r true false b = 1)) :
    differentialSpectrum (unitBinomialMap F r) 0 = (Fintype.card F - 3) / 4 ∧
    differentialSpectrum (unitBinomialMap F r) 1 = (3 * Fintype.card F - 1) / 4 ∧
    differentialSpectrum (unitBinomialMap F r) ((Fintype.card F + 1) / 4) = 1 ∧
    ∀ i : ℕ, i ≠ 0 → i ≠ 1 → i ≠ (Fintype.card F + 1) / 4 →
      differentialSpectrum (unitBinomialMap F r) i = 0 := by
  have hmain := isLocallyPN_of_diffPairCount hcard4 hr hgcd hdiff hD00_two hdisj
  obtain ⟨hw0, hw1, hwm⟩ := differentialSpectrum_three_vals_of_locallyPN
    hcard4 (by omega) hr hgcd hmain.2.1 hmain.2.2.1
  exact ⟨hw0, hw1, hwm, fun i hi0 hi1 him ↦
    differentialSpectrum_eq_zero_of_locallyPN_ne hcard4 hr hgcd hmain.2.1 hi0 hi1 him⟩

/-- When $|F| \equiv 3 \pmod{4}$ and $\gcd(r, |F| - 1) \in \{1, 2\}$, the boomerang uniformity
$\beta_{F_r}$ equals $0$ if and only if $\delta_{F_r}(1, b) \le 1$ for all $b \in F^\times$. -/
theorem boomerangUniformity_eq_zero_iff (hcard4 : Fintype.card F % 4 = 3)
    {r : ℕ} (hgcd : Nat.gcd r (Fintype.card F - 1) ∈ ({1, 2} : Set ℕ)) :
    boomerangUniformity (unitBinomialMap F r) = 0 ↔
      ∀ b : F, b ≠ 0 → differentialCount (unitBinomialMap F r) 1 b ≤ 1 := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four_eq_three hcard4
  have hgcd2 : Nat.gcd r (Fintype.card F - 1) ∣ 2 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgcd
    rcases hgcd with h | h <;> simp [h]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · rw [Nat.gcd_zero_left] at hgcd; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgcd
    obtain ⟨h30, _⟩ := card_three_elems_props hcard4 (by omega)
    have h30' : (1 : F) + 1 + 1 = 0 := by linear_combination h30
    have h11 : (1 : F) + 1 = -1 := by linear_combination h30'
    have hf0 : unitBinomialMap F 0 0 = 1 := by rw [unitBinomialMap_apply]; simp
    have hf1 : unitBinomialMap F 0 1 = 2 := unitBinomialMap_one 0
    have hfn1 : unitBinomialMap F 0 (-1) = 0 := unitBinomialMap_neg_one hcard4 0
    constructor
    · intro hbeta; exfalso
      have hpos : 1 ≤ boomerangCount (unitBinomialMap F 0) 1 1 := by
        rw [boomerangCount_eq_card]
        exact Nat.succ_le_iff.mpr (card_pos.mpr ⟨(0, -1), mem_filter.mpr ⟨mem_univ _,
          by rw [hf0, hfn1]; ring, by rw [zero_add, neg_add_cancel, hf1, hf0]; ring⟩⟩)
      have hle := boomerangCount_le_boomerangUniformity (f := unitBinomialMap F 0)
        one_ne_zero one_ne_zero; omega
    · intro hdiff1; exfalso
      have hle := hdiff1 1 one_ne_zero; rw [differentialCount_eq_card] at hle
      have hsub : ({0, 1} : Finset F) ⊆
          univ.filter (fun x : F ↦ unitBinomialMap F 0 (x + 1) - unitBinomialMap F 0 x = 1) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_filter]
        rcases hx with rfl | rfl
        · exact ⟨mem_univ _, by rw [zero_add, hf1, hf0]; ring⟩
        · exact ⟨mem_univ _, by rw [h11, hfn1, hf1]; linear_combination -h30'⟩
      have h2le := card_le_card hsub
      rw [card_insert_of_notMem (by simp [zero_ne_one]), card_singleton] at h2le; omega
  · have hinj_val : ∀ {u v : F}, unitBinomialMap F r u = unitBinomialMap F r v →
        unitBinomialMap F r u ≠ 0 → u = v := fun heq hnz ↦ by
      have hχu := quadraticChar_eq_one_of_unitBinomialMap_ne_zero hrpos hnz
      have hχv := quadraticChar_eq_one_of_unitBinomialMap_ne_zero hrpos (heq ▸ hnz)
      rw [unitBinomialMap_of_quadraticChar_eq_one hχu,
        unitBinomialMap_of_quadraticChar_eq_one hχv] at heq
      exact injOn_pow_of_gcd_dvd_two hcard4 hgcd2 hχu hχv (mul_left_cancel₀ h2 heq)
    constructor
    · intro hbeta b hb; by_contra hlt
      have hge2 : 2 ≤ differentialCount (unitBinomialMap F r) 1 b := by omega
      rw [differentialCount_eq_card] at hge2
      rcases one_lt_card.mp hge2 with ⟨x₁, hx₁, x₂, hx₂, hne⟩
      simp only [mem_filter, mem_univ, true_and] at hx₁ hx₂
      set c : F := unitBinomialMap F r x₁ - unitBinomialMap F r x₂
      have hc2 : unitBinomialMap F r (x₁ + 1) - unitBinomialMap F r (x₂ + 1) = c := by
        dsimp [c]; linear_combination hx₁ - hx₂
      have hc_ne : c ≠ 0 := fun hc0 ↦ by
        have heq1 := sub_eq_zero.mp hc0; have heq2 := sub_eq_zero.mp (hc2.trans hc0)
        by_cases hfx : unitBinomialMap F r x₁ = 0
        · apply hne; apply add_right_cancel; apply hinj_val heq2
          rw [hfx, sub_zero] at hx₁; exact hx₁.symm ▸ hb
        · exact hne (hinj_val heq1 hfx)
      have hpos : 1 ≤ boomerangCount (unitBinomialMap F r) 1 c := by
        rw [boomerangCount_eq_card]
        exact Nat.succ_le_iff.mpr (card_pos.mpr ⟨(x₁, x₂), mem_filter.mpr ⟨mem_univ _, rfl, hc2⟩⟩)
      have hle := boomerangCount_le_boomerangUniformity (f := unitBinomialMap F r) one_ne_zero hc_ne
      omega
    · intro hdiff1
      rw [← Nat.le_zero, boomerangUniformity_le_iff]; intro a b ha hb
      obtain ⟨b', hb', hbc⟩ := boomerangCount_unitBinomialMap hcard4 r ha b
      rw [hbc, Nat.le_zero, boomerangCount_eq_card, card_eq_zero, eq_empty_iff_forall_notMem]
      have hb'0 : b' ≠ 0 := hb' hb; intro ⟨x, y⟩ hxy
      simp only [mem_filter, mem_univ, true_and] at hxy
      set c : F := unitBinomialMap F r (x + 1) - unitBinomialMap F r x
      have hcy : unitBinomialMap F r (y + 1) - unitBinomialMap F r y = c := by
        dsimp [c]; linear_combination hxy.1 - hxy.2
      by_cases hc0 : c = 0
      · have hvan : ∀ z : F, unitBinomialMap F r (z + 1) = unitBinomialMap F r z →
            unitBinomialMap F r z = 0 := fun z hz ↦ by
          by_contra hnz; exact one_ne_zero (by linear_combination hinj_val hz (hz.symm ▸ hnz))
        rw [hvan x (sub_eq_zero.mp hc0), hvan y (sub_eq_zero.mp (hcy.trans hc0)), sub_zero] at hxy
        exact hb'0 hxy.1.symm
      · have hle := hdiff1 c hc0; rw [differentialCount_eq_card, card_le_one] at hle
        have hxy_eq := hle x (mem_filter.mpr ⟨mem_univ _, rfl⟩) y (mem_filter.mpr ⟨mem_univ _, hcy⟩)
        subst hxy_eq; rw [sub_self] at hxy; exact hb'0 hxy.1.symm

end LocallyPNAndZeroBoomerang

end Papers.arxiv_2605_23224
