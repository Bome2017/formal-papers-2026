module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Calderon, "Ljunggren--Jacobsthal and
   Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients", arXiv:2608.00347,
   https://arxiv.org/abs/2608.00347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00347.PowerSums

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Block Translation, Complete Rectangles, and the Ljunggren--Jacobsthal Congruence

Formalization of the second half of Section 3 of Kevin Calderon's
*Ljunggren--Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*
(`arXiv:2608.00347`, `reccongruencestex.tex`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_00347.blockTranslation_modEq`
* `Papers.arxiv_2608_00347.completeRectangles_modEq`
* `Papers.arxiv_2608_00347.rectBinom_dilation_ratio`
* `Papers.arxiv_2608_00347.ljunggren_congruence`

## Formalization Notes

None.
-/

public section

open QuadraticAlgebra
open scoped Finset QuadraticAlgebra

namespace Papers.arxiv_2608_00347

/-! ### 3. Block Translation, Complete Rectangles, and the Ljunggren--Jacobsthal Congruence -/

section LjunggrenCongruence

/-- Translated-block product congruence: for every prime $p > 5$ with $p \equiv 3 \pmod 4$, $k
\ge 1$, and
$t \in \mathbb{Z}[i]$, $\prod_{z \in \mathcal{U}_k} (z + p^k t) \equiv G_k \pmod{p^{3k}}$. -/
theorem blockTranslation_modEq {p k : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hp4 : p % 4 = 3)
    (hk : 1 ≤ k) (t : QuadraticAlgebra ℤ (-1) 0) :
    QModEq (p ^ (3 * k))
      (rectToRat (∏ z ∈ unitBlock p k, (z + (p : QuadraticAlgebra ℤ (-1) 0) ^ k * t)))
      (rectToRat (unitBlockProd p k)) := by
  have : Fact p.Prime := ⟨hp⟩; let R := QuadraticAlgebra ℤ_[p] (-1) 0
  let _ : Invertible (2 : R) := (by
    rw [show (2 : R) = algebraMap ℤ_[p] R (2 : ℤ_[p]) by rw [map_ofNat]]
    exact (PadicInt.isUnit_two (by omega)).map _ : IsUnit (2 : R)).invertible
  let aL : QuadraticAlgebra ℤ (-1) 0 → R := fun z ↦ Ring.inverse (rectToPadicInt p z)
  let tL : R := rectToPadicInt p t
  obtain ⟨wL, hwL⟩ := Finset.exists_prod_one_add_pow_mul_sub_eq (p : R) k tL (unitBlock p k) aL
  have hL_lift : toPadicI p (rectToRat (∏ z ∈ unitBlock p k,
      (z + (p : QuadraticAlgebra ℤ (-1) 0) ^ k * t))) =
      padicCoeHom p (∏ z ∈ unitBlock p k, (rectToPadicInt p z + (p : R) ^ k * tL)) := by
    rw [← padicCoeHom_rect]; congr 1
    simp only [map_prod, map_add, map_mul, map_pow, map_natCast, tL]
  have hG_lift : toPadicI p (rectToRat (unitBlockProd p k)) =
      padicCoeHom p (∏ z ∈ unitBlock p k, rectToPadicInt p z) := by
    rw [← padicCoeHom_rect, unitBlockProd_def, map_prod]
  rw [qModEq_ppow_iff_dvd_padicI hL_lift hG_lift,
    show ∏ z ∈ unitBlock p k, (rectToPadicInt p z + (p : R) ^ k * tL) =
      (∏ z ∈ unitBlock p k, rectToPadicInt p z) *
        ∏ z ∈ unitBlock p k, (1 + (p : R) ^ k * tL * aL z) by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun z hz ↦ ?_
      rw [show rectToPadicInt p z * (1 + (p : R) ^ k * tL * aL z) =
        rectToPadicInt p z + (p : R) ^ k * tL * (rectToPadicInt p z * aL z) by ring,
        Ring.mul_inverse_cancel _ (isUnit_padicInt_unitBlock hp4 hz), mul_one],
    ← mul_sub_one]
  refine dvd_mul_of_dvd_right ?_ _; obtain ⟨hH1, hH2⟩ := powerSums_modEq hp hp5 hp4 hk
  set S₁ := ∑ z ∈ unitBlock p k, aL z; set S₂ := ∑ z ∈ unitBlock p k, aL z ^ 2
  obtain ⟨c₁, hc₁⟩ : (p : R) ^ (2 * k) ∣ S₁ := by
    rw [show S₁ = recipPowerSumPadic p k 1 from
      Finset.sum_congr rfl fun _ _ ↦ by dsimp only [aL]; rw [pow_one]; rfl]
    exact (qModEq_zero_iff_dvd_recip hp4).mp hH1
  obtain ⟨c₂, hc₂⟩ : (p : R) ^ k ∣ S₂ := (qModEq_zero_iff_dvd_recip hp4).mp hH2
  rw [show (∏ z ∈ unitBlock p k, (1 + (p : R) ^ k * tL * aL z)) - 1 = (p : R) ^ (3 * k) * wL +
      ((p : R) ^ k * tL * S₁ + ⅟2 * (p : R) ^ (2 * k) * tL ^ 2 * (S₁ ^ 2 - S₂)) by
    linear_combination hwL, hc₁, hc₂]
  have hp3k : (p : R) ^ (3 * k) = (p : R) ^ k * (p : R) ^ (2 * k) := by
    rw [← pow_add, show k + 2 * k = 3 * k by omega]
  have hp6k :
      (p : R) ^ (2 * k) * ((p : R) ^ (2 * k)) ^ 2 = (p : R) ^ (3 * k) * (p : R) ^ (3 * k) := by
    rw [← pow_mul, ← pow_add, ← pow_add, show 2 * k + 2 * k * 2 = 3 * k + 3 * k by omega]
  refine ⟨wL + tL * c₁ + ⅟2 * tL ^ 2 * ((p : R) ^ (3 * k) * c₁ ^ 2 - c₂), ?_⟩
  linear_combination (-(tL * c₁ - ⅟2 * tL ^ 2 * c₂)) * hp3k - (⅟2 * tL ^ 2 * c₁ ^ 2) * hp6k

/-- Complete-rectangle unit product congruence: for every prime $p > 5$ with $p \equiv 3 \pmod
4$, $k \ge 1$, and
$X, Y \ge 0$, $F_k(X, Y) \equiv G_k^{XY} \pmod{p^{3k}}$. -/
theorem completeRectangles_modEq {p k X Y : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hp4 : p % 4 = 3) (hk : 1 ≤ k) :
    QModEq (p ^ (3 * k)) (rectToRat (rectUnitProd (-1) 0 p k X Y))
      (rectToRat (unitBlockProd p k) ^ (X * Y)) := by
  have := fact_neg_one_rat; have hpdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
  have hEq : rectToRat (rectUnitProd (-1) 0 p k X Y) = ∏ r ∈ Finset.range X,
      ∏ s ∈ Finset.range Y, rectToRat (∏ z ∈ unitBlock p k,
        (z + (p : QuadraticAlgebra ℤ (-1) 0) ^ k * ⟨(r : ℤ), (s : ℤ)⟩)) := by
    rw [show rectUnitProd (-1) 0 p k X Y = ∏ r ∈ Finset.range X, ∏ s ∈ Finset.range Y,
        ∏ z ∈ unitBlock p k, (z + (p : QuadraticAlgebra ℤ (-1) 0) ^ k * ⟨(r : ℤ), (s : ℤ)⟩) by
      rw [rectUnitProd_eq_prod_filter, Finset.prod_filter, Finset.prod_product,
        prod_Icc_mul_eq_prod_range]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Finset.prod_comm, prod_Icc_mul_eq_prod_range]; refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [Finset.prod_comm, unitBlock_def, Finset.prod_image (injOn_mk_int _), Finset.prod_filter,
        Finset.prod_product]
      refine Finset.prod_congr rfl fun x₀ _ ↦ Finset.prod_congr rfl fun y₀ _ ↦ ?_
      simp only [not_congr (and_congr (Nat.dvd_add_right (dvd_mul_of_dvd_right hpdvd r))
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hpdvd s)))]
      by_cases hnd : p ∣ x₀ ∧ p ∣ y₀
      · simp [hnd]
      · simp only [hnd, not_false_eq_true, ↓reduceIte]; rw [natCast_pow_qa]
        exact QuadraticAlgebra.ext (by dsimp; ring) (by dsimp; ring)]
    simp only [map_prod]
  rw [hEq]
  have hm1 : Rat.IsModIntegral (p ^ (3 * k)) (-1 : ℚ) := Rat.isModIntegral_intCast _ (-1)
  have hz0 : Rat.IsModIntegral (p ^ (3 * k)) (0 : ℚ) := Rat.isModIntegral_zero _
  refine (QModEq.prod hm1 hz0 (Finset.range X) (fun _ _ ↦ Finset.prod_induction _
      (fun x ↦ IsModIntegral (p ^ (3 * k)) x) (fun _ _ hx hy ↦ isModInt_mul hx hy)
      (isModIntegral_one _) fun _ _ ↦ isModInt_rect _ _) fun r _ ↦
    QModEq.prod hm1 hz0 (Finset.range Y) (fun _ _ ↦ isModInt_rect _ _) fun s _ ↦
      blockTranslation_modEq hp hp5 hp4 hk ⟨(r : ℤ), (s : ℤ)⟩).congr rfl ?_
  rw [show (∏ _r ∈ Finset.range X, ∏ _s ∈ Finset.range Y, rectToRat (unitBlockProd p k)) =
      (rectToRat (unitBlockProd p k) ^ Y) ^ X by simp_rw [Finset.prod_const, Finset.card_range],
    ← pow_mul, mul_comm]

private lemma rectToRat_rectFactorial_dilation {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (X Y : ℕ) :
    rectToRat (rectFactorial (p ^ k * X) (p ^ k * Y)) =
      rectToRat (rectUnitProd (-1) 0 p k X Y) *
        (p : QuadraticAlgebra ℚ (-1) 0) ^ (p ^ (2 * (k - 1)) * (X * Y)) *
        rectToRat (rectFactorial (p ^ (k - 1) * X) (p ^ (k - 1) * Y)) := by
  have hp0 : 0 < p := hp.pos
  have hpk_eq : p ^ k = p * p ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [show rectFactorial (p ^ k * X) (p ^ k * Y) = rectUnitProd (-1) 0 p k X Y *
      ∏ xy ∈ Finset.Icc 1 (p ^ (k - 1) * X) ×ˢ Finset.Icc 1 (p ^ (k - 1) * Y),
        ((p : QuadraticAlgebra ℤ (-1) 0) * ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩) by
    rw [rectFactorial_eq_prod, ← Finset.prod_product',
      ← Finset.prod_filter_mul_prod_filter_not _ (fun xy ↦ ¬ (p ∣ xy.1 ∧ p ∣ xy.2)),
      ← rectUnitProd_eq_prod_filter]
    exact congrArg _ (Finset.prod_bij (fun xy _ ↦ (p * xy.1, p * xy.2))
      (fun ⟨_, _⟩ hxy ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, not_not] at hxy ⊢
        rw [hpk_eq, mul_assoc, mul_assoc]
        exact ⟨⟨⟨by nlinarith, Nat.mul_le_mul_left _ hxy.1.2⟩,
          ⟨by nlinarith, Nat.mul_le_mul_left _ hxy.2.2⟩⟩, ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩⟩)
      (fun _ _ _ _ hEq ↦ Prod.ext (Nat.mul_left_cancel hp0 (congrArg Prod.fst hEq))
        (Nat.mul_left_cancel hp0 (congrArg Prod.snd hEq)))
      (fun ⟨_, _⟩ hxy ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, not_not] at hxy
        rcases hxy.2 with ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩; rw [hpk_eq, mul_assoc, mul_assoc] at hxy
        exact ⟨(x', y'), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
          Nat.le_of_mul_le_mul_left hxy.1.1.2 hp0⟩, Finset.mem_Icc.mpr ⟨by nlinarith,
          Nat.le_of_mul_le_mul_left hxy.1.2.2 hp0⟩⟩, rfl⟩)
      fun _ _ ↦ by ext <;> simp).symm,
    map_mul, Finset.prod_mul_distrib, map_mul, map_prod, Finset.prod_const, Finset.card_product,
    Nat.card_Icc, Nat.card_Icc, show (p ^ (k - 1) * X + 1 - 1) * (p ^ (k - 1) * Y + 1 - 1) =
      p ^ (2 * (k - 1)) * (X * Y) by simp only [Nat.add_sub_cancel]; rw [show 2 * (k - 1) =
        (k - 1) + (k - 1) by omega, pow_add]; ring,
    show ∏ xy ∈ Finset.Icc 1 (p ^ (k - 1) * X) ×ˢ Finset.Icc 1 (p ^ (k - 1) * Y),
      (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : QuadraticAlgebra ℤ (-1) 0) =
      rectFactorial (p ^ (k - 1) * X) (p ^ (k - 1) * Y) by
      rw [rectFactorial_eq_prod, ← Finset.prod_product'], map_natCast, mul_assoc]

private lemma rectUnitProd_ne_zero (p k X Y : ℕ) :
    rectToRat (rectUnitProd (-1) 0 p k X Y) ≠ 0 := by
  have := fact_neg_one_rat; rw [rectUnitProd_eq_prod_filter, map_prod, Finset.prod_ne_zero_iff]
  exact fun _ hxy ↦ rectToRat_ne_zero (Or.inl (by
    have hx1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1).1
    simp; omega))

/-- Dilation-ratio identity: for every prime $p$, $k \ge 1$,
$C \le A$, and $D \le B$,
$R_k / R_{k-1} = F_k(A, B) F_k(A - C, B - D) / (F_k(A - C, B) F_k(A, B - D) F_k(C, D))$. -/
theorem rectBinom_dilation_ratio {p k A B C D : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hCA : C ≤ A) (hDB : D ≤ B) :
    rectBinom (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D) /
      rectBinom (p ^ (k - 1) * A) (p ^ (k - 1) * B) (p ^ (k - 1) * C) (p ^ (k - 1) * D) =
      (rectToRat (rectUnitProd (-1) 0 p k A B) *
        rectToRat (rectUnitProd (-1) 0 p k (A - C) (B - D))) /
      (rectToRat (rectUnitProd (-1) 0 p k (A - C) B) *
        rectToRat (rectUnitProd (-1) 0 p k A (B - D)) *
        rectToRat (rectUnitProd (-1) 0 p k C D)) := by
  have := fact_neg_one_rat
  rw [rectBinom_eq_rectFactorial_div (Nat.mul_le_mul_left _ hCA) (Nat.mul_le_mul_left _ hDB),
    rectBinom_eq_rectFactorial_div (Nat.mul_le_mul_left _ hCA) (Nat.mul_le_mul_left _ hDB)]
  simp only [← Nat.mul_sub_left_distrib, rectToRat_rectFactorial_dilation hp hk]
  have hpQ : (p : QuadraticAlgebra ℚ (-1) 0) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let F (X Y : ℕ) := rectToRat (rectUnitProd (-1) 0 p k X Y)
  let P (X Y : ℕ) := rectToRat (rectFactorial (p ^ (k - 1) * X) (p ^ (k - 1) * Y))
  let Q (X Y : ℕ) : QuadraticAlgebra ℚ (-1) 0 :=
    (p : QuadraticAlgebra ℚ (-1) 0) ^ (p ^ (2 * (k - 1)) * (X * Y))
  have hF := fun X Y ↦ rectUnitProd_ne_zero p k X Y
  have hP := fun X Y ↦ rectToRat_rectFactorial_ne_zero (p ^ (k - 1) * X) (p ^ (k - 1) * Y)
  have hQ (X Y : ℕ) : Q X Y ≠ 0 := pow_ne_zero _ hpQ
  have hPowEq : Q A B * Q (A - C) (B - D) = Q (A - C) B * Q A (B - D) * Q C D := by
    dsimp only [Q]; rw [← pow_add, ← pow_add, ← pow_add]; congr 1
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le hCA; obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le hDB
    simp only [Nat.add_sub_cancel_left]; ring
  change (F A B * Q A B * P A B * (F (A - C) (B - D) * Q (A - C) (B - D) * P (A - C) (B - D)) /
    (F (A - C) B * Q (A - C) B * P (A - C) B * (F A (B - D) * Q A (B - D) * P A (B - D)) *
      (F C D * Q C D * P C D))) /
    (P A B * P (A - C) (B - D) / (P (A - C) B * P A (B - D) * P C D)) =
    F A B * F (A - C) (B - D) / (F (A - C) B * F A (B - D) * F C D)
  have hP345 := mul_ne_zero (mul_ne_zero (hP (A - C) B) (hP A (B - D))) (hP C D)
  have hDen1 := div_ne_zero (mul_ne_zero (hP A B) (hP (A - C) (B - D))) hP345
  have hDen2 := mul_ne_zero (mul_ne_zero (hF (A - C) B) (hF A (B - D))) (hF C D)
  have hDen3 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hF (A - C) B) (hQ (A - C) B))
    (hP (A - C) B)) (mul_ne_zero (mul_ne_zero (hF A (B - D)) (hQ A (B - D))) (hP A (B - D))))
    (mul_ne_zero (mul_ne_zero (hF C D) (hQ C D)) (hP C D))
  rw [div_eq_div_iff hDen1 hDen2, div_mul_eq_mul_div, div_eq_iff hDen3]
  have hDiv := div_mul_cancel₀ (P A B * P (A - C) (B - D)) hP345
  linear_combination (F A B * F (A - C) (B - D) * P A B * P (A - C) (B - D) *
    F (A - C) B * F A (B - D) * F C D) * hPowEq + (F A B * F (A - C) (B - D) *
    (F (A - C) B * Q (A - C) B * (F A (B - D) * Q A (B - D)) * (F C D * Q C D))) * hDiv.symm

/-- **Ljunggren--Jacobsthal congruence for rectangular Gaussian binomial coefficients**: for
every prime $p > 5$ with
$p \equiv 3 \pmod 4$, $k \ge 1$, $A \ge C \ge 1$, and $B \ge D \ge 1$,
$\mathcal{R}(p^k A, p^k B; p^k C, p^k D) \equiv
\mathcal{R}(p^{k-1} A, p^{k-1} B; p^{k-1} C, p^{k-1} D) \pmod{p^{3k}}$. -/
theorem ljunggren_congruence {p k A B C D : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hp4 : p % 4 = 3) (hk : 1 ≤ k) (hC : 1 ≤ C) (hCA : C ≤ A) (hD : 1 ≤ D) (hDB : D ≤ B) :
    QModEq (p ^ (3 * k))
      (rectBinom (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D))
      (rectBinom (p ^ (k - 1) * A) (p ^ (k - 1) * B) (p ^ (k - 1) * C) (p ^ (k - 1) * D)) := by
  have : Fact p.Prime := ⟨hp⟩; have := fact_neg_one_rat; let R := QuadraticAlgebra ℤ_[p] (-1) 0
  set Rk := rectBinom (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D)
  set Rk1 := rectBinom (p ^ (k - 1) * A) (p ^ (k - 1) * B) (p ^ (k - 1) * C) (p ^ (k - 1) * D)
  have hCAk1 : p ^ (k - 1) * C ≤ p ^ (k - 1) * A := Nat.mul_le_mul_left _ hCA
  have hDBk1 : p ^ (k - 1) * D ≤ p ^ (k - 1) * B := Nat.mul_le_mul_left _ hDB
  have hRk1_ne : Rk1 ≠ 0 := by
    dsimp only [Rk1]; rw [rectBinom_eq_rectFactorial_div hCAk1 hDBk1]
    exact div_ne_zero (mul_ne_zero (rectToRat_rectFactorial_ne_zero _ _)
      (rectToRat_rectFactorial_ne_zero _ _)) (mul_ne_zero (mul_ne_zero
      (rectToRat_rectFactorial_ne_zero _ _) (rectToRat_rectFactorial_ne_zero _ _))
      (rectToRat_rectFactorial_ne_zero _ _))
  let uP X Y := rectUnitProd (-1) 0 p k X Y
  set numF := rectToRat (uP A B) * rectToRat (uP (A - C) (B - D))
  set denF := rectToRat (uP (A - C) B) * rectToRat (uP A (B - D)) * rectToRat (uP C D)
  let numFL : R := rectToPadicInt p (uP A B) * rectToPadicInt p (uP (A - C) (B - D))
  let denFL : R :=
    rectToPadicInt p (uP (A - C) B) * rectToPadicInt p (uP A (B - D)) * rectToPadicInt p (uP C D)
  have hNumLift : toPadicI p numF = padicCoeHom p numFL := by
    simp only [numF, numFL, map_mul, padicCoeHom_rect]
  have hDenLift : toPadicI p denF = padicCoeHom p denFL := by
    simp only [denF, denFL, map_mul, padicCoeHom_rect]
  have hUnitF (X Y : ℕ) : IsUnit (rectToPadicInt p (uP X Y)) := by
    rw [show uP X Y = rectUnitProd (-1) 0 p k X Y from rfl, rectUnitProd_eq_prod_filter, map_prod]
    exact Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun xy hxy ↦ isUnit_padicInt_nat (not_dvd_sq_add_sq hp hp4 (Finset.mem_filter.mp hxy).2)
  have hDenU : IsUnit denFL := ((hUnitF _ _).mul (hUnitF _ _)).mul (hUnitF _ _)
  have hRatioLift : toPadicI p (numF / denF) = padicCoeHom p (Ring.inverse denFL * numFL) := by
    have hden0 : denF ≠ 0 := mul_ne_zero (mul_ne_zero (rectUnitProd_ne_zero _ _ _ _)
      (rectUnitProd_ne_zero _ _ _ _)) (rectUnitProd_ne_zero _ _ _ _)
    have hinv : padicCoeHom p (Ring.inverse denFL) * toPadicI p denF = 1 := by
      rw [hDenLift, ← map_mul, Ring.inverse_mul_cancel _ hDenU, map_one]
    calc toPadicI p (numF / denF) = padicCoeHom p (Ring.inverse denFL) * toPadicI p numF *
          (toPadicI p denF * toPadicI p denF⁻¹) := by
            rw [div_eq_mul_inv, ← mul_one (toPadicI p (numF * _)), ← hinv, map_mul]; ring
      _ = padicCoeHom p (Ring.inverse denFL * numFL) := by
            rw [← map_mul (toPadicI p), mul_inv_cancel₀ hden0, map_one, mul_one, hNumLift,
              ← map_mul]
  have hExp : A * B + (A - C) * (B - D) = (A - C) * B + A * (B - D) + C * D := by
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le hCA; obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le hDB
    rw [← Nat.sub_add_cancel hC, ← Nat.sub_add_cancel hD]
    simp only [Nat.add_sub_cancel_left]; ring
  set Gk := rectToRat (unitBlockProd p k)
  have hGkInt : IsModIntegral (p ^ (3 * k)) Gk := isModInt_rect _ _
  have hCR (X Y : ℕ) := completeRectangles_modEq (X := X) (Y := Y) hp hp5 hp4 hk
  have hNumMod : QModEq (p ^ (3 * k)) numF (Gk ^ (A * B + (A - C) * (B - D))) :=
    (qModEq_qa_mul (isModInt_rect _ _) (isModInt_pow hGkInt _)
      (hCR _ _) (hCR _ _)).congr rfl (by rw [pow_add])
  have hDenMod : QModEq (p ^ (3 * k)) denF (Gk ^ ((A - C) * B + A * (B - D) + C * D)) :=
    (qModEq_qa_mul (isModInt_mul (isModInt_rect _ _) (isModInt_rect _ _))
      (isModInt_pow hGkInt _) (qModEq_qa_mul (isModInt_rect _ _) (isModInt_pow hGkInt _)
      (hCR _ _) (hCR _ _)) (hCR _ _)).congr rfl (by rw [pow_add, pow_add])
  have hdvdRatio : (p : R) ^ (3 * k) ∣ Ring.inverse denFL * numFL - 1 := by
    rw [show Ring.inverse denFL * numFL - 1 = Ring.inverse denFL * (numFL - denFL) by
      rw [mul_sub, Ring.inverse_mul_cancel _ hDenU]]
    exact dvd_mul_of_dvd_right ((qModEq_ppow_iff_dvd_padicI hNumLift hDenLift).mp
      (hNumMod.trans ((hExp ▸ hDenMod).symm))) _
  refine (qModEq_mul_l
    (isModInt_pow_r (rectBinom_isModIntegral hp4 hCAk1 hDBk1)) ?_).congr
    (mul_div_cancel₀ Rk hRk1_ne) (mul_one Rk1)
  rw [show Rk / Rk1 = numF / denF from rectBinom_dilation_ratio hp hk hCA hDB]
  exact (qModEq_ppow_iff_dvd_padicI hRatioLift (map_one _).symm).mpr hdvdRatio

end LjunggrenCongruence

end Papers.arxiv_2608_00347
