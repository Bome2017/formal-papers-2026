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
# Extension to Imaginary Quadratic Orders

Formalization of Section 6.1 of Kevin Calderon's
*Ljunggren--Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*
(`arXiv:2608.00347`, `reccongruencestex.tex`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `orderUnitBlock`, `orderUnitBlockProd`, `orderRecipPowerSum`, `orderRecipPowerSumPadic`,
  `orderRecipPowerSum_isModIntegral`, `qModEq_zero_iff_dvd_orderRecip`
* `OmegaMomentsConjecture`, `OmegaLjunggrenConjecture`,
  `omegaLjunggrenConjecture_of_omegaMomentsConjecture`
* `orderDiscr_TN`, `orderOmega_sq_sub_add_eq_zero`, `orderOmega_star`, `orderNorm_TN`
* `omegaMomentsConjecture_gaussian`, `quadraticOrders_nonvacuity_witness`

## Formalization Notes

None.
-/

public section

open QuadraticAlgebra
open scoped Finset QuadraticAlgebra

namespace Papers.arxiv_2608_00347

/-! ### 1. Unit Blocks and Reciprocal Power Sums for General Quadratic Orders -/

section OrderUnitBlocks

/-- Unit block $U_{\omega, k} = \{x + y\omega : 1 \le x, y \le p^k,\ p \nmid (x, y)\}$ in
`QuadraticAlgebra ℤ a b`. -/
@[expose] def orderUnitBlock (a b : ℤ) (p k : ℕ) : Finset (QuadraticAlgebra ℤ a b) :=
  ((Finset.Icc 1 (p ^ k) ×ˢ Finset.Icc 1 (p ^ k)).filter
    (fun xy ↦ ¬ (p ∣ xy.1 ∧ p ∣ xy.2))).image (fun xy ↦ ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩)

/-- Definitional unfolding of `orderUnitBlock`. -/
theorem orderUnitBlock_def (a b : ℤ) (p k : ℕ) : orderUnitBlock a b p k =
    ((Finset.Icc 1 (p ^ k) ×ˢ Finset.Icc 1 (p ^ k)).filter
      (fun xy ↦ ¬ (p ∣ xy.1 ∧ p ∣ xy.2))).image (fun xy ↦ ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩) := rfl
/-- Membership characterization for `orderUnitBlock a b p k`. -/
theorem mem_orderUnitBlock_iff {a b : ℤ} {p k : ℕ} {z : QuadraticAlgebra ℤ a b} :
    z ∈ orderUnitBlock a b p k ↔ ∃ x ∈ Finset.Icc 1 (p ^ k), ∃ y ∈ Finset.Icc 1 (p ^ k),
      ¬ (p ∣ x ∧ p ∣ y) ∧ z = ⟨(x : ℤ), (y : ℤ)⟩ := by
  rw [orderUnitBlock_def, Finset.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩; simp only [Finset.mem_filter, Finset.mem_product] at hxy
    exact ⟨x, hxy.1.1, y, hxy.1.2, hxy.2, rfl⟩
  · rintro ⟨x, hx, y, hy, hnd, rfl⟩
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hnd⟩, rfl⟩
/-- Specialization of `orderUnitBlock` to the Gaussian order `a = -1, b = 0`. -/
theorem orderUnitBlock_neg_one_zero (p k : ℕ) : orderUnitBlock (-1) 0 p k = unitBlock p k := rfl

/-- Unit-block product $\prod_{z \in U_{\omega, k}} z$ in `QuadraticAlgebra ℤ a b`. -/
@[expose] def orderUnitBlockProd (a b : ℤ) (p k : ℕ) : QuadraticAlgebra ℤ a b :=
  ∏ z ∈ orderUnitBlock a b p k, z
/-- Definitional unfolding of `orderUnitBlockProd`. -/
theorem orderUnitBlockProd_def (a b : ℤ) (p k : ℕ) :
    orderUnitBlockProd a b p k = ∏ z ∈ orderUnitBlock a b p k, z := rfl

/-- Reciprocal power sum $H_{r, \omega}(k) = \sum_{z \in U_{\omega, k}} z^{-r}$ in
`QuadraticAlgebra ℚ a b`. -/
@[expose] def orderRecipPowerSum (a b : ℤ) (p k r : ℕ) : QuadraticAlgebra ℚ a b :=
  ∑ z ∈ orderUnitBlock a b p k, (mapRingHom (Int.castRingHom ℚ) a b z)⁻¹ ^ r
/-- Definitional unfolding of `orderRecipPowerSum`. -/
theorem orderRecipPowerSum_def (a b : ℤ) (p k r : ℕ) :
    orderRecipPowerSum a b p k r =
      ∑ z ∈ orderUnitBlock a b p k, (mapRingHom (Int.castRingHom ℚ) a b z)⁻¹ ^ r := rfl
/-- Specialization of `orderRecipPowerSum` to the Gaussian order `a = -1, b = 0`. -/
theorem orderRecipPowerSum_neg_one_zero (p k r : ℕ) :
    orderRecipPowerSum (-1) 0 p k r = recipPowerSum p k r := by
  rw [orderRecipPowerSum_def, recipPowerSum_def, orderUnitBlock_neg_one_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- $p$-adic reciprocal power sum $H_{r, \omega}(k)$ in `QuadraticAlgebra ℤ_[p] a b`. -/
@[expose] noncomputable def orderRecipPowerSumPadic (a b : ℤ) (p k r : ℕ) [Fact p.Prime] :
    QuadraticAlgebra ℤ_[p] a b :=
  ∑ z ∈ orderUnitBlock a b p k, Ring.inverse (mapRingHom (Int.castRingHom ℤ_[p]) a b z) ^ r
/-- Definitional unfolding of `orderRecipPowerSumPadic`. -/
theorem orderRecipPowerSumPadic_def (a b : ℤ) (p k r : ℕ) [Fact p.Prime] :
    orderRecipPowerSumPadic a b p k r =
      ∑ z ∈ orderUnitBlock a b p k,
        Ring.inverse (mapRingHom (Int.castRingHom ℤ_[p]) a b z) ^ r := rfl

private def orderToRat (a b : ℤ) : QuadraticAlgebra ℤ a b →+* QuadraticAlgebra ℚ a b :=
  ⟨⟨⟨fun z ↦ ⟨(z.re : ℚ), (z.im : ℚ)⟩, by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩,
    by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩
private noncomputable def orderToPadicInt (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    QuadraticAlgebra ℤ a b →+* QuadraticAlgebra ℤ_[p] a b :=
  ⟨⟨⟨fun z ↦ ⟨(z.re : ℤ_[p]), (z.im : ℤ_[p])⟩, by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩,
    by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩
private noncomputable def orderPadicIntToPadic (p : ℕ) [Fact p.Prime] (a b : ℤ) :
    QuadraticAlgebra ℤ_[p] a b →+* QuadraticAlgebra ℚ_[p] a b :=
  ⟨⟨⟨fun z ↦ ⟨(z.re : ℚ_[p]), (z.im : ℚ_[p])⟩, by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩,
    by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩

private lemma fact_not_isSquare_rat {a b : ℤ} (hd : discr a b < 0) :
    Fact (¬ IsSquare (discr (a : ℚ) (b : ℚ))) :=
  ⟨fun ⟨r, hr⟩ ↦ by
    rw [discr_intCast] at hr; have hlt : ((discr a b : ℤ) : ℚ) < 0 := Int.cast_lt_zero.mpr hd
    nlinarith [sq_nonneg r]⟩

private lemma isUnit_padicInt_mk_nat {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) {x y : ℕ} (hnd : ¬ (p ∣ x ∧ p ∣ y)) :
    IsUnit (orderToPadicInt p a b ⟨(x : ℤ), (y : ℤ)⟩) := by
  rw [isUnit_padicInt_iff hleg]; rintro ⟨hdx, hdy⟩
  refine hnd ⟨Int.natCast_dvd_natCast.mp (by simpa [orderToPadicInt] using
      (PadicInt.pow_p_dvd_int_iff (p := p) 1 (x : ℤ)).mp (by simpa [orderToPadicInt] using hdx)),
    Int.natCast_dvd_natCast.mp (by simpa [orderToPadicInt] using
      (PadicInt.pow_p_dvd_int_iff (p := p) 1 (y : ℤ)).mp (by simpa [orderToPadicInt] using hdy))⟩

/-- Every element of `orderUnitBlock a b p k` maps to a unit in `QuadraticAlgebra ℤ_[p] a b` when
`legendreSym p (discr a b) = -1`. -/
theorem isUnit_padicInt_orderUnitBlock {a b : ℤ} {p k : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) {z : QuadraticAlgebra ℤ a b}
    (hz : z ∈ orderUnitBlock a b p k) :
    IsUnit (mapRingHom (Int.castRingHom ℤ_[p]) a b z) := by
  obtain ⟨_, _, _, _, hnd, rfl⟩ :=
    mem_orderUnitBlock_iff.mp hz; exact isUnit_padicInt_mk_nat hleg hnd

private lemma toPadic_orderToRat (a b : ℤ) (p : ℕ) [Fact p.Prime] (z : QuadraticAlgebra ℤ a b) :
    toPadic p a b (orderToRat a b z) = orderPadicIntToPadic p a b (orderToPadicInt p a b z) :=
  QuadraticAlgebra.ext rfl rfl
private lemma toPadic_inv_orderToRat {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hd : discr a b < 0) (hleg : legendreSym p (discr a b) = -1)
    {z : QuadraticAlgebra ℤ a b} (hu : IsUnit (orderToPadicInt p a b z)) :
    toPadic p a b (orderToRat a b z)⁻¹ =
      orderPadicIntToPadic p a b (Ring.inverse (orderToPadicInt p a b z)) := by
  have := fact_not_isSquare_rat hd; have : NeZero (2 : ℚ_[p]) := ⟨two_ne_zero⟩
  have : Fact (¬ IsSquare (discr (a : ℚ_[p]) (b : ℚ_[p]))) := ⟨not_isSquare_discr_padic hleg⟩
  rw [map_inv₀]; refine inv_eq_of_mul_eq_one_right ?_
  rw [toPadic_orderToRat, ← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
private lemma toPadic_orderRecipPowerSum {a b : ℤ} {p k r : ℕ} [Fact p.Prime]
    (hd : discr a b < 0) (hleg : legendreSym p (discr a b) = -1) :
    toPadic p a b (orderRecipPowerSum a b p k r) =
      orderPadicIntToPadic p a b (orderRecipPowerSumPadic a b p k r) := by
  rw [orderRecipPowerSum_def, orderRecipPowerSumPadic_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  change toPadic p a b ((orderToRat a b z)⁻¹ ^ r) =
    orderPadicIntToPadic p a b (Ring.inverse (orderToPadicInt p a b z) ^ r)
  rw [map_pow, map_pow, toPadic_inv_orderToRat hd hleg (isUnit_padicInt_orderUnitBlock hleg hz)]
private lemma qModEq_ppow_iff_dvd_of_toPadic_eq {a b : ℤ} {p m : ℕ} [Fact p.Prime]
    {x y : QuadraticAlgebra ℚ a b} {xL yL : QuadraticAlgebra ℤ_[p] a b}
    (hx : toPadic p a b x = orderPadicIntToPadic p a b xL)
    (hy : toPadic p a b y = orderPadicIntToPadic p a b yL) :
    QModEq (p ^ m) x y ↔ (p : QuadraticAlgebra ℤ_[p] a b) ^ m ∣ xL - yL := by
  have hI (z : QuadraticAlgebra ℚ a b) (zL : QuadraticAlgebra ℤ_[p] a b)
      (hz : toPadic p a b z = orderPadicIntToPadic p a b zL) :
      ∃ hzI : IsModIntegral p z, padicLift z hzI = zL :=
    ⟨(mem_range_mapRingHom_padicInt_iff z).mp ⟨zL, by rw [hz]; ext <;> rfl⟩,
      QuadraticAlgebra.ext (Subtype.ext (by simpa [orderPadicIntToPadic] using congrArg re hz))
        (Subtype.ext (by simpa [orderPadicIntToPadic] using congrArg im hz))⟩
  obtain ⟨hxI, hxEq⟩ := hI x xL hx; obtain ⟨hyI, hyEq⟩ := hI y yL hy
  rw [qModEq_prime_pow_iff_dvd_padicLift hxI hyI, hxEq, hyEq]

/-- For `discr a b < 0` and an inert prime `p`, `orderRecipPowerSum a b p k r` is $p$-integral. -/
theorem orderRecipPowerSum_isModIntegral {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hd : discr a b < 0) (hleg : legendreSym p (discr a b) = -1) (k r : ℕ) :
    IsModIntegral p (orderRecipPowerSum a b p k r) :=
  (mem_range_mapRingHom_padicInt_iff _).mp
    ⟨orderRecipPowerSumPadic a b p k r, by rw [toPadic_orderRecipPowerSum hd hleg]; ext <;> rfl⟩

/-- `QModEq (p ^ m) (orderRecipPowerSum a b p k r) 0` holds iff
`(p : QuadraticAlgebra ℤ_[p] a b) ^ m` divides `orderRecipPowerSumPadic a b p k r`. -/
theorem qModEq_zero_iff_dvd_orderRecip {a b : ℤ} {p m k r : ℕ} [Fact p.Prime]
    (hd : discr a b < 0) (hleg : legendreSym p (discr a b) = -1) :
    QModEq (p ^ m) (orderRecipPowerSum a b p k r) 0 ↔
      (p : QuadraticAlgebra ℤ_[p] a b) ^ m ∣ orderRecipPowerSumPadic a b p k r := by
  simpa only [sub_zero] using qModEq_ppow_iff_dvd_of_toPadic_eq
    (toPadic_orderRecipPowerSum hd hleg)
    ((map_zero (toPadic p a b)).trans (map_zero (orderPadicIntToPadic p a b)).symm)

end OrderUnitBlocks

/-! ### 2. Conjectures and Implication for Imaginary Quadratic Orders -/

section OrderConjectures

/-- Local reciprocal moment conjecture for an imaginary quadratic order: for every inert prime
$p > 5$ and $k \ge 1$,
$H_{1, \omega}(k) \equiv 0 \pmod{p^{2k}}$ and $H_{2, \omega}(k) \equiv 0 \pmod{p^k}$. -/
@[expose] def OmegaMomentsConjecture (a b : ℤ) (p : ℕ) : Prop :=
  ∀ [Fact p.Prime], 5 < p → discr a b < 0 → legendreSym p (discr a b) = -1 →
    ∀ k : ℕ, 1 ≤ k →
      QModEq (p ^ (2 * k)) (orderRecipPowerSum a b p k 1) 0 ∧
      QModEq (p ^ k) (orderRecipPowerSum a b p k 2) 0

/-- Definitional unfolding of `OmegaMomentsConjecture`. -/
theorem omegaMomentsConjecture_def (a b : ℤ) (p : ℕ) :
    OmegaMomentsConjecture a b p =
      (∀ [Fact p.Prime], 5 < p → discr a b < 0 → legendreSym p (discr a b) = -1 →
        ∀ k : ℕ, 1 ≤ k →
          QModEq (p ^ (2 * k)) (orderRecipPowerSum a b p k 1) 0 ∧
          QModEq (p ^ k) (orderRecipPowerSum a b p k 2) 0) := rfl

/-- Ljunggren--Jacobsthal congruence and $p$-adic convergence conjecture for an imaginary
quadratic order. -/
@[expose] def OmegaLjunggrenConjecture (a b : ℤ) (p : ℕ) : Prop :=
  ∀ [Fact p.Prime], 5 < p → discr a b < 0 → (hleg : legendreSym p (discr a b) = -1) →
    (∀ k A B C D : ℕ, 1 ≤ k → 1 ≤ C → C ≤ A → 1 ≤ D → D ≤ B →
      QModEq (p ^ (3 * k))
        (orderRectBinom a b (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D))
        (orderRectBinom a b (p ^ (k - 1) * A) (p ^ (k - 1) * B)
          (p ^ (k - 1) * C) (p ^ (k - 1) * D))) ∧
    (∀ A B C D : ℕ, 1 ≤ C → (hCA : C ≤ A) → 1 ≤ D → (hDB : D ≤ B) →
      ∃ L : QuadraticAlgebra ℤ_[p] a b,
        Filter.Tendsto
          (fun k ↦ orderRectBinomPadic a b p (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D)
            hleg (Nat.mul_le_mul_left _ hCA) (Nat.mul_le_mul_left _ hDB))
          Filter.atTop (nhds L))

/-- Definitional unfolding of `OmegaLjunggrenConjecture`. -/
theorem omegaLjunggrenConjecture_def (a b : ℤ) (p : ℕ) :
    OmegaLjunggrenConjecture a b p =
      (∀ [Fact p.Prime], 5 < p → discr a b < 0 → (hleg : legendreSym p (discr a b) = -1) →
        (∀ k A B C D : ℕ, 1 ≤ k → 1 ≤ C → C ≤ A → 1 ≤ D → D ≤ B →
          QModEq (p ^ (3 * k))
            (orderRectBinom a b (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D))
            (orderRectBinom a b (p ^ (k - 1) * A) (p ^ (k - 1) * B)
              (p ^ (k - 1) * C) (p ^ (k - 1) * D))) ∧
        (∀ A B C D : ℕ, 1 ≤ C → (hCA : C ≤ A) → 1 ≤ D → (hDB : D ≤ B) →
          ∃ L : QuadraticAlgebra ℤ_[p] a b,
            Filter.Tendsto
              (fun k ↦ orderRectBinomPadic a b p (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D)
                hleg (Nat.mul_le_mul_left _ hCA) (Nat.mul_le_mul_left _ hDB))
              Filter.atTop (nhds L))) := rfl

private lemma injOn_mk_int_order (a b : ℤ) (s : Set (ℕ × ℕ)) :
    Set.InjOn (fun nm : ℕ × ℕ ↦ (⟨(nm.1 : ℤ), (nm.2 : ℤ)⟩ : QuadraticAlgebra ℤ a b)) s :=
  fun _ _ _ _ h ↦ Prod.ext (Int.ofNat.inj (congrArg re h)) (Int.ofNat.inj (congrArg im h))
private lemma natCast_pow_qa_order (a b : ℤ) (p k : ℕ) :
    (p : QuadraticAlgebra ℤ a b) ^ k = ⟨(p : ℤ) ^ k, 0⟩ := by
  rw [show (p : QuadraticAlgebra ℤ a b) ^ k = algebraMap ℤ _ ((p : ℤ) ^ k) by
    rw [map_pow, map_natCast]]; rfl
private lemma isModInt_orderInt (a b : ℤ) (M : ℕ) (z : QuadraticAlgebra ℤ a b) :
    IsModIntegral M (orderToRat a b z) :=
  ⟨Rat.isModIntegral_intCast M _, Rat.isModIntegral_intCast M _⟩
private lemma isModInt_order_pow_r {a b : ℤ} {p r : ℕ} {x : QuadraticAlgebra ℚ a b}
    (hx : IsModIntegral p x) : IsModIntegral (p ^ r) x := by
  rcases eq_or_ne r 0 with rfl | _
  · rw [pow_zero, isModIntegral_iff]; simp [Rat.isModIntegral_iff]
  · exact ⟨hx.1.pow_right r, hx.2.pow_right r⟩

private lemma orderBlockTranslation_modEq {a b : ℤ} {p k : ℕ} [Fact p.Prime]
    (hp5 : 5 < p) (hd : discr a b < 0) (hleg : legendreSym p (discr a b) = -1)
    (hH1 : QModEq (p ^ (2 * k)) (orderRecipPowerSum a b p k 1) 0)
    (hH2 : QModEq (p ^ k) (orderRecipPowerSum a b p k 2) 0) (t : QuadraticAlgebra ℤ a b) :
    QModEq (p ^ (3 * k))
      (orderToRat a b (∏ z ∈ orderUnitBlock a b p k, (z + (p : QuadraticAlgebra ℤ a b) ^ k * t)))
      (orderToRat a b (orderUnitBlockProd a b p k)) := by
  let R := QuadraticAlgebra ℤ_[p] a b; let ψ := orderToPadicInt p a b
  let _ : Invertible (2 : R) := (by
    rw [show (2 : R) = algebraMap ℤ_[p] R (2 : ℤ_[p]) by rw [map_ofNat]]
    exact (PadicInt.isUnit_two (by omega)).map _ : IsUnit (2 : R)).invertible
  let aL : QuadraticAlgebra ℤ a b → R := fun z ↦ Ring.inverse (ψ z); let tL : R := ψ t
  obtain ⟨wL, hwL⟩ := Finset.exists_prod_one_add_pow_mul_sub_eq
    (p : R) k tL (orderUnitBlock a b p k) aL
  have hL_lift : toPadic p a b (orderToRat a b
      (∏ z ∈ orderUnitBlock a b p k, (z + (p : QuadraticAlgebra ℤ a b) ^ k * t))) =
      orderPadicIntToPadic p a b (∏ z ∈ orderUnitBlock a b p k, (ψ z + (p : R) ^ k * tL)) := by
    rw [toPadic_orderToRat]; congr 1
    simp only [map_prod, map_add, map_mul, map_pow, map_natCast, ψ, tL]
  have hG_lift : toPadic p a b (orderToRat a b (orderUnitBlockProd a b p k)) =
      orderPadicIntToPadic p a b (∏ z ∈ orderUnitBlock a b p k, ψ z) := by
    rw [toPadic_orderToRat, orderUnitBlockProd_def, map_prod]
  rw [qModEq_ppow_iff_dvd_of_toPadic_eq hL_lift hG_lift,
    show ∏ z ∈ orderUnitBlock a b p k, (ψ z + (p : R) ^ k * tL) =
      (∏ z ∈ orderUnitBlock a b p k, ψ z) *
        ∏ z ∈ orderUnitBlock a b p k, (1 + (p : R) ^ k * tL * aL z) by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun z hz ↦ ?_
      have hzu : IsUnit (ψ z) := isUnit_padicInt_orderUnitBlock hleg hz
      rw [show ψ z * (1 + (p : R) ^ k * tL * aL z) = ψ z + (p : R) ^ k * tL * (ψ z * aL z) by
        ring, Ring.mul_inverse_cancel _ hzu, mul_one], ← mul_sub_one]
  refine dvd_mul_of_dvd_right ?_ _
  set S₁ := ∑ z ∈ orderUnitBlock a b p k, aL z; set S₂ := ∑ z ∈ orderUnitBlock a b p k, aL z ^ 2
  obtain ⟨c₁, hc₁⟩ : (p : R) ^ (2 * k) ∣ S₁ := by
    rw [show S₁ = orderRecipPowerSumPadic a b p k 1 from
      Finset.sum_congr rfl fun _ _ ↦ by dsimp only [aL, ψ]; rw [pow_one]; rfl]
    exact (qModEq_zero_iff_dvd_orderRecip hd hleg).mp hH1
  obtain ⟨c₂, hc₂⟩ : (p : R) ^ k ∣ S₂ := by
    rw [show S₂ = orderRecipPowerSumPadic a b p k 2 from Finset.sum_congr rfl fun _ _ ↦ rfl]
    exact (qModEq_zero_iff_dvd_orderRecip hd hleg).mp hH2
  rw [show (∏ z ∈ orderUnitBlock a b p k, (1 + (p : R) ^ k * tL * aL z)) - 1 = (p : R) ^ (3 * k) *
      wL + ((p : R) ^ k * tL * S₁ + ⅟2 * (p : R) ^ (2 * k) * tL ^ 2 * (S₁ ^ 2 - S₂)) by
    linear_combination hwL, hc₁, hc₂]
  have hp3k : (p : R) ^ (3 * k) = (p : R) ^ k * (p : R) ^ (2 * k) := by
    rw [← pow_add, show k + 2 * k = 3 * k by omega]
  have hp6k : (p : R) ^ (2 * k) * ((p : R) ^ (2 * k)) ^ 2 = (p : R) ^ (3 * k) * (p : R) ^ (3 * k) :=
    by rw [← pow_mul, ← pow_add, ← pow_add, show 2 * k + 2 * k * 2 = 3 * k + 3 * k by omega]
  refine ⟨wL + tL * c₁ + ⅟2 * tL ^ 2 * ((p : R) ^ (3 * k) * c₁ ^ 2 - c₂), ?_⟩
  linear_combination (-(tL * c₁ - ⅟2 * tL ^ 2 * c₂)) * hp3k - (⅟2 * tL ^ 2 * c₁ ^ 2) * hp6k

private lemma orderCompleteRectangles_modEq {a b : ℤ} {p k X Y : ℕ} [Fact p.Prime]
    (hp5 : 5 < p) (hd : discr a b < 0) (hleg : legendreSym p (discr a b) = -1) (hk : 1 ≤ k)
    (hH1 : QModEq (p ^ (2 * k)) (orderRecipPowerSum a b p k 1) 0)
    (hH2 : QModEq (p ^ k) (orderRecipPowerSum a b p k 2) 0) :
    QModEq (p ^ (3 * k)) (orderToRat a b (rectUnitProd a b p k X Y))
      (orderToRat a b (orderUnitBlockProd a b p k) ^ (X * Y)) := by
  have hpdvd : p ∣ p ^ k := dvd_pow_self p (by omega); let φ := orderToRat a b
  have hEq : φ (rectUnitProd a b p k X Y) = ∏ r ∈ Finset.range X, ∏ s ∈ Finset.range Y,
      φ (∏ z ∈ orderUnitBlock a b p k,
        (z + (p : QuadraticAlgebra ℤ a b) ^ k * ⟨(r : ℤ), (s : ℤ)⟩)) := by
    rw [show rectUnitProd a b p k X Y = ∏ r ∈ Finset.range X, ∏ s ∈ Finset.range Y,
        ∏ z ∈ orderUnitBlock a b p k,
          (z + (p : QuadraticAlgebra ℤ a b) ^ k * ⟨(r : ℤ), (s : ℤ)⟩) by
      rw [rectUnitProd_eq_prod_filter, Finset.prod_filter, Finset.prod_product,
        prod_Icc_mul_eq_prod_range]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Finset.prod_comm, prod_Icc_mul_eq_prod_range]; refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [Finset.prod_comm, orderUnitBlock_def, Finset.prod_image (injOn_mk_int_order a b _),
        Finset.prod_filter, Finset.prod_product]
      refine Finset.prod_congr rfl fun x₀ _ ↦ Finset.prod_congr rfl fun y₀ _ ↦ ?_
      simp only [not_congr (and_congr (Nat.dvd_add_right (dvd_mul_of_dvd_right hpdvd r))
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hpdvd s)))]
      by_cases hnd : p ∣ x₀ ∧ p ∣ y₀
      · simp [hnd]
      · simp only [hnd, not_false_eq_true, ↓reduceIte]; rw [natCast_pow_qa_order]
        exact QuadraticAlgebra.ext (by dsimp; ring) (by dsimp; ring)]
    simp only [map_prod]
  rw [hEq]
  have ha : Rat.IsModIntegral (p ^ (3 * k)) (a : ℚ) := Rat.isModIntegral_intCast _ a
  have hb : Rat.IsModIntegral (p ^ (3 * k)) (b : ℚ) := Rat.isModIntegral_intCast _ b
  refine (QModEq.prod ha hb (Finset.range X) (fun _ _ ↦ Finset.prod_induction _
      (fun x ↦ IsModIntegral (p ^ (3 * k)) x) (fun _ _ hx hy ↦ hx.mul ha hb hy)
      (isModIntegral_one _) fun _ _ ↦ isModInt_orderInt a b _ _) fun r _ ↦
    QModEq.prod ha hb (Finset.range Y) (fun _ _ ↦ isModInt_orderInt a b _ _) fun s _ ↦
      orderBlockTranslation_modEq hp5 hd hleg hH1 hH2 ⟨(r : ℤ), (s : ℤ)⟩).congr rfl ?_
  rw [show (∏ _r ∈ Finset.range X, ∏ _s ∈ Finset.range Y, φ (orderUnitBlockProd a b p k)) =
      (φ (orderUnitBlockProd a b p k) ^ Y) ^ X by simp_rw [Finset.prod_const, Finset.card_range],
    ← pow_mul, mul_comm]

private lemma orderRectFactorial_dilation {a b : ℤ} {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (X Y : ℕ) :
    orderToRat a b (orderRectFactorial a b (p ^ k * X) (p ^ k * Y)) =
      orderToRat a b (rectUnitProd a b p k X Y) *
        (p : QuadraticAlgebra ℚ a b) ^ (p ^ (2 * (k - 1)) * (X * Y)) *
        orderToRat a b (orderRectFactorial a b (p ^ (k - 1) * X) (p ^ (k - 1) * Y)) := by
  have hp0 : 0 < p := hp.pos
  have hpk_eq : p ^ k = p * p ^ (k - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [show orderRectFactorial a b (p ^ k * X) (p ^ k * Y) = rectUnitProd a b p k X Y *
      ∏ xy ∈ Finset.Icc 1 (p ^ (k - 1) * X) ×ˢ Finset.Icc 1 (p ^ (k - 1) * Y),
        ((p : QuadraticAlgebra ℤ a b) * ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩) by
    rw [orderRectFactorial_def, ← Finset.prod_product',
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
      (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : QuadraticAlgebra ℤ a b) =
      orderRectFactorial a b (p ^ (k - 1) * X) (p ^ (k - 1) * Y) by
      rw [orderRectFactorial_def, ← Finset.prod_product'], map_natCast, mul_assoc]

private lemma orderRectUnitProd_ne_zero {a b : ℤ} (hd : discr a b < 0) (p k X Y : ℕ) :
    orderToRat a b (rectUnitProd a b p k X Y) ≠ 0 := by
  have := fact_not_isSquare_rat hd; rw [rectUnitProd_eq_prod_filter, map_prod,
    Finset.prod_ne_zero_iff]
  intro xy hxy h0
  have hx1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1).1
  exact (by omega : xy.1 ≠ 0) (by simpa [orderToRat] using congrArg re h0)

private lemma orderRectBinom_dilation_ratio {a b : ℤ} {p k A B C D : ℕ}
    (hp : p.Prime) (hd : discr a b < 0) (hk : 1 ≤ k) (hCA : C ≤ A) (hDB : D ≤ B) :
    orderRectBinom a b (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D) /
      orderRectBinom a b (p ^ (k - 1) * A) (p ^ (k - 1) * B) (p ^ (k - 1) * C) (p ^ (k - 1) * D) =
      (orderToRat a b (rectUnitProd a b p k A B) *
        orderToRat a b (rectUnitProd a b p k (A - C) (B - D))) /
      (orderToRat a b (rectUnitProd a b p k (A - C) B) *
        orderToRat a b (rectUnitProd a b p k A (B - D)) *
        orderToRat a b (rectUnitProd a b p k C D)) := by
  have := fact_not_isSquare_rat hd
  have hφ (z : QuadraticAlgebra ℤ a b) :
      (mapRingHom (Int.castRingHom ℚ) a b z : QuadraticAlgebra ℚ a b) = orderToRat a b z := rfl
  rw [orderRectBinom_eq_rectFactorial_div hd (Nat.mul_le_mul_left _ hCA)
      (Nat.mul_le_mul_left _ hDB),
    orderRectBinom_eq_rectFactorial_div hd (Nat.mul_le_mul_left _ hCA)
      (Nat.mul_le_mul_left _ hDB)]
  simp only [hφ, ← Nat.mul_sub_left_distrib, orderRectFactorial_dilation hp hk]
  have hpQ : (p : QuadraticAlgebra ℚ a b) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let F (X Y : ℕ) := orderToRat a b (rectUnitProd a b p k X Y)
  let P (X Y : ℕ) := orderToRat a b (orderRectFactorial a b (p ^ (k - 1) * X) (p ^ (k - 1) * Y))
  let Q (X Y : ℕ) : QuadraticAlgebra ℚ a b :=
    (p : QuadraticAlgebra ℚ a b) ^ (p ^ (2 * (k - 1)) * (X * Y))
  have hF := fun X Y ↦ orderRectUnitProd_ne_zero hd p k X Y
  have hP (X Y : ℕ) : P X Y ≠ 0 := mapRingHom_orderRectFactorial_ne_zero hd _ _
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

private lemma orderLjunggren_step {a b : ℤ} {p k A B C D : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 < p) (hd : discr a b < 0) (hleg : legendreSym p (discr a b) = -1)
    (hk : 1 ≤ k) (hC : 1 ≤ C) (hCA : C ≤ A) (hD : 1 ≤ D) (hDB : D ≤ B)
    (hH1 : QModEq (p ^ (2 * k)) (orderRecipPowerSum a b p k 1) 0)
    (hH2 : QModEq (p ^ k) (orderRecipPowerSum a b p k 2) 0) :
    QModEq (p ^ (3 * k))
      (orderRectBinom a b (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D))
      (orderRectBinom a b (p ^ (k - 1) * A) (p ^ (k - 1) * B)
        (p ^ (k - 1) * C) (p ^ (k - 1) * D)) := by
  have := fact_not_isSquare_rat hd; have : NeZero (2 : ℚ_[p]) := ⟨two_ne_zero⟩
  have : Fact (¬ IsSquare (discr (a : ℚ_[p]) (b : ℚ_[p]))) := ⟨not_isSquare_discr_padic hleg⟩
  let R := QuadraticAlgebra ℤ_[p] a b
  let φ := orderToRat a b; let ψ := orderToPadicInt p a b; let ι := orderPadicIntToPadic p a b
  set Rk := orderRectBinom a b (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D)
  set Rk1 := orderRectBinom a b (p ^ (k - 1) * A) (p ^ (k - 1) * B)
    (p ^ (k - 1) * C) (p ^ (k - 1) * D)
  have hCAk1 : p ^ (k - 1) * C ≤ p ^ (k - 1) * A := Nat.mul_le_mul_left _ hCA
  have hDBk1 : p ^ (k - 1) * D ≤ p ^ (k - 1) * B := Nat.mul_le_mul_left _ hDB
  have hRk1_ne : Rk1 ≠ 0 := by
    dsimp only [Rk1]; rw [orderRectBinom_eq_rectFactorial_div hd hCAk1 hDBk1]
    exact div_ne_zero (mul_ne_zero (mapRingHom_orderRectFactorial_ne_zero hd _ _)
      (mapRingHom_orderRectFactorial_ne_zero hd _ _)) (mul_ne_zero (mul_ne_zero
      (mapRingHom_orderRectFactorial_ne_zero hd _ _)
      (mapRingHom_orderRectFactorial_ne_zero hd _ _))
      (mapRingHom_orderRectFactorial_ne_zero hd _ _))
  let uP X Y := rectUnitProd a b p k X Y
  set numF := φ (uP A B) * φ (uP (A - C) (B - D))
  set denF := φ (uP (A - C) B) * φ (uP A (B - D)) * φ (uP C D)
  let numFL : R := ψ (uP A B) * ψ (uP (A - C) (B - D))
  let denFL : R := ψ (uP (A - C) B) * ψ (uP A (B - D)) * ψ (uP C D)
  have hNumLift : toPadic p a b numF = ι numFL := by simp only [numF, numFL, map_mul, φ, ψ, ι,
    toPadic_orderToRat]
  have hDenLift : toPadic p a b denF = ι denFL := by simp only [denF, denFL, map_mul, φ, ψ, ι,
    toPadic_orderToRat]
  have hUnitF (X Y : ℕ) : IsUnit (ψ (uP X Y)) := by
    rw [show uP X Y = rectUnitProd a b p k X Y from rfl, rectUnitProd_eq_prod_filter, map_prod]
    exact Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ hx hy ↦ hx.mul hy) isUnit_one
      fun xy hxy ↦ isUnit_padicInt_mk_nat hleg (Finset.mem_filter.mp hxy).2
  have hDenU : IsUnit denFL := ((hUnitF _ _).mul (hUnitF _ _)).mul (hUnitF _ _)
  have hRatioLift : toPadic p a b (numF / denF) = ι (Ring.inverse denFL * numFL) := by
    have hden0 : denF ≠ 0 := mul_ne_zero (mul_ne_zero (orderRectUnitProd_ne_zero hd _ _ _ _)
      (orderRectUnitProd_ne_zero hd _ _ _ _)) (orderRectUnitProd_ne_zero hd _ _ _ _)
    have hinv : ι (Ring.inverse denFL) * toPadic p a b denF = 1 := by
      rw [hDenLift, ← map_mul, Ring.inverse_mul_cancel _ hDenU, map_one]
    calc toPadic p a b (numF / denF) = ι (Ring.inverse denFL) * toPadic p a b numF *
          (toPadic p a b denF * toPadic p a b denF⁻¹) := by
            rw [div_eq_mul_inv, ← mul_one (toPadic p a b (numF * _)), ← hinv, map_mul]; ring
      _ = ι (Ring.inverse denFL * numFL) := by
            rw [← map_mul (toPadic p a b), mul_inv_cancel₀ hden0, map_one, mul_one, hNumLift,
              ← map_mul]
  have hExp : A * B + (A - C) * (B - D) = (A - C) * B + A * (B - D) + C * D := by
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le hCA; obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le hDB
    rw [← Nat.sub_add_cancel hC, ← Nat.sub_add_cancel hD]; simp only [Nat.add_sub_cancel_left]; ring
  set Gk := φ (orderUnitBlockProd a b p k)
  have ha : Rat.IsModIntegral (p ^ (3 * k)) (a : ℚ) := Rat.isModIntegral_intCast _ a
  have hb : Rat.IsModIntegral (p ^ (3 * k)) (b : ℚ) := Rat.isModIntegral_intCast _ b
  have hGkInt : IsModIntegral (p ^ (3 * k)) Gk := isModInt_orderInt a b _ _
  have hCR (X Y : ℕ) := orderCompleteRectangles_modEq (X := X) (Y := Y) hp5 hd hleg hk hH1 hH2
  have hNumMod : QModEq (p ^ (3 * k)) numF (Gk ^ (A * B + (A - C) * (B - D))) :=
    ((hCR _ _).mul ha hb (isModInt_orderInt a b _ _) (hGkInt.pow ha hb _) (hCR _ _)).congr rfl
      (by rw [pow_add])
  have hDenMod : QModEq (p ^ (3 * k)) denF (Gk ^ ((A - C) * B + A * (B - D) + C * D)) :=
    (((hCR _ _).mul ha hb (isModInt_orderInt a b _ _) (hGkInt.pow ha hb _) (hCR _ _)).mul ha hb
      ((isModInt_orderInt a b _ _).mul ha hb (isModInt_orderInt a b _ _))
      (hGkInt.pow ha hb _) (hCR _ _)).congr rfl (by rw [pow_add, pow_add])
  have hdvdRatio : (p : R) ^ (3 * k) ∣ Ring.inverse denFL * numFL - 1 := by
    rw [show Ring.inverse denFL * numFL - 1 = Ring.inverse denFL * (numFL - denFL) by
      rw [mul_sub, Ring.inverse_mul_cancel _ hDenU]]
    exact dvd_mul_of_dvd_right ((qModEq_ppow_iff_dvd_of_toPadic_eq hNumLift hDenLift).mp
      (hNumMod.trans ((hExp ▸ hDenMod).symm))) _
  refine (QModEq.mul_left ha hb
    (isModInt_order_pow_r (orderRectBinom_isModIntegral hleg hCAk1 hDBk1)) ?_).congr
    (mul_div_cancel₀ Rk hRk1_ne) (mul_one Rk1)
  rw [show Rk / Rk1 = numF / denF from orderRectBinom_dilation_ratio hp.out hd hk hCA hDB]
  exact (qModEq_ppow_iff_dvd_of_toPadic_eq hRatioLift
    ((map_one (toPadic p a b)).trans (map_one ι).symm)).mpr hdvdRatio

/-- Conditional implication `\label{conj:omega-moments}` $\Rightarrow$
`\label{conj:omega-ljunggren}`: the reciprocal moment bounds for an imaginary quadratic order
imply both the $p^{3k}$-congruence and $p$-adic convergence of the dilated rectangular binomial
coefficients. -/
theorem omegaLjunggrenConjecture_of_omegaMomentsConjecture {a b : ℤ} {p : ℕ}
    (hmom : OmegaMomentsConjecture a b p) : OmegaLjunggrenConjecture a b p := by
  intro hp hp5 hd hleg
  have hCong : ∀ k A B C D : ℕ, 1 ≤ k → 1 ≤ C → C ≤ A → 1 ≤ D → D ≤ B →
      QModEq (p ^ (3 * k))
        (orderRectBinom a b (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D))
        (orderRectBinom a b (p ^ (k - 1) * A) (p ^ (k - 1) * B)
          (p ^ (k - 1) * C) (p ^ (k - 1) * D)) := fun k A B C D hk hC hCA hD hDB ↦ by
    obtain ⟨hH1, hH2⟩ := hmom hp5 hd hleg k hk
    exact orderLjunggren_step hp5 hd hleg hk hC hCA hD hDB hH1 hH2
  refine ⟨hCong, fun A B C D hC hCA hD hDB ↦ exists_tendsto_of_pow_p_dvd_sub
    (f := fun k ↦ 3 * (k + 1)) (Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun n hn ↦ by omega⟩)
    fun k ↦ (qModEq_prime_pow_iff_dvd_padicLift
      (orderRectBinom_isModIntegral hleg (Nat.mul_le_mul_left _ hCA) (Nat.mul_le_mul_left _ hDB))
      (orderRectBinom_isModIntegral hleg (Nat.mul_le_mul_left _ hCA)
        (Nat.mul_le_mul_left _ hDB))).mp (hCong (k + 1) A B C D (by omega) hC hCA hD hDB)⟩

end OrderConjectures

/-! ### 3. $(T, N)$-Coordinate Bridges and Gaussian Specialization Witness -/

section CoordinateBridgesAndWitness

/-- Discriminant in $(T, N)$-coordinates:
$\Delta = T^2 - 4N$ for $a = -N, b = T$. -/
theorem orderDiscr_TN (T N : ℤ) : discr (-N) T = T ^ 2 - 4 * N := by rw [discr_def]; ring
/-- Minimal polynomial in $(T, N)$-coordinates:
$\omega^2 - T\omega + N = 0$ in `QuadraticAlgebra ℤ (-N) T`. -/
theorem orderOmega_sq_sub_add_eq_zero (T N : ℤ) :
    (ω : QuadraticAlgebra ℤ (-N) T) ^ 2 - (T : QuadraticAlgebra ℤ (-N) T) * ω +
      (N : QuadraticAlgebra ℤ (-N) T) = 0 := by ext <;> simp [sq]
/-- Conjugation of $\omega$ in $(T, N)$-coordinates: $\overline{\omega} = T - \omega$. -/
theorem orderOmega_star (T N : ℤ) :
    star (ω : QuadraticAlgebra ℤ (-N) T) = (T : QuadraticAlgebra ℤ (-N) T) - ω := by ext <;> simp
/-- Norm form in $(T, N)$-coordinates: $N(x + y\omega) = x^2 + T x y + N y^2$. -/
theorem orderNorm_TN (T N x y : ℤ) :
    QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticAlgebra ℤ (-N) T) = x ^ 2 + T * x * y + N * y ^ 2 := by
  rw [norm_def]; ring

/-- Unconditional Gaussian specialization of `OmegaMomentsConjecture` (`a = -1, b = 0`), derived
from `powerSums_modEq`. -/
theorem omegaMomentsConjecture_gaussian (p : ℕ) : OmegaMomentsConjecture (-1) 0 p := by
  intro hp hp5 _ hleg k hk
  have hp4 : p % 4 = 3 := by
    have hp2 : p ≠ 2 := by omega
    have h2z : ((2 : ℤ) : ZMod p) ≠ 0 := fun h0 ↦ by
      have hle : p ≤ 2 := by
        exact_mod_cast Int.le_of_dvd (by norm_num) ((ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h0)
      omega
    have hχ : ZMod.χ₄ p = -1 := by
      rw [discr_def, show (0 : ℤ) ^ 2 + 4 * (-1) = (-1) * 2 ^ 2 by norm_num, legendreSym.mul,
        legendreSym.at_neg_one hp2, legendreSym.sq_one' p h2z, mul_one] at hleg; exact hleg
    have hodd : p % 2 = 1 := (hp.out.eq_two_or_odd).resolve_left hp2
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
    · rw [ZMod.χ₄_nat_one_mod_four h1] at hχ; norm_num at hχ
    · exact h3
  have hps := powerSums_modEq hp.out hp5 hp4 hk
  rw [orderRecipPowerSum_neg_one_zero, orderRecipPowerSum_neg_one_zero]; exact hps

local instance instFactPrimeSevenQuadraticOrders : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Unconditional concrete non-vacuity witness for `OmegaMomentsConjecture` and
`OmegaLjunggrenConjecture` at the Gaussian order `(-1, 0)` and inert prime $p = 7$. -/
theorem quadraticOrders_nonvacuity_witness :
    OmegaMomentsConjecture (-1) 0 7 ∧ OmegaLjunggrenConjecture (-1) 0 7 ∧
      discr (-1 : ℤ) 0 = -4 ∧ legendreSym 7 (discr (-1 : ℤ) 0) = -1 :=
  ⟨omegaMomentsConjecture_gaussian 7,
    omegaLjunggrenConjecture_of_omegaMomentsConjecture (omegaMomentsConjecture_gaussian 7),
    by rw [discr_def]; decide, legendreSym_neg_four_of_mod_four_eq_three (p := 7) (by decide)⟩

end CoordinateBridgesAndWitness

end Papers.arxiv_2608_00347
