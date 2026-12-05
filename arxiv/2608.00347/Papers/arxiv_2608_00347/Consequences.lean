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

public import Papers.arxiv_2608_00347.Bailey
public import Papers.arxiv_2608_00347.GammaRepresentations
public import Papers.arxiv_2608_00347.Ljunggren

import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime Characterization, $p$-adic Stabilization, and Joint Non-Vacuity

Formalization of Section 6 (`\label{sec:consequences}`, lines 946--979) of Kevin Calderon's
*Ljunggren--Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*
(`arXiv:2608.00347`, `reccongruencestex.tex`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_00347.ljunggren_k1_iff_prime_gt_five_and_mod_four_eq_three`
  (Section 6 Proposition: universal $k = 1$ congruence modulo $p^3$ holds iff $p > 5$ and
  $p \equiv 3 \pmod 4$)
* `Papers.arxiv_2608_00347.ljunggren_padic_cauchySeq_and_tendsto` (`\label{cor:padic-limit}`:
  Cauchy property and convergence in `QuadraticAlgebra ℤ_[p] (-1) 0`)
* `Papers.arxiv_2608_00347.main_theorems_nonvacuity_witness` (joint non-vacuity witness at
  $p = 7$)

## Formalization Notes

None.
-/

public section

open QuadraticAlgebra
open scoped Finset QuadraticAlgebra

namespace Papers.arxiv_2608_00347

/-! ### 1. Split-Prime Obstruction for the Universal $k = 1$ Congruence -/

section SplitPrimeObstruction

private lemma fact_neg_one_rat_conseq : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + 0 * r) :=
  ⟨fun r hr ↦ by nlinarith [sq_nonneg r]⟩

private lemma exists_ordered_sq_add_sq {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = p ∧ 0 < b ∧ b < a := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hpos : ∀ u v : ℕ, u ^ 2 + v ^ 2 = p → 0 < u := fun u v huv ↦ by
    by_contra h0
    have hueq : u = 0 := by omega
    rw [hueq, zero_pow two_ne_zero, zero_add] at huv
    rcases hp.eq_one_or_self_of_dvd v ⟨v, by rw [← huv, sq]⟩ with rfl | rfl
    · have := hp.two_le; omega
    · nlinarith [hp.two_le]
  have hne : x ≠ y := by
    rintro rfl; have := Nat.dvd_iff_mod_eq_zero.mp (⟨x ^ 2, by linarith⟩ : 2 ∣ p); omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨y, x, by linarith, hpos x y hxy, hlt⟩
  · exact ⟨x, y, hxy, hpos y x (by linarith), hgt⟩

private lemma prime_pow_dvd_right_of_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    {π x y : R} (hπ : Prime π) (hx : ¬ π ∣ x) : ∀ n : ℕ, π ^ n ∣ x * y → π ^ n ∣ y
  | 0, _ => by rw [pow_zero]; exact one_dvd y
  | n + 1, h => by
    obtain ⟨y', rfl⟩ :=
      (hπ.dvd_or_dvd (dvd_trans (dvd_pow_self π (Nat.succ_ne_zero n)) h)).resolve_left hx
    obtain ⟨k, hk⟩ := h
    have h' : π ^ n ∣ x * y' := ⟨k, mul_left_cancel₀ hπ.ne_zero <| by
      calc π * (x * y') = x * (π * y') := by ring
        _ = π ^ (n + 1) * k := hk
        _ = π * (π ^ n * k) := by rw [pow_succ]; ring⟩
    obtain ⟨m, hm⟩ := prime_pow_dvd_right_of_not_dvd hπ hx n h'
    exact ⟨m, by rw [hm, pow_succ]; ring⟩

private lemma sum_zmod_eq_zero_of_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ r : ZMod p, r = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have := hp.out.two_le; omega
  have hneg : ∑ r : ZMod p, (-r) = ∑ r : ZMod p, r :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) (fun r : ZMod p ↦ r)
  have h2sum : (2 : ZMod p) * ∑ r : ZMod p, r = 0 := by
    calc (2 : ZMod p) * ∑ r : ZMod p, r = (∑ r : ZMod p, r) + ∑ r : ZMod p, r := two_mul _
      _ = (∑ r : ZMod p, r) + ∑ r : ZMod p, (-r) := by rw [hneg]
      _ = ∑ r : ZMod p, (r + -r) := (Finset.sum_add_distrib).symm
      _ = 0 := by simp
  exact (mul_eq_zero.mp h2sum).resolve_left h2

private lemma sum_Icc_one_eq_mul_half {p : ℕ} (hpodd : p % 2 = 1) :
    ∑ x ∈ Finset.Icc 1 p, (x : ℤ) = (p : ℤ) * (((p + 1) / 2 : ℕ) : ℤ) := by
  have h2 : ∀ n : ℕ, 2 * ∑ x ∈ Finset.Icc 1 n, x = n * (n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), mul_add, ih]; ring
  have hnat : ∑ x ∈ Finset.Icc 1 p, x = p * ((p + 1) / 2) := by
    set q := (p + 1) / 2
    have hhalf : p + 1 = 2 * q := by omega
    have hmul : 2 * ∑ x ∈ Finset.Icc 1 p, x = 2 * (p * q) := by
      rw [h2 p, hhalf]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
  rw [← Nat.cast_sum, hnat, Nat.cast_mul]

private lemma zsqrtd_sum_re_im {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re ∧ (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    exact ⟨by rw [Finset.sum_cons, Zsqrtd.re_add, ih.1, Finset.sum_cons],
      by rw [Finset.sum_cons, Zsqrtd.im_add, ih.2, Finset.sum_cons]⟩

private lemma rectBinom_one_one_isModIntegral {p A B : ℕ} (hpodd : p % 2 = 1)
    (hA : 1 ≤ A) (hB : 1 ≤ B) : IsModIntegral p (rectBinom A B 1 1) := by
  have := fact_neg_one_rat_conseq
  have hEq : rectBinom A B 1 1 =
      (⟨((A : ℚ) + (B : ℚ)) / 2, ((B : ℚ) - (A : ℚ)) / 2⟩ : QuadraticAlgebra ℚ (-1) 0) := by
    rw [rectBinom_eq_rectangle hA hB, div_eq_iff (rectToRat_rectFactorial_ne_zero 1 1),
      show Finset.Icc (A - 1 + 1) A = {A} by rw [Nat.sub_add_cancel hA, Finset.Icc_self],
      show Finset.Icc (B - 1 + 1) B = {B} by rw [Nat.sub_add_cancel hB, Finset.Icc_self],
      Finset.prod_singleton, Finset.prod_singleton, rectFactorial_one_one]
    ext <;> simp <;> ring
  rw [hEq, isModIntegral_iff]
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  exact ⟨((Rat.isModIntegral_natCast p A).add (Rat.isModIntegral_natCast p B)).div_natCast
      (by decide) hcop,
    ((Rat.isModIntegral_natCast p B).sub (Rat.isModIntegral_natCast p A)).div_natCast
      (by decide) hcop⟩

private lemma exists_rectBinom_not_isModIntegral_of_mod_four_eq_one {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) :
    ∃ A B : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ ¬ IsModIntegral p (rectBinom (p * A) (p * B) p p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpodd : p % 2 = 1 := by omega
  obtain ⟨a, b, hab, hb0, hba⟩ := exists_ordered_sq_add_sq hp hp4
  have ha_lt : a < p := by nlinarith
  have hb_lt : b < p := by nlinarith
  have haZ : (a : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a p).mp h0); omega
  have hbZ : (b : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd hb0 ((ZMod.natCast_eq_zero_iff b p).mp h0); omega
  have habZ : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
    simpa [ZMod.natCast_self] using congrArg (Nat.cast (R := ZMod p)) hab
  let c : ZMod p := -(a : ZMod p) * (b : ZMod p)⁻¹
  have hc2 : c ^ 2 = -1 := by
    have hbb : (b : ZMod p) * (b : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hbZ
    have hsq : (a : ZMod p) ^ 2 = -((b : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left habZ
    dsimp only [c]
    calc (-(a : ZMod p) * (b : ZMod p)⁻¹) ^ 2
        = (a : ZMod p) ^ 2 * ((b : ZMod p)⁻¹) ^ 2 := by ring
      _ = -(((b : ZMod p) * (b : ZMod p)⁻¹) ^ 2) := by rw [hsq]; ring
      _ = -1 := by rw [hbb, one_pow]
  let φ : GaussianInt →+* ZMod p :=
    { toFun := fun z ↦ (z.re : ZMod p) + c * (z.im : ZMod p)
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun z w ↦ by simp; ring
      map_mul' := fun z w ↦ by
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg,
          Int.cast_one]
        linear_combination -(z.im : ZMod p) * (w.im : ZMod p) * hc2 }
  have hφ_apply : ∀ z : GaussianInt, φ z = (z.re : ZMod p) + c * (z.im : ZMod p) := fun _ ↦ rfl
  let π : GaussianInt := ⟨(a : ℤ), (b : ℤ)⟩
  let πBar : GaussianInt := ⟨(a : ℤ), -(b : ℤ)⟩
  have hπ_mul : π * πBar = (p : GaussianInt) := by
    apply Zsqrtd.ext
    · simp only [π, πBar, Zsqrtd.re_mul, Zsqrtd.re_natCast]
      have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hab
      linarith
    · simp only [π, πBar, Zsqrtd.im_mul, Zsqrtd.im_natCast]; ring
  have hπBar_ne : πBar ≠ 0 := fun h0 ↦ by
    have : (a : ℤ) = 0 := congrArg Zsqrtd.re h0; omega
  have hφ_π : φ π = 0 := by
    rw [hφ_apply]; simp only [π, c, Int.cast_natCast]
    calc (a : ZMod p) + -(a : ZMod p) * (b : ZMod p)⁻¹ * (b : ZMod p)
        = (a : ZMod p) - (a : ZMod p) * ((b : ZMod p)⁻¹ * (b : ZMod p)) := by ring
      _ = 0 := by rw [inv_mul_cancel₀ hbZ, mul_one, sub_self]
  have hφ_iff : ∀ z : GaussianInt, φ z = 0 ↔ π ∣ z := fun z ↦ by
    constructor
    · intro hz
      have hbz : (b : ZMod p) * (z.re : ZMod p) - (a : ZMod p) * (z.im : ZMod p) = 0 := by
        have hmul := congrArg ((b : ZMod p) * ·) hz
        simp only [hφ_apply, c, mul_zero] at hmul
        calc (b : ZMod p) * (z.re : ZMod p) - (a : ZMod p) * (z.im : ZMod p)
            = (b : ZMod p) * (z.re : ZMod p) -
                (a : ZMod p) * ((b : ZMod p) * (b : ZMod p)⁻¹) * (z.im : ZMod p) := by
              rw [mul_inv_cancel₀ hbZ, mul_one]
          _ = (b : ZMod p) * ((z.re : ZMod p) +
                -(a : ZMod p) * (b : ZMod p)⁻¹ * (z.im : ZMod p)) := by ring
          _ = 0 := hmul
      obtain ⟨u, hu⟩ : (p : ℤ) ∣ (πBar * z).re := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        apply (mul_eq_zero.mp ?_).resolve_left hbZ
        simp only [πBar, Zsqrtd.re_mul]; push_cast
        linear_combination (a : ZMod p) * hbz + (z.im : ZMod p) * habZ
      obtain ⟨v, hv⟩ : (p : ℤ) ∣ (πBar * z).im := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp only [πBar, Zsqrtd.im_mul]; push_cast; linear_combination -hbz
      refine ⟨⟨u, v⟩, mul_left_cancel₀ hπBar_ne ?_⟩
      calc πBar * z = (p : GaussianInt) * ⟨u, v⟩ := by apply Zsqrtd.ext <;> simp [hu, hv]
        _ = πBar * (π * ⟨u, v⟩) := by rw [← hπ_mul]; ring
    · rintro ⟨w, rfl⟩; rw [map_mul, hφ_π, zero_mul]
  have hπ_prime : Prime π := by
    refine ⟨fun h0 ↦ by have : (a : ℤ) = 0 := congrArg Zsqrtd.re h0; omega,
      fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
    · obtain ⟨w, hw⟩ := hu.exists_right_inv
      have h1 := congrArg φ hw; rw [map_mul, hφ_π, zero_mul, map_one] at h1; exact zero_ne_one h1
    · rwa [← hφ_iff, map_mul, mul_eq_zero, hφ_iff, hφ_iff] at hxy
  have h2Z : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have := hp.two_le; omega
  have hφ_πBar : φ πBar ≠ 0 := by
    rw [hφ_apply]; dsimp only [πBar]
    rw [Int.cast_natCast, Int.cast_neg, Int.cast_natCast]
    have hEq : (a : ZMod p) + c * -(b : ZMod p) = (2 : ZMod p) * (a : ZMod p) := by
      dsimp only [c]
      calc (a : ZMod p) + -(a : ZMod p) * (b : ZMod p)⁻¹ * -(b : ZMod p)
          = (a : ZMod p) + (a : ZMod p) * ((b : ZMod p)⁻¹ * (b : ZMod p)) := by ring
        _ = (2 : ZMod p) * (a : ZMod p) := by rw [inv_mul_cancel₀ hbZ, mul_one]; ring
    rw [hEq]; exact mul_ne_zero h2Z haZ
  let Qp : Finset (ℕ × ℕ) := Finset.Icc 1 p ×ˢ Finset.Icc 1 p
  let g : ℕ × ℕ → GaussianInt := fun xy ↦ ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩
  let S : Finset (ℕ × ℕ) := Qp.filter (fun xy ↦ φ (g xy) = 0)
  let liftIcc : ZMod p → ℕ := fun r ↦ 1 + (r - 1).val
  have hlift_mem : ∀ r : ZMod p, liftIcc r ∈ Finset.Icc 1 p := fun r ↦ by
    have := ZMod.val_lt (r - 1); dsimp only [liftIcc]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hlift_cast : ∀ r : ZMod p, (liftIcc r : ZMod p) = r := fun r ↦ by simp [liftIcc]
  have hinj_Icc : ∀ m₁ ∈ Finset.Icc 1 p, ∀ m₂ ∈ Finset.Icc 1 p,
      (m₁ : ZMod p) = (m₂ : ZMod p) → m₁ = m₂ := fun m₁ hm₁ m₂ hm₂ hEq ↦ by
    simp only [Finset.mem_Icc] at hm₁ hm₂
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((m₁ : ℤ) - m₂) p).mp
      (by push_cast; simp [hEq])
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  have hmem_S_iff_y : ∀ xy ∈ Qp, xy ∈ S ↔ (xy.2 : ZMod p) = c * (xy.1 : ZMod p) := fun xy hxy ↦ by
    simp only [S, Finset.mem_filter, hxy, true_and, hφ_apply, g, Int.cast_natCast]
    exact ⟨fun h0 ↦ by linear_combination -c * h0 + (xy.2 : ZMod p) * hc2,
      fun h1 ↦ by rw [h1]; linear_combination (xy.1 : ZMod p) * hc2⟩
  have hmem_S_iff_x : ∀ xy ∈ Qp, xy ∈ S ↔ (xy.1 : ZMod p) = -c * (xy.2 : ZMod p) := fun xy hxy ↦ by
    simp only [S, Finset.mem_filter, hxy, true_and, hφ_apply, g, Int.cast_natCast]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have hS_img_x : S = (Finset.Icc 1 p).image (fun x : ℕ ↦ (x, liftIcc (c * (x : ZMod p)))) := by
    ext xy; simp only [Finset.mem_image]; constructor
    · intro hxy
      have hq := (Finset.mem_filter.mp hxy).1
      have hx := (Finset.mem_product.mp hq).1; have hy := (Finset.mem_product.mp hq).2
      exact ⟨xy.1, hx, Prod.ext rfl
        (hinj_Icc _ (hlift_mem _) _ hy ((hlift_cast _).trans ((hmem_S_iff_y xy hq).mp hxy).symm))⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hmem_S_iff_y _ (Finset.mem_product.mpr ⟨hx, hlift_mem _⟩)).mpr (hlift_cast _)
  have hS_img_y : S = (Finset.Icc 1 p).image (fun y : ℕ ↦ (liftIcc (-c * (y : ZMod p)), y)) := by
    ext xy; simp only [Finset.mem_image]; constructor
    · intro hxy
      have hq := (Finset.mem_filter.mp hxy).1
      have hx := (Finset.mem_product.mp hq).1; have hy := (Finset.mem_product.mp hq).2
      exact ⟨xy.2, hy, Prod.ext
        (hinj_Icc _ (hlift_mem _) _ hx ((hlift_cast _).trans ((hmem_S_iff_x xy hq).mp hxy).symm))
        rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hmem_S_iff_x _ (Finset.mem_product.mpr ⟨hlift_mem _, hy⟩)).mpr (hlift_cast _)
  have hS_card : S.card = p := by
    rw [hS_img_x, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Nat.card_Icc]
    omega
  have hsum_re : ∑ xy ∈ S, (xy.1 : ℤ) = (p : ℤ) * (((p + 1) / 2 : ℕ) : ℤ) := by
    rw [hS_img_x, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1),
      sum_Icc_one_eq_mul_half hpodd]
  have hsum_im : ∑ xy ∈ S, (xy.2 : ℤ) = (p : ℤ) * (((p + 1) / 2 : ℕ) : ℤ) := by
    rw [hS_img_y, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
      sum_Icc_one_eq_mul_half hpodd]
  let q : ℕ × ℕ → GaussianInt := fun xy ↦
    ⟨(πBar * g xy).re / (p : ℤ), (πBar * g xy).im / (p : ℤ)⟩
  have hq_spec : ∀ xy ∈ S, g xy = π * q xy := fun xy hxy ↦ by
    obtain ⟨w, hw⟩ := (hφ_iff (g xy)).mp (Finset.mem_filter.mp hxy).2
    have hmul : πBar * g xy = (p : GaussianInt) * w := by
      rw [hw, ← mul_assoc, mul_comm πBar π, hπ_mul]
    have hw_eq : q xy = w := by
      apply Zsqrtd.ext
      · change (πBar * g xy).re / (p : ℤ) = w.re
        rw [hmul, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero, zero_mul,
          add_zero, Int.mul_ediv_cancel_left _ (by omega : (p : ℤ) ≠ 0)]
      · change (πBar * g xy).im / (p : ℤ) = w.im
        rw [hmul, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, zero_mul, add_zero,
          Int.mul_ediv_cancel_left _ (by omega : (p : ℤ) ≠ 0)]
    rw [hw_eq, hw]
  have hsum_q : ∑ xy ∈ S, q xy = πBar * (((p + 1) / 2 : ℕ) : GaussianInt) * ⟨1, 1⟩ := by
    apply mul_left_cancel₀ hπ_prime.ne_zero
    rw [Finset.mul_sum, ← Finset.sum_congr rfl hq_spec, ← mul_assoc, ← mul_assoc, hπ_mul]
    apply Zsqrtd.ext
    · rw [(zsqrtd_sum_re_im S g).1, hsum_re]; simp
    · rw [(zsqrtd_sum_re_im S g).2, hsum_im]; simp
  have hφ_sum_q : φ (∑ xy ∈ S, q xy) ≠ 0 := by
    rw [hsum_q, map_mul, map_mul]
    have hhalfZ : φ (((p + 1) / 2 : ℕ) : GaussianInt) ≠ 0 := by
      rw [hφ_apply, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Int.cast_zero, mul_zero, add_zero,
        Int.cast_natCast]
      intro h0
      have h2m : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
        simpa [ZMod.natCast_self] using
          congrArg (Nat.cast (R := ZMod p)) (show 2 * ((p + 1) / 2) = p + 1 by omega)
      rw [h0, mul_zero] at h2m; exact zero_ne_one h2m
    have h11Z : φ ⟨1, 1⟩ ≠ 0 := by
      rw [hφ_apply]; simp only [Int.cast_one, mul_one]; intro h0
      have hbm : (b : ZMod p) - (a : ZMod p) = 0 := by
        have hmul := congrArg ((b : ZMod p) * ·) h0; simp only [c, mul_zero] at hmul
        calc (b : ZMod p) - (a : ZMod p)
            = (b : ZMod p) - (a : ZMod p) * ((b : ZMod p) * (b : ZMod p)⁻¹) := by
              rw [mul_inv_cancel₀ hbZ, mul_one]
          _ = (b : ZMod p) * (1 + -(a : ZMod p) * (b : ZMod p)⁻¹) := by ring
          _ = 0 := hmul
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((b : ℤ) - a) p).mp (by simpa using hbm)
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk; omega
    exact mul_ne_zero (mul_ne_zero hφ_πBar hhalfZ) h11Z
  have hex_r0 : ∃ r₀ : ZMod p, ∀ xy ∈ S, φ (q xy) ≠ r₀ := by
    by_contra hall; push Not at hall
    have himg : S.image (fun xy ↦ φ (q xy)) = Finset.univ := by
      ext r; simp only [Finset.mem_image, Finset.mem_univ, iff_true]; exact hall r
    have hinj : Set.InjOn (fun xy ↦ φ (q xy)) S := Finset.injOn_of_card_image_eq <| by
      rw [himg, Finset.card_univ, ZMod.card, hS_card]
    have hsum0 : φ (∑ xy ∈ S, q xy) = 0 := by
      rw [map_sum]
      have h1 : ∑ r ∈ S.image (fun xy ↦ φ (q xy)), r = ∑ xy ∈ S, φ (q xy) :=
        Finset.sum_image (f := fun r : ZMod p ↦ r) (g := fun xy ↦ φ (q xy))
          (fun x hx y hy hxy ↦ hinj hx hy hxy)
      rw [← h1, himg]; exact sum_zmod_eq_zero_of_odd hp2
    exact hφ_sum_q hsum0
  obtain ⟨r₀, hr₀⟩ := hex_r0
  let t₀ : ZMod p := -(φ πBar)⁻¹ * r₀
  let A : ℕ := 1 + t₀.val
  let B : ℕ := 1
  have hA1 : 1 ≤ A := by omega
  have hB1 : 1 ≤ B := le_rfl
  let τ : GaussianInt := ⟨((A - 1 : ℕ) : ℤ), 0⟩
  have hφ_πBar_τ : φ (πBar * τ) = -r₀ := by
    rw [map_mul, show φ τ = t₀ by rw [hφ_apply]; simp [τ, A]]; dsimp only [t₀]
    calc φ πBar * (-(φ πBar)⁻¹ * r₀) = -(φ πBar * (φ πBar)⁻¹) * r₀ := by ring
      _ = -r₀ := by rw [mul_inv_cancel₀ hφ_πBar, neg_one_mul]
  let N_g : GaussianInt := ∏ xy ∈ Qp, (g xy + (p : GaussianInt) * τ)
  let D_g : GaussianInt := ∏ xy ∈ Qp, g xy
  have hD_dvd : π ^ (p + 1) ∣ D_g := by
    let xy₀ : ℕ × ℕ := (a ^ 2 - b ^ 2, 2 * a * b)
    have hxy0_Qp : xy₀ ∈ Qp := by
      have : b ^ 2 < a ^ 2 := by nlinarith
      have : 2 * a * b < p := by nlinarith
      dsimp only [Qp, xy₀]
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by nlinarith, by omega⟩⟩
    have hxy0_eq : g xy₀ = π ^ 2 := by
      have hsq : b ^ 2 ≤ a ^ 2 := by nlinarith
      apply Zsqrtd.ext
      · change ((a ^ 2 - b ^ 2 : ℕ) : ℤ) = (π ^ 2).re
        rw [Nat.cast_sub hsq]; simp only [sq, Zsqrtd.re_mul, π]; push_cast; ring
      · change ((2 * a * b : ℕ) : ℤ) = (π ^ 2).im
        simp only [sq, Zsqrtd.im_mul, π]; push_cast; ring
    have hxy0_S : xy₀ ∈ S :=
      Finset.mem_filter.mpr ⟨hxy0_Qp, by rw [hxy0_eq, map_pow, hφ_π, zero_pow two_ne_zero]⟩
    dsimp only [D_g]
    rw [(Finset.prod_filter_mul_prod_filter_not Qp (fun xy ↦ φ (g xy) = 0) g).symm]
    refine dvd_mul_of_dvd_left ?_ _
    rw [← Finset.mul_prod_erase S g hxy0_S, hxy0_eq]
    have herase : ∏ xy ∈ S.erase xy₀, g xy =
        π ^ (S.erase xy₀).card * ∏ xy ∈ S.erase xy₀, q xy := by
      rw [Finset.prod_congr rfl fun xy hxy ↦ hq_spec xy (Finset.mem_of_mem_erase hxy),
        Finset.prod_mul_distrib, Finset.prod_const]
    rw [herase, ← mul_assoc, ← pow_add, Finset.card_erase_of_mem hxy0_S, hS_card,
      show 2 + (p - 1) = p + 1 by omega]
    exact dvd_mul_right _ _
  have hN_not_dvd : ¬ π ^ (p + 1) ∣ N_g := by
    let Sc : Finset (ℕ × ℕ) := Qp.filter (fun xy ↦ ¬ φ (g xy) = 0)
    have hS_prod : ∏ xy ∈ S, (g xy + (p : GaussianInt) * τ) =
        π ^ p * ∏ xy ∈ S, (q xy + πBar * τ) := by
      rw [Finset.prod_congr rfl (fun xy hxy ↦ show g xy + (p : GaussianInt) * τ =
        π * (q xy + πBar * τ) by rw [hq_spec xy hxy, ← hπ_mul]; ring),
        Finset.prod_mul_distrib, Finset.prod_const, hS_card]
    let U : GaussianInt :=
      (∏ xy ∈ S, (q xy + πBar * τ)) * ∏ xy ∈ Sc, (g xy + (p : GaussianInt) * τ)
    have hN_eq : N_g = π ^ p * U := by
      dsimp only [N_g]
      rw [(Finset.prod_filter_mul_prod_filter_not Qp (fun xy ↦ φ (g xy) = 0)
        (fun xy ↦ g xy + (p : GaussianInt) * τ)).symm, hS_prod, mul_assoc]
    have hφ_U : φ U ≠ 0 := by
      dsimp only [U]; rw [map_mul, map_prod, map_prod]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun xy hxy ↦ ?_)
        (Finset.prod_ne_zero_iff.mpr fun xy hxy ↦ ?_)
      · rw [map_add, hφ_πBar_τ, ← sub_eq_add_neg]; exact sub_ne_zero.mpr (hr₀ xy hxy)
      · rw [map_add, map_mul, ← hπ_mul, map_mul, hφ_π, zero_mul, zero_mul, add_zero]
        exact (Finset.mem_filter.mp hxy).2
    intro hdvd; rw [hN_eq] at hdvd; obtain ⟨k, hk⟩ := hdvd
    exact hφ_U ((hφ_iff U).mpr ⟨k, mul_left_cancel₀ (pow_ne_zero p hπ_prime.ne_zero) <| by
      calc π ^ p * U = π ^ (p + 1) * k := hk
        _ = π ^ p * (π * k) := by rw [pow_succ, mul_assoc]⟩)
  refine ⟨A, B, hA1, hB1, fun hInt ↦ ?_⟩
  have hD_eq : rectFactorial p p = gaussianIntEquiv.symm D_g := by
    apply gaussianIntEquiv.injective
    rw [RingEquiv.apply_symm_apply, rectFactorial_eq_prod, map_prod]
    dsimp only [D_g, Qp]; rw [Finset.prod_product]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [map_prod]; exact Finset.prod_congr rfl fun _ _ ↦ rfl
  have hRB_eq : rectBinom (p * A) (p * B) p p =
      rectToRat (gaussianIntEquiv.symm N_g) / rectToRat (gaussianIntEquiv.symm D_g) := by
    rw [rectBinom_eq_rectangle (Nat.le_mul_of_pos_right p hA1) (Nat.le_mul_of_pos_right p hB1),
      hD_eq]
    congr 1; dsimp only [N_g, Qp]
    rw [Finset.prod_product, map_prod, map_prod, show p * B - p + 1 = 1 by simp [B],
      show p * B = p by simp [B]]
    have hpa : p * A = p * (A - 1) + p := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hA1]
    refine Finset.prod_bij (fun x _ ↦ x - p * (A - 1))
      (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
      (fun x₁ hx₁ x₂ hx₂ hEq ↦ by simp only [Finset.mem_Icc] at hx₁ hx₂; omega)
      (fun x' hx' ↦ by
        simp only [Finset.mem_Icc] at hx'
        exact ⟨x' + p * (A - 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun x hx ↦ by
        simp only [Finset.mem_Icc] at hx; rw [map_prod, map_prod]
        refine Finset.prod_congr rfl fun y _ ↦ ?_; ext
        · simp only [re_rectToRat, re_gaussianIntEquiv_symm, Zsqrtd.re_add, Zsqrtd.re_mul,
            Zsqrtd.re_natCast, Zsqrtd.im_natCast, g, τ, mul_zero, add_zero]
          rw [Nat.cast_sub (by omega : p * (A - 1) ≤ x)]; push_cast; ring
        · simp only [im_rectToRat, im_gaussianIntEquiv_symm, Zsqrtd.im_add, Zsqrtd.im_mul,
            Zsqrtd.re_natCast, Zsqrtd.im_natCast, g, τ, zero_mul, mul_zero, add_zero]
          push_cast; ring)
  set z := rectBinom (p * A) (p * B) p p
  let d : ℕ := z.re.den * z.im.den
  have hd_cop : d.Coprime p := hInt.1.mul_left hInt.2
  let W : GaussianInt := ⟨z.re.num * (z.im.den : ℤ), z.im.num * (z.re.den : ℤ)⟩
  have hdz : (d : QuadraticAlgebra ℚ (-1) 0) * z = rectToRat (gaussianIntEquiv.symm W) := by
    have hre_mul : (z.re.den : ℚ) * z.re = (z.re.num : ℚ) := by
      conv_lhs => rhs; rw [← Rat.num_div_den z.re]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr z.re.den_ne_zero)
    have him_mul : (z.im.den : ℚ) * z.im = (z.im.num : ℚ) := by
      conv_lhs => rhs; rw [← Rat.num_div_den z.im]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr z.im.den_ne_zero)
    ext
    · simp only [re_mul, re_natCast, im_natCast, mul_zero, zero_mul, add_zero, re_rectToRat,
        re_gaussianIntEquiv_symm, W, d]
      push_cast; linear_combination (z.im.den : ℚ) * hre_mul
    · simp only [im_mul, re_natCast, im_natCast, zero_mul, add_zero, im_rectToRat,
        im_gaussianIntEquiv_symm, W, d]
      push_cast; linear_combination (z.re.den : ℚ) * him_mul
  have hmul_qa : rectToRat (gaussianIntEquiv.symm ((d : GaussianInt) * N_g)) =
      rectToRat (gaussianIntEquiv.symm (W * D_g)) := by
    have := fact_neg_one_rat_conseq
    have hD_ne : rectToRat (gaussianIntEquiv.symm D_g) ≠ 0 :=
      hD_eq ▸ rectToRat_rectFactorial_ne_zero p p
    have h1 : (d : QuadraticAlgebra ℚ (-1) 0) * rectToRat (gaussianIntEquiv.symm N_g) =
        rectToRat (gaussianIntEquiv.symm W) * rectToRat (gaussianIntEquiv.symm D_g) := by
      rw [← hdz, mul_assoc, hRB_eq, div_mul_cancel₀ _ hD_ne]
    simpa only [map_mul, map_natCast] using h1
  have hmul_g : (d : GaussianInt) * N_g = W * D_g := gaussianIntEquiv.symm.injective <|
    QuadraticAlgebra.ext (Int.cast_injective (α := ℚ) (congrArg QuadraticAlgebra.re hmul_qa))
      (Int.cast_injective (α := ℚ) (congrArg QuadraticAlgebra.im hmul_qa))
  have hπ_ndvd_d : ¬ π ∣ (d : GaussianInt) := by
    rw [← hφ_iff, hφ_apply, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Int.cast_zero, mul_zero,
      add_zero, Int.cast_natCast]
    intro h0
    have h1 : p ∣ Nat.gcd d p := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff d p).mp h0) dvd_rfl
    rw [hd_cop.gcd_eq_one] at h1; exact hp.not_dvd_one h1
  exact hN_not_dvd (prime_pow_dvd_right_of_not_dvd hπ_prime hπ_ndvd_d (p + 1)
    (hmul_g ▸ dvd_mul_of_dvd_right hD_dvd W))

end SplitPrimeObstruction

/-! ### 2. Prime Characterization and $p$-adic Stabilization -/

section MainConsequences

/-- Exact prime characterization for the universal $k = 1$ Ljunggren--Jacobsthal congruence: for a
rational prime $p$, the congruence
$\mathcal{R}(pA, pB; pC, pD) \equiv \mathcal{R}(A, B; C, D) \pmod{p^3}$ holds for all
$A \ge C \ge 1$ and $B \ge D \ge 1$ if and only if $p > 5$ and $p \equiv 3 \pmod 4$. -/
theorem ljunggren_k1_iff_prime_gt_five_and_mod_four_eq_three {p : ℕ} (hp : p.Prime) :
    (∀ A B C D : ℕ, 1 ≤ C → C ≤ A → 1 ≤ D → D ≤ B →
      QModEq (p ^ 3) (rectBinom (p * A) (p * B) (p * C) (p * D)) (rectBinom A B C D)) ↔
    (5 < p ∧ p % 4 = 3) := by
  constructor
  · intro hAll
    by_cases hp2 : p = 2
    · subst hp2
      have h2 := hAll 2 2 1 1 le_rfl (by decide) le_rfl (by decide)
      norm_num only [rectBinom_four_four_two_two, rectBinom_two_two_one_one, qModEq_iff] at h2
      exact False.elim ((by norm_num [Rat.qModEq_iff] : ¬ Rat.QModEq 8 30 2) h2.1)
    by_cases hp3 : p = 3
    · subst hp3
      have h3 := hAll 2 2 1 1 le_rfl (by decide) le_rfl (by decide)
      norm_num only [rectBinom_six_six_three_three, rectBinom_two_two_one_one, qModEq_iff] at h3
      exact False.elim ((by norm_num [Rat.qModEq_iff] : ¬ Rat.QModEq 27 (20008 / 5) 2) h3.1)
    have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with hp4 | hp4
    · obtain ⟨A, B, hA, hB, hNotInt⟩ := exists_rectBinom_not_isModIntegral_of_mod_four_eq_one hp hp4
      have hCong := hAll A B 1 1 le_rfl hA le_rfl hB
      simp only [mul_one] at hCong
      exact False.elim (hNotInt ((hCong.of_dvd (dvd_pow_self p (by decide))).isModIntegral_left
        (rectBinom_one_one_isModIntegral hpodd hA hB)))
    · exact ⟨by omega, hp4⟩
  · rintro ⟨hp5, hp4⟩ A B C D hC hCA hD hDB
    simpa using ljunggren_congruence (k := 1) hp hp5 hp4 le_rfl hC hCA hD hDB

/-- **$p$-adic stabilization**: for every prime $p > 5$ with
$p \equiv 3 \pmod 4$ and $A \ge C \ge 1$, $B \ge D \ge 1$, the sequence
$\{\mathcal{R}(p^k A, p^k B; p^k C, p^k D)\}_{k \ge 0}$ is Cauchy in
`QuadraticAlgebra ℤ_[p] (-1) 0` and converges to a limit in `QuadraticAlgebra ℤ_[p] (-1) 0`. -/
theorem ljunggren_padic_cauchySeq_and_tendsto {p A B C D : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 < p) (hp4 : p % 4 = 3) (hC : 1 ≤ C) (hCA : C ≤ A) (hD : 1 ≤ D) (hDB : D ≤ B) :
    CauchySeq (fun k ↦ rectBinomPadic p (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D)
      hp4 (Nat.mul_le_mul_left _ hCA) (Nat.mul_le_mul_left _ hDB)) ∧
    ∃ L : QuadraticAlgebra ℤ_[p] (-1) 0,
      Filter.Tendsto (fun k ↦ rectBinomPadic p (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D)
        hp4 (Nat.mul_le_mul_left _ hCA) (Nat.mul_le_mul_left _ hDB)) Filter.atTop (nhds L) := by
  let z : ℕ → QuadraticAlgebra ℤ_[p] (-1 : ℤ) (0 : ℤ) := fun k ↦
    rectBinomPadic p (p ^ k * A) (p ^ k * B) (p ^ k * C) (p ^ k * D)
      hp4 (Nat.mul_le_mul_left _ hCA) (Nat.mul_le_mul_left _ hDB)
  have hf : Filter.Tendsto (fun k : ℕ ↦ 3 * (k + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ by dsimp only [id]; omega) Filter.tendsto_id
  have hdvd : ∀ k : ℕ, (p : QuadraticAlgebra ℤ_[p] (-1 : ℤ) (0 : ℤ)) ^ (3 * (k + 1)) ∣
      z (k + 1) - z k := fun k ↦ by
    have hCong := ljunggren_congruence (k := k + 1) hp.out hp5 hp4 (Nat.succ_pos k) hC hCA hD hDB
    simp only [Nat.add_sub_cancel] at hCong
    exact (qModEq_prime_pow_iff_dvd_padicLift
      (rectBinom_isModIntegral hp4 (Nat.mul_le_mul_left _ hCA) (Nat.mul_le_mul_left _ hDB))
      (rectBinom_isModIntegral hp4 (Nat.mul_le_mul_left _ hCA) (Nat.mul_le_mul_left _ hDB))).mp
      hCong
  exact ⟨cauchySeq_of_pow_p_dvd_sub hf hdvd, exists_tendsto_of_pow_p_dvd_sub hf hdvd⟩

end MainConsequences

/-! ### 3. Joint Non-Vacuity Witness for the Main Theorems -/

section Witnesses

/-- Unconditional joint non-vacuity witness at $p = 7$, $k = 1$, $A = B = \alpha = \beta = 2$,
$C = D = \gamma = \delta = 1$ instantiating `ljunggren_congruence`, `bailey_congruence`,
`ljunggren_k1_iff_prime_gt_five_and_mod_four_eq_three`, and
`ljunggren_padic_cauchySeq_and_tendsto`. -/
theorem main_theorems_nonvacuity_witness :
    let _ : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    (Nat.Prime 7 ∧ 5 < 7 ∧ 7 % 4 = 3) ∧
    QModEq (7 ^ 3) (rectBinom 14 14 7 7) (rectBinom 2 2 1 1) ∧
    QModEq 7 (rectBinom 16 16 8 8)
      (rectBinom 2 2 1 1 * rectBinom 2 2 1 1 *
        (((2 : ℕ).choose 1 : ℚ) : QuadraticAlgebra ℚ (-1) 0) ^ 1 *
        (((2 : ℕ).choose 1 : ℚ) : QuadraticAlgebra ℚ (-1) 0) ^ 1) ∧
    (∀ A B C D : ℕ, 1 ≤ C → C ≤ A → 1 ≤ D → D ≤ B →
      QModEq (7 ^ 3) (rectBinom (7 * A) (7 * B) (7 * C) (7 * D)) (rectBinom A B C D)) ∧
    (CauchySeq (fun k ↦ rectBinomPadic 7 (7 ^ k * 2) (7 ^ k * 2) (7 ^ k * 1) (7 ^ k * 1)
      (by decide) (Nat.mul_le_mul_left _ (by decide)) (Nat.mul_le_mul_left _ (by decide))) ∧
    ∃ L : QuadraticAlgebra ℤ_[7] (-1) 0,
      Filter.Tendsto (fun k ↦ rectBinomPadic 7 (7 ^ k * 2) (7 ^ k * 2) (7 ^ k * 1) (7 ^ k * 1)
        (by decide) (Nat.mul_le_mul_left _ (by decide)) (Nat.mul_le_mul_left _ (by decide)))
        Filter.atTop (nhds L)) := by
  intro _
  have hp7 : Nat.Prime 7 := Nat.prime_seven
  have h57 : 5 < 7 := by decide
  have h74 : 7 % 4 = 3 := by decide
  have h12 : (1 : ℕ) ≤ 2 := by decide
  have hLj := ljunggren_congruence (p := 7) (k := 1) (A := 2) (B := 2) (C := 1) (D := 1)
    hp7 h57 h74 le_rfl le_rfl h12 le_rfl h12
  have hBa := bailey_congruence (p := 7) hp7 h74 (A := 2) (B := 2) (C := 1) (D := 1)
    (α := 2) (β := 2) (γ := 1) (δ := 1) h12 h12 h12 (by decide) h12 (by decide)
  have hIff := (ljunggren_k1_iff_prime_gt_five_and_mod_four_eq_three hp7).mpr ⟨h57, h74⟩
  have hLim := ljunggren_padic_cauchySeq_and_tendsto (p := 7) (A := 2) (B := 2) (C := 1) (D := 1)
    h57 h74 le_rfl h12 le_rfl h12
  exact ⟨⟨hp7, h57, h74⟩, by simpa using hLj, by simpa using hBa, hIff, hLim⟩

end Witnesses

end Papers.arxiv_2608_00347
