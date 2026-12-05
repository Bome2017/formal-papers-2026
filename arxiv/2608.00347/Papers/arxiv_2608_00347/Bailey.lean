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

public import Papers.arxiv_2608_00347.Defs

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rectangular Bailey-Type Congruence and Quadratic-Order Extension

Section 4 and Section 6.1's Bailey-type extension
(`\label{subsec:quadratic-orders}`, proving `\label{conj:omega-bailey}` unconditionally) of
Kevin Calderon's `arXiv:2608.00347` (`reccongruencestex.tex`) under standard Lean axioms:

* **Factorial splitting**: `orderRectFactorial_splitting`, `rectFactorial_splitting`.
* **Blocks, strips, and unit products mod $p$**: `order_unitBlock_prod_zmod`,
  `order_vertical_strip_zmod`, `order_horizontal_strip_zmod`, `strip_products_zmod`,
  `orderBaileyUnitProd_mod_p`, `baileyUnitProd_mod_p`.
* **Bailey-type congruences**: `order_bailey_congruence`, `bailey_congruence`,
  `conj_omega_bailey`.
-/

public section

open QuadraticAlgebra
open scoped Finset Polynomial QuadraticAlgebra

namespace Papers.arxiv_2608_00347

/-! ### 1. Rectangular Factorial Splitting -/

section FactorialSplitting

/-- General quadratic-order splitting of `orderRectFactorial a b (p * M + c) (p * N + d)` for
`c < p` and `d < p` (`eq:P-splitting` for arbitrary `(a, b)`). -/
theorem orderRectFactorial_splitting (a b : ℤ) (p M N c d : ℕ) (hc : c < p) (hd : d < p) :
    orderRectFactorial a b (p * M + c) (p * N + d) =
      (p : QuadraticAlgebra ℤ a b) ^ (M * N) * orderRectFactorial a b M N *
        baileyUnitProd a b p M N c d := by
  have hp0 : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  let S := Finset.Icc 1 (p * M + c) ×ˢ Finset.Icc 1 (p * N + d)
  have hsplit := Finset.prod_filter_mul_prod_filter_not S (fun xy ↦ p ∣ xy.1 ∧ p ∣ xy.2)
    (fun xy ↦ (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : QuadraticAlgebra ℤ a b))
  have hbij : ∏ xy ∈ S.filter (fun xy ↦ p ∣ xy.1 ∧ p ∣ xy.2),
        (⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩ : QuadraticAlgebra ℤ a b) =
      ∏ xy ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 N,
        ((p : QuadraticAlgebra ℤ a b) * ⟨(xy.1 : ℤ), (xy.2 : ℤ)⟩) := by
    symm
    refine Finset.prod_bij (fun xy _ ↦ (p * xy.1, p * xy.2))
      (fun xy hxy ↦ ?_) (fun _ _ _ _ heq ↦ ?_) (fun xy hxy ↦ ?_) (fun _ _ ↦ by ext <;> simp)
    · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy ⊢
      exact ⟨⟨⟨by nlinarith [hxy.1.1], by nlinarith [hxy.1.2]⟩,
        ⟨by nlinarith [hxy.2.1], by nlinarith [hxy.2.2]⟩⟩,
        dvd_mul_right p xy.1, dvd_mul_right p xy.2⟩
    · simp only [Prod.mk.injEq] at heq
      exact Prod.ext (mul_left_cancel₀ hp0.ne' heq.1) (mul_left_cancel₀ hp0.ne' heq.2)
    · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
      rcases hxy.2 with ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩
      have hx0 : 0 < x' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hx'; omega
      have hy0 : 0 < y' := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hy'; omega
      exact ⟨(x', y'), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx0, Nat.lt_succ_iff.mp
        (Nat.lt_of_mul_lt_mul_left (by nlinarith))⟩, Finset.mem_Icc.mpr ⟨hy0, Nat.lt_succ_iff.mp
        (Nat.lt_of_mul_lt_mul_left (by nlinarith))⟩⟩, Prod.ext hx'.symm hy'.symm⟩
  rw [orderRectFactorial_def, ← Finset.prod_product' (Finset.Icc 1 (p * M + c))
      (Finset.Icc 1 (p * N + d)) (fun x y ↦ (⟨(x : ℤ), (y : ℤ)⟩ : QuadraticAlgebra ℤ a b)),
    ← hsplit, hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_product,
    Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel,
    Finset.prod_product' (Finset.Icc 1 M) (Finset.Icc 1 N)
      (fun x y ↦ (⟨(x : ℤ), (y : ℤ)⟩ : QuadraticAlgebra ℤ a b)),
    ← orderRectFactorial_def, ← baileyUnitProd_eq_prod_filter]

/-- Gaussian rectangular factorial splitting `\label{eq:P-splitting}` at `(a, b) = (-1, 0)`. -/
theorem rectFactorial_splitting (p M N a b : ℕ) (ha : a < p) (hb : b < p) :
    rectFactorial (p * M + a) (p * N + b) =
      (p : QuadraticAlgebra ℤ (-1) 0) ^ (M * N) * rectFactorial M N *
        baileyUnitProd (-1) 0 p M N a b := by
  rw [rectFactorial_def, rectFactorial_def, orderRectFactorial_splitting (-1) 0 p M N a b ha hb]

end FactorialSplitting

/-! ### 2. Complete Blocks, Boundary Strips, and Unit Products Modulo $p$ -/

section StripProductsAndUnitBlock

private lemma fact_forall_sq_ne_zmod {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) :
    Fact (∀ r : ZMod p, r ^ 2 ≠ (a : ZMod p) + (b : ZMod p) * r) :=
  ⟨isField_iff_forall_sq_ne.mp (isField_zmod_of_legendreSym_eq_neg_one hleg)⟩

private lemma zmod_natCast_injOn_shifted_Icc {p : ℕ} (s : ℕ) :
    Set.InjOn (fun x : ℕ ↦ (x : ZMod p)) (Finset.Icc (p * s + 1) (p * s + p)) := by
  intro x hx y hy hxy
  simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd ((x : ℤ) - y) p).mp
      (by push_cast; simp only [hxy, sub_self]) with ⟨k, hk⟩
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk; omega

private lemma exists_shifted_Icc_natCast_zmod {p : ℕ} (hp : 0 < p) (s : ℕ) (r : ZMod p) :
    ∃ x ∈ Finset.Icc (p * s + 1) (p * s + p), (x : ZMod p) = r := by
  have : NeZero p := ⟨hp.ne'⟩
  refine ⟨p * s + 1 + (r - 1).val,
    Finset.mem_Icc.mpr ⟨by omega, by have := ZMod.val_lt (r - 1); omega⟩, ?_⟩
  push_cast; simp

private lemma prod_shifted_Icc_zmod {α : Type*} [CommMonoid α] {p : ℕ} [hp : Fact p.Prime]
    (s : ℕ) (g : ZMod p → α) :
    ∏ x ∈ Finset.Icc (p * s + 1) (p * s + p), g (x : ZMod p) = ∏ t : ZMod p, g t :=
  Finset.prod_bij (fun x _ ↦ (x : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ hx₁ _ hx₂ h ↦ zmod_natCast_injOn_shifted_Icc s hx₁ hx₂ h)
    (fun t _ ↦ let ⟨x, hx, hxt⟩ := exists_shifted_Icc_natCast_zmod hp.out.pos s t; ⟨x, hx, hxt⟩)
    (fun _ _ ↦ rfl)

/-- Complete $p \times p$ unit block product in `QuadraticAlgebra (ZMod p) a b` reduces to `-1`
when `legendreSym p (discr a b) = -1`. -/
theorem order_unitBlock_prod_zmod {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) :
    ∏ xy ∈ (Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun xy ↦ ¬ (p ∣ xy.1 ∧ p ∣ xy.2)),
      (⟨(xy.1 : ZMod p), (xy.2 : ZMod p)⟩ : QuadraticAlgebra (ZMod p) a b) = -1 := by
  classical
  let F := QuadraticAlgebra (ZMod p) a b
  let _ : Field F := fieldZModOfLegendreSym hleg
  let _ : Fintype F := Fintype.ofEquiv (ZMod p × ZMod p) (equivProd _ _).symm
  have hprod : ∏ u : Fˣ, (u : F) = -1 := by
    simpa [Units.coe_prod] using congrArg (Units.val : Fˣ → F)
      (FiniteField.prod_univ_units_id_eq_neg_one (K := F))
  rw [← hprod]
  refine Finset.prod_bij
    (fun xy hxy ↦ Units.mk0 (⟨(xy.1 : ZMod p), (xy.2 : ZMod p)⟩ : F) fun h0 ↦ ?_)
    (fun _ _ ↦ Finset.mem_univ _) (fun xy₁ hxy₁ xy₂ hxy₂ heq ↦ ?_) (fun u _ ↦ ?_)
    (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter] at hxy
    exact hxy.2 ⟨(ZMod.natCast_eq_zero_iff _ p).mp (congrArg re h0),
      (ZMod.natCast_eq_zero_iff _ p).mp (congrArg im h0)⟩
  · simp only [Finset.mem_filter, Finset.mem_product] at hxy₁ hxy₂
    have hval := congrArg Units.val heq
    have hinj := zmod_natCast_injOn_shifted_Icc (p := p) 0; simp only [mul_zero, zero_add] at hinj
    exact Prod.ext (hinj hxy₁.1.1 hxy₂.1.1 (congrArg re hval))
      (hinj hxy₁.1.2 hxy₂.1.2 (congrArg im hval))
  · obtain ⟨x, hx, hxr⟩ := exists_shifted_Icc_natCast_zmod hp.out.pos 0 (u : F).re
    obtain ⟨y, hy, hyr⟩ := exists_shifted_Icc_natCast_zmod hp.out.pos 0 (u : F).im
    simp only [mul_zero, zero_add] at hx hy
    have hnd : ¬ (p ∣ x ∧ p ∣ y) := fun ⟨hdx, hdy⟩ ↦ Units.ne_zero u <| by
      ext <;> [rw [← hxr, (ZMod.natCast_eq_zero_iff x p).mpr hdx];
        rw [← hyr, (ZMod.natCast_eq_zero_iff y p).mpr hdy]] <;> rfl
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hnd⟩, Units.ext ?_⟩
    ext <;> simp [hxr, hyr]

private lemma order_shifted_unitBlock_prod_zmod {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) (r s : ℕ) :
    ∏ xy ∈ (Finset.Icc (p * r + 1) (p * r + p) ×ˢ
        Finset.Icc (p * s + 1) (p * s + p)).filter (fun xy ↦ ¬ (p ∣ xy.1 ∧ p ∣ xy.2)),
      (⟨(xy.1 : ZMod p), (xy.2 : ZMod p)⟩ : QuadraticAlgebra (ZMod p) a b) = -1 := by
  rw [← order_unitBlock_prod_zmod hleg]; symm
  refine Finset.prod_bij (fun xy _ ↦ (p * r + xy.1, p * s + xy.2))
    (fun xy hxy ↦ ?_) (fun _ _ _ _ heq ↦ Prod.ext (by simp only [Prod.mk.injEq] at heq; omega)
      (by simp only [Prod.mk.injEq] at heq; omega)) (fun xy hxy ↦ ?_) (fun _ _ ↦ by ext <;> simp)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy ⊢
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, fun ⟨h1, h2⟩ ↦ hxy.2
      ⟨(Nat.dvd_add_right (dvd_mul_right p r)).mp h1,
        (Nat.dvd_add_right (dvd_mul_right p s)).mp h2⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxy
    refine ⟨(xy.1 - p * r, xy.2 - p * s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      fun ⟨h1, h2⟩ ↦ hxy.2 ⟨by convert dvd_add (dvd_mul_right p r) h1 using 1; omega,
        by convert dvd_add (dvd_mul_right p s) h2 using 1; omega⟩⟩,
      Prod.ext (by omega) (by omega)⟩

private lemma pow_prime_sub_eq_prod_sub_zmod {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (z : QuadraticAlgebra (ZMod p) a b) :
    z ^ p - z = ∏ t : ZMod p, (z - algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a b) t) := by
  have hroots : (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).roots =
      (Finset.univ : Finset (ZMod p)).val := by
    simpa [ZMod.card p] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hprod := (show (Polynomial.X ^ p - Polynomial.X : (ZMod p)[X]).Splits by
    rw [Polynomial.splits_iff_card_roots, hroots, ← Finset.card_def, Finset.card_univ,
      ZMod.card p, Polynomial.natDegree_X_pow_sub_X hp.out.one_lt]).eq_prod_roots_of_monic
    (Polynomial.monic_X_pow_sub (by simpa [Polynomial.degree_X] using
      (Nat.cast_lt (α := WithBot ℕ)).mpr hp.out.one_lt))
  rw [hroots, ← Finset.prod_eq_multiset_prod] at hprod
  simpa [map_sub, map_pow, map_prod] using congrArg (Polynomial.aeval z) hprod

private lemma two_zmod_ne_zero {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
  have := ne_two_of_legendreSym_eq_neg_one hleg
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
  have := hp.out.two_le; omega

/-- Vertical strip product formula `\label{eq:omega-vertical-strip}` in
`QuadraticAlgebra (ZMod p) a b`. -/
theorem order_vertical_strip_zmod {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) (x : ZMod p) :
    (∏ t : ZMod p,
        (algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a b) x +
          algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a b) t * ω) =
      ((ω - star ω) / ω) * algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a b) x) ∧
    ((ω - star ω) / ω : QuadraticAlgebra (ZMod p) a b) ≠ 0 := by
  let _ := fact_forall_sq_ne_zmod hleg
  have hpOdd : Odd p := Nat.odd_iff.mpr
    (hp.out.eq_two_or_odd.resolve_left (ne_two_of_legendreSym_eq_neg_one hleg))
  have hω : (ω : QuadraticAlgebra (ZMod p) a b) ≠ 0 := fun h0 ↦ one_ne_zero (congrArg im h0)
  have hsω : (star (ω : QuadraticAlgebra (ZMod p) a b)) ≠ 0 := fun h0 ↦
    one_ne_zero (neg_eq_zero.mp (by simpa using congrArg im h0 : (-1 : ZMod p) = 0))
  have hdiff : (ω - star ω : QuadraticAlgebra (ZMod p) a b) ≠ 0 := fun h0 ↦
    two_zmod_ne_zero hleg
      (by linear_combination (by simpa using congrArg im h0 : (1 + 1 : ZMod p) = 0))
  refine ⟨?_, div_ne_zero hdiff hω⟩
  let xA := algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a b) x
  have h1 : (-ω : QuadraticAlgebra (ZMod p) a b) ^ p = -star ω := by
    rw [neg_pow, hpOdd.neg_one_pow, pow_prime_eq_star_zmod hleg ω, neg_one_mul]
  have h2 : (-xA / ω : QuadraticAlgebra (ZMod p) a b) ^ p = -xA / star ω := by
    have hxp : xA ^ p = xA := by dsimp only [xA]; rw [← map_pow, ZMod.pow_card]
    rw [div_pow, neg_pow, hpOdd.neg_one_pow, neg_one_mul, pow_prime_eq_star_zmod hleg ω, hxp]
  rw [Finset.prod_congr rfl (fun t _ ↦ show xA + algebraMap (ZMod p) _ t * ω =
      (-ω) * ((-xA / ω) - algebraMap (ZMod p) _ t) by field_simp [hω]; ring),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card p,
    ← pow_prime_sub_eq_prod_sub_zmod (-xA / ω), h1, h2]
  field_simp [hω, hsω]; ring

/-- Horizontal strip product formula `\label{eq:omega-horizontal-strip}` in
`QuadraticAlgebra (ZMod p) a b`. -/
theorem order_horizontal_strip_zmod {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) (y : ZMod p) :
    (∏ t : ZMod p,
        (algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a b) t +
          algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a b) y * ω) =
      (star ω - ω) * algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a b) y) ∧
    ((star ω - ω : QuadraticAlgebra (ZMod p) a b) ≠ 0) := by
  have hpOdd : Odd p := Nat.odd_iff.mpr
    (hp.out.eq_two_or_odd.resolve_left (ne_two_of_legendreSym_eq_neg_one hleg))
  have hdiff : (star ω - ω : QuadraticAlgebra (ZMod p) a b) ≠ 0 := fun h0 ↦
    two_zmod_ne_zero hleg
      (by linear_combination -(by simpa using congrArg im h0 : (-1 - 1 : ZMod p) = 0))
  refine ⟨?_, hdiff⟩
  let yA := algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a b) y
  have hyp : yA ^ p = yA := by dsimp only [yA]; rw [← map_pow, ZMod.pow_card]
  rw [Finset.prod_congr rfl (fun t _ ↦ show algebraMap (ZMod p) _ t + yA * ω =
      (-1) * (-(yA * ω) - algebraMap (ZMod p) _ t) by ring),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card p,
    ← pow_prime_sub_eq_prod_sub_zmod (-(yA * ω)), hpOdd.neg_one_pow, neg_pow,
    hpOdd.neg_one_pow, mul_pow, pow_prime_eq_star_zmod hleg ω, hyp]
  ring

/-- Gaussian strip product formulas `\label{eq:strip-products}` in
`QuadraticAlgebra (ZMod p) (-1) 0` for $p \equiv 3 \pmod 4$. -/
theorem strip_products_zmod {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 3) (x y : ZMod p) :
    (∏ t : ZMod p,
        (algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) (-1) 0) x +
          algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) (-1) 0) t * ω) =
      2 * algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) (-1) 0) x) ∧
    (∏ t : ZMod p,
        (algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) (-1) 0) t +
          algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) (-1) 0) y * ω) =
      -2 * ω * algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) (-1) 0) y) := by
  have hleg := legendreSym_neg_four_of_mod_four_eq_three (p := p) hp4
  have hgen : ∀ (a₀ b₀ : ZMod p), a₀ = ((-1 : ℤ) : ZMod p) → b₀ = ((0 : ℤ) : ZMod p) →
      (∏ t : ZMod p, (algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a₀ b₀) x +
          algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a₀ b₀) t * ω) =
        2 * algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a₀ b₀) x) ∧
      (∏ t : ZMod p, (algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a₀ b₀) t +
          algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a₀ b₀) y * ω) =
        -2 * ω * algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a₀ b₀) y) := by
    rintro a₀ b₀ rfl rfl
    let _ := fact_forall_sq_ne_zmod hleg
    have hstar : star (ω : QuadraticAlgebra (ZMod p) ((-1 : ℤ) : ZMod p) ((0 : ℤ) : ZMod p)) =
        -ω := by ext <;> simp
    have hv := (order_vertical_strip_zmod hleg x).1
    have hh := (order_horizontal_strip_zmod hleg y).1
    rw [hstar, sub_neg_eq_add, ← two_mul,
      mul_div_cancel_right₀ _ (fun h0 ↦ one_ne_zero (congrArg im h0))] at hv
    rw [hstar, show (-ω - ω : QuadraticAlgebra (ZMod p) ((-1 : ℤ) : ZMod p) ((0 : ℤ) : ZMod p)) =
      -2 * ω by ring] at hh
    exact ⟨hv, hh⟩
  exact hgen (-1) 0 (by push_cast; rfl) (by push_cast; rfl)

private lemma prod_Icc_mul {α : Type*} [CommMonoid α] (p M : ℕ) (g : ℕ → α) :
    ∏ x ∈ Finset.Icc 1 (p * M), g x =
      ∏ r ∈ Finset.range M, ∏ x ∈ Finset.Icc (p * r + 1) (p * r + p), g x := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hu : Finset.Icc 1 (p * (M + 1)) =
        Finset.Icc 1 (p * M) ∪ Finset.Icc (p * M + 1) (p * M + p) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; rw [mul_add, mul_one]; omega
    rw [hu, Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega), ih, Finset.prod_range_succ]

private lemma prod_Icc_add_split {α : Type*} [CommMonoid α] (A B : ℕ) (g : ℕ → α) :
    ∏ x ∈ Finset.Icc 1 (A + B), g x =
      (∏ x ∈ Finset.Icc 1 A, g x) * ∏ x ∈ Finset.Icc (A + 1) (A + B), g x := by
  have hu : Finset.Icc 1 (A + B) = Finset.Icc 1 A ∪ Finset.Icc (A + 1) (A + B) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hu, Finset.prod_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Finset.mem_Icc] at h1 h2; omega)]

private lemma prod_Icc_shift_mul {α : Type*} [CommMonoid α] (A B : ℕ) (g : ℕ → α) :
    ∏ x ∈ Finset.Icc (A + 1) (A + B), g x = ∏ x' ∈ Finset.Icc 1 B, g (A + x') :=
  (Finset.prod_bij (fun x' _ ↦ A + x')
    (fun _ hx' ↦ by simp only [Finset.mem_Icc] at hx' ⊢; omega) (fun _ _ _ _ _ ↦ by omega)
    (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; exact ⟨x - A, Finset.mem_Icc.mpr
      ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)).symm

private lemma prod_Icc_algebraMap_zmod {a b : ℤ} {p : ℕ} (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) a b) (k : ZMod p) =
      (n.factorial : QuadraticAlgebra (ZMod p) a b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.prod_insert (by simp), ih, Nat.factorial_succ, Nat.cast_mul]
    simp only [map_natCast, mul_comm]

private lemma prod_Icc_strip_pow {a b : ℤ} {p : ℕ} (M c : ℕ)
    (f : ℕ → ℕ → QuadraticAlgebra (ZMod p) a b) (C : QuadraticAlgebra (ZMod p) a b)
    (h : ∀ s ∈ Finset.range M, ∀ k ∈ Finset.Icc 1 c,
      ∏ t ∈ Finset.Icc (p * s + 1) (p * s + p), f k t =
        C * algebraMap (ZMod p) _ (k : ZMod p)) :
    ∏ k ∈ Finset.Icc 1 c, ∏ t ∈ Finset.Icc 1 (p * M), f k t =
      (C ^ c * (c.factorial : QuadraticAlgebra (ZMod p) a b)) ^ M := by
  simp_rw [prod_Icc_mul p M]; rw [Finset.prod_comm]
  have h1 : ∀ s ∈ Finset.range M,
      ∏ k ∈ Finset.Icc 1 c, ∏ t ∈ Finset.Icc (p * s + 1) (p * s + p), f k t =
        C ^ c * (c.factorial : QuadraticAlgebra (ZMod p) a b) := fun s hs ↦ by
    rw [Finset.prod_congr rfl (h s hs), Finset.prod_mul_distrib, Finset.prod_const,
      Nat.card_Icc, Nat.add_sub_cancel, prod_Icc_algebraMap_zmod]
  rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_range]

private lemma not_dvd_shifted_Icc {p M c x' : ℕ} (hc : c < p) (hx' : x' ∈ Finset.Icc 1 c) :
    ¬ p ∣ (p * M + x') := fun hdvd ↦ by
  simp only [Finset.mem_Icc] at hx'
  have := Nat.le_of_dvd hx'.1 ((Nat.dvd_add_right (dvd_mul_right p M)).mp hdvd); omega

private lemma fact_forall_sq_ne_rat_of_legendreSym {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) :
    Fact (∀ r : ℚ, r ^ 2 ≠ (a : ℚ) + (b : ℚ) * r) := by
  refine ⟨isField_iff_forall_sq_ne.mp (isField_iff_not_isSquare_discr.mpr ?_)⟩
  rintro ⟨r, hr⟩
  refine not_isSquare_discr_padic hleg ⟨(r : ℚ_[p]), ?_⟩
  rw [discr_intCast] at hr ⊢
  simpa [Rat.cast_intCast] using congrArg (Rat.cast : ℚ → ℚ_[p]) hr

private lemma imi_map {a b : ℤ} (M : ℕ) (z : QuadraticAlgebra ℤ a b) :
    IsModIntegral M (mapRingHom (Int.castRingHom ℚ) a b z) :=
  isModIntegral_iff.mpr ⟨Rat.isModIntegral_intCast M z.re, Rat.isModIntegral_intCast M z.im⟩

private lemma imi_mul {a b : ℤ} {M : ℕ} {x y : QuadraticAlgebra ℚ a b}
    (hx : IsModIntegral M x) (hy : IsModIntegral M y) : IsModIntegral M (x * y) :=
  hx.mul (Rat.isModIntegral_intCast M a) (Rat.isModIntegral_intCast M b) hy

private lemma imi_pow {a b : ℤ} {M : ℕ} {x : QuadraticAlgebra ℚ a b}
    (hx : IsModIntegral M x) (n : ℕ) : IsModIntegral M (x ^ n) :=
  hx.pow (Rat.isModIntegral_intCast M a) (Rat.isModIntegral_intCast M b) n

private lemma mapRingHom_mk_nat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) (x y : ℕ) : mapRingHom f a b ⟨(x : R), (y : R)⟩ = ⟨(x : S), (y : S)⟩ := by
  ext <;> exact map_natCast f _

private lemma zmodOf_mapRingHom_intCast {a b : ℤ} (M : ℕ) (z : QuadraticAlgebra ℤ a b) :
    zmodOf M (mapRingHom (Int.castRingHom ℚ) a b z) =
      mapRingHom (Int.castRingHom (ZMod M)) a b z := by
  rw [show mapRingHom (Int.castRingHom ℚ) a b z = (z.re : QuadraticAlgebra ℚ a b) +
      (z.im : QuadraticAlgebra ℚ a b) * ω by ext <;> simp <;> rfl,
    show mapRingHom (Int.castRingHom (ZMod M)) a b z = (z.re : QuadraticAlgebra (ZMod M) a b) +
      (z.im : QuadraticAlgebra (ZMod M) a b) * ω by ext <;> simp <;> rfl,
    zmodOf_add (isModIntegral_intCast M z.re)
      (imi_mul (isModIntegral_intCast M z.im) (isModIntegral_omega M)),
    zmodOf_mul (isModIntegral_intCast M z.im) (isModIntegral_omega M),
    zmodOf_intCast, zmodOf_intCast, zmodOf_omega]

private lemma zmodOf_sub {a b : ℤ} {M : ℕ} {x y : QuadraticAlgebra ℚ a b}
    (hx : IsModIntegral M x) (hy : IsModIntegral M y) :
    zmodOf M (x - y) = zmodOf M x - zmodOf M y := by
  have hneg : zmodOf M (-y) = -zmodOf M y :=
    eq_neg_iff_add_eq_zero.mpr <| by rw [← zmodOf_add hy.neg hy, neg_add_cancel, zmodOf_zero]
  rw [sub_eq_add_neg, zmodOf_add hx hy.neg, hneg, ← sub_eq_add_neg]

private lemma zmodOf_pow {a b : ℤ} {M : ℕ} {x : QuadraticAlgebra ℚ a b}
    (hx : IsModIntegral M x) (n : ℕ) : zmodOf M (x ^ n) = (zmodOf M x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, zmodOf_mul (imi_pow hx n) hx, ih]

private lemma zmodOf_mul3 {a b : ℤ} {M : ℕ} {x y z : QuadraticAlgebra ℚ a b}
    (hx : IsModIntegral M x) (hy : IsModIntegral M y) (hz : IsModIntegral M z) :
    zmodOf M (x * y * z) = zmodOf M x * zmodOf M y * zmodOf M z := by
  rw [zmodOf_mul (imi_mul hx hy) hz, zmodOf_mul hx hy]

private lemma zmodOf_mul4 {a b : ℤ} {M : ℕ} {w x y z : QuadraticAlgebra ℚ a b}
    (hw : IsModIntegral M w) (hx : IsModIntegral M x)
    (hy : IsModIntegral M y) (hz : IsModIntegral M z) :
    zmodOf M (w * x * y * z) = zmodOf M w * zmodOf M x * zmodOf M y * zmodOf M z := by
  rw [zmodOf_mul (imi_mul (imi_mul hw hx) hy) hz, zmodOf_mul3 hw hx hy]

private lemma zmodOf_star_omega {a b : ℤ} (M : ℕ) :
    zmodOf M (star (ω : QuadraticAlgebra ℚ a b)) = star (ω : QuadraticAlgebra (ZMod M) a b) := by
  rw [show star (ω : QuadraticAlgebra ℚ a b) = (b : QuadraticAlgebra ℚ a b) - ω by ext <;> simp,
    show star (ω : QuadraticAlgebra (ZMod M) a b) = (b : QuadraticAlgebra (ZMod M) a b) - ω by
      ext <;> simp,
    zmodOf_sub (isModIntegral_intCast M b) (isModIntegral_omega M), zmodOf_intCast, zmodOf_omega]

private lemma isModIntegral_omega_inv {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) :
    IsModIntegral p (ω : QuadraticAlgebra ℚ a b)⁻¹ := by
  let _ := fact_forall_sq_ne_rat_of_legendreSym hleg
  have hω0 : (ω : QuadraticAlgebra ℚ a b) ≠ 0 := fun h0 ↦ one_ne_zero (congrArg im h0)
  have hnorm : (norm (ω : QuadraticAlgebra ℚ a b)).num.natAbs.Coprime p := by
    rw [show norm (ω : QuadraticAlgebra ℚ a b) = ((-a : ℤ) : ℚ) by simp [norm_def],
      Rat.num_intCast, Int.natAbs_neg, Nat.coprime_comm]
    refine hp.out.coprime_iff_not_dvd.mpr fun hdv ↦ ?_
    have ha0 : (a : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr (Int.natCast_dvd.mpr hdv)
    exact (legendreSym.eq_neg_one_iff p).mp hleg ⟨(b : ZMod p), by
      rw [discr_def]; push_cast; rw [ha0]; ring⟩
  exact isModIntegral_inv_of_coprime_norm (Rat.isModIntegral_intCast p b) hω0
    (isModIntegral_omega p) hnorm

private lemma zmodOf_baileyUnitProd_eq {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) (M N c d : ℕ) (hc : c < p) (hd : d < p) :
    let _ := fact_forall_sq_ne_zmod hleg
    zmodOf p (mapRingHom (Int.castRingHom ℚ) a b (baileyUnitProd a b p M N c d)) =
      (-1 : QuadraticAlgebra (ZMod p) a b) ^ (M * N) *
        ((((ω - star ω) / ω : QuadraticAlgebra (ZMod p) a b) ^ c *
          (c.factorial : QuadraticAlgebra (ZMod p) a b)) ^ N) *
        (((star ω - ω : QuadraticAlgebra (ZMod p) a b) ^ d *
          (d.factorial : QuadraticAlgebra (ZMod p) a b)) ^ M) *
        mapRingHom (Int.castRingHom (ZMod p)) a b (orderRectFactorial a b c d) := by
  intro _; rw [zmodOf_mapRingHom_intCast]
  let φZ := mapRingHom (Int.castRingHom (ZMod p)) a b
  let f : ℕ → ℕ → QuadraticAlgebra (ZMod p) a b := fun x y ↦
    if p ∣ x ∧ p ∣ y then 1 else ⟨(x : ZMod p), (y : ZMod p)⟩
  have hf_map : φZ (baileyUnitProd a b p M N c d) =
      ∏ x ∈ Finset.Icc 1 (p * M + c), ∏ y ∈ Finset.Icc 1 (p * N + d), f x y := by
    rw [baileyUnitProd_def, map_prod]; refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [map_prod]; refine Finset.prod_congr rfl fun y _ ↦ ?_
    by_cases h : p ∣ x ∧ p ∣ y
    · simp [f, h, Int.natCast_dvd_natCast.mpr h.1, Int.natCast_dvd_natCast.mpr h.2]
    · have h' : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y) := fun ⟨h1, h2⟩ ↦
        h ⟨Int.natCast_dvd_natCast.mp h1, Int.natCast_dvd_natCast.mp h2⟩
      simp only [f, h, h', ↓reduceIte]; exact mapRingHom_mk_nat _ _ _ x y
  rw [hf_map, prod_Icc_add_split]
  simp_rw [prod_Icc_add_split (p * N) d, Finset.prod_mul_distrib]
  have hMain : (∏ x ∈ Finset.Icc 1 (p * M), ∏ y ∈ Finset.Icc 1 (p * N), f x y) =
      (-1 : QuadraticAlgebra (ZMod p) a b) ^ (M * N) := by
    rw [prod_Icc_mul p M]
    have hrow : ∀ r ∈ Finset.range M,
        (∏ x ∈ Finset.Icc (p * r + 1) (p * r + p), ∏ y ∈ Finset.Icc 1 (p * N), f x y) =
          (-1) ^ N := fun r _ ↦ by
      rw [Finset.prod_comm, prod_Icc_mul p N, Finset.prod_congr rfl fun s _ ↦ Finset.prod_comm]
      have hblk : ∀ s ∈ Finset.range N, (∏ x ∈ Finset.Icc (p * r + 1) (p * r + p),
          ∏ y ∈ Finset.Icc (p * s + 1) (p * s + p), f x y) = -1 := fun s _ ↦ by
        rw [← Finset.prod_product', ← order_shifted_unitBlock_prod_zmod hleg r s,
          Finset.prod_filter]
        exact Finset.prod_congr rfl fun xy _ ↦ by
          by_cases hxy : p ∣ xy.1 ∧ p ∣ xy.2 <;> simp [f, hxy]
      rw [Finset.prod_congr rfl hblk, Finset.prod_const, Finset.card_range]
    rw [Finset.prod_congr rfl hrow, Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
  have hVert : (∏ x ∈ Finset.Icc (p * M + 1) (p * M + c), ∏ y ∈ Finset.Icc 1 (p * N), f x y) =
      ((((ω - star ω) / ω : QuadraticAlgebra (ZMod p) a b) ^ c *
        (c.factorial : QuadraticAlgebra (ZMod p) a b)) ^ N) := by
    rw [prod_Icc_shift_mul]
    refine (Finset.prod_congr rfl fun x' hx' ↦ Finset.prod_congr rfl fun y _ ↦ ?_).trans
      (prod_Icc_strip_pow N c (fun x' y ↦ algebraMap (ZMod p) _ (x' : ZMod p) +
        algebraMap (ZMod p) _ (y : ZMod p) * ω) _ fun s _ x' _ ↦ ?_)
    · simp only [f, not_dvd_shifted_Icc hc hx', false_and]; ext <;> simp
    · rw [prod_shifted_Icc_zmod s (fun t ↦
          algebraMap (ZMod p) _ (x' : ZMod p) + algebraMap (ZMod p) _ t * ω)]
      exact (order_vertical_strip_zmod hleg (x' : ZMod p)).1
  have hHoriz : (∏ x ∈ Finset.Icc 1 (p * M), ∏ y ∈ Finset.Icc (p * N + 1) (p * N + d), f x y) =
      (((star ω - ω : QuadraticAlgebra (ZMod p) a b) ^ d *
        (d.factorial : QuadraticAlgebra (ZMod p) a b)) ^ M) := by
    rw [Finset.prod_comm, prod_Icc_shift_mul]
    refine (Finset.prod_congr rfl fun y' hy' ↦ Finset.prod_congr rfl fun x _ ↦ ?_).trans
      (prod_Icc_strip_pow M d (fun y' x ↦ algebraMap (ZMod p) _ (x : ZMod p) +
        algebraMap (ZMod p) _ (y' : ZMod p) * ω) _ fun r _ y' _ ↦ ?_)
    · simp only [f, not_dvd_shifted_Icc hd hy', and_false]; ext <;> simp
    · rw [prod_shifted_Icc_zmod r (fun t ↦
          algebraMap (ZMod p) _ t + algebraMap (ZMod p) _ (y' : ZMod p) * ω)]
      exact (order_horizontal_strip_zmod hleg (y' : ZMod p)).1
  have hCorner : (∏ x ∈ Finset.Icc (p * M + 1) (p * M + c),
        ∏ y ∈ Finset.Icc (p * N + 1) (p * N + d), f x y) = φZ (orderRectFactorial a b c d) := by
    rw [orderRectFactorial_def, map_prod, prod_Icc_shift_mul]
    refine Finset.prod_congr rfl fun x' hx' ↦ ?_; rw [map_prod, prod_Icc_shift_mul]
    exact Finset.prod_congr rfl fun y' _ ↦ by
      simp only [f, not_dvd_shifted_Icc hc hx', false_and, ↓reduceIte]
      rw [mapRingHom_mk_nat]; ext <;> simp
  rw [hMain, hVert, hHoriz, hCorner]; ring

/-- General quadratic-order congruence modulo $p$ for `baileyUnitProd a b p M N c d` (`c, d < p`).
-/
theorem orderBaileyUnitProd_mod_p (a b : ℤ) {p : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) (M N c d : ℕ) (hc : c < p) (hd : d < p) :
    QModEq p (mapRingHom (Int.castRingHom ℚ) a b (baileyUnitProd a b p M N c d))
      ((-1 : QuadraticAlgebra ℚ a b) ^ (M * N) *
        ((((ω - star ω) / ω : QuadraticAlgebra ℚ a b) ^ c *
          (c.factorial : QuadraticAlgebra ℚ a b)) ^ N) *
        (((star ω - ω : QuadraticAlgebra ℚ a b) ^ d *
          (d.factorial : QuadraticAlgebra ℚ a b)) ^ M) *
        mapRingHom (Int.castRingHom ℚ) a b (orderRectFactorial a b c d)) := by
  let _ := fact_forall_sq_ne_rat_of_legendreSym hleg
  let _ := fact_forall_sq_ne_zmod hleg
  have hbωInt := IsModIntegral.star (a := a) (b := b)
    (Rat.isModIntegral_intCast p b) (isModIntegral_omega p)
  have hωInvInt := isModIntegral_omega_inv hleg
  have hvcInt : IsModIntegral p ((ω - star ω) / ω : QuadraticAlgebra ℚ a b) := by
    rw [div_eq_mul_inv]; exact imi_mul ((isModIntegral_omega p).sub hbωInt) hωInvInt
  have hhcInt : IsModIntegral p (star ω - ω : QuadraticAlgebra ℚ a b) :=
    hbωInt.sub (isModIntegral_omega p)
  have h1Int := imi_pow (a := a) (b := b) (isModIntegral_one p).neg (M * N)
  have h2Int : IsModIntegral p ((((ω - star ω) / ω : QuadraticAlgebra ℚ a b) ^ c *
      (c.factorial : QuadraticAlgebra ℚ a b)) ^ N) :=
    imi_pow (imi_mul (imi_pow hvcInt c) (isModIntegral_natCast p c.factorial)) N
  have h3Int : IsModIntegral p (((star ω - ω : QuadraticAlgebra ℚ a b) ^ d *
      (d.factorial : QuadraticAlgebra ℚ a b)) ^ M) :=
    imi_pow (imi_mul (imi_pow hhcInt d) (isModIntegral_natCast p d.factorial)) M
  have h4Int := imi_map (a := a) (b := b) p (orderRectFactorial a b c d)
  rw [qModEq_iff_zmodOf_eq (imi_map p _) (imi_mul (imi_mul (imi_mul h1Int h2Int) h3Int) h4Int)]
  have hω0 : (ω : QuadraticAlgebra (ZMod p) a b) ≠ 0 := fun h0 ↦ one_ne_zero (congrArg im h0)
  have hωInvZ : zmodOf p (ω : QuadraticAlgebra ℚ a b)⁻¹ =
      (ω : QuadraticAlgebra (ZMod p) a b)⁻¹ := mul_left_cancel₀ hω0 <| by
    rw [mul_inv_cancel₀ hω0, ← zmodOf_omega p, ← zmodOf_mul (isModIntegral_omega p) hωInvInt,
      mul_inv_cancel₀ (fun h0 ↦ one_ne_zero (congrArg im h0)), zmodOf_one]
  have hvcZ : zmodOf p ((ω - star ω) / ω : QuadraticAlgebra ℚ a b) =
      ((ω - star ω) / ω : QuadraticAlgebra (ZMod p) a b) := by
    rw [div_eq_mul_inv, zmodOf_mul ((isModIntegral_omega p).sub hbωInt) hωInvInt,
      zmodOf_sub (isModIntegral_omega p) hbωInt, zmodOf_star_omega p, zmodOf_omega, hωInvZ,
      ← div_eq_mul_inv]
  have hhcZ : zmodOf p (star ω - ω : QuadraticAlgebra ℚ a b) =
      (star ω - ω : QuadraticAlgebra (ZMod p) a b) := by
    rw [zmodOf_sub hbωInt (isModIntegral_omega p), zmodOf_star_omega p, zmodOf_omega]
  have hneg1 : zmodOf p (-1 : QuadraticAlgebra ℚ a b) = -1 := by
    simpa using zmodOf_intCast (a := a) (b := b) p (-1)
  rw [zmodOf_baileyUnitProd_eq hleg M N c d hc hd, zmodOf_mul4 h1Int h2Int h3Int h4Int,
    zmodOf_pow (isModIntegral_one p).neg, hneg1,
    zmodOf_pow (imi_mul (imi_pow hvcInt c) (isModIntegral_natCast p c.factorial)),
    zmodOf_mul (imi_pow hvcInt c) (isModIntegral_natCast p c.factorial), zmodOf_pow hvcInt, hvcZ,
    zmodOf_natCast, zmodOf_pow (imi_mul (imi_pow hhcInt d) (isModIntegral_natCast p d.factorial)),
    zmodOf_mul (imi_pow hhcInt d) (isModIntegral_natCast p d.factorial), zmodOf_pow hhcInt, hhcZ,
    zmodOf_natCast, zmodOf_mapRingHom_intCast]

/-- Unit-product congruence modulo $p$ `\label{lem:unit-product-mod-p}` for `(a, b) = (-1, 0)`
and $p \equiv 3 \pmod 4$. -/
theorem baileyUnitProd_mod_p {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (M N a b : ℕ) (ha : a < p) (hb : b < p) :
    QModEq p (rectToRat (baileyUnitProd (-1) 0 p M N a b))
      ((-1 : QuadraticAlgebra ℚ (-1) 0) ^ (M * N) *
        rectToRat (baileyStripX a) ^ N *
        rectToRat (baileyStripY b) ^ M *
        rectToRat (rectFactorial a b)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + 0 * r) := ⟨fun r hr ↦ by nlinarith [sq_nonneg r]⟩
  have hstar : star (ω : QuadraticAlgebra ℚ (-1) 0) = -ω := by ext <;> simp
  have hvc : ((ω - star ω) / ω : QuadraticAlgebra ℚ (-1) 0) = 2 := by
    rw [hstar, sub_neg_eq_add, ← two_mul,
      mul_div_cancel_right₀ _ (fun h0 ↦ one_ne_zero (congrArg im h0))]
  have hhc : (star ω - ω : QuadraticAlgebra ℚ (-1) 0) = -2 * ω := by rw [hstar]; ring
  have hω_rat : rectToRat ω = ω := by ext <;> simp [rectToRat_def]
  rw [show rectToRat (baileyStripX a) =
      (2 : QuadraticAlgebra ℚ (-1) 0) ^ a * (a.factorial : QuadraticAlgebra ℚ (-1) 0) by
      rw [baileyStripX_def, map_mul, map_pow, map_natCast, map_ofNat],
    show rectToRat (baileyStripY b) = ((-2 : QuadraticAlgebra ℚ (-1) 0) * ω) ^ b *
      (b.factorial : QuadraticAlgebra ℚ (-1) 0) by
      rw [baileyStripY_def, map_mul, map_pow, map_mul, map_neg, map_ofNat, hω_rat, map_natCast],
    rectToRat_eq_mapRingHom, rectFactorial_def, ← hhc, ← hvc]
  exact orderBaileyUnitProd_mod_p (-1) 0
    (legendreSym_neg_four_of_mod_four_eq_three (p := p) hp4) M N a b ha hb

end StripProductsAndUnitBlock

/-! ### 3. Main Rectangular Bailey-Type Congruences -/

section BaileyCongruences

private lemma prod_Icc_zmod_ne_zero {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) {c d : ℕ} (hc : c < p) :
    mapRingHom (Int.castRingHom (ZMod p)) a b (orderRectFactorial a b c d) ≠ 0 := by
  let _ := fact_forall_sq_ne_zmod hleg
  rw [orderRectFactorial_def, map_prod, Finset.prod_ne_zero_iff]
  intro x hx; rw [map_prod, Finset.prod_ne_zero_iff]; intro y _ h0
  simp only [Finset.mem_Icc] at hx
  have hre : ((x : ℤ) : ZMod p) = 0 := congrArg re h0
  rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at hre
  have := Nat.le_of_dvd hx.1 hre; omega

private lemma factorial_zmod_ne_zero {a b : ℤ} {p : ℕ} [hp : Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) {c : ℕ} (hc : c < p) :
    (c.factorial : QuadraticAlgebra (ZMod p) a b) ≠ 0 := by
  let _ := fact_forall_sq_ne_zmod hleg
  intro h0
  exact (hp.out.dvd_factorial.not.mpr (by omega))
    ((ZMod.natCast_eq_zero_iff c.factorial p).mp (by simpa using congrArg re h0))

private lemma strip_binom_cancel_zmod {a b : ℤ} {p : ℕ}
    (v : QuadraticAlgebra (ZMod p) a b) {M N c d : ℕ} (hNM : N ≤ M) (hdc : d ≤ c) :
    (v ^ c * (c.factorial : QuadraticAlgebra (ZMod p) a b)) ^ M *
        (v ^ (c - d) * ((c - d).factorial : QuadraticAlgebra (ZMod p) a b)) ^ (M - N) =
      (c.choose d : QuadraticAlgebra (ZMod p) a b) ^ N *
        ((v ^ (c - d) * ((c - d).factorial : QuadraticAlgebra (ZMod p) a b)) ^ M *
          (v ^ c * (c.factorial : QuadraticAlgebra (ZMod p) a b)) ^ (M - N) *
          (v ^ d * (d.factorial : QuadraticAlgebra (ZMod p) a b)) ^ N) := by
  let F : ℕ → QuadraticAlgebra (ZMod p) a b := fun k ↦ k.factorial
  have hfacN := congrArg (· ^ N) (show F c = (c.choose d : QuadraticAlgebra (ZMod p) a b) *
      F d * F (c - d) by
    simpa [F, Nat.cast_mul] using congrArg (Nat.cast : ℕ → QuadraticAlgebra (ZMod p) a b)
      (Nat.choose_mul_factorial_mul_factorial hdc).symm)
  have hExp : c * M + (c - d) * (M - N) = (c - d) * M + c * (M - N) + d * N := by
    zify [hdc, hNM]; ring
  have hpow : ∀ z : QuadraticAlgebra (ZMod p) a b, z ^ M = z ^ (M - N) * z ^ N := fun z ↦ by
    rw [← pow_add, Nat.sub_add_cancel hNM]
  simp only [mul_pow, ← pow_mul] at hfacN ⊢
  calc v ^ (c * M) * F c ^ M * (v ^ ((c - d) * (M - N)) * F (c - d) ^ (M - N))
      = v ^ (c * M + (c - d) * (M - N)) * (F c ^ (M - N) * F c ^ N * F (c - d) ^ (M - N)) := by
        rw [← hpow (F c), pow_add]; ring
    _ = _ := by rw [hExp, hfacN, hpow (F (c - d)), pow_add, pow_add]; ring

private lemma isModIntegral_bailey_rhs {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) {A B C D α β γ δ : ℕ}
    (hCA : C ≤ A) (hDB : D ≤ B) (hγα : γ ≤ α) (hδβ : δ ≤ β) :
    IsModIntegral p (orderRectBinom a b A B C D * orderRectBinom a b α β γ δ *
      ((α.choose γ : ℚ) : QuadraticAlgebra ℚ a b) ^ D *
      ((β.choose δ : ℚ) : QuadraticAlgebra ℚ a b) ^ C) :=
  imi_mul (imi_mul (imi_mul (orderRectBinom_isModIntegral hleg hCA hDB)
    (orderRectBinom_isModIntegral hleg hγα hδβ))
    (imi_pow (isModIntegral_natCast p (α.choose γ) :
      IsModIntegral p ((α.choose γ : ℚ) : QuadraticAlgebra ℚ a b)) D))
    (imi_pow (isModIntegral_natCast p (β.choose δ) :
      IsModIntegral p ((β.choose δ : ℚ) : QuadraticAlgebra ℚ a b)) C)

/-- Unconditional quadratic-order Bailey-type congruence modulo $p$, proving
`\label{conj:omega-bailey}` under standard Lean axioms for every `discr a b < 0`, prime `p` with
`legendreSym p (discr a b) = -1`, and `C ≤ A`, `D ≤ B`, `γ ≤ α ≤ p - 1`, `δ ≤ β ≤ p - 1`
(generalizing `5 < p`, `¬ (p : ℤ) ∣ discr a b`, and `1 ≤ C, D, γ, δ`). -/
theorem order_bailey_congruence {a b : ℤ} (hd : discr a b < 0) {p : ℕ} [hp : Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) {A B C D α β γ δ : ℕ}
    (hCA : C ≤ A) (hDB : D ≤ B) (hγα : γ ≤ α) (hα : α ≤ p - 1)
    (hδβ : δ ≤ β) (hβ : β ≤ p - 1) :
    QModEq p (orderRectBinom a b (p * A + α) (p * B + β) (p * C + γ) (p * D + δ))
      (orderRectBinom a b A B C D * orderRectBinom a b α β γ δ *
        ((α.choose γ : ℚ) : QuadraticAlgebra ℚ a b) ^ D *
        ((β.choose δ : ℚ) : QuadraticAlgebra ℚ a b) ^ C) := by
  let _ := fact_forall_sq_ne_rat_of_legendreSym hleg
  let _ := fact_forall_sq_ne_zmod hleg
  have hp0 := hp.out.pos
  have ⟨hαp, hβp, hαγp, hβδp, hγp, hδp⟩ :
      α < p ∧ β < p ∧ α - γ < p ∧ β - δ < p ∧ γ < p ∧ δ < p := by omega
  have hCA_big : p * C + γ ≤ p * A + α := Nat.add_le_add (Nat.mul_le_mul_left p hCA) hγα
  have hDB_big : p * D + δ ≤ p * B + β := Nat.add_le_add (Nat.mul_le_mul_left p hDB) hδβ
  have hsub_A : (p * A + α) - (p * C + γ) = p * (A - C) + (α - γ) := by
    zify [hCA, hγα, hCA_big]; ring
  have hsub_B : (p * B + β) - (p * D + δ) = p * (B - D) + (β - δ) := by
    zify [hDB, hδβ, hDB_big]; ring
  have hLHSInt := orderRectBinom_isModIntegral hleg hCA_big hDB_big
  have hR1Int := orderRectBinom_isModIntegral hleg hCA hDB
  have hR2Int := orderRectBinom_isModIntegral hleg hγα hδβ
  rw [qModEq_iff_zmodOf_eq hLHSInt (isModIntegral_bailey_rhs hleg hCA hDB hγα hδβ)]
  let φ := mapRingHom (Int.castRingHom ℚ) a b
  let φZ := mapRingHom (Int.castRingHom (ZMod p)) a b
  let P := orderRectFactorial a b
  let V := baileyUnitProd a b p
  let pA : QuadraticAlgebra ℚ a b := p
  have hPne : ∀ X Y : ℕ, φ (P X Y) ≠ 0 := fun X Y ↦ mapRingHom_orderRectFactorial_ne_zero hd X Y
  have hRec : ∀ {X Y Z W : ℕ}, Z ≤ X → W ≤ Y →
      φ (P X Y) * φ (P (X - Z) (Y - W)) =
        orderRectBinom a b X Y Z W * (φ (P (X - Z) Y) * φ (P X (Y - W)) * φ (P Z W)) :=
    fun hZX hWY ↦ by
      rw [orderRectBinom_eq_rectFactorial_div hd hZX hWY,
        div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (hPne _ _) (hPne _ _)) (hPne _ _))]
  have hBigMul := (hRec hCA_big hDB_big).symm; rw [hsub_A, hsub_B] at hBigMul
  have hsplit_eq : ∀ M N c d : ℕ, c < p → d < p →
      φ (P (p * M + c) (p * N + d)) = pA ^ (M * N) * φ (P M N) * φ (V M N c d) :=
    fun M N c d hc hd ↦ by
      simpa only [map_mul, map_pow, map_natCast] using
        congrArg φ (orderRectFactorial_splitting a b p M N c d hc hd)
  rw [hsplit_eq A B α β hαp hβp, hsplit_eq (A - C) (B - D) (α - γ) (β - δ) hαγp hβδp,
    hsplit_eq (A - C) B (α - γ) β hαγp hβp, hsplit_eq A (B - D) α (β - δ) hαp hβδp,
    hsplit_eq C D γ δ hγp hδp] at hBigMul
  have hExp : A * B + (A - C) * (B - D) = (A - C) * B + A * (B - D) + C * D := by
    zify [hCA, hDB]; ring
  let K : QuadraticAlgebra ℚ a b :=
    pA ^ ((A - C) * B + A * (B - D) + C * D) * (φ (P (A - C) B) * φ (P A (B - D)) * φ (P C D))
  have hKne : K ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    (mul_ne_zero (mul_ne_zero (hPne _ _) (hPne _ _)) (hPne _ _))
  let U_num : QuadraticAlgebra ℚ a b := φ (V A B α β) * φ (V (A - C) (B - D) (α - γ) (β - δ))
  let U_den : QuadraticAlgebra ℚ a b :=
    φ (V (A - C) B (α - γ) β) * φ (V A (B - D) α (β - δ)) * φ (V C D γ δ)
  have hRatId : orderRectBinom a b (p * A + α) (p * B + β) (p * C + γ) (p * D + δ) * U_den =
      orderRectBinom a b A B C D * U_num := mul_right_cancel₀ hKne <| by
    calc orderRectBinom a b (p * A + α) (p * B + β) (p * C + γ) (p * D + δ) * U_den * K
        = orderRectBinom a b (p * A + α) (p * B + β) (p * C + γ) (p * D + δ) *
            ((pA ^ ((A - C) * B) * φ (P (A - C) B) * φ (V (A - C) B (α - γ) β)) *
              (pA ^ (A * (B - D)) * φ (P A (B - D)) * φ (V A (B - D) α (β - δ))) *
              (pA ^ (C * D) * φ (P C D) * φ (V C D γ δ))) := by
          simp only [K, U_den]; rw [pow_add, pow_add]; ring
      _ = pA ^ (A * B + (A - C) * (B - D)) * (φ (P A B) * φ (P (A - C) (B - D))) * U_num := by
          rw [hBigMul]; simp only [U_num, pow_add]; ring
      _ = orderRectBinom a b A B C D * U_num * K := by
          rw [hExp, hRec hCA hDB]; simp only [K]; ring
  have hZModId := congrArg (zmodOf p) hRatId
  rw [zmodOf_mul hLHSInt (imi_mul (imi_mul (imi_map p _) (imi_map p _)) (imi_map p _)),
    zmodOf_mul hR1Int (imi_mul (imi_map p _) (imi_map p _))] at hZModId
  have hDigZ := congrArg (zmodOf p) (hRec hγα hδβ)
  rw [zmodOf_mul (imi_map p _) (imi_map p _),
    zmodOf_mul hR2Int (imi_mul (imi_mul (imi_map p _) (imi_map p _)) (imi_map p _)),
    zmodOf_mul3 (imi_map p _) (imi_map p _) (imi_map p _)] at hDigZ
  simp only [zmodOf_mapRingHom_intCast] at hDigZ
  have hVne : ∀ M N c d : ℕ, c < p → d < p → zmodOf p (φ (V M N c d)) ≠ 0 :=
    fun M N c d hc' hd' ↦ by
      rw [zmodOf_baileyUnitProd_eq hleg M N c d hc' hd']
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp))
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (order_vertical_strip_zmod hleg 1).2)
          (factorial_zmod_ne_zero hleg hc'))))
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (order_horizontal_strip_zmod hleg 1).2)
          (factorial_zmod_ne_zero hleg hd')))) (prod_Icc_zmod_ne_zero hleg hc')
  have hUdenZ : zmodOf p U_den = zmodOf p (φ (V (A - C) B (α - γ) β)) *
      zmodOf p (φ (V A (B - D) α (β - δ))) * zmodOf p (φ (V C D γ δ)) :=
    zmodOf_mul3 (imi_map p _) (imi_map p _) (imi_map p _)
  have hUden_ne : zmodOf p U_den ≠ 0 := hUdenZ ▸ mul_ne_zero
    (mul_ne_zero (hVne _ _ _ _ hαγp hβp) (hVne _ _ _ _ hαp hβδp)) (hVne _ _ _ _ hγp hδp)
  have hCh : ∀ n : ℕ, IsModIntegral p ((n : ℚ) : QuadraticAlgebra ℚ a b) ∧
      zmodOf p ((n : ℚ) : QuadraticAlgebra ℚ a b) = n :=
    fun n ↦ ⟨isModIntegral_natCast p n, zmodOf_natCast p n⟩
  rw [zmodOf_mul4 hR1Int hR2Int (imi_pow (hCh _).1 D) (imi_pow (hCh _).1 C),
    zmodOf_pow (hCh _).1, zmodOf_pow (hCh _).1, (hCh _).2, (hCh _).2]
  apply mul_right_cancel₀ hUden_ne
  rw [hZModId, show zmodOf p U_num = zmodOf p (φ (V A B α β)) *
      zmodOf p (φ (V (A - C) (B - D) (α - γ) (β - δ))) from
      zmodOf_mul (imi_map p _) (imi_map p _),
    hUdenZ, zmodOf_baileyUnitProd_eq hleg A B α β hαp hβp,
    zmodOf_baileyUnitProd_eq hleg (A - C) (B - D) (α - γ) (β - δ) hαγp hβδp,
    zmodOf_baileyUnitProd_eq hleg (A - C) B (α - γ) β hαγp hβp,
    zmodOf_baileyUnitProd_eq hleg A (B - D) α (β - δ) hαp hβδp,
    zmodOf_baileyUnitProd_eq hleg C D γ δ hγp hδp]
  have hsign : (-1 : QuadraticAlgebra (ZMod p) a b) ^ (A * B) * (-1) ^ ((A - C) * (B - D)) =
      (-1) ^ ((A - C) * B) * (-1) ^ (A * (B - D)) * (-1) ^ (C * D) := by
    rw [← pow_add, ← pow_add, ← pow_add, hExp]
  have hRegroup : ∀ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : QuadraticAlgebra (ZMod p) a b,
      (x₁ * x₂ * x₃ * x₄) * (y₁ * y₂ * y₃ * y₄) = (x₁ * y₁) * (x₂ * y₂) * (x₃ * y₃) * (x₄ * y₄) :=
    fun _ _ _ _ _ _ _ _ ↦ by ring
  rw [hRegroup, hsign, strip_binom_cancel_zmod ((ω - star ω) / ω) hDB hγα,
    strip_binom_cancel_zmod (star ω - ω) hCA hδβ, hDigZ]; ring

/-- Rectangular Bailey-type congruence modulo $p$ `\label{thm:bailey}` for `p.Prime` and `p % 4
= 3` (generalized to `C ≤ A`, `D ≤ B`,
`γ ≤ α ≤ p - 1`, `δ ≤ β ≤ p - 1`). -/
theorem bailey_congruence {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    {A B C D α β γ δ : ℕ} (hCA : C ≤ A) (hDB : D ≤ B)
    (hγα : γ ≤ α) (hα : α ≤ p - 1) (hδβ : δ ≤ β) (hβ : β ≤ p - 1) :
    QModEq p (rectBinom (p * A + α) (p * B + β) (p * C + γ) (p * D + δ))
      (rectBinom A B C D * rectBinom α β γ δ *
        ((α.choose γ : ℚ) : QuadraticAlgebra ℚ (-1) 0) ^ D *
        ((β.choose δ : ℚ) : QuadraticAlgebra ℚ (-1) 0) ^ C) := by
  have : Fact p.Prime := ⟨hp⟩
  have hleg := legendreSym_neg_four_of_mod_four_eq_three (p := p) hp4
  have hd : discr (-1 : ℤ) 0 < 0 := by rw [discr_def]; decide
  rw [rectBinom_def, rectBinom_def, rectBinom_def]
  exact order_bailey_congruence hd hleg hCA hDB hγα hα hδβ hβ

/-- Unconditional $p$-adic order form of `\label{conj:omega-bailey}` in
`QuadraticAlgebra ℤ_[p] a b` (`\mathcal{O}_{\omega, p}`), derived from `order_bailey_congruence`
without requiring `5 < p`, `¬ (p : ℤ) ∣ discr a b`, or `1 ≤ C, D, γ, δ`. -/
theorem conj_omega_bailey {a b : ℤ} (hd : discr a b < 0) {p : ℕ} [Fact p.Prime]
    (hleg : legendreSym p (discr a b) = -1) {A B C D α β γ δ : ℕ}
    (hCA : C ≤ A) (hDB : D ≤ B) (hγα : γ ≤ α) (hα : α ≤ p - 1)
    (hδβ : δ ≤ β) (hβ : β ≤ p - 1) :
    let lhs := orderRectBinom a b (p * A + α) (p * B + β) (p * C + γ) (p * D + δ)
    let rhs := orderRectBinom a b A B C D * orderRectBinom a b α β γ δ *
      ((α.choose γ : ℚ) : QuadraticAlgebra ℚ a b) ^ D *
      ((β.choose δ : ℚ) : QuadraticAlgebra ℚ a b) ^ C
    ∃ (hl : IsModIntegral p lhs) (hr : IsModIntegral p rhs),
      (p : QuadraticAlgebra ℤ_[p] a b) ∣ padicLift lhs hl - padicLift rhs hr := by
  have hl := orderRectBinom_isModIntegral hleg
    (Nat.add_le_add (Nat.mul_le_mul_left p hCA) hγα)
    (Nat.add_le_add (Nat.mul_le_mul_left p hDB) hδβ)
  have hr := isModIntegral_bailey_rhs hleg hCA hDB hγα hδβ
  have hq := order_bailey_congruence hd hleg hCA hDB hγα hα hδβ hβ
  refine ⟨hl, hr, ?_⟩
  simpa using (qModEq_prime_pow_iff_dvd_padicLift (r := 1) hl hr).mp (by simpa using hq)

end BaileyCongruences

end Papers.arxiv_2608_00347
