module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonbin Kim, "Polychromatic blocks and
   explicit lower bounds for multicolour van der Waerden numbers", arXiv:2610.32000v1,
   https://arxiv.org/abs/2610.32000v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32000.CubicBurgess
public import Papers.arxiv_2610_32000.PowerResidueBlocks

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Window-Sum and Weil Threshold Bounds for Cubic Polychromatic Blocks

Formalization of parts (a) and (b) of Proposition `\label{prop:cubic}` from Section 6 of
Seonbin Kim, *Polychromatic blocks and explicit lower bounds for multicolour van der Waerden
numbers* (`main.tex`).

## Main declarations

- **Cubic primes, primitive roots, and characters**: `seven_le_of_prime_dvd_three_sub_one`,
  `prime_modEq_one_three_iff_dvd`, `exists_primitive_root_zmod_prime`, `exists_cubic_mulChar`,
  `isKPolychromatic_cubic_iff_forall_primRoot`.
- **Sufficient window-sum, Pólya–Vinogradov, and Burgess bounds (part (a))**:
  `window_sum_cyclicWindow_eq_fin`, `isKPolychromatic_cubic_of_window_sum_lt`,
  `window_sum_lt_of_sqrt_mul_log`, `isKPolychromatic_cubic_of_sqrt_mul_log`,
  `window_sum_lt_of_burgess`, `isKPolychromatic_cubic_of_le_rpow`.
- **Upper bound via Weil's bound (part (b))**: `not_isKPolychromatic_cubic_of_le`.

## Source correspondence

`main.tex`, Section 6 (`\label{prop:cubic}`):
- Part (a): `isKPolychromatic_cubic_of_window_sum_lt`, `isKPolychromatic_cubic_of_sqrt_mul_log`,
  `window_sum_lt_of_burgess`, `isKPolychromatic_cubic_of_le_rpow`.
- Part (b): `not_isKPolychromatic_cubic_of_le`.
-/

public section

open Filter Finset
open scoped BigOperators

namespace Papers.arxiv_2610_32000

/-! ### 1. Cubic primes, primitive roots, and character-colouring correspondence -/

/-- Every prime `q` satisfying `3 ∣ q - 1` is at least `7`. -/
theorem seven_le_of_prime_dvd_three_sub_one {q : ℕ} (hq : q.Prime) (h3 : 3 ∣ q - 1) : 7 ≤ q := by
  by_contra hlt
  have h2 := hq.two_le
  rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) with
      rfl | rfl | rfl | rfl | rfl
  · exact absurd h3 (by decide)
  · exact absurd h3 (by decide)
  · exact absurd hq (by decide)
  · exact absurd h3 (by decide)
  · exact absurd hq (by decide)

/-- For a prime `q`, `q ≡ 1 [MOD 3]` holds if and only if `3 ∣ q - 1`. -/
theorem prime_modEq_one_three_iff_dvd {q : ℕ} (hq : q.Prime) : q ≡ 1 [MOD 3] ↔ 3 ∣ q - 1 := by
  have h1 := hq.one_le
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by decide : 1 < 3), Nat.dvd_iff_mod_eq_zero]
  omega

/-- Every prime modulus `q` admits a primitive root generating `(ZMod q)ˣ`. -/
theorem exists_primitive_root_zmod_prime (q : ℕ) [Fact q.Prime] :
    ∃ g : (ZMod q)ˣ, ∀ x, x ∈ Subgroup.zpowers g := by
  have _ : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_prime (Fact.out : q.Prime)
  exact IsCyclic.exists_generator

private lemma cubic_root_sq_add_add_one {w : ℂ} (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) :
    w ^ 2 + w + 1 = 0 := by
  have hfac : (w - 1) * (w ^ 2 + w + 1) = 0 := by
    calc
      (w - 1) * (w ^ 2 + w + 1) = w ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hw3
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw1)

private lemma cubic_root_re_eq_neg_half {w : ℂ} (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) :
    w.re = -(1 / 2 : ℝ) := by
  have hsq := cubic_root_sq_add_add_one hw3 hw1
  have hn : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw3 (by decide)
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hn
  have hstar_mul : star w * w = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hn]; norm_num
  have hw2_mul : w ^ 2 * w = 1 := by rw [← pow_succ]; exact hw3
  have hstar_eq : star w = w ^ 2 := mul_right_cancel₀ hw0 (hstar_mul.trans hw2_mul.symm)
  have hadd : w + star w = ((2 * w.re : ℝ) : ℂ) := Complex.ext (by simp; ring) (by simp)
  have hsum : w + star w = -1 := by rw [hstar_eq]; linear_combination hsq
  have hre := congrArg Complex.re (hadd.symm.trans hsum)
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
  linarith

/-- Whenever `q` is prime and `3 ∣ q - 1`, there exists a cubic character
`χ : MulChar (ZMod q) ℂ` of exact order `3`. -/
theorem exists_cubic_mulChar {q : ℕ} [Fact q.Prime] (h3 : 3 ∣ q - 1) :
    ∃ χ : MulChar (ZMod q) ℂ, orderOf χ = 3 := by
  obtain ⟨g, hg⟩ := exists_primitive_root_zmod_prime q
  let ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  have hω_sq : ω ^ 2 + ω + 1 = 0 := Complex.ext (by
    simp only [ω, sq, Complex.add_re, Complex.mul_re, Complex.one_re]
    rw [show Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = (Real.sqrt 3) ^ 2 / 4 by ring,
      Real.sq_sqrt (by norm_num)]
    norm_num) (by simp [ω, sq]; ring)
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω_sq
  have hω1 : ω ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    norm_num [ω] at hre
  have hω0 : ω ≠ 0 := fun h ↦ by simp [h] at hω3
  let u : ℂˣ := Units.mk0 ω hω0
  have hu3 : u ^ 3 = 1 := Units.ext (by simpa [u] using hω3)
  have hord_g : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  let φ : (ZMod q)ˣ →* ℂˣ := monoidHomOfForallMemZpowers hg (g' := u) (by
    rw [hord_g, ← Nat.mul_div_cancel' h3]
    exact dvd_mul_of_dvd_left (orderOf_dvd_of_pow_eq_one hu3) _)
  let χ : MulChar (ZMod q) ℂ := MulChar.ofUnitHom φ
  have hχg : χ (g : ZMod q) = ω := by
    rw [MulChar.ofUnitHom_coe]
    simp [φ, u]
  have hχ3 : χ ^ 3 = 1 := by
    ext x
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, MulChar.ofUnitHom_coe,
      ← Units.val_pow_eq_pow_val]
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    rw [← zpow_natCast, map_zpow, monoidHomOfForallMemZpowers_apply_gen, ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast, hu3, one_zpow, Units.val_one]
  refine ⟨χ, (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hχ3)
    |>.resolve_left fun h1 ↦ hω1 ?_⟩
  have hg1 := congrArg (fun ψ : MulChar (ZMod q) ℂ ↦ ψ (g : ZMod q)) (orderOf_eq_one_iff.mp h1)
  simpa [hχg, MulChar.one_apply_coe] using hg1

private lemma mulChar_gen_pow_three_and_ne_one {q : ℕ} [Fact q.Prime] {g : (ZMod q)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) {χ : MulChar (ZMod q) ℂ} (hχ : orderOf χ = 3) :
    χ (g : ZMod q) ^ 3 = 1 ∧ χ (g : ZMod q) ≠ 1 := by
  have hχ3 : χ ^ 3 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have hg3 : χ (g : ZMod q) ^ 3 = 1 := by
    rw [← MulChar.pow_apply_coe χ 3 g, hχ3, MulChar.one_apply_coe]
  have hg1 : χ (g : ZMod q) ≠ 1 := fun h1 ↦ by
    have htriv : χ = 1 := MulChar.ext fun x ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      have hx : χ ((g ^ k : (ZMod q)ˣ) : ZMod q) = (χ (g : ZMod q)) ^ k := by
        change ((χ.toUnitHom (g ^ k) : ℂˣ) : ℂ) = ((χ.toUnitHom g : ℂˣ) : ℂ) ^ k
        rw [map_zpow, Units.val_zpow_eq_zpow_val]
      rw [hx, h1, one_zpow, MulChar.one_apply_coe]
    simp [htriv] at hχ
  exact ⟨hg3, hg1⟩

private lemma mulChar_apply_eq_pow_powerResidue {q : ℕ} [Fact q.Prime] {g : (ZMod q)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (h3 : 3 ∣ q - 1) (z : Fin 3) {χ : MulChar (ZMod q) ℂ}
    (hχ : orderOf χ = 3) {y : ZMod q} (hy : y ≠ 0) :
    χ y = χ (g : ZMod q) ^ (powerResidueColoring g hg h3 id z y).1 := by
  obtain ⟨hω3, _⟩ := mulChar_gen_pow_three_and_ne_one hg hχ
  obtain ⟨a, ha⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 y hy))
  dsimp only at ha
  have hay : (g : ZMod q) ^ a = y := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val ha
  have hidx : (discreteIndex g hg 3 h3 y).val = a % 3 := by
    rw [← hay, discreteIndex_pow_gen, ZMod.val_natCast]
  have hcol : (powerResidueColoring g hg h3 id z y).1 = a % 3 := by
    rw [powerResidueColoring_of_ne_zero g hg h3 id z hy]; exact hidx
  have hpow : χ y = χ (g : ZMod q) ^ a := by
    rw [← hay, ← Units.val_pow_eq_pow_val]
    change ((χ.toUnitHom (g ^ a) : ℂˣ) : ℂ) = ((χ.toUnitHom g : ℂˣ) : ℂ) ^ a
    rw [map_pow, Units.val_pow_eq_pow_val]
  rw [hpow, hcol]
  nth_rw 1 [← Nat.div_add_mod a 3]
  rw [pow_add, pow_mul, hω3, one_pow, one_mul]

private lemma mulChar_pow_three_eq_one' {q : ℕ} [Fact q.Prime] {χ : MulChar (ZMod q) ℂ}
    (hχ : orderOf χ = 3) {z : ZMod q} (hz : z ≠ 0) : χ z ^ 3 = 1 := by
  rw [← MulChar.pow_apply' χ (by decide : 3 ≠ 0) z, ← hχ, pow_orderOf_eq_one χ,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hz)]

private lemma mulChar_star_eq_sq' {q : ℕ} [Fact q.Prime] {χ : MulChar (ZMod q) ℂ}
    (hχ : orderOf χ = 3) (z : ZMod q) : star (χ z) = χ (z ^ 2) := by
  by_cases hz : z = 0
  · simp [hz, DirichletCharacter.map_zero' χ (Fact.out : q.Prime).ne_one]
  · have h3 := mulChar_pow_three_eq_one' hχ hz
    have hn : ‖χ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h3 (by decide)
    refine mul_right_cancel₀ (show χ z ≠ 0 from fun h0 ↦ by simp [h0] at hn) ?_
    rw [Complex.star_def, Complex.conj_mul', hn, ← map_mul, show z ^ 2 * z = z ^ 3 by ring,
      map_pow, h3]
    norm_num

private lemma zmodToFin_three_eq_id : zmodToFin (h := 3) (by decide) = id :=
  funext fun _ ↦ Fin.ext rfl

/-- For `m(0) = 0`, `k`-polychromaticity of the cubic-residue colouring does not depend on the
choice of primitive root `g`. -/
theorem isKPolychromatic_cubic_iff_forall_primRoot {q k : ℕ} [Fact q.Prime] (h3 : 3 ∣ q - 1) :
    (∃ (g : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g),
        IsKPolychromatic (k := k) (powerResidueColoring g hg h3 id 0)) ↔
      (∀ (g : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g),
        IsKPolychromatic (k := k) (powerResidueColoring g hg h3 id 0)) := by
  refine ⟨fun ⟨g₁, hg₁, hm₁⟩ g₂ hg₂ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, ha⟩ := mem_powers_iff_mem_zpowers.mpr (hg₂ g₁)
    obtain ⟨b, hb⟩ := mem_powers_iff_mem_zpowers.mpr (hg₁ g₂)
    dsimp only at ha hb
    have hord₁ : orderOf g₁ = q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg₁, Nat.card_eq_fintype_card, ZMod.card_units]
    have hord₂ : orderOf g₂ = q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg₂, Nat.card_eq_fintype_card, ZMod.card_units]
    have hq3 : 3 ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt) h3
    have ha0 : a ≠ 0 := fun ha0 ↦ by
      rw [ha0, pow_zero] at ha
      have h1 := congrArg orderOf ha
      rw [orderOf_one, hord₁] at h1; omega
    have hb0 : b ≠ 0 := fun hb0 ↦ by
      rw [hb0, pow_zero] at hb
      have h1 := congrArg orderOf hb
      rw [orderOf_one, hord₂] at h1; omega
    have hpos : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero ha0 hb0)
    have hdvd : q - 1 ∣ a * b - 1 := by
      rw [← hord₁]
      refine orderOf_dvd_of_pow_eq_one ?_
      have hab_pow : g₁ ^ (a * b) = g₁ := by rw [mul_comm, pow_mul, hb, ha]
      calc
        g₁ ^ (a * b - 1) = g₁ ^ (a * b - 1) * g₁ * g₁⁻¹ := by rw [mul_inv_cancel_right]
        _ = g₁ ^ (a * b) * g₁⁻¹ := by rw [← pow_succ, Nat.sub_add_cancel hpos]
        _ = 1 := by rw [hab_pow, mul_inv_cancel]
    obtain ⟨t, ht⟩ := dvd_trans h3 hdvd
    have hab_mod : (a * b) % 3 = 1 := by omega
    let e : Fin 3 ≃ Fin 3 :=
      { toFun := fun c ↦ ⟨(a * c.1) % 3, Nat.mod_lt _ (by decide)⟩
        invFun := fun c ↦ ⟨(b * c.1) % 3, Nat.mod_lt _ (by decide)⟩
        left_inv := fun c ↦ Fin.ext (by
          dsimp only; rw [Nat.mul_mod_mod, ← mul_assoc, mul_comm b a, Nat.mul_mod (a * b),
            hab_mod, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt c.2])
        right_inv := fun c ↦ Fin.ext (by
          dsimp only; rw [Nat.mul_mod_mod, ← mul_assoc, Nat.mul_mod (a * b),
            hab_mod, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt c.2]) }
    have hcomp : powerResidueColoring g₂ hg₂ h3 id 0 =
        e ∘ powerResidueColoring g₁ hg₁ h3 id 0 := by
      rw [← zmodToFin_three_eq_id]
      funext y; by_cases hy : y = 0
      · subst hy; rw [powerResidueColoring_zero, Function.comp_apply, powerResidueColoring_zero]
        exact Fin.ext (by simp [e])
      · obtain ⟨r, hr⟩ := mem_powers_iff_mem_zpowers.mpr (hg₁ (Units.mk0 y hy))
        dsimp only at hr
        have hry : (g₁ : ZMod q) ^ r = y := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hr
        have hgy : (g₂ : ZMod q) ^ (a * r) = y := by
          rw [pow_mul, ← Units.val_pow_eq_pow_val, ha, hry]
        have hidx₂ : discreteIndex g₂ hg₂ 3 h3 y = ((a * r : ℕ) : ZMod 3) := by
          rw [← hgy, discreteIndex_pow_gen]
        have hidx₁ : discreteIndex g₁ hg₁ 3 h3 y = (r : ZMod 3) := by
          rw [← hry, discreteIndex_pow_gen]
        rw [powerResidueColoring_of_ne_zero g₂ hg₂ h3 _ 0 hy, Function.comp_apply,
          powerResidueColoring_of_ne_zero g₁ hg₁ h3 _ 0 hy, hidx₂, hidx₁]
        refine Fin.ext ?_
        change (((a * r : ℕ) : ZMod 3)).val = (a * (((r : ℕ) : ZMod 3)).val) % 3
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mul_mod_mod]
    rw [hcomp]
    exact hm₁.comp_equiv e
  · obtain ⟨g, hg⟩ := exists_primitive_root_zmod_prime q
    exact ⟨g, hg, h g hg⟩

/-! ### 2. Proposition `prop:cubic` part (a): window sums, Pólya–Vinogradov, and Burgess -/

/-- When `k ≤ q`, the character sum over `cyclicWindow q k u` equals the `Fin k` sum. -/
theorem window_sum_cyclicWindow_eq_fin {q k : ℕ} (hkq : k ≤ q) (χ : MulChar (ZMod q) ℂ)
    (u : ZMod q) :
    ∑ y ∈ cyclicWindow q k u, χ y = ∑ i : Fin k, χ (u + (i.1 : ZMod q)) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkq; simp
  · have _ : NeZero q := ⟨hq0⟩
    have hinj : ((Finset.range k : Finset ℕ) : Set ℕ).InjOn (fun i : ℕ ↦ u + (i : ZMod q)) := by
      intro i hi j hj hij
      have hiq : i < q := (Finset.mem_range.mp hi).trans_le hkq
      have hjq : j < q := (Finset.mem_range.mp hj).trans_le hkq
      have hval := congrArg ZMod.val (add_left_cancel hij)
      simpa [ZMod.val_natCast_of_lt hiq, ZMod.val_natCast_of_lt hjq] using hval
    rw [cyclicWindow_def, sum_image hinj, ← Fin.sum_univ_eq_sum_range]

/-- **Window-sum polychromaticity criterion for cubic blocks**: if `q > k` is prime with
`3 ∣ q - 1`, `χ` is a cubic character modulo `q`, and `‖∑ y ∈ cyclicWindow q k u, χ y‖ < (k - 1)/2`
for every `u : ZMod q`, then the cubic-residue colouring (with any `z = m(0)`) is
`k`-polychromatic. -/
theorem isKPolychromatic_cubic_of_window_sum_lt {q k : ℕ} [Fact q.Prime] (hkq : k < q)
    (h3 : 3 ∣ q - 1) (g : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) (z : Fin 3)
    {χ : MulChar (ZMod q) ℂ} (hχ : orderOf χ = 3)
    (hsum : ∀ u : ZMod q, ‖∑ y ∈ cyclicWindow q k u, χ y‖ < ((k : ℝ) - 1) / 2) :
    IsKPolychromatic (k := k) (powerResidueColoring g hg h3 id z) := by
  have hk_ge2 : 2 ≤ k := by
    have h0 := lt_of_le_of_lt (norm_nonneg _) (hsum 0)
    have : (1 : ℝ) < k := by linarith
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · norm_num at this
    · norm_num at this
    · exact hk2
  by_contra hnot
  have hnot' : ¬ IsKPolychromatic (k := k)
      (powerResidueColoring g hg h3 (zmodToFin (by decide : 1 ≤ 3)) z) := by
    simpa [zmodToFin_three_eq_id] using hnot
  rw [isKPolychromatic_powerResidue_iff_of_two_le g hg h3 (by decide : 2 ≤ 3)] at hnot'
  push Not at hnot'
  obtain ⟨u, c, hc⟩ := hnot'
  let ω : ℂ := χ (g : ZMod q)
  obtain ⟨hω3, hω1⟩ := mulChar_gen_pow_three_and_ne_one hg hχ
  have hω_norm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω3 (by decide)
  let α : ℂ := (star ω) ^ c.val
  have hα_norm : ‖α‖ = 1 := by simp [α, hω_norm]
  have hterm : ∀ y ∈ cyclicWindow q k u, y ≠ 0 → -(α * χ y).re = (1 / 2 : ℝ) := by
    intro y hy hy0
    obtain ⟨i, hi_k, rfl⟩ := mem_cyclicWindow_iff.mp hy
    have hneq := hc ⟨i, hi_k⟩ hy0
    have hm_val : (powerResidueColoring g hg h3 id z (u + (i : ZMod q))).1 =
        (discreteIndex g hg 3 h3 (u + (i : ZMod q))).val := by
      rw [powerResidueColoring_of_ne_zero g hg h3 id z hy0]; rfl
    have hχy := mulChar_apply_eq_pow_powerResidue hg h3 z hχ hy0
    rw [hm_val] at hχy
    set d : ℕ := (discreteIndex g hg 3 h3 (u + (i : ZMod q))).val
    have hd_lt : d < 3 := ZMod.val_lt _
    have hc_lt : c.val < 3 := ZMod.val_lt _
    have hdc_ne : d ≠ c.val := fun heq ↦ hneq (ZMod.val_injective 3 heq)
    have hω0 : ω ≠ 0 := fun h0 ↦ by simp [h0] at hω_norm
    have hstar_ω : star ω * ω = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hω_norm]; norm_num
    have hstar_eq_sq : star ω = ω ^ 2 := mul_right_cancel₀ hω0 (by
      calc star ω * ω = 1 := hstar_ω
        _ = ω ^ 3 := hω3.symm
        _ = ω ^ 2 * ω := by ring)
    have hpow_mod : ∀ m : ℕ, ω ^ m = ω ^ (m % 3) := fun m ↦ by
      nth_rw 1 [← Nat.div_add_mod m 3]
      rw [pow_add, pow_mul, hω3, one_pow, one_mul]
    have hpow_mul : (star ω) ^ c.val * ω ^ d = ω ^ ((d + 3 - c.val) % 3) := by
      rw [hstar_eq_sq, ← pow_mul, ← pow_add, hpow_mod]
      congr 1
      omega
    have hw3 : (α * χ (u + (i : ZMod q))) ^ 3 = 1 := by
      dsimp only [α]
      rw [hχy, hpow_mul, ← pow_mul, mul_comm _ 3, pow_mul, hω3, one_pow]
    have hw1 : α * χ (u + (i : ZMod q)) ≠ 1 := by
      dsimp only [α]
      rw [hχy, hpow_mul]
      have hmod_pos : 0 < (d + 3 - c.val) % 3 := by omega
      have hmod_lt : (d + 3 - c.val) % 3 < 3 := Nat.mod_lt _ (by decide)
      rcases (by omega : (d + 3 - c.val) % 3 = 1 ∨ (d + 3 - c.val) % 3 = 2) with he1 | he2
      · rw [he1, pow_one]; exact hω1
      · rw [he2]; intro hw21
        have hsq := cubic_root_sq_add_add_one hω3 hω1
        have : ω = -2 := by linear_combination hsq - hw21
        have hnorm2 : ‖ω‖ = 2 := by rw [this]; norm_num
        linarith [hω_norm]
    have hre := cubic_root_re_eq_neg_half hw3 hw1
    linarith
  have hsum_ge : ((k : ℝ) - 1) / 2 ≤ ‖∑ y ∈ cyclicWindow q k u, χ y‖ := by
    have hrot : ‖∑ y ∈ cyclicWindow q k u, χ y‖ =
        ‖∑ y ∈ cyclicWindow q k u, α * χ y‖ := by
      rw [← mul_sum, norm_mul, hα_norm, one_mul]
    have hre_le : -(∑ y ∈ cyclicWindow q k u, α * χ y).re ≤
        ‖∑ y ∈ cyclicWindow q k u, α * χ y‖ := by
      have habs := Complex.abs_re_le_norm (∑ y ∈ cyclicWindow q k u, α * χ y)
      exact (neg_le_abs _).trans habs
    have hre_eq : -(∑ y ∈ cyclicWindow q k u, α * χ y).re =
        ∑ _y ∈ (cyclicWindow q k u).erase 0, (1 / 2 : ℝ) := by
      rw [Complex.re_sum, ← Finset.sum_neg_distrib]
      have hsplit : ∑ y ∈ cyclicWindow q k u, -(α * χ y).re =
          ∑ y ∈ (cyclicWindow q k u).erase 0, -(α * χ y).re := by
        by_cases h0 : (0 : ZMod q) ∈ cyclicWindow q k u
        · conv_lhs => rw [← Finset.insert_erase h0]
          rw [Finset.sum_insert (Finset.notMem_erase _ _),
            DirichletCharacter.map_zero' χ (Fact.out : q.Prime).ne_one, mul_zero,
            Complex.zero_re, neg_zero, zero_add]
        · rw [Finset.erase_eq_of_notMem h0]
      rw [hsplit]
      exact Finset.sum_congr rfl fun y hy ↦
        hterm y (Finset.erase_subset _ _ hy) (Finset.ne_of_mem_erase hy)
    have hcard : (k : ℝ) - 1 ≤ (((cyclicWindow q k u).erase 0).card : ℝ) := by
      have hcard_w := card_cyclicWindow_of_le hkq.le (q := q) (u := u)
      have hcard_nat : k - 1 ≤ ((cyclicWindow q k u).erase 0).card := by
        simpa [hcard_w] using Finset.pred_card_le_card_erase (s := cyclicWindow q k u) (a := 0)
      have hcast : ((k - 1 : ℕ) : ℝ) ≤ (((cyclicWindow q k u).erase 0).card : ℝ) := by
        exact_mod_cast hcard_nat
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
    calc
      ((k : ℝ) - 1) / 2 ≤ (((cyclicWindow q k u).erase 0).card : ℝ) * (1 / 2 : ℝ) := by linarith
      _ = ∑ _y ∈ (cyclicWindow q k u).erase 0, (1 / 2 : ℝ) := by simp
      _ = -(∑ y ∈ cyclicWindow q k u, α * χ y).re := hre_eq.symm
      _ ≤ ‖∑ y ∈ cyclicWindow q k u, α * χ y‖ := hre_le
      _ = ‖∑ y ∈ cyclicWindow q k u, χ y‖ := hrot.symm
  linarith [hsum u]

/-- Pólya–Vinogradov implies the window-sum hypothesis whenever
`Real.sqrt q * Real.log q ≤ ((k : ℝ) - 1) / 2`. -/
theorem window_sum_lt_of_sqrt_mul_log {q k : ℕ} [Fact q.Prime] (hkq : k ≤ q) (h3 : 3 ∣ q - 1)
    {χ : MulChar (ZMod q) ℂ} (hχ : orderOf χ = 3)
    (hbd : Real.sqrt q * Real.log q ≤ ((k : ℝ) - 1) / 2) (u : ZMod q) :
    ‖∑ y ∈ cyclicWindow q k u, χ y‖ < ((k : ℝ) - 1) / 2 := by
  have hq7 : 7 ≤ q := seven_le_of_prime_dvd_three_sub_one Fact.out h3
  have hχ1 : χ ≠ 1 := fun h1 ↦ by simp [h1] at hχ
  rw [window_sum_cyclicWindow_eq_fin hkq]
  exact (norm_sum_fin_mulChar_lt_sqrt_mul_log hq7 hχ1 u k).trans_le hbd

/-- **Pólya–Vinogradov threshold for cubic blocks**: if `q > k` is prime with `3 ∣ q - 1` and
`Real.sqrt q * Real.log q ≤ (k - 1) / 2`, then the cubic-residue colouring (with any `z = m(0)`) is
`k`-polychromatic. -/
theorem isKPolychromatic_cubic_of_sqrt_mul_log {q k : ℕ} [Fact q.Prime] (hkq : k < q)
    (h3 : 3 ∣ q - 1) (g : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) (z : Fin 3)
    (hbd : Real.sqrt q * Real.log q ≤ ((k : ℝ) - 1) / 2) :
    IsKPolychromatic (k := k) (powerResidueColoring g hg h3 id z) := by
  obtain ⟨χ, hχ⟩ := exists_cubic_mulChar h3
  exact isKPolychromatic_cubic_of_window_sum_lt hkq h3 g hg z hχ
    (window_sum_lt_of_sqrt_mul_log hkq.le h3 hχ hbd)

/-- **Burgess window-sum bound for cubic characters**: for every `ε > 0`, there exists `k₀` such
that for all `k ≥ k₀`, all primes `q > k` with `3 ∣ q - 1` and `q ≤ k ^ (4 - ε)`, every cubic
character `χ` modulo `q` satisfies `‖∑ y ∈ cyclicWindow q k u, χ y‖ < (k - 1) / 2` for every
`u : ZMod q`. -/
theorem window_sum_lt_of_burgess {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ {k q : ℕ} [Fact q.Prime], k₀ ≤ k → k < q → 3 ∣ q - 1 →
      (q : ℝ) ≤ (k : ℝ) ^ (4 - ε) → ∀ {χ : MulChar (ZMod q) ℂ}, orderOf χ = 3 →
        ∀ u : ZMod q, ‖∑ y ∈ cyclicWindow q k u, χ y‖ < ((k : ℝ) - 1) / 2 := by
  by_cases hε4 : 4 ≤ ε
  · refine ⟨1, fun {k q} _ hk1 _ h3 hqr {χ} _ u ↦ ?_⟩
    have hq7 : (7 : ℝ) ≤ q := by exact_mod_cast seven_le_of_prime_dvd_three_sub_one Fact.out h3
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hrpow_le1 : (k : ℝ) ^ (4 - ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk_ge1 (by linarith)
    linarith
  · push Not at hε4
    have h4ε : 0 < 4 - ε := sub_pos.mpr hε4
    let δ : ℝ := ε / (8 * (4 - ε))
    have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) h4ε)
    obtain ⟨q₀, hq₀⟩ := burgess_cubic_fin hδ (by norm_num : (0 : ℝ) < 1 / 4)
    let B : ℝ := 2 * (Real.sqrt q₀ * Real.log q₀) + 2
    refine ⟨max 3 ⌈B⌉₊, fun {k q} _ hk hkq h3 hqr {χ} hχ u ↦ ?_⟩
    have hk3 : 3 ≤ k := le_trans (le_max_left _ _) hk
    have hkB : B ≤ k := (Nat.le_ceil B).trans (by exact_mod_cast le_trans (le_max_right _ _) hk)
    by_cases hqq₀ : q < q₀
    · have hq7 : 7 ≤ q := seven_le_of_prime_dvd_three_sub_one Fact.out h3
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hq_lt_R : (q : ℝ) ≤ q₀ := by exact_mod_cast hqq₀.le
      have hlog : Real.log q ≤ Real.log q₀ := Real.log_le_log hq_pos hq_lt_R
      have hsqrt : Real.sqrt q ≤ Real.sqrt q₀ := Real.sqrt_le_sqrt hq_lt_R
      have hlog_nn : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
      have hprod : Real.sqrt q * Real.log q ≤ Real.sqrt q₀ * Real.log q₀ :=
        mul_le_mul hsqrt hlog hlog_nn (Real.sqrt_nonneg q₀)
      have hbd : Real.sqrt q * Real.log q ≤ ((k : ℝ) - 1) / 2 := by
        dsimp only [B] at hkB; linarith
      exact window_sum_lt_of_sqrt_mul_log hkq.le h3 hχ hbd u
    · push Not at hqq₀
      have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_le
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hexp_le : (1 : ℝ) / 4 + δ ≤ 1 / (4 - ε) := by
        dsimp only [δ]
        have hdiff : 1 / (4 - ε) - (1 / 4 + ε / (8 * (4 - ε))) = ε / (8 * (4 - ε)) := by
          field_simp [h4ε.ne']; ring
        linarith [show 0 ≤ ε / (8 * (4 - ε)) by positivity]
      have hk_rpow : (q : ℝ) ^ ((1 : ℝ) / 4 + δ) ≤ k := by
        calc
          (q : ℝ) ^ ((1 : ℝ) / 4 + δ) ≤ (q : ℝ) ^ (1 / (4 - ε)) :=
            Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le
          _ ≤ ((k : ℝ) ^ (4 - ε)) ^ (1 / (4 - ε)) :=
            Real.rpow_le_rpow (by positivity) hqr (by positivity)
          _ = k := by
            rw [← Real.rpow_mul hk_pos.le, mul_one_div_cancel h4ε.ne', Real.rpow_one]
      have hburg := hq₀ hqq₀ hχ u k hk_rpow
      rw [window_sum_cyclicWindow_eq_fin hkq.le]
      have hk3_R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      linarith

/-- **Burgess polychromaticity bound for cubic blocks**: for every `ε > 0`, there exists `k₀` such
that for all `k ≥ k₀` and all primes `q > k` with `3 ∣ q - 1` and `q ≤ k ^ (4 - ε)`, the
cubic-residue colouring (with any `z = m(0)`) is `k`-polychromatic. -/
theorem isKPolychromatic_cubic_of_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ {k q : ℕ} [Fact q.Prime], k₀ ≤ k → k < q → (h3 : 3 ∣ q - 1) →
      (q : ℝ) ≤ (k : ℝ) ^ (4 - ε) → ∀ (g : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
        (z : Fin 3), IsKPolychromatic (k := k) (powerResidueColoring g hg h3 id z) := by
  obtain ⟨k₀, hk₀⟩ := window_sum_lt_of_burgess hε
  refine ⟨k₀, fun {k q} _ hk hkq h3 hqr g hg z ↦ ?_⟩
  obtain ⟨χ, hχ⟩ := exists_cubic_mulChar h3
  exact isKPolychromatic_cubic_of_window_sum_lt hkq h3 g hg z hχ (hk₀ hk hkq h3 hqr hχ)

/-! ### 3. Exponential upper bound via Weil's bound -/

private lemma prod_cubic_ind_sum_eq {q k : ℕ} [NeZero q] (χ : MulChar (ZMod q) ℂ) (w : Fin 3 → ℂ)
    (hw : ∀ y : ZMod q, (2 : ℂ) - χ y - χ (y ^ 2) = ∑ a : Fin 3, w a * χ (y ^ a.1))
    (hw0 : w 0 = 2) :
    (∑ x : ZMod q, ∏ i : Fin k, ((2 : ℂ) - χ (x + (i.1 : ZMod q)) -
      χ ((x + (i.1 : ZMod q)) ^ 2))) =
    (2 : ℂ) ^ k * (q : ℂ) +
      ∑ f ∈ univ.erase (0 : Fin k → Fin 3), (∏ i : Fin k, w (f i)) *
        ∑ x : ZMod q, χ (∏ i : Fin k, (x + (i.1 : ZMod q)) ^ (f i).1) := by
  have hP_exp (x : ZMod q) :
      (∏ i : Fin k, ((2 : ℂ) - χ (x + (i.1 : ZMod q)) - χ ((x + (i.1 : ZMod q)) ^ 2))) =
      ∑ f : Fin k → Fin 3, (∏ i : Fin k, w (f i)) *
        χ (∏ i : Fin k, (x + (i.1 : ZMod q)) ^ (f i).1) := by
    have h1 :
        (∏ i : Fin k, ((2 : ℂ) - χ (x + (i.1 : ZMod q)) - χ ((x + (i.1 : ZMod q)) ^ 2))) =
        ∏ i : Fin k, ∑ a : Fin 3, w a * χ ((x + (i.1 : ZMod q)) ^ a.1) :=
      prod_congr rfl fun _ _ ↦ hw _
    have h2 := Fintype.prod_sum fun (i : Fin k) (a : Fin 3) ↦
      w a * χ ((x + (i.1 : ZMod q)) ^ a.1)
    rw [h1, h2]
    exact sum_congr rfl fun f _ ↦ by rw [prod_mul_distrib, ← map_prod]
  have hsum_comm :
      (∑ x : ZMod q, ∏ i : Fin k, ((2 : ℂ) - χ (x + (i.1 : ZMod q)) -
        χ ((x + (i.1 : ZMod q)) ^ 2))) =
      ∑ f : Fin k → Fin 3, (∏ i : Fin k, w (f i)) *
        ∑ x : ZMod q, χ (∏ i : Fin k, (x + (i.1 : ZMod q)) ^ (f i).1) := by
    rw [sum_congr rfl fun x _ ↦ hP_exp x, sum_comm]
    exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  have h0_term :
      (∏ i : Fin k, w ((0 : Fin k → Fin 3) i)) *
        ∑ x : ZMod q, χ (∏ i : Fin k, (x + (i.1 : ZMod q)) ^ ((0 : Fin k → Fin 3) i).1) =
      (2 : ℂ) ^ k * (q : ℂ) := by
    simp [hw0, ZMod.card]
  rw [hsum_comm, ← Finset.add_sum_erase _ _ (mem_univ (0 : Fin k → Fin 3)), h0_term]

/-- **Weil upper bound for cubic blocks**: if `q` is a prime with `3 ∣ q - 1` and
`k ^ 2 * 4 ^ k ≤ q`, then the cubic-residue colouring `powerResidueColoring g hg h3 id z` (with
any `z = m(0)`) is not `k`-polychromatic. -/
theorem not_isKPolychromatic_cubic_of_le {q k : ℕ} [Fact q.Prime] (h3 : 3 ∣ q - 1)
    (hq_bd : k ^ 2 * 4 ^ k ≤ q) (g : (ZMod q)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (z : Fin 3) :
    ¬ IsKPolychromatic (k := k) (powerResidueColoring g hg h3 id z) := by
  have hq_prime : q.Prime := Fact.out
  by_cases hk3 : k < 3
  · intro hm
    have := hm.h_le_k_of_ne_one hq_prime.ne_one
    omega
  · push Not at hk3
    have hkq : k < q := lt_of_lt_of_le (by nlinarith [Nat.one_le_pow k 4 (by decide)]) hq_bd
    obtain ⟨χ, hχ⟩ := exists_cubic_mulChar h3
    let m : ZMod q → Fin 3 := powerResidueColoring g hg h3 id z
    let w : Fin 3 → ℂ := fun a ↦ if a = 0 then (2 : ℂ) else (-1 : ℂ)
    have hw_sum_norm : ∑ a : Fin 3, ‖w a‖ = (4 : ℝ) := by
      rw [Fin.sum_univ_three]; norm_num [w]
    have hind_eq (y : ZMod q) :
        (2 : ℂ) - χ y - χ (y ^ 2) = ∑ a : Fin 3, w a * χ (y ^ a.1) := by
      rw [Fin.sum_univ_three]
      simp [w, pow_zero, pow_one, MulChar.map_one]; ring
    have hind_zero {y : ZMod q} (hy0 : y ≠ 0) (hmy : m y = 0) :
        (2 : ℂ) - χ y - χ (y ^ 2) = 0 := by
      have hχy : χ y = 1 := by
        rw [mulChar_apply_eq_pow_powerResidue hg h3 z hχ hy0]
        change χ (g : ZMod q) ^ (m y).1 = 1
        rw [hmy]; simp
      have hχy2 : χ (y ^ 2) = 1 := by rw [← mulChar_star_eq_sq' hχ y, hχy, star_one]
      rw [hχy, hχy2]; norm_num
    let P : ZMod q → ℂ := fun x ↦ ∏ i : Fin k, (2 - χ (x + (i.1 : ZMod q)) -
      χ ((x + (i.1 : ZMod q)) ^ 2))
    let G : Finset (ZMod q) :=
      univ.filter fun x ↦ ∀ i : Fin k, x + (i.1 : ZMod q) ≠ 0 ∧ m (x + (i.1 : ZMod q)) ≠ 0
    let Bad : Finset (ZMod q) :=
      univ.filter fun x ↦ ∃ i : Fin k, x + (i.1 : ZMod q) = 0
    have hP_good {x : ZMod q} (hx : x ∈ G) : P x = (3 : ℂ) ^ k := by
      have hx' := (mem_filter.mp hx).2
      have hfac : ∀ i : Fin k, (2 : ℂ) - χ (x + (i.1 : ZMod q)) -
          χ ((x + (i.1 : ZMod q)) ^ 2) = 3 := fun i ↦ by
        obtain ⟨hy0, hmy0⟩ := hx' i
        have hχy3 : χ (x + (i.1 : ZMod q)) ^ 3 = 1 := mulChar_pow_three_eq_one' hχ hy0
        have hχy1 : χ (x + (i.1 : ZMod q)) ≠ 1 := by
          obtain ⟨hω3, hω1⟩ := mulChar_gen_pow_three_and_ne_one hg hχ
          rw [mulChar_apply_eq_pow_powerResidue hg h3 z hχ hy0]
          change χ (g : ZMod q) ^ (m (x + (i.1 : ZMod q))).1 ≠ 1
          have hlt3 : (m (x + (i.1 : ZMod q))).1 < 3 := (m _).2
          have hne0 : (m (x + (i.1 : ZMod q))).1 ≠ 0 := fun h0 ↦ hmy0 (Fin.ext h0)
          rcases (by omega : (m (x + (i.1 : ZMod q))).1 = 1 ∨
              (m (x + (i.1 : ZMod q))).1 = 2) with h1 | h2
          · rw [h1, pow_one]; exact hω1
          · rw [h2]; intro heq
            have hsq := cubic_root_sq_add_add_one hω3 hω1
            have : χ (g : ZMod q) = -2 := by linear_combination hsq - heq
            have hn : ‖χ (g : ZMod q)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω3 (by decide)
            have hn2 : ‖χ (g : ZMod q)‖ = 2 := by rw [this]; norm_num
            linarith
        have hre := cubic_root_re_eq_neg_half hχy3 hχy1
        have hadd : χ (x + (i.1 : ZMod q)) + star (χ (x + (i.1 : ZMod q))) =
            ((2 * (χ (x + (i.1 : ZMod q))).re : ℝ) : ℂ) :=
          Complex.ext (by simp; ring) (by simp)
        rw [← mulChar_star_eq_sq' hχ,
          show (2 : ℂ) - χ (x + (i.1 : ZMod q)) - star (χ (x + (i.1 : ZMod q))) =
            2 - (χ (x + (i.1 : ZMod q)) + star (χ (x + (i.1 : ZMod q)))) by ring,
          hadd, hre]
        norm_num
      simp only [P, prod_congr rfl fun i _ ↦ hfac i, prod_const, card_fin]
    have hP_zero {x : ZMod q} (hxG : x ∉ G) (hxB : x ∉ Bad) : P x = 0 := by
      simp only [G, Bad, mem_filter, mem_univ, true_and] at hxG hxB
      push Not at hxG hxB
      obtain ⟨i₀, hi₀⟩ := hxG
      refine prod_eq_zero (mem_univ i₀) (hind_zero (hxB i₀) (hi₀ (hxB i₀)))
    have hnorm_χ_le (y : ZMod q) : ‖χ y‖ ≤ 1 := by
      by_cases hy : IsUnit y
      · have hpow : χ y ^ (q - 1) = 1 := by
          rw [← map_pow, ← hy.unit_spec, ← Units.val_pow_eq_pow_val, ← ZMod.card_units q,
            pow_card_eq_one, Units.val_one, map_one]
        exact (Complex.norm_eq_one_of_pow_eq_one hpow
          (Nat.sub_ne_zero_of_lt hq_prime.one_lt)).le
      · rw [MulChar.map_nonunit χ hy, norm_zero]; exact zero_le_one
    have hP_bad_norm (x : ZMod q) : ‖P x‖ ≤ (4 : ℝ) ^ k := by
      dsimp only [P]
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (g := fun _ ↦ (4 : ℝ)) (fun _ _ ↦ norm_nonneg _)
        fun i _ ↦ ?_).trans_eq (by simp)
      calc
        ‖(2 : ℂ) - χ (x + (i.1 : ZMod q)) - χ ((x + (i.1 : ZMod q)) ^ 2)‖
          ≤ ‖(2 : ℂ) - χ (x + (i.1 : ZMod q))‖ + ‖χ ((x + (i.1 : ZMod q)) ^ 2)‖ :=
            norm_sub_le _ _
        _ ≤ (‖(2 : ℂ)‖ + ‖χ (x + (i.1 : ZMod q))‖) + ‖χ ((x + (i.1 : ZMod q)) ^ 2)‖ := by
            linarith [norm_sub_le (2 : ℂ) (χ (x + (i.1 : ZMod q)))]
        _ ≤ 4 := by
            have h1 := hnorm_χ_le (x + (i.1 : ZMod q))
            have h2 := hnorm_χ_le ((x + (i.1 : ZMod q)) ^ 2)
            have h3 : ‖(2 : ℂ)‖ = 2 := by norm_num
            linarith
    have hBad_card : (Bad.card : ℝ) ≤ k := by
      have hsub : Bad ⊆ (univ : Finset (Fin k)).image (fun i : Fin k ↦ -(i.1 : ZMod q)) := by
        intro x hx
        obtain ⟨i, hi⟩ := (mem_filter.mp hx).2
        exact mem_image.mpr ⟨i, mem_univ i, neg_eq_iff_add_eq_zero.mpr (by rw [add_comm, hi])⟩
      exact_mod_cast (card_le_card hsub).trans (card_image_le.trans_eq (by simp))
    have hsum_upper : ‖∑ x : ZMod q, P x‖ ≤ (G.card : ℝ) * 3 ^ k + (k : ℝ) * 4 ^ k := by
      have hsplit : ∑ x : ZMod q, ‖P x‖ =
          ∑ x ∈ G, ‖P x‖ + ∑ x ∈ Bad \ G, ‖P x‖ := by
        have hsub : G ∪ (Bad \ G) ⊆ univ := subset_univ _
        rw [← sum_subset hsub fun x _ hx ↦ by
          simp only [mem_union, Finset.mem_sdiff] at hx; push Not at hx
          have hxG : x ∉ G := hx.1
          have hxB : x ∉ Bad := fun h ↦ hxG (hx.2 h)
          rw [hP_zero hxG hxB, norm_zero]]
        exact sum_union disjoint_sdiff_self_right
      have hG_sum : ∑ x ∈ G, ‖P x‖ = (G.card : ℝ) * 3 ^ k := by
        have hcongr : ∑ x ∈ G, ‖P x‖ = ∑ _x ∈ G, (3 : ℝ) ^ k :=
          sum_congr rfl fun x hx ↦ by rw [hP_good hx, norm_pow, Complex.norm_ofNat]
        rw [hcongr, sum_const, nsmul_eq_mul]
      have hB_sum : ∑ x ∈ Bad \ G, ‖P x‖ ≤ (k : ℝ) * 4 ^ k := by
        have hs1 := sum_le_sum (s := Bad \ G) (f := fun x ↦ ‖P x‖) (g := fun _ ↦ (4 : ℝ) ^ k)
          fun x _ ↦ hP_bad_norm x
        have hs2 : ((Bad \ G).card : ℝ) ≤ k := by
          have : ((Bad \ G).card : ℝ) ≤ Bad.card := by exact_mod_cast card_le_card sdiff_subset
          exact this.trans hBad_card
        exact (hs1.trans (by simp)).trans (mul_le_mul_of_nonneg_right hs2 (by positivity))
      exact (norm_sum_le _ _).trans (by linarith)
    have hsum_exp : ∑ x : ZMod q, P x = (2 : ℂ) ^ k * (q : ℂ) +
        ∑ f ∈ univ.erase (0 : Fin k → Fin 3), (∏ i : Fin k, w (f i)) *
          ∑ x : ZMod q, χ (∏ i : Fin k, (x + (i.1 : ZMod q)) ^ (f i).1) :=
      prod_cubic_ind_sum_eq χ w hind_eq rfl
    have hweil_bd : ∀ f ∈ (univ.erase (0 : Fin k → Fin 3) : Finset (Fin k → Fin 3)),
        ‖∑ x : ZMod q, χ (∏ i : Fin k, (x + (i.1 : ZMod q)) ^ (f i).1)‖ ≤
          ((k : ℝ) - 1) * Real.sqrt q := by
      intro f hf
      have hf0 : f ≠ 0 := (mem_erase.mp hf).1
      let A : Finset (Fin k) := univ.filter fun i ↦ f i ≠ 0
      have hA_ne : A.Nonempty := by
        by_contra hAE
        exact hf0 (funext fun i ↦ by
          by_contra hi
          exact hAE ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩)
      have hinj : Function.Injective (fun i : Fin k ↦ (i.1 : ZMod q)) := fun i j hij ↦ by
        have hv := congrArg ZMod.val hij
        rw [ZMod.val_natCast_of_lt (i.2.trans hkq),
          ZMod.val_natCast_of_lt (j.2.trans hkq)] at hv
        exact Fin.ext hv
      let A' : Finset (ZMod q) := A.image fun i : Fin k ↦ (i.1 : ZMod q)
      let e' : ZMod q → ℕ := fun a ↦ if ha : a.val < k then (f ⟨a.val, ha⟩).1 else 0
      have hprod_eq (x : ZMod q) :
          (∏ i : Fin k, (x + (i.1 : ZMod q)) ^ (f i).1) = ∏ a ∈ A', (x + a) ^ e' a := by
        have hfilt : (∏ i : Fin k, (x + (i.1 : ZMod q)) ^ (f i).1) =
            ∏ i ∈ A, (x + (i.1 : ZMod q)) ^ (f i).1 := by
          rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin k ↦ f i ≠ 0)]
          have hones : ∏ i ∈ univ.filter (fun i : Fin k ↦ ¬ f i ≠ 0),
              (x + (i.1 : ZMod q)) ^ (f i).1 = 1 := prod_eq_one fun i hi ↦ by
            have hfi0 : f i = 0 := not_not.mp (mem_filter.mp hi).2
            simp [hfi0]
          rw [hones, mul_one]
        rw [hfilt, prod_image fun _ _ _ _ h ↦ hinj h]
        refine prod_congr rfl fun i _ ↦ ?_
        have hval : (i.1 : ZMod q).val = i.1 := ZMod.val_natCast_of_lt (i.2.trans hkq)
        simp [e', hval, i.isLt]
      have hA'_bd : A'.card ≤ k :=
        (card_image_le.trans (card_filter_le _ _)).trans_eq (by simp)
      have he' : ∀ a ∈ A', e' a = 1 ∨ e' a = 2 := fun a ha ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        have hne : f i ≠ 0 := (mem_filter.mp hi).2
        have hval : (i.1 : ZMod q).val = i.1 := ZMod.val_natCast_of_lt (i.2.trans hkq)
        have hfi_lt : (f i).1 < 3 := (f i).2
        have hfi_ne : (f i).1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        simp only [e', hval, i.isLt, ↓reduceDIte, Fin.eta]
        omega
      simp_rw [hprod_eq]
      refine (norm_sum_mulChar_prod_pow_add_le hχ (hA_ne.image _) e' he').trans ?_
      have hcard_R : (A'.card : ℝ) ≤ k := by exact_mod_cast hA'_bd
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg q)
    have hcoeff_sum : ∑ f ∈ (univ.erase (0 : Fin k → Fin 3) : Finset (Fin k → Fin 3)),
        ‖∏ i : Fin k, w (f i)‖ = (4 : ℝ) ^ k - 2 ^ k := by
      have htot : ∑ f : Fin k → Fin 3, ‖∏ i : Fin k, w (f i)‖ = (4 : ℝ) ^ k := by
        simp_rw [norm_prod, ← Fintype.prod_sum (fun (_ : Fin k) a ↦ ‖w a‖), hw_sum_norm,
          prod_const, card_fin]
      rw [← Finset.add_sum_erase _ _ (mem_univ (0 : Fin k → Fin 3))] at htot
      have h0 : ‖∏ _i : Fin k, w ((0 : Fin k → Fin 3) _i)‖ = (2 : ℝ) ^ k := by
        simp [w, norm_pow]
      linarith
    have hrem_norm : ‖∑ f ∈ univ.erase (0 : Fin k → Fin 3), (∏ i : Fin k, w (f i)) *
        ∑ x : ZMod q, χ (∏ i : Fin k, (x + (i.1 : ZMod q)) ^ (f i).1)‖ ≤
        ((4 : ℝ) ^ k - 2 ^ k) * (((k : ℝ) - 1) * Real.sqrt q) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ f ∈ univ.erase (0 : Fin k → Fin 3), ‖(∏ i : Fin k, w (f i)) *
            ∑ x : ZMod q, χ (∏ i : Fin k, (x + (i.1 : ZMod q)) ^ (f i).1)‖
          ≤ ∑ f ∈ univ.erase (0 : Fin k → Fin 3),
              ‖∏ i : Fin k, w (f i)‖ * (((k : ℝ) - 1) * Real.sqrt q) := by
            refine sum_le_sum fun f hf ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hweil_bd f hf) (norm_nonneg _)
        _ = ((4 : ℝ) ^ k - 2 ^ k) * (((k : ℝ) - 1) * Real.sqrt q) := by
            rw [← sum_mul, hcoeff_sum]
    have hsum_lower : (2 : ℝ) ^ k * q - ((4 : ℝ) ^ k - 2 ^ k) * (((k : ℝ) - 1) * Real.sqrt q) ≤
        ‖∑ x : ZMod q, P x‖ := by
      have hmain_norm : ‖(2 : ℂ) ^ k * (q : ℂ)‖ = (2 : ℝ) ^ k * q := by
        rw [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
      have htri := norm_add_le (∑ x : ZMod q, P x)
        (-(∑ f ∈ univ.erase (0 : Fin k → Fin 3), (∏ i : Fin k, w (f i)) *
          ∑ x : ZMod q, χ (∏ i : Fin k, (x + (i.1 : ZMod q)) ^ (f i).1)))
      have heq : ∑ x : ZMod q, P x +
          (-(∑ f ∈ univ.erase (0 : Fin k → Fin 3), (∏ i : Fin k, w (f i)) *
            ∑ x : ZMod q, χ (∏ i : Fin k, (x + (i.1 : ZMod q)) ^ (f i).1))) =
          (2 : ℂ) ^ k * (q : ℂ) := by rw [hsum_exp]; ring
      rw [heq, hmain_norm, norm_neg] at htri
      linarith
    have ht_ge : (k : ℝ) * 2 ^ k ≤ Real.sqrt q := by
      refine Real.le_sqrt_of_sq_le ?_
      have hq_R : ((k : ℝ) ^ 2 * 4 ^ k) ≤ q := by exact_mod_cast hq_bd
      calc
        ((k : ℝ) * 2 ^ k) ^ 2 = (k : ℝ) ^ 2 * ((2 : ℝ) ^ 2) ^ k := by
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        _ = (k : ℝ) ^ 2 * 4 ^ k := by norm_num
        _ ≤ q := hq_R
    have hG_pos_R : 0 < (G.card : ℝ) * 3 ^ k := by
      set t : ℝ := Real.sqrt q
      have hq_t2 : (q : ℝ) = t ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg q)).symm
      have hk_R : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      have ht_nn : 0 ≤ t := Real.sqrt_nonneg q
      have h1 : ((4 : ℝ) ^ k - 2 ^ k) * (((k : ℝ) - 1) * t) ≤
          (4 : ℝ) ^ k * (((k : ℝ) - 1) * t) := by
        have : 0 ≤ ((k : ℝ) - 1) * t := mul_nonneg (by linarith) ht_nn
        gcongr; linarith [show (0 : ℝ) ≤ 2 ^ k by positivity]
      have h4_eq : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      have hstep : (2 : ℝ) ^ k * q - ((4 : ℝ) ^ k - 2 ^ k) * (((k : ℝ) - 1) * t) -
          (k : ℝ) * 4 ^ k ≥
          (2 : ℝ) ^ k * t * (t - ((k : ℝ) - 1) * 2 ^ k) - (k : ℝ) * 4 ^ k := by
        rw [hq_t2, h4_eq]
        rw [h4_eq] at h1
        linarith [show (2 : ℝ) ^ k * t ^ 2 - (2 : ℝ) ^ k * 2 ^ k * (((k : ℝ) - 1) * t) =
          (2 : ℝ) ^ k * t * (t - ((k : ℝ) - 1) * 2 ^ k) by ring]
      have hsub_ge : (2 : ℝ) ^ k ≤ t - ((k : ℝ) - 1) * 2 ^ k := by linarith
      have hprod_ge : (k : ℝ) * 4 ^ k * 2 ^ k ≤ (2 : ℝ) ^ k * t * (t - ((k : ℝ) - 1) * 2 ^ k) := by
        calc
          (k : ℝ) * 4 ^ k * 2 ^ k = (2 : ℝ) ^ k * ((k : ℝ) * 2 ^ k) * 2 ^ k := by
            rw [h4_eq]; ring
          _ ≤ (2 : ℝ) ^ k * t * 2 ^ k := by gcongr
          _ ≤ (2 : ℝ) ^ k * t * (t - ((k : ℝ) - 1) * 2 ^ k) := by gcongr
      have h2k_gt1 : (1 : ℝ) < 2 ^ k := by
        have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
        exact_mod_cast (by omega : 1 < 2 ^ k)
      have hpos : 0 < (k : ℝ) * 4 ^ k * (2 ^ k - 1) :=
        mul_pos (mul_pos (by positivity) (by positivity)) (by linarith)
      linarith
    have hG_ne : G.Nonempty := Finset.card_pos.mp (by
      by_contra h0
      have hcard0 : G.card = 0 := by omega
      simp [hcard0] at hG_pos_R)
    obtain ⟨x, hxG⟩ := hG_ne
    intro hm
    have h1ne : (1 : ZMod q) ≠ 0 := by
      let _ : Fact (1 < q) := ⟨hq_prime.one_lt⟩; exact one_ne_zero
    obtain ⟨i, hi⟩ := hm x 1 h1ne 0
    have hmem := (mem_filter.mp hxG).2 i
    rw [mul_one] at hi
    exact hmem.2 hi

end Papers.arxiv_2610_32000
