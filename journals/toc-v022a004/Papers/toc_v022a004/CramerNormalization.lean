module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev ®, "A Lower Bound for
   Polynomial Calculus with Extension Rule", toc-v022a004, DOI:
   https://doi.org/10.4086/toc.2026.v022a004. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v022a004.Defs

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Denominator Products and `2 × 2` Cramer Normalization

This module provides denominator-clearing primitives for rational polynomials and `2 × 2` Cramer
normalization for linear combinations in both `MvPolynomial V ℚ` (used in Theorems 3.5 and 4.12)
and `LinearEq n ℚ` (used in Theorems 4.7 and 4.10).

## Main definitions

* `Papers.toc_v022a004.polyDenProd`: product of reduced denominators of nonzero coefficients of a
  rational multivariate polynomial.
* `Papers.toc_v022a004.IsIntPoly`: predicate that a rational polynomial lies in the image of
  `ℤ[V] → ℚ[V]`.

## Main results

* `Papers.toc_v022a004.exists_cramer_scalars`: any coordinatewise rational linear combination
  `h = a * f + b * g` admits scalars `a', b'` determined by at most a `2 × 2` system.
* `Papers.toc_v022a004.exists_bounded_poly_linear_comb`: polynomial linear-combination
  normalization bounding scalar denominators by `2 ^ (Size(p) + Size(q) + Size(r) + 1)`.
* `Papers.toc_v022a004.exists_normalized_pcDerivation`: extracts a witnessed `PCDerivation` on
  the exact same lines with Cramer-bounded scalar denominators.
* `Papers.toc_v022a004.exists_bounded_linearEq_comb`: linear-equation normalization bounding
  `ratSize α' + ratSize β'` linearly in `L₁.ratSize + L₂.ratSize + L₃.ratSize`.
-/

public section

namespace Papers.toc_v022a004

open MvPolynomial

/-! ### Denominator products and integer-valued rational polynomials -/

/-- Product of the reduced denominators of all nonzero coefficients of a rational polynomial. -/
noncomputable def polyDenProd {V : Type*} (p : MvPolynomial V ℚ) : ℕ :=
  ∏ m ∈ p.support, (p.coeff m).den

theorem polyDenProd_eq {V : Type*} (p : MvPolynomial V ℚ) :
    polyDenProd p = ∏ m ∈ p.support, (p.coeff m).den := by rfl

theorem polyDenProd_pos {V : Type*} (p : MvPolynomial V ℚ) : 0 < polyDenProd p :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ => (p.coeff m).den_pos.ne')

theorem polyDenProd_zero {V : Type*} : polyDenProd (0 : MvPolynomial V ℚ) = 1 := by
  simp [polyDenProd]

theorem polyDenProd_le_two_pow_ratPolySize {V : Type*} (p : MvPolynomial V ℚ) :
    polyDenProd p ≤ 2 ^ ratPolySize p := by
  by_cases hp : p = 0
  · simp [hp, polyDenProd]
  · rw [polyDenProd, ratPolySize_eq_sum hp]
    calc ∏ m ∈ p.support, (p.coeff m).den
        ≤ ∏ m ∈ p.support, 2 ^ ratSize (p.coeff m) :=
          Finset.prod_le_prod fun m _ => den_le_two_pow_ratSize (p.coeff m)
      _ = 2 ^ ∑ m ∈ p.support, ratSize (p.coeff m) := by rw [Finset.prod_pow_eq_pow_sum]

/-- Predicate asserting that a rational polynomial lies in the image of `ℤ[V] → ℚ[V]`. -/
def IsIntPoly {V : Type*} (p : MvPolynomial V ℚ) : Prop :=
  ∃ z : MvPolynomial V ℤ, z.map (Int.castRingHom ℚ) = p

theorem isIntPoly_iff {V : Type*} {p : MvPolynomial V ℚ} :
    IsIntPoly p ↔ ∃ z : MvPolynomial V ℤ, z.map (Int.castRingHom ℚ) = p := by rfl

theorem isIntPoly_iff_forall_den_eq_one {V : Type*} {p : MvPolynomial V ℚ} :
    IsIntPoly p ↔ ∀ m : V →₀ ℕ, (p.coeff m).den = 1 := by
  constructor
  · rintro ⟨z, rfl⟩ m
    rw [MvPolynomial.coeff_map]
    simp
  · intro hden
    refine ⟨∑ m ∈ p.support, monomial m (p.coeff m).num, ?_⟩
    rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum p]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, Int.coe_castRingHom]
    congr 1
    have hq := Rat.num_div_den (p.coeff m)
    rw [hden m, Nat.cast_one, div_one] at hq
    exact hq

theorem isIntPoly_mul_of_isIntPoly {V : Type*} {p : MvPolynomial V ℚ} (k : ℕ)
    (hp : IsIntPoly p) : IsIntPoly (C (k : ℚ) * p) := by
  rcases hp with ⟨z, rfl⟩
  exact ⟨C (k : ℤ) * z, by simp⟩

theorem polyDenProd_rename {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (p : MvPolynomial V ℚ) : polyDenProd (rename f p) = polyDenProd p := by
  classical
  have hsupp : (rename f p).support = p.support.image (Finsupp.mapDomain f) := by
    ext s
    simp only [mem_support_iff, Finset.mem_image]
    constructor
    · intro hs
      have hex : ∃ m ∈ p.support, Finsupp.mapDomain f m = s := by
        by_contra hno
        push Not at hno
        apply hs
        conv_lhs => rw [MvPolynomial.as_sum p]
        rw [map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [rename_monomial, coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd h (hno m hm))]
      obtain ⟨m, hm, rfl⟩ := hex
      exact ⟨m, mem_support_iff.mp hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      rw [coeff_rename_mapDomain f hf]
      exact hm
  unfold polyDenProd
  rw [hsupp, Finset.prod_image (fun a _ b _ hab => Finsupp.mapDomain_injective hf hab)]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [coeff_rename_mapDomain f hf]

/-! ### General `2 × 2` Cramer normalization -/

/-- For any coordinatewise rational linear combination `h = a * f + b * g`, there exist scalars
`a', b' ∈ ℚ` giving the same combination and explicitly expressed via at most a `2 × 2` system. -/
theorem exists_cramer_scalars {ι : Type*} (f g h : ι → ℚ) {a b : ℚ}
    (heq : ∀ i, h i = a * f i + b * g i) :
    ∃ a' b' : ℚ, (∀ i, h i = a' * f i + b' * g i) ∧
      ((a' = 0 ∧ b' = 0) ∨
       (∃ i, f i ≠ 0 ∧ a' = h i / f i ∧ b' = 0) ∨
       (∃ i, g i ≠ 0 ∧ a' = 0 ∧ b' = h i / g i) ∨
       (∃ i j, i ≠ j ∧ f i * g j - f j * g i ≠ 0 ∧
         a' = (h i * g j - h j * g i) / (f i * g j - f j * g i) ∧
         b' = (f i * h j - f j * h i) / (f i * g j - f j * g i))) := by
  by_cases hdet : ∃ i j, f i * g j - f j * g i ≠ 0
  · obtain ⟨i, j, hne⟩ := hdet
    have hij : i ≠ j := by
      rintro rfl
      exact hne (by ring)
    refine ⟨a, b, heq, Or.inr (Or.inr (Or.inr ⟨i, j, hij, hne, ?_, ?_⟩))⟩
    · rw [eq_div_iff hne, heq i, heq j]; ring
    · rw [eq_div_iff hne, heq i, heq j]; ring
  · push Not at hdet
    by_cases hf : ∃ i, f i ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hf
      refine ⟨h i₀ / f i₀, 0, ?_, Or.inr (Or.inl ⟨i₀, hi₀, rfl, rfl⟩)⟩
      intro i
      rw [zero_mul, add_zero, div_mul_eq_mul_div, eq_div_iff hi₀]
      have hcomm : f i₀ * g i = f i * g i₀ := sub_eq_zero.mp (hdet i₀ i)
      rw [heq i, heq i₀]
      linear_combination b * hcomm
    · push Not at hf
      by_cases hg : ∃ i, g i ≠ 0
      · obtain ⟨i₀, hi₀⟩ := hg
        refine ⟨0, h i₀ / g i₀, ?_, Or.inr (Or.inr (Or.inl ⟨i₀, hi₀, rfl, rfl⟩))⟩
        intro i
        rw [zero_mul, zero_add, div_mul_eq_mul_div, eq_div_iff hi₀]
        rw [heq i, heq i₀, hf i, hf i₀]
        ring
      · push Not at hg
        refine ⟨0, 0, ?_, Or.inl ⟨rfl, rfl⟩⟩
        intro i
        rw [heq i, hf i, hg i]
        ring

/-- If `r = P / Q` for integers `P, Q` with `Q ≠ 0`, then `|r.num| ≤ |P|` and `r.den ≤ |Q|`. -/
theorem rat_num_den_le_of_eq_div {r : ℚ} {P Q : ℤ} (hQ : Q ≠ 0) (hr : r = (P : ℚ) / (Q : ℚ)) :
    r.num.natAbs ≤ P.natAbs ∧ r.den ≤ Q.natAbs := by
  have hQrat : (Q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hQ
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
  have hmulQ : (r.num : ℚ) * (Q : ℚ) = (P : ℚ) * (r.den : ℚ) := by
    have h1 : r * (Q : ℚ) = (P : ℚ) := by rw [hr, div_mul_cancel₀ _ hQrat]
    rw [← Rat.num_div_den r] at h1
    field_simp [hden_ne] at h1
    linarith
  have hmulZ : r.num * Q = P * (r.den : ℤ) := by exact_mod_cast hmulQ
  have hmulN : r.num.natAbs * Q.natAbs = P.natAbs * r.den := by
    have := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using this
  have hdvd_den : r.den ∣ Q.natAbs :=
    r.reduced.symm.dvd_of_dvd_mul_left ⟨P.natAbs, by linarith⟩
  have hden_le : r.den ≤ Q.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hQ) hdvd_den
  have hnum_le : r.num.natAbs ≤ P.natAbs := by
    by_cases hP : P = 0
    · have hr0 : r = 0 := by rw [hr, hP]; simp
      simp [hr0]
    · have hdvd_num : r.num.natAbs ∣ P.natAbs :=
        r.reduced.dvd_of_dvd_mul_right ⟨Q.natAbs, by linarith⟩
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hP) hdvd_num
  exact ⟨hnum_le, hden_le⟩

/-- Bound `ratSize r` from upper bounds on `|r.num|` and `r.den` by `2 ^ B`. -/
theorem ratSize_le_of_le_two_pow {r : ℚ} {B : ℕ}
    (hnum : r.num.natAbs ≤ 2 ^ B) (hden : r.den ≤ 2 ^ B) :
    ratSize r ≤ 2 * B + 3 := by
  have hc1 : Nat.clog 2 (r.num.natAbs + 1) ≤ B + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    have : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hc2 : Nat.clog 2 (r.den + 1) ≤ B + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    have : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hle := ratSize_le_of_clog_le hc1 hc2
  omega

/-- Tight numerator and denominator bounds for `(u₁ * v₂ - u₂ * v₁) / (w₁ * v₂ - w₂ * v₁)`,
where the shared column denominators `v₁.den * v₂.den` cancel out. -/
theorem rat_cramer_shared_col_bound {u₁ u₂ v₁ v₂ w₁ w₂ : ℚ} {Bu Bv Bw : ℕ}
    (hdet : w₁ * v₂ - w₂ * v₁ ≠ 0)
    (hu1n : u₁.num.natAbs * u₂.den ≤ 2 ^ Bu) (hu2n : u₂.num.natAbs * u₁.den ≤ 2 ^ Bu)
    (hud : u₁.den * u₂.den ≤ 2 ^ Bu)
    (hv1n : v₁.num.natAbs * v₂.den ≤ 2 ^ Bv) (hv2n : v₂.num.natAbs * v₁.den ≤ 2 ^ Bv)
    (hw1n : w₁.num.natAbs * w₂.den ≤ 2 ^ Bw) (hw2n : w₂.num.natAbs * w₁.den ≤ 2 ^ Bw)
    (hwd : w₁.den * w₂.den ≤ 2 ^ Bw) :
    ((u₁ * v₂ - u₂ * v₁) / (w₁ * v₂ - w₂ * v₁)).num.natAbs ≤ 2 ^ (Bu + Bv + Bw + 1) ∧
    ((u₁ * v₂ - u₂ * v₁) / (w₁ * v₂ - w₂ * v₁)).den ≤ 2 ^ (Bu + Bv + Bw + 1) := by
  let P : ℤ :=
    (w₁.den : ℤ) * (w₂.den : ℤ) *
      (u₁.num * (u₂.den : ℤ) * (v₂.num * (v₁.den : ℤ)) -
        u₂.num * (u₁.den : ℤ) * (v₁.num * (v₂.den : ℤ)))
  let Q : ℤ :=
    (u₁.den : ℤ) * (u₂.den : ℤ) *
      (w₁.num * (w₂.den : ℤ) * (v₂.num * (v₁.den : ℤ)) -
        w₂.num * (w₁.den : ℤ) * (v₁.num * (v₂.den : ℤ)))
  have hu1d : (u₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u₁.den_pos.ne'
  have hu2d : (u₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u₂.den_pos.ne'
  have hv1d : (v₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v₁.den_pos.ne'
  have hv2d : (v₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v₂.den_pos.ne'
  have hw1d : (w₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w₁.den_pos.ne'
  have hw2d : (w₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w₂.den_pos.ne'
  have hQne : Q ≠ 0 := by
    intro h0; apply hdet
    have h0q : (Q : ℚ) = 0 := by exact_mod_cast h0
    simp only [Q, Int.cast_mul, Int.cast_sub, Int.cast_natCast] at h0q
    have hsub :
        (w₁.num : ℚ) * w₂.den * (v₂.num * v₁.den) -
          w₂.num * w₁.den * (v₁.num * v₂.den) = 0 :=
      (mul_eq_zero.mp h0q).resolve_left (mul_ne_zero hu1d hu2d)
    rw [← Rat.num_div_den w₁, ← Rat.num_div_den w₂, ← Rat.num_div_den v₁, ← Rat.num_div_den v₂]
    field_simp [hw1d, hw2d, hv1d, hv2d]; linarith
  have hdiv : (u₁ * v₂ - u₂ * v₁) / (w₁ * v₂ - w₂ * v₁) = (P : ℚ) / (Q : ℚ) := by
    rw [div_eq_div_iff hdet (Int.cast_ne_zero.mpr hQne)]
    conv_lhs =>
      arg 1
      rw [← Rat.num_div_den u₁, ← Rat.num_div_den u₂, ← Rat.num_div_den v₁, ← Rat.num_div_den v₂]
    conv_rhs =>
      arg 2
      rw [← Rat.num_div_den w₁, ← Rat.num_div_den w₂, ← Rat.num_div_den v₁, ← Rat.num_div_den v₂]
    simp only [P, Q, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    field_simp [hu1d, hu2d, hv1d, hv2d, hw1d, hw2d]
  obtain ⟨hP, hQ⟩ := rat_num_den_le_of_eq_div hQne hdiv
  have hPabs : P.natAbs ≤ 2 ^ (Bu + Bv + Bw + 1) := by
    have hsub :
        (u₁.num * (u₂.den : ℤ) * (v₂.num * (v₁.den : ℤ)) -
          u₂.num * (u₁.den : ℤ) * (v₁.num * (v₂.den : ℤ))).natAbs ≤ 2 ^ (Bu + Bv + 1) := by
      calc _ ≤ (u₁.num * (u₂.den : ℤ) * (v₂.num * (v₁.den : ℤ))).natAbs +
              (u₂.num * (u₁.den : ℤ) * (v₁.num * (v₂.den : ℤ))).natAbs := Int.natAbs_sub_le _ _
        _ = (u₁.num.natAbs * u₂.den) * (v₂.num.natAbs * v₁.den) +
            (u₂.num.natAbs * u₁.den) * (v₁.num.natAbs * v₂.den) := by simp [Int.natAbs_mul]
        _ ≤ 2 ^ Bu * 2 ^ Bv + 2 ^ Bu * 2 ^ Bv :=
            Nat.add_le_add (Nat.mul_le_mul hu1n hv2n) (Nat.mul_le_mul hu2n hv1n)
        _ = 2 ^ (Bu + Bv + 1) := by rw [pow_succ, pow_add]; ring
    have hPeq : P.natAbs = (w₁.den * w₂.den) *
        (u₁.num * (u₂.den : ℤ) * (v₂.num * (v₁.den : ℤ)) -
          u₂.num * (u₁.den : ℤ) * (v₁.num * (v₂.den : ℤ))).natAbs := by
      simp [P, Int.natAbs_mul]
    rw [hPeq]
    calc _ ≤ 2 ^ Bw * 2 ^ (Bu + Bv + 1) := Nat.mul_le_mul hwd hsub
      _ = 2 ^ (Bu + Bv + Bw + 1) := by rw [← pow_add]; congr 1; omega
  have hQabs : Q.natAbs ≤ 2 ^ (Bu + Bv + Bw + 1) := by
    have hsub :
        (w₁.num * (w₂.den : ℤ) * (v₂.num * (v₁.den : ℤ)) -
          w₂.num * (w₁.den : ℤ) * (v₁.num * (v₂.den : ℤ))).natAbs ≤ 2 ^ (Bw + Bv + 1) := by
      calc _ ≤ (w₁.num * (w₂.den : ℤ) * (v₂.num * (v₁.den : ℤ))).natAbs +
              (w₂.num * (w₁.den : ℤ) * (v₁.num * (v₂.den : ℤ))).natAbs := Int.natAbs_sub_le _ _
        _ = (w₁.num.natAbs * w₂.den) * (v₂.num.natAbs * v₁.den) +
            (w₂.num.natAbs * w₁.den) * (v₁.num.natAbs * v₂.den) := by simp [Int.natAbs_mul]
        _ ≤ 2 ^ Bw * 2 ^ Bv + 2 ^ Bw * 2 ^ Bv :=
            Nat.add_le_add (Nat.mul_le_mul hw1n hv2n) (Nat.mul_le_mul hw2n hv1n)
        _ = 2 ^ (Bw + Bv + 1) := by rw [pow_succ, pow_add]; ring
    have hQeq : Q.natAbs = (u₁.den * u₂.den) *
        (w₁.num * (w₂.den : ℤ) * (v₂.num * (v₁.den : ℤ)) -
          w₂.num * (w₁.den : ℤ) * (v₁.num * (v₂.den : ℤ))).natAbs := by
      simp [Q, Int.natAbs_mul]
    rw [hQeq]
    calc _ ≤ 2 ^ Bu * 2 ^ (Bw + Bv + 1) := Nat.mul_le_mul hud hsub
      _ = 2 ^ (Bu + Bv + Bw + 1) := by rw [← pow_add]; congr 1; omega
  exact ⟨hP.trans hPabs, hQ.trans hQabs⟩

/-- Tight numerator and denominator bounds for a single ratio `u / v` (`v ≠ 0`). -/
theorem rat_div_bound {u v : ℚ} {Bu Bv : ℕ} (hv : v ≠ 0)
    (hun : u.num.natAbs ≤ 2 ^ Bu) (hud : u.den ≤ 2 ^ Bu)
    (hvn : v.num.natAbs ≤ 2 ^ Bv) (hvd : v.den ≤ 2 ^ Bv) :
    (u / v).num.natAbs ≤ 2 ^ (Bu + Bv) ∧ (u / v).den ≤ 2 ^ (Bu + Bv) := by
  have hvnum : v.num ≠ 0 := Rat.num_ne_zero.mpr hv
  have hQne : (u.den : ℤ) * v.num ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr u.den_pos.ne') hvnum
  have hdiv : u / v = ((u.num * (v.den : ℤ) : ℤ) : ℚ) / (((u.den : ℤ) * v.num : ℤ) : ℚ) := by
    have hud' : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_pos.ne'
    have hvd' : (v.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.den_pos.ne'
    have hvn' : (v.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvnum
    conv_lhs => rw [← Rat.num_div_den u, ← Rat.num_div_den v]
    push_cast; field_simp [hud', hvd', hvn']
  obtain ⟨hP, hQ⟩ := rat_num_den_le_of_eq_div hQne hdiv
  refine ⟨hP.trans ?_, hQ.trans ?_⟩
  · simp only [Int.natAbs_mul, Int.natAbs_natCast]
    calc u.num.natAbs * v.den ≤ 2 ^ Bu * 2 ^ Bv := Nat.mul_le_mul hun hvd
      _ = 2 ^ (Bu + Bv) := (pow_add _ _ _).symm
  · simp only [Int.natAbs_mul, Int.natAbs_natCast]
    calc u.den * v.num.natAbs ≤ 2 ^ Bu * 2 ^ Bv := Nat.mul_le_mul hud hvn
      _ = 2 ^ (Bu + Bv) := (pow_add _ _ _).symm

/-! ### Polynomial linear-combination normalization -/

private noncomputable def coeffWeight {V : Type*} (p : MvPolynomial V ℚ) (m : V →₀ ℕ) : ℕ :=
  if p.coeff m = 0 then 0 else ratSize (p.coeff m)

private theorem coeff_num_le_two_pow_weight {V : Type*} (p : MvPolynomial V ℚ) (m : V →₀ ℕ) :
    (p.coeff m).num.natAbs ≤ 2 ^ coeffWeight p m := by
  unfold coeffWeight
  split_ifs with h0
  · simp [h0]
  · exact num_natAbs_le_two_pow_ratSize (p.coeff m)

private theorem coeff_den_le_two_pow_weight {V : Type*} (p : MvPolynomial V ℚ) (m : V →₀ ℕ) :
    (p.coeff m).den ≤ 2 ^ coeffWeight p m := by
  unfold coeffWeight
  split_ifs with h0
  · simp [h0]
  · exact den_le_two_pow_ratSize (p.coeff m)

private theorem coeffWeight_le_ratPolySize {V : Type*} (p : MvPolynomial V ℚ) (m : V →₀ ℕ) :
    coeffWeight p m ≤ ratPolySize p := by
  unfold coeffWeight
  split_ifs with h0
  · exact Nat.zero_le _
  · exact ratSize_le_ratPolySize p m (MvPolynomial.mem_support_iff.mpr h0)

private theorem coeffWeight_add_le_ratPolySize {V : Type*} (p : MvPolynomial V ℚ)
    {m₁ m₂ : V →₀ ℕ} (hne : m₁ ≠ m₂) :
    coeffWeight p m₁ + coeffWeight p m₂ ≤ ratPolySize p := by
  classical
  unfold coeffWeight
  split_ifs with h1 h2 h3
  · exact Nat.zero_le _
  · simpa using ratSize_le_ratPolySize p m₂ (MvPolynomial.mem_support_iff.mpr h2)
  · simpa using ratSize_le_ratPolySize p m₁ (MvPolynomial.mem_support_iff.mpr h1)
  · have hm1 : m₁ ∈ p.support := MvPolynomial.mem_support_iff.mpr h1
    have hm2 : m₂ ∈ p.support := MvPolynomial.mem_support_iff.mpr h3
    have hp : p ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₁, hm1⟩
    rw [ratPolySize_eq_sum hp]
    have hsub : ({m₁, m₂} : Finset (V →₀ ℕ)) ⊆ p.support := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hm1
      · rcases Finset.mem_singleton.mp hx with rfl; exact hm2
    calc ratSize (p.coeff m₁) + ratSize (p.coeff m₂)
        = ∑ m ∈ ({m₁, m₂} : Finset (V →₀ ℕ)), ratSize (p.coeff m) := by rw [Finset.sum_pair hne]
      _ ≤ ∑ m ∈ p.support, ratSize (p.coeff m) := Finset.sum_le_sum_of_subset hsub

private theorem poly_pair_num_den_le {V : Type*} (p : MvPolynomial V ℚ)
    {i j : V →₀ ℕ} (hij : i ≠ j) :
    (p.coeff i).num.natAbs * (p.coeff j).den ≤ 2 ^ ratPolySize p ∧
    (p.coeff j).num.natAbs * (p.coeff i).den ≤ 2 ^ ratPolySize p ∧
    (p.coeff i).den * (p.coeff j).den ≤ 2 ^ ratPolySize p := by
  have hw := coeffWeight_add_le_ratPolySize p hij
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ 2 ^ coeffWeight p i * 2 ^ coeffWeight p j :=
          Nat.mul_le_mul (coeff_num_le_two_pow_weight p i) (coeff_den_le_two_pow_weight p j)
      _ = 2 ^ (coeffWeight p i + coeffWeight p j) := (pow_add _ _ _).symm
      _ ≤ 2 ^ ratPolySize p := Nat.pow_le_pow_right (by decide) hw
  · calc _ ≤ 2 ^ coeffWeight p j * 2 ^ coeffWeight p i :=
          Nat.mul_le_mul (coeff_num_le_two_pow_weight p j) (coeff_den_le_two_pow_weight p i)
      _ = 2 ^ (coeffWeight p i + coeffWeight p j) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ ratPolySize p := Nat.pow_le_pow_right (by decide) hw
  · calc _ ≤ 2 ^ coeffWeight p i * 2 ^ coeffWeight p j :=
          Nat.mul_le_mul (coeff_den_le_two_pow_weight p i) (coeff_den_le_two_pow_weight p j)
      _ = 2 ^ (coeffWeight p i + coeffWeight p j) := (pow_add _ _ _).symm
      _ ≤ 2 ^ ratPolySize p := Nat.pow_le_pow_right (by decide) hw

/-- Cramer normalization for polynomial linear combinations: any `r = C a * p + C b * q` in
`MvPolynomial V ℚ` can be rewritten as `r = C a' * p + C b' * q` with denominators bounded by
`2 ^ (ratPolySize p + ratPolySize q + ratPolySize r + 1)`. -/
theorem exists_bounded_poly_linear_comb {V : Type*} {p q r : MvPolynomial V ℚ} {a b : ℚ}
    (heq : r = C a * p + C b * q) :
    ∃ a' b' : ℚ, r = C a' * p + C b' * q ∧
      a'.den ≤ 2 ^ (ratPolySize p + ratPolySize q + ratPolySize r + 1) ∧
      b'.den ≤ 2 ^ (ratPolySize p + ratPolySize q + ratPolySize r + 1) := by
  have hcoord : ∀ m : V →₀ ℕ, r.coeff m = a * p.coeff m + b * q.coeff m := fun m => by
    simp [heq, coeff_C_mul]
  obtain ⟨a', b', hcoord', hcases⟩ := exists_cramer_scalars p.coeff q.coeff r.coeff hcoord
  have heq' : r = C a' * p + C b' * q := by
    ext m; simp [coeff_C_mul, hcoord' m]
  refine ⟨a', b', heq', ?_⟩
  let S := ratPolySize p + ratPolySize q + ratPolySize r
  have h1_le : 1 ≤ 2 ^ (S + 1) := Nat.one_le_two_pow
  rcases hcases with ⟨rfl, rfl⟩ | ⟨i, hpi, rfl, rfl⟩ | ⟨i, hqi, rfl, rfl⟩ |
      ⟨i, j, hij, hdet, rfl, rfl⟩
  · exact ⟨by simpa using h1_le, by simpa using h1_le⟩
  · have hb := (rat_div_bound hpi
      ((coeff_num_le_two_pow_weight r i).trans
        (Nat.pow_le_pow_right (by decide) (coeffWeight_le_ratPolySize r i)))
      ((coeff_den_le_two_pow_weight r i).trans
        (Nat.pow_le_pow_right (by decide) (coeffWeight_le_ratPolySize r i)))
      ((coeff_num_le_two_pow_weight p i).trans
        (Nat.pow_le_pow_right (by decide) (coeffWeight_le_ratPolySize p i)))
      ((coeff_den_le_two_pow_weight p i).trans
        (Nat.pow_le_pow_right (by decide) (coeffWeight_le_ratPolySize p i)))).2
    exact ⟨hb.trans (Nat.pow_le_pow_right (by decide) (by omega)), by simpa using h1_le⟩
  · have hb := (rat_div_bound hqi
      ((coeff_num_le_two_pow_weight r i).trans
        (Nat.pow_le_pow_right (by decide) (coeffWeight_le_ratPolySize r i)))
      ((coeff_den_le_two_pow_weight r i).trans
        (Nat.pow_le_pow_right (by decide) (coeffWeight_le_ratPolySize r i)))
      ((coeff_num_le_two_pow_weight q i).trans
        (Nat.pow_le_pow_right (by decide) (coeffWeight_le_ratPolySize q i)))
      ((coeff_den_le_two_pow_weight q i).trans
        (Nat.pow_le_pow_right (by decide) (coeffWeight_le_ratPolySize q i)))).2
    exact ⟨by simpa using h1_le, hb.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  · obtain ⟨hp1, hp2, hpd⟩ := poly_pair_num_den_le p hij
    obtain ⟨hq1, hq2, hqd⟩ := poly_pair_num_den_le q hij
    obtain ⟨hr1, hr2, hrd⟩ := poly_pair_num_den_le r hij
    have ha' := (rat_cramer_shared_col_bound hdet hr1 hr2 hrd hq1 hq2 hp1 hp2 hpd).2
    have hdet' : q.coeff i * p.coeff j - q.coeff j * p.coeff i ≠ 0 := fun h0 =>
      hdet (by linarith)
    have hb_eq : (p.coeff i * r.coeff j - p.coeff j * r.coeff i) /
        (p.coeff i * q.coeff j - p.coeff j * q.coeff i) =
        (r.coeff i * p.coeff j - r.coeff j * p.coeff i) /
        (q.coeff i * p.coeff j - q.coeff j * p.coeff i) := by
      rw [div_eq_div_iff hdet hdet']; ring
    have hb' := (rat_cramer_shared_col_bound hdet' hr1 hr2 hrd hp1 hp2 hq1 hq2 hqd).2
    rw [← hb_eq] at hb'
    exact ⟨ha'.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      hb'.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- From any unwitnessed `IsPCDerivation` over `ℚ`, extract a witnessed `PCDerivation` on the
exact same lines whose linear-combination denominators are all bounded by
`2 ^ (3 * ratProofSize ls + 1)` and whose scalar list has length at most `2 * ls.length`. -/
theorem exists_normalized_pcDerivation {V : Type*} {w : Bool}
    {Γ ls : List (MvPolynomial V ℚ)} (h : IsPCDerivation w Γ ls) :
    Nonempty { d : PCDerivation V ℚ w Γ ls //
      d.linScalars.length ≤ 2 * ls.length ∧
      ∀ a ∈ d.linScalars, a.den ≤ 2 ^ (3 * ratProofSize ls + 1) } := by
  induction h with
  | nil => exact ⟨⟨.nil, by simp⟩⟩
  | mem _ hp ih =>
    obtain ⟨⟨d, hlen, hden⟩⟩ := ih
    refine ⟨⟨d.cons (.mem _ hp), ?_, ?_⟩⟩
    · simp only [PCDerivation.linScalars_cons_mem, List.length_cons]; omega
    · intro a ha
      rw [PCDerivation.linScalars_cons_mem] at ha
      refine (hden a ha).trans (Nat.pow_le_pow_right (by decide) ?_)
      simp only [ratProofSize_cons]; omega
  | @linear ls₀ p q a b _ hp hq ih =>
    obtain ⟨⟨d, hlen, hden⟩⟩ := ih
    obtain ⟨a', b', heq', ha', hb'⟩ :=
      exists_bounded_poly_linear_comb (p := p) (q := q) (r := C a * p + C b * q) rfl
    let hstep : PCStep V ℚ w Γ ls₀ (C a * p + C b * q) :=
      heq'.symm ▸ PCStep.linear a' b' p q hp hq
    have hsc : (d.cons hstep).linScalars = a' :: b' :: d.linScalars := by
      change (d.cons (heq'.symm ▸ PCStep.linear a' b' p q hp hq)).linScalars = _
      generalize C a * p + C b * q = r at heq' ⊢
      subst heq'
      simp
    refine ⟨⟨d.cons hstep, ?_, ?_⟩⟩
    · rw [hsc]; simp only [List.length_cons]; omega
    · intro c hc
      rw [hsc] at hc
      have hpS : ratPolySize p ≤ ratProofSize ls₀ := ratPolySize_le_ratProofSize hp
      have hqS : ratPolySize q ≤ ratProofSize ls₀ := ratPolySize_le_ratProofSize hq
      have htot : ratPolySize p + ratPolySize q + ratPolySize (C a * p + C b * q) + 1 ≤
          3 * ratProofSize ((C a * p + C b * q) :: ls₀) + 1 := by
        simp only [ratProofSize_cons]; omega
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha'.trans (Nat.pow_le_pow_right (by decide) htot)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact hb'.trans (Nat.pow_le_pow_right (by decide) htot)
        · exact (hden c hc).trans (Nat.pow_le_pow_right (by decide)
            (by simp only [ratProofSize_cons]; omega))
  | mulVar v _ hp ih =>
    obtain ⟨⟨d, hlen, hden⟩⟩ := ih
    refine ⟨⟨d.cons (.mulVar v _ hp), ?_, ?_⟩⟩
    · simp only [PCDerivation.linScalars_cons_mulVar, List.length_cons]; omega
    · intro a ha
      rw [PCDerivation.linScalars_cons_mulVar] at ha
      exact (hden a ha).trans (Nat.pow_le_pow_right (by decide)
        (by simp only [ratProofSize_cons]; omega))
  | sqrt _ hp hsq hw ih =>
    obtain ⟨⟨d, hlen, hden⟩⟩ := ih
    refine ⟨⟨d.cons (.sqrt _ _ hp hsq hw), ?_, ?_⟩⟩
    · simp only [PCDerivation.linScalars_cons_sqrt, List.length_cons]; omega
    · intro a ha
      rw [PCDerivation.linScalars_cons_sqrt] at ha
      exact (hden a ha).trans (Nat.pow_le_pow_right (by decide)
        (by simp only [ratProofSize_cons]; omega))

/-! ### Linear-equation Cramer normalization (for Theorems 4.7 and 4.10) -/

/-- Coordinate accessor `Option (Fin n) → ℚ` for a rational linear equation (`none ↦ rhs`,
`some i ↦ coeffs i`). -/
private def linearEqCoord {n : ℕ} (L : LinearEq n ℚ) : Option (Fin n) → ℚ
  | none => L.rhs
  | some i => L.coeffs i

private theorem linearEqCoord_size_le {n : ℕ} (L : LinearEq n ℚ) (c : Option (Fin n)) :
    ratSize (linearEqCoord L c) ≤ L.ratSize := by
  cases c with
  | none =>
    rw [LinearEq.ratSize_eq]; simp [linearEqCoord]
  | some i =>
    rw [LinearEq.ratSize_eq]
    have h := Finset.single_le_sum (f := fun j : Fin n => ratSize (L.coeffs j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [linearEqCoord]; omega

private theorem linearEqCoord_pair_size_le {n : ℕ} (L : LinearEq n ℚ)
    {c₁ c₂ : Option (Fin n)} (hne : c₁ ≠ c₂) :
    ratSize (linearEqCoord L c₁) + ratSize (linearEqCoord L c₂) ≤ L.ratSize := by
  cases c₁ with
  | none =>
    cases c₂ with
    | none => exact absurd rfl hne
    | some j =>
      rw [LinearEq.ratSize_eq]
      have h := Finset.single_le_sum (f := fun k : Fin n => ratSize (L.coeffs k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simp only [linearEqCoord]; omega
  | some i =>
    cases c₂ with
    | none =>
      rw [LinearEq.ratSize_eq]
      have h := Finset.single_le_sum (f := fun k : Fin n => ratSize (L.coeffs k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [linearEqCoord]; omega
    | some j =>
      have hij : i ≠ j := fun h => hne (congrArg some h)
      rw [LinearEq.ratSize_eq]
      have hpair : ratSize (L.coeffs i) + ratSize (L.coeffs j) ≤
          ∑ k : Fin n, ratSize (L.coeffs k) := by
        calc ratSize (L.coeffs i) + ratSize (L.coeffs j)
            = ∑ k ∈ ({i, j} : Finset (Fin n)), ratSize (L.coeffs k) := by rw [Finset.sum_pair hij]
          _ ≤ ∑ k ∈ Finset.univ, ratSize (L.coeffs k) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      simp only [linearEqCoord]; omega

private theorem linearEq_pair_num_den_le {n : ℕ} (L : LinearEq n ℚ)
    {c₁ c₂ : Option (Fin n)} (hne : c₁ ≠ c₂) :
    (linearEqCoord L c₁).num.natAbs * (linearEqCoord L c₂).den ≤ 2 ^ L.ratSize ∧
    (linearEqCoord L c₂).num.natAbs * (linearEqCoord L c₁).den ≤ 2 ^ L.ratSize ∧
    (linearEqCoord L c₁).den * (linearEqCoord L c₂).den ≤ 2 ^ L.ratSize := by
  have hw := linearEqCoord_pair_size_le L hne
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ 2 ^ ratSize (linearEqCoord L c₁) * 2 ^ ratSize (linearEqCoord L c₂) :=
          Nat.mul_le_mul (num_natAbs_le_two_pow_ratSize _) (den_le_two_pow_ratSize _)
      _ = 2 ^ (ratSize (linearEqCoord L c₁) + ratSize (linearEqCoord L c₂)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ L.ratSize := Nat.pow_le_pow_right (by decide) hw
  · calc _ ≤ 2 ^ ratSize (linearEqCoord L c₂) * 2 ^ ratSize (linearEqCoord L c₁) :=
          Nat.mul_le_mul (num_natAbs_le_two_pow_ratSize _) (den_le_two_pow_ratSize _)
      _ = 2 ^ (ratSize (linearEqCoord L c₁) + ratSize (linearEqCoord L c₂)) := by
          rw [← pow_add, add_comm]
      _ ≤ 2 ^ L.ratSize := Nat.pow_le_pow_right (by decide) hw
  · calc _ ≤ 2 ^ ratSize (linearEqCoord L c₁) * 2 ^ ratSize (linearEqCoord L c₂) :=
          Nat.mul_le_mul (den_le_two_pow_ratSize _) (den_le_two_pow_ratSize _)
      _ = 2 ^ (ratSize (linearEqCoord L c₁) + ratSize (linearEqCoord L c₂)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ L.ratSize := Nat.pow_le_pow_right (by decide) hw

/-- Cramer normalization for rational linear equations: any `L₃ = α L₁ + β L₂` admits scalars
`α', β' ∈ ℚ` with `L₃ = α' L₁ + β' L₂` and both `ratSize α', ratSize β'` bounded linearly in
`L₁.ratSize + L₂.ratSize + L₃.ratSize`. -/
theorem exists_bounded_linearEq_comb {n : ℕ} {L₁ L₂ L₃ : LinearEq n ℚ} {α β : ℚ}
    (heq : L₃ = LinearEq.linComb α β L₁ L₂) :
    ∃ α' β' : ℚ, L₃ = LinearEq.linComb α' β' L₁ L₂ ∧
      ratSize α' ≤ 2 * (L₁.ratSize + L₂.ratSize + L₃.ratSize) + 5 ∧
      ratSize β' ≤ 2 * (L₁.ratSize + L₂.ratSize + L₃.ratSize) + 5 := by
  have hcoord : ∀ c : Option (Fin n),
      linearEqCoord L₃ c = α * linearEqCoord L₁ c + β * linearEqCoord L₂ c := by
    rintro (_ | i) <;> simp [linearEqCoord, heq]
  obtain ⟨α', β', hcoord', hcases⟩ :=
    exists_cramer_scalars (linearEqCoord L₁) (linearEqCoord L₂) (linearEqCoord L₃) hcoord
  have heq' : L₃ = LinearEq.linComb α' β' L₁ L₂ := by
    ext i
    · simpa [linearEqCoord] using hcoord' (some i)
    · simpa [linearEqCoord] using hcoord' none
  refine ⟨α', β', heq', ?_⟩
  let S := L₁.ratSize + L₂.ratSize + L₃.ratSize
  have h0_le : ratSize 0 ≤ 2 * S + 5 := by
    have : ratSize 0 = 2 := by decide
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨c, hc1, rfl, rfl⟩ | ⟨c, hc2, rfl, rfl⟩ |
      ⟨c₁, c₂, hne, hdet, rfl, rfl⟩
  · exact ⟨h0_le, h0_le⟩
  · have hb := rat_div_bound hc1
      ((num_natAbs_le_two_pow_ratSize _).trans
        (Nat.pow_le_pow_right (by decide) (linearEqCoord_size_le L₃ c)))
      ((den_le_two_pow_ratSize _).trans
        (Nat.pow_le_pow_right (by decide) (linearEqCoord_size_le L₃ c)))
      ((num_natAbs_le_two_pow_ratSize _).trans
        (Nat.pow_le_pow_right (by decide) (linearEqCoord_size_le L₁ c)))
      ((den_le_two_pow_ratSize _).trans
        (Nat.pow_le_pow_right (by decide) (linearEqCoord_size_le L₁ c)))
    have hs := ratSize_le_of_le_two_pow hb.1 hb.2
    exact ⟨by omega, h0_le⟩
  · have hb := rat_div_bound hc2
      ((num_natAbs_le_two_pow_ratSize _).trans
        (Nat.pow_le_pow_right (by decide) (linearEqCoord_size_le L₃ c)))
      ((den_le_two_pow_ratSize _).trans
        (Nat.pow_le_pow_right (by decide) (linearEqCoord_size_le L₃ c)))
      ((num_natAbs_le_two_pow_ratSize _).trans
        (Nat.pow_le_pow_right (by decide) (linearEqCoord_size_le L₂ c)))
      ((den_le_two_pow_ratSize _).trans
        (Nat.pow_le_pow_right (by decide) (linearEqCoord_size_le L₂ c)))
    have hs := ratSize_le_of_le_two_pow hb.1 hb.2
    exact ⟨h0_le, by omega⟩
  · obtain ⟨hp1, hp2, hpd⟩ := linearEq_pair_num_den_le L₁ hne
    obtain ⟨hq1, hq2, hqd⟩ := linearEq_pair_num_den_le L₂ hne
    obtain ⟨hr1, hr2, hrd⟩ := linearEq_pair_num_den_le L₃ hne
    have ha := rat_cramer_shared_col_bound hdet hr1 hr2 hrd hq1 hq2 hp1 hp2 hpd
    have hdet' : linearEqCoord L₂ c₁ * linearEqCoord L₁ c₂ -
        linearEqCoord L₂ c₂ * linearEqCoord L₁ c₁ ≠ 0 := fun h0 => hdet (by linarith)
    have hb_eq :
        (linearEqCoord L₁ c₁ * linearEqCoord L₃ c₂ -
          linearEqCoord L₁ c₂ * linearEqCoord L₃ c₁) /
          (linearEqCoord L₁ c₁ * linearEqCoord L₂ c₂ -
            linearEqCoord L₁ c₂ * linearEqCoord L₂ c₁) =
        (linearEqCoord L₃ c₁ * linearEqCoord L₁ c₂ -
          linearEqCoord L₃ c₂ * linearEqCoord L₁ c₁) /
          (linearEqCoord L₂ c₁ * linearEqCoord L₁ c₂ -
            linearEqCoord L₂ c₂ * linearEqCoord L₁ c₁) := by
      rw [div_eq_div_iff hdet hdet']; ring
    have hb := rat_cramer_shared_col_bound hdet' hr1 hr2 hrd hp1 hp2 hq1 hq2 hqd
    rw [← hb_eq] at hb
    have hsa := ratSize_le_of_le_two_pow ha.1 ha.2
    have hsb := ratSize_le_of_le_two_pow hb.1 hb.2
    exact ⟨by omega, by omega⟩

end Papers.toc_v022a004
