module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjil P. Saikia, "Generalized Frobenius
   Partitions Modulo Powers of $2$", arXiv:2609.11813, https://arxiv.org/abs/2609.11813. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_11813/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.FrobeniusNineColors
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2609_11813.GeneralModPowTwo

/-!
# Congruences Modulo $16$ and $8$ for $18$-Colored Generalized Frobenius Partitions

This module formalizes Section 4 (`frobenius.tex:158-262, 518-712`) and the $k = 18$ part of
Concluding Remark 1 (`frobenius.tex:783-790`) of Manjil P. Saikia, *Generalized Frobenius
Partitions Modulo Powers of $2$* (`arXiv:2609.11813`).

## Main declarations

* `Papers.arxiv_2609_11813.cphi_nine_exact`: Chan--Wang--Yang exact identity (`eq:C9-exact`).
* `Papers.arxiv_2609_11813.etaFactor_one_pow_nine_mul_CPhi_nine_intermediate_zmod_four`,
  `etaFactor_one_pow_nine_mul_CPhi_nine_zmod_four`,
  `coeff_etaFactor_one_pow_nine_mul_CPhi_nine_mod_four` (`lem:C9mod4`).
* `Papers.arxiv_2609_11813.borweinCubicA_eq_expand_three_add`, `invEtaFactor_cube_eq`,
  `dissect_three_zero_invEtaFactor_cube`, `dissect_three_one_invEtaFactor_cube`,
  `dissect_three_two_invEtaFactor_cube`,
  `etaFactor_one_pow_nine_mul_CPhi_nine_zmod_four_of_CGT` (`rem:CGT`).
* `Papers.arxiv_2609_11813.hSeries`, `odd_part_cphi_18_eq_four_mul_hSeries`,
  `borweinCubicA_sq_zmod_four`, `borweinCubicA_pow_four_zmod_eight`, `hSeries_zmod_four_via_psi`,
  `hSeries_zmod_four`, `odd_part_cphi_18_zmod_16`,
  `coeff_cphi_18_two_mul_add_one_mod_16` (**Theorem `thm:odd18`**).
* `Papers.arxiv_2609_11813.rSeries`, `unsignedPentagonalSeries`,
  `rSeries_eq_unsignedPentagonalSeries`, `cphi_18_6n_add_1_zmod_16`,
  `dissect_six_one_cphi_18_zmod_16`,
  `coeff_cphi_18_six_mul_add_one_mod_16` (**Theorem `thm:strong`**).
* `Papers.arxiv_2609_11813.cphi_18_6n_add_1_mod_16`,
  `cphi_18_6n_add_1_mod_16_of_legendreSym_eq_neg_one`, `conj_DNS`,
  `cphi_18_30n_add_19_mod_16`, `cphi_18_30n_add_25_mod_16`, `cphi_18_42n_add_19_mod_16`,
  `cphi_18_42n_add_25_mod_16`, `cphi_18_42n_add_37_mod_16` (**Corollary `cor:sharp`**, `conj:DNS`).
* `Papers.arxiv_2609_11813.cphi_18_2n_add_1_mod_8`,
  `cphi_18_2n_add_1_mod_8_of_legendreSym_eq_neg_one`, `cphi_18_6n_add_5_mod_8`,
  `cphi_18_10n_add_5_mod_8`, `cphi_18_10n_add_9_mod_8` (**Corollary `cor:mod8`**).
* `Papers.arxiv_2609_11813.odd_part_cphi_18_zmod_16_simplified`,
  `coeff_cphi_18_two_mul_add_one_simplified_mod_16`, `even_part_cphi_18_zmod_16`,
  `coeff_cphi_18_two_mul_mod_16` (Concluding Remark 1).

## Source correspondence

* `frobenius.tex:158-262`, `518-712`, `783-790`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11813

open PowerSeries QAnalogue Combinatorics _root_.PaperLib.PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Private Helpers -/

section Helpers

private lemma map_expand_ps {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {p : ℕ} (hp : p ≠ 0) (f : R⟦X⟧) :
    map φ (expand p hp f) = expand p hp (map φ f) := by
  ext n; rw [coeff_map]
  by_cases hpn : p ∣ n
  · obtain ⟨q, rfl⟩ := hpn; rw [coeff_expand_mul, coeff_expand_mul, coeff_map]
  · rw [coeff_expand_of_not_dvd p hp _ hpn, coeff_expand_of_not_dvd p hp _ hpn, map_zero]

private lemma zmod_ps_zero {k : ℕ} (n : ℕ) (x : (ZMod k)⟦X⟧)
    (hx : x = C (n : ZMod k)) (h : (n : ZMod k) = 0) : x = 0 := by
  rw [hx, h, map_zero]

private lemma zmod_ps_cast {k : ℕ} (n : ℕ) (m : ℤ) (x y : (ZMod k)⟦X⟧)
    (hx : x = C (n : ZMod k)) (hy : y = C (m : ZMod k)) (h : (n : ZMod k) = m) : x = y := by
  rw [hx, hy, h]

private lemma int_modEq_of_map_zmod {k : ℕ} {f g : ℤ⟦X⟧}
    (h : map (Int.castRingHom (ZMod k)) f = map (Int.castRingHom (ZMod k)) g) (n : ℕ) :
    coeff n f ≡ coeff n g [ZMOD k] := by
  have hc := congrArg (coeff n) h
  rw [coeff_map, coeff_map, eq_intCast, eq_intCast] at hc
  exact (ZMod.intCast_eq_intCast_iff _ _ k).mp hc

private lemma mul_eq_mul_of_zmod {k : ℕ} (c : ℕ) (hk : c * k = 16) {f g : ℤ⟦X⟧}
    (h : map (Int.castRingHom (ZMod k)) f = map (Int.castRingHom (ZMod k)) g) :
    ((c : ℕ) : (ZMod 16)⟦X⟧) * map (Int.castRingHom (ZMod 16)) f =
      ((c : ℕ) : (ZMod 16)⟦X⟧) * map (Int.castRingHom (ZMod 16)) g := by
  ext n
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (int_modEq_of_map_zmod h n)
  have h16 : (c : ℤ) * coeff n f ≡ (c : ℤ) * coeff n g [ZMOD 16] := by
    rw [Int.modEq_iff_dvd]; refine ⟨q, ?_⟩
    have hck : (c : ℤ) * (k : ℤ) = 16 := by exact_mod_cast hk
    calc (c : ℤ) * coeff n g - (c : ℤ) * coeff n f = (c : ℤ) * (coeff n g - coeff n f) := by ring
      _ = 16 * q := by rw [hq, ← mul_assoc, hck]
  have hz := (ZMod.intCast_eq_intCast_iff _ _ 16).mpr h16
  rw [← map_natCast (C : ZMod 16 →+* _) c, coeff_C_mul, coeff_C_mul,
    coeff_map, coeff_map, eq_intCast, eq_intCast]
  simpa only [Int.cast_mul, Int.cast_natCast] using hz

end Helpers

/-! ### Chan--Wang--Yang Identity, Lemma `lem:C9mod4`, and Remark `rem:CGT` -/

section CPhiNineModFour

/-- Exact Chan--Wang--Yang identity (`eq:C9-exact`, `frobenius.tex:523-532`) for
$\mathrm{C}\Phi_9(q)$ over any commutative ring $R$. -/
theorem cphi_nine_exact (R : Type*) [CommRing R] :
    CPhi R 9 =
      324 * X * etaFactor R 3 ^ 8 * invEtaFactor R 1 ^ 9 +
        19683 * X ^ 4 * etaFactor R 9 ^ 12 * invEtaFactor R 1 ^ 9 * invEtaFactor R 3 ^ 4 -
        240 * X * etaFactor R 9 ^ 3 * invEtaFactor R 3 ^ 4 -
        1458 * X ^ 2 * etaFactor R 9 ^ 6 * invEtaFactor R 1 ^ 3 * invEtaFactor R 3 ^ 4 +
        etaFactor R 1 ^ 3 * invEtaFactor R 3 ^ 4 :=
  CPhi_nine_eq_CWY R

private lemma cphi9_interm_alg {A : Type*} [CommRing A] {f₁ f₃ f₉ i₁ i₃ x : A}
    (u1 : f₁ * i₁ = 1) :
    f₁ ^ 9 * (0 * x * f₃ ^ 8 * i₁ ^ 9 + (-1) * x ^ 4 * f₉ ^ 12 * i₁ ^ 9 * i₃ ^ 4 -
        0 * x * f₉ ^ 3 * i₃ ^ 4 - (-2) * x ^ 2 * f₉ ^ 6 * i₁ ^ 3 * i₃ ^ 4 + f₁ ^ 3 * i₃ ^ 4) =
      (f₁ ^ 12 + 2 * x ^ 2 * f₁ ^ 6 * f₉ ^ 6 - x ^ 4 * f₉ ^ 12) * i₃ ^ 4 := by
  calc _ = -(x ^ 4 * f₉ ^ 12 * (f₁ * i₁) ^ 9 * i₃ ^ 4) +
            2 * x ^ 2 * f₁ ^ 6 * f₉ ^ 6 * (f₁ * i₁) ^ 3 * i₃ ^ 4 + f₁ ^ 12 * i₃ ^ 4 := by ring
    _ = _ := by rw [u1, one_pow]; ring

/-- Intermediate congruence (`eq:C9-intermediate`, `frobenius.tex:544-552`) in `(ZMod 4)⟦X⟧`. -/
theorem etaFactor_one_pow_nine_mul_CPhi_nine_intermediate_zmod_four :
    etaFactor (ZMod 4) 1 ^ 9 * CPhi (ZMod 4) 9 =
      (etaFactor (ZMod 4) 1 ^ 12 +
          2 * X ^ 2 * etaFactor (ZMod 4) 1 ^ 6 * etaFactor (ZMod 4) 9 ^ 6 -
        X ^ 4 * etaFactor (ZMod 4) 9 ^ 12) * invEtaFactor (ZMod 4) 3 ^ 4 := by
  have hC1 : (-1 : (ZMod 4)⟦X⟧) = C ((-1 : ℤ) : ZMod 4) := by
    rw [Int.cast_neg, Int.cast_one, map_neg, map_one]
  have hC2 : (-2 : (ZMod 4)⟦X⟧) = C ((-2 : ℤ) : ZMod 4) := by
    rw [Int.cast_neg, Int.cast_ofNat, map_neg]; rfl
  rw [cphi_nine_exact (ZMod 4),
    zmod_ps_zero 324 324 rfl (by decide),
    zmod_ps_cast 19683 (-1) 19683 (-1) rfl hC1 (by decide),
    zmod_ps_zero 240 240 rfl (by decide),
    zmod_ps_cast 1458 (-2) 1458 (-2) rfl hC2 (by decide)]
  exact cphi9_interm_alg (etaFactor_mul_invEtaFactor 1)

private lemma cphi9_mod4_alg {A : Type*} [CommRing A] {f₁ f₃ f₉ i₃ a₃ x : A}
    (u3 : f₃ * i₃ = 1) (h4 : (4 : A) = 0) (hc : f₁ ^ 3 = a₃ * f₃ + x * f₉ ^ 3) :
    (f₁ ^ 12 + 2 * x ^ 2 * f₁ ^ 6 * f₉ ^ 6 - x ^ 4 * f₉ ^ 12) * i₃ ^ 4 =
      a₃ ^ 4 + 2 * x ^ 4 * f₉ ^ 12 * i₃ ^ 4 := by
  have hf12 : f₁ ^ 12 + 2 * x ^ 2 * f₁ ^ 6 * f₉ ^ 6 - x ^ 4 * f₉ ^ 12 =
      (f₁ ^ 3) ^ 4 + 2 * (f₁ ^ 3) ^ 2 * (x * f₉ ^ 3) ^ 2 - (x * f₉ ^ 3) ^ 4 := by ring
  rw [hf12, hc]
  have hnum : (a₃ * f₃ + x * f₉ ^ 3) ^ 4 + 2 * (a₃ * f₃ + x * f₉ ^ 3) ^ 2 * (x * f₉ ^ 3) ^ 2 -
        (x * f₉ ^ 3) ^ 4 =
      a₃ ^ 4 * f₃ ^ 4 + 2 * x ^ 4 * f₉ ^ 12 +
        4 * (a₃ ^ 3 * f₃ ^ 3 * (x * f₉ ^ 3) + 2 * a₃ ^ 2 * f₃ ^ 2 * (x * f₉ ^ 3) ^ 2 +
          2 * a₃ * f₃ * (x * f₉ ^ 3) ^ 3) := by ring
  rw [hnum, h4, zero_mul, add_zero]
  calc (a₃ ^ 4 * f₃ ^ 4 + 2 * x ^ 4 * f₉ ^ 12) * i₃ ^ 4
      = a₃ ^ 4 * (f₃ * i₃) ^ 4 + 2 * x ^ 4 * f₉ ^ 12 * i₃ ^ 4 := by ring
    _ = a₃ ^ 4 + 2 * x ^ 4 * f₉ ^ 12 * i₃ ^ 4 := by rw [u3, one_pow, mul_one]

/-- **Lemma `lem:C9mod4`** (`eq:C9mod4`, `frobenius.tex:534-561`):
$f_1^9 \mathrm{C}\Phi_9(q) \equiv a(q^3)^4 + 2 q^4 \frac{f_9^{12}}{f_3^4} \pmod{4}$. -/
theorem etaFactor_one_pow_nine_mul_CPhi_nine_zmod_four :
    etaFactor (ZMod 4) 1 ^ 9 * CPhi (ZMod 4) 9 =
      expand 3 (NeZero.ne 3) (borweinCubicA (ZMod 4)) ^ 4 +
        2 * X ^ 4 * etaFactor (ZMod 4) 9 ^ 12 * invEtaFactor (ZMod 4) 3 ^ 4 := by
  rw [etaFactor_one_pow_nine_mul_CPhi_nine_intermediate_zmod_four]
  have h := pentagonalSeries_cube_eq_borweinCubicA (ZMod 4)
  rw [← etaFactor_eq_expand (NeZero.ne 3), ← etaFactor_eq_expand (NeZero.ne 9),
    ← etaFactor_one] at h
  have hC1 : (-1 : (ZMod 4)⟦X⟧) = C ((-1 : ℤ) : ZMod 4) := by
    rw [Int.cast_neg, Int.cast_one, map_neg, map_one]
  rw [zmod_ps_cast 3 (-1) 3 (-1) rfl hC1 (by decide)] at h
  have hc : etaFactor (ZMod 4) 1 ^ 3 =
      expand 3 (NeZero.ne 3) (borweinCubicA (ZMod 4)) * etaFactor (ZMod 4) 3 +
        X * etaFactor (ZMod 4) 9 ^ 3 := by
    rw [h]; ring
  exact cphi9_mod4_alg (etaFactor_mul_invEtaFactor 3) (zmod_ps_zero 4 4 rfl (by decide)) hc

/-- Coefficientwise `Int.ModEq` form of **Lemma `lem:C9mod4`**. -/
theorem coeff_etaFactor_one_pow_nine_mul_CPhi_nine_mod_four (n : ℕ) :
    coeff n (etaFactor ℤ 1 ^ 9 * CPhi ℤ 9) ≡
      coeff n (expand 3 (NeZero.ne 3) (borweinCubicA ℤ) ^ 4 +
        2 * X ^ 4 * etaFactor ℤ 9 ^ 12 * invEtaFactor ℤ 3 ^ 4) [ZMOD 4] := by
  refine int_modEq_of_map_zmod ?_ n
  simpa only [map_add, map_mul, map_pow, map_ofNat, map_X, map_expand_ps _ (NeZero.ne 3),
    map_borweinCubicA, map_etaFactor, map_invEtaFactor, map_CPhi] using
    etaFactor_one_pow_nine_mul_CPhi_nine_zmod_four

/-- Cui--Gu--Tang relation `CGT (4.3)` (`frobenius.tex:569`) over any commutative ring $R$:
$a(q) = a(q^3) + 6 q \frac{f_9^3}{f_3}$. -/
theorem borweinCubicA_eq_expand_three_add (R : Type*) [CommRing R] :
    borweinCubicA R =
      expand 3 (NeZero.ne 3) (borweinCubicA R) +
        6 * X * etaFactor R 9 ^ 3 * invEtaFactor R 3 := by
  have hc0 : expand 3 (NeZero.ne 3) (borweinCubicCZero R) * etaFactor R 3 =
      3 * etaFactor R 9 ^ 3 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) (borweinCubicCZero_mul_pentagonalSeries R)
    rwa [map_mul, map_mul, map_ofNat, map_pow, ← expand_mul 3 (NeZero.ne 3) 3 (NeZero.ne 3),
      ← etaFactor_eq_expand (NeZero.ne 3), ← etaFactor_eq_expand (NeZero.ne 9)] at h
  have hc0' : expand 3 (NeZero.ne 3) (borweinCubicCZero R) =
      3 * etaFactor R 9 ^ 3 * invEtaFactor R 3 := by
    calc _ = (expand 3 (NeZero.ne 3) (borweinCubicCZero R) * etaFactor R 3) * invEtaFactor R 3 := by
            rw [mul_assoc, etaFactor_mul_invEtaFactor, mul_one]
      _ = _ := by rw [hc0]
  conv_lhs => rw [borweinCubicA_three_dissect R]
  rw [two_nsmul, ← two_mul, hc0']; ring

private lemma invEtaFactor_cube_alg {A : Type*} [CommRing A] {f₁ f₃ f₉ i₁ i₃ a₃ x : A}
    (u1 : f₁ * i₁ = 1) (u3 : f₃ * i₃ = 1)
    (h1 : f₁ ^ 3 = a₃ * f₃ - 3 * x * f₉ ^ 3)
    (h2 : a₃ ^ 3 * f₃ ^ 3 * f₉ ^ 3 = f₃ ^ 12 + 27 * x ^ 3 * f₉ ^ 12) :
    i₁ ^ 3 = a₃ ^ 2 * f₉ ^ 3 * i₃ ^ 10 + x * (3 * a₃ * f₉ ^ 6 * i₃ ^ 11) +
      x ^ 2 * (9 * f₉ ^ 9 * i₃ ^ 12) := by
  have hdiff : f₁ ^ 3 * (a₃ ^ 2 * f₃ ^ 2 + 3 * x * a₃ * f₃ * f₉ ^ 3 +
      9 * x ^ 2 * f₉ ^ 6) * f₉ ^ 3 = f₃ ^ 12 := by
    rw [h1]
    calc _ = a₃ ^ 3 * f₃ ^ 3 * f₉ ^ 3 - 27 * x ^ 3 * f₉ ^ 12 := by ring
      _ = f₃ ^ 12 := by rw [h2]; ring
  calc i₁ ^ 3 = i₁ ^ 3 * (f₃ * i₃) ^ 12 := by rw [u3, one_pow, mul_one]
    _ = i₁ ^ 3 * (f₁ ^ 3 * (a₃ ^ 2 * f₃ ^ 2 + 3 * x * a₃ * f₃ * f₉ ^ 3 +
          9 * x ^ 2 * f₉ ^ 6) * f₉ ^ 3) * i₃ ^ 12 := by rw [hdiff]; ring
    _ = (f₁ * i₁) ^ 3 * (a₃ ^ 2 * (f₃ * i₃) ^ 2 * f₉ ^ 3 * i₃ ^ 10 +
          x * (3 * a₃ * (f₃ * i₃) * f₉ ^ 6 * i₃ ^ 11) +
          x ^ 2 * (9 * f₉ ^ 9 * i₃ ^ 12)) := by ring
    _ = _ := by rw [u1, u3]; ring

/-- Cui--Gu--Tang $3$-dissection `CGT (4.5)` of $1 / f_1^3$ (`frobenius.tex:570`) over any
commutative ring $R$. -/
theorem invEtaFactor_cube_eq (R : Type*) [CommRing R] :
    invEtaFactor R 1 ^ 3 =
      expand 3 (NeZero.ne 3) (borweinCubicA R ^ 2 * etaFactor R 3 ^ 3 * invEtaFactor R 1 ^ 10) +
        X * expand 3 (NeZero.ne 3)
          (3 * borweinCubicA R * etaFactor R 3 ^ 6 * invEtaFactor R 1 ^ 11) +
        X ^ 2 * expand 3 (NeZero.ne 3) (9 * etaFactor R 3 ^ 9 * invEtaFactor R 1 ^ 12) := by
  have he1 : expand 3 (NeZero.ne 3)
      (borweinCubicA R ^ 2 * etaFactor R 3 ^ 3 * invEtaFactor R 1 ^ 10) =
      expand 3 (NeZero.ne 3) (borweinCubicA R) ^ 2 * etaFactor R 9 ^ 3 * invEtaFactor R 3 ^ 10 := by
    rw [map_mul, map_mul, map_pow, map_pow, map_pow,
      expand_etaFactor (R := R) (NeZero.ne 3), expand_invEtaFactor (R := R) (NeZero.ne 3)]
  have he2 : expand 3 (NeZero.ne 3)
      (3 * borweinCubicA R * etaFactor R 3 ^ 6 * invEtaFactor R 1 ^ 11) =
      3 * expand 3 (NeZero.ne 3) (borweinCubicA R) * etaFactor R 9 ^ 6 * invEtaFactor R 3 ^ 11 := by
    rw [map_mul, map_mul, map_mul, map_ofNat, map_pow, map_pow,
      expand_etaFactor (R := R) (NeZero.ne 3), expand_invEtaFactor (R := R) (NeZero.ne 3)]
  have he3 : expand 3 (NeZero.ne 3) (9 * etaFactor R 3 ^ 9 * invEtaFactor R 1 ^ 12) =
      9 * etaFactor R 9 ^ 9 * invEtaFactor R 3 ^ 12 := by
    rw [map_mul, map_mul, map_ofNat, map_pow, map_pow,
      expand_etaFactor (R := R) (NeZero.ne 3), expand_invEtaFactor (R := R) (NeZero.ne 3)]
  rw [he1, he2, he3]
  have h1 : etaFactor R 1 ^ 3 = expand 3 (NeZero.ne 3) (borweinCubicA R) * etaFactor R 3 -
      3 * X * etaFactor R 9 ^ 3 := by
    have h := pentagonalSeries_cube_eq_borweinCubicA R
    rwa [← etaFactor_eq_expand (NeZero.ne 3), ← etaFactor_eq_expand (NeZero.ne 9),
      ← etaFactor_one] at h
  have h2 : expand 3 (NeZero.ne 3) (borweinCubicA R) ^ 3 * etaFactor R 3 ^ 3 * etaFactor R 9 ^ 3 =
      etaFactor R 3 ^ 12 + 27 * X ^ 3 * etaFactor R 9 ^ 12 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) (borweinCubicA_cube_mul R)
    simp only [map_add, map_mul, map_pow, map_ofNat, expand_X, ← etaFactor_one,
      expand_etaFactor (R := R) (NeZero.ne 3)] at h
    simpa only [show 3 * 3 = 9 from rfl] using h
  exact invEtaFactor_cube_alg (etaFactor_mul_invEtaFactor 1) (etaFactor_mul_invEtaFactor 3) h1 h2

/-- Residue-$0$ $3$-dissection component of $1 / f_1^3$. -/
theorem dissect_three_zero_invEtaFactor_cube (R : Type*) [CommRing R] :
    dissect 3 0 (invEtaFactor R 1 ^ 3) =
      borweinCubicA R ^ 2 * etaFactor R 3 ^ 3 * invEtaFactor R 1 ^ 10 :=
  dissect_three_zero_of_eq (invEtaFactor_cube_eq R)

/-- Residue-$1$ $3$-dissection component of $1 / f_1^3$. -/
theorem dissect_three_one_invEtaFactor_cube (R : Type*) [CommRing R] :
    dissect 3 1 (invEtaFactor R 1 ^ 3) =
      3 * borweinCubicA R * etaFactor R 3 ^ 6 * invEtaFactor R 1 ^ 11 :=
  dissect_three_one_of_eq (invEtaFactor_cube_eq R)

/-- Residue-$2$ $3$-dissection component of $1 / f_1^3$. -/
theorem dissect_three_two_invEtaFactor_cube (R : Type*) [CommRing R] :
    dissect 3 2 (invEtaFactor R 1 ^ 3) = 9 * etaFactor R 3 ^ 9 * invEtaFactor R 1 ^ 12 :=
  dissect_three_two_of_eq (invEtaFactor_cube_eq R)

private lemma cphi9_cgt_prep_alg {A : Type*} [CommRing A] {f₁ i₁ a a₃ t1 t2 : A}
    (u1 : f₁ * i₁ = 1) :
    f₁ ^ 9 * (a ^ 3 * a₃ * i₁ ^ 9 + t1 * i₁ ^ 12 + t2 * i₁ ^ 12) =
      a ^ 3 * a₃ + t1 * i₁ ^ 3 + t2 * i₁ ^ 3 := by
  calc _ = a ^ 3 * a₃ * (f₁ * i₁) ^ 9 + t1 * (f₁ * i₁) ^ 9 * i₁ ^ 3 +
            t2 * (f₁ * i₁) ^ 9 * i₁ ^ 3 := by ring
    _ = _ := by rw [u1, one_pow]; ring

private lemma cphi9_cgt_alg {A : Type*} [CommRing A] {f₃ f₉ i₁ i₃ a a₃ x : A}
    (u3 : f₃ * i₃ = 1) (h4 : (4 : A) = 0)
    (ha : a = a₃ + 2 * x * f₉ ^ 3 * i₃)
    (hi : i₁ ^ 3 = a₃ ^ 2 * f₉ ^ 3 * i₃ ^ 10 + x * (3 * a₃ * f₉ ^ 6 * i₃ ^ 11) +
      x ^ 2 * (9 * f₉ ^ 9 * i₃ ^ 12)) :
    a ^ 3 * a₃ + 2 * x * a * f₃ ^ 9 * i₁ ^ 3 + 2 * x ^ 2 * f₃ ^ 8 * f₉ ^ 3 * i₁ ^ 3 =
      a₃ ^ 4 + 2 * x ^ 4 * f₉ ^ 12 * i₃ ^ 4 := by
  have hf9 : f₃ ^ 9 * i₁ ^ 3 = (f₃ * i₃) ^ 9 * (a₃ ^ 2 * f₉ ^ 3 * i₃ +
      3 * x * a₃ * f₉ ^ 6 * i₃ ^ 2 + 9 * x ^ 2 * f₉ ^ 9 * i₃ ^ 3) := by
    rw [hi]; ring
  have hf8 : f₃ ^ 8 * i₁ ^ 3 = (f₃ * i₃) ^ 8 * (a₃ ^ 2 * f₉ ^ 3 * i₃ ^ 2 +
      3 * x * a₃ * f₉ ^ 6 * i₃ ^ 3 + 9 * x ^ 2 * f₉ ^ 9 * i₃ ^ 4) := by
    rw [hi]; ring
  rw [u3, one_pow, one_mul] at hf9 hf8
  rw [show 2 * x * a * f₃ ^ 9 * i₁ ^ 3 = 2 * x * a * (f₃ ^ 9 * i₁ ^ 3) by ring,
    show 2 * x ^ 2 * f₃ ^ 8 * f₉ ^ 3 * i₁ ^ 3 = 2 * x ^ 2 * f₉ ^ 3 * (f₃ ^ 8 * i₁ ^ 3) by ring,
    hf9, hf8, ha]
  calc _ = a₃ ^ 4 + 2 * x ^ 4 * f₉ ^ 12 * i₃ ^ 4 +
          4 * (2 * a₃ ^ 3 * (x * f₉ ^ 3 * i₃) + 6 * a₃ ^ 2 * (x * f₉ ^ 3 * i₃) ^ 2 +
            11 * a₃ * (x * f₉ ^ 3 * i₃) ^ 3 + 13 * (x * f₉ ^ 3 * i₃) ^ 4) := by ring
    _ = _ := by rw [h4, zero_mul, add_zero]

/-- **Remark `rem:CGT`** (`frobenius.tex:563-571`): independent derivation of `lem:C9mod4` from
`CPhi_nine_eq_CGT`, `borweinCubicA_eq_expand_three_add`, and `invEtaFactor_cube_eq`. -/
theorem etaFactor_one_pow_nine_mul_CPhi_nine_zmod_four_of_CGT :
    etaFactor (ZMod 4) 1 ^ 9 * CPhi (ZMod 4) 9 =
      expand 3 (NeZero.ne 3) (borweinCubicA (ZMod 4)) ^ 4 +
        2 * X ^ 4 * etaFactor (ZMod 4) 9 ^ 12 * invEtaFactor (ZMod 4) 3 ^ 4 := by
  have hcgt : etaFactor (ZMod 4) 1 ^ 9 * CPhi (ZMod 4) 9 =
      borweinCubicA (ZMod 4) ^ 3 * expand 3 (NeZero.ne 3) (borweinCubicA (ZMod 4)) +
        54 * X * borweinCubicA (ZMod 4) * etaFactor (ZMod 4) 3 ^ 9 * invEtaFactor (ZMod 4) 1 ^ 3 +
        162 * X ^ 2 * etaFactor (ZMod 4) 3 ^ 8 * etaFactor (ZMod 4) 9 ^ 3 *
          invEtaFactor (ZMod 4) 1 ^ 3 := by
    rw [CPhi_nine_eq_CGT (ZMod 4)]
    have hp := cphi9_cgt_prep_alg (a := borweinCubicA (ZMod 4))
      (a₃ := expand 3 (NeZero.ne 3) (borweinCubicA (ZMod 4)))
      (t1 := 54 * X * borweinCubicA (ZMod 4) * etaFactor (ZMod 4) 3 ^ 9)
      (t2 := 162 * X ^ 2 * etaFactor (ZMod 4) 3 ^ 8 * etaFactor (ZMod 4) 9 ^ 3)
      (etaFactor_mul_invEtaFactor 1)
    simpa only [mul_assoc] using hp
  have ha := borweinCubicA_eq_expand_three_add (ZMod 4)
  rw [zmod_ps_cast 6 2 6 2 rfl rfl (by decide)] at ha
  have hi₁ := invEtaFactor_cube_eq (ZMod 4)
  simp only [map_mul, map_pow, map_ofNat, expand_etaFactor (R := ZMod 4) (NeZero.ne 3),
    expand_invEtaFactor (R := ZMod 4) (NeZero.ne 3)] at hi₁
  rw [show (3 * 3 : ℕ) = 9 from rfl] at hi₁
  rw [hcgt, zmod_ps_cast 54 2 54 2 rfl rfl (by decide),
    zmod_ps_cast 162 2 162 2 rfl rfl (by decide)]
  exact cphi9_cgt_alg (etaFactor_mul_invEtaFactor 3) (zmod_ps_zero 4 4 rfl (by decide)) ha hi₁

end CPhiNineModFour

/-! ### Auxiliary Series $H(q)$ and Theorem `thm:odd18` -/

section OddPartEighteen

/-- Auxiliary series $H(q) := \frac{f_4^4}{f_1^4}\mathrm{C}\Phi_9(q)$ (`eq:H`, `frobenius.tex:575`).
-/
@[expose] noncomputable def hSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  etaFactor R 4 ^ 4 * invEtaFactor R 1 ^ 4 * CPhi R 9

lemma hSeries_def (R : Type*) [CommRing R] :
    hSeries R = etaFactor R 4 ^ 4 * invEtaFactor R 1 ^ 4 * CPhi R 9 := rfl

@[simp] lemma map_hSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (hSeries R) = hSeries S := by
  simp [hSeries_def, map_CPhi]

/-- Odd-index specialization (`eq:oddpart`, `frobenius.tex:578-582`) of Theorem `thm:general`
for $k = 18$, $m = 4$:
$\sum_{n \ge 0} c\phi_{18}(2n + 1) q^n \equiv 4 H(q) \pmod{16}$. -/
theorem odd_part_cphi_18_eq_four_mul_hSeries :
    dissect 2 1 (CPhi (ZMod 16) 18) = 4 * hSeries (ZMod 16) := by
  have h := odd_part_cphi_mod_two_pow_zmod (m := 4) (k := 18) (by decide) (by decide)
  change dissect 2 1 (CPhi (ZMod 16) 18) =
    4 * (etaFactor (ZMod 16) 4 ^ 4 * invEtaFactor (ZMod 16) 1 ^ 4) * CPhi (ZMod 16) 9 at h
  rw [h, hSeries_def, mul_assoc]

private lemma borweinCubicA_eq_one_add_two_mul :
    ∃ B : ℤ⟦X⟧, borweinCubicA ℤ = 1 + 2 * B := by
  refine ⟨mk fun n ↦ if n = 0 then 0 else coeff n (borweinCubicA ℤ) / 2, ?_⟩
  ext n; rcases n with _ | n
  · rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_borweinCubicA, map_add,
      coeff_zero_eq_constantCoeff_apply, map_one, show (2 : ℤ⟦X⟧) = C 2 from rfl,
      coeff_C_mul, coeff_mk]
    simp
  · rw [map_add, coeff_one, ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero n)), zero_add,
      show (2 : ℤ⟦X⟧) = C 2 from rfl, coeff_C_mul, coeff_mk,
      ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero n)),
      Int.mul_ediv_cancel' (even_coeff_borweinCubicA (Nat.succ_pos n))]

/-- Congruence $a(q)^2 \equiv 1 \pmod{4}$ (`frobenius.tex:613`). -/
theorem borweinCubicA_sq_zmod_four : borweinCubicA (ZMod 4) ^ 2 = 1 := by
  obtain ⟨B, hB⟩ := borweinCubicA_eq_one_add_two_mul
  have hmap := congrArg (map (Int.castRingHom (ZMod 4)))
    (by rw [hB]; ring : borweinCubicA ℤ ^ 2 = 1 + 4 * (B + B ^ 2))
  rw [map_pow, map_borweinCubicA, map_add, map_one, map_mul, map_ofNat,
    zmod_ps_zero 4 4 rfl (by decide), zero_mul, add_zero] at hmap
  exact hmap

/-- Congruence $a(q)^4 \equiv 1 \pmod{8}$ (`frobenius.tex:614`). -/
theorem borweinCubicA_pow_four_zmod_eight : borweinCubicA (ZMod 8) ^ 4 = 1 := by
  obtain ⟨B, hB⟩ := borweinCubicA_eq_one_add_two_mul
  have hmap := congrArg (map (Int.castRingHom (ZMod 8)))
    (by rw [hB]; ring : borweinCubicA ℤ ^ 4 = 1 + 8 * (B + B ^ 2 + 2 * (B + B ^ 2) ^ 2))
  rw [map_pow, map_borweinCubicA, map_add, map_one, map_mul, map_ofNat,
    zmod_ps_zero 8 8 rfl (by decide), zero_mul, add_zero] at hmap
  exact hmap

/-- Congruence $a(q)^4 \equiv 1 \pmod{4}$. -/
theorem borweinCubicA_pow_four_zmod_four : borweinCubicA (ZMod 4) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, borweinCubicA_sq_zmod_four, one_pow]

/-- Intermediate congruence (`eq:H-via-psi`, `frobenius.tex:586-592`) for $H(q)$ modulo $4$:
$H(q) \equiv \psi(q) a(q^3)^4 + 2 q^4 \psi(q) \frac{f_9^{12}}{f_3^4} \pmod{4}$. -/
theorem hSeries_zmod_four_via_psi :
    hSeries (ZMod 4) =
      ramanujanPsi (ZMod 4) * expand 3 (NeZero.ne 3) (borweinCubicA (ZMod 4)) ^ 4 +
        2 * X ^ 4 * ramanujanPsi (ZMod 4) *
          etaFactor (ZMod 4) 9 ^ 12 * invEtaFactor (ZMod 4) 3 ^ 4 := by
  have ha : etaFactor (ZMod 4) 1 ^ 4 = etaFactor (ZMod 4) 2 ^ 2 := by
    simpa using etaFactor_pow_two_pow_zmod (m := 2) (by decide) 1
  have hb : etaFactor (ZMod 4) 2 ^ 4 = etaFactor (ZMod 4) 4 ^ 2 := by
    simpa using etaFactor_pow_two_pow_zmod (m := 2) (by decide) 2
  have h14 : etaFactor (ZMod 4) 4 ^ 4 = etaFactor (ZMod 4) 1 ^ 16 := by
    calc etaFactor (ZMod 4) 4 ^ 4 = (etaFactor (ZMod 4) 4 ^ 2) ^ 2 := by ring
      _ = (etaFactor (ZMod 4) 2 ^ 4) ^ 2 := by rw [← hb]
      _ = (etaFactor (ZMod 4) 2 ^ 2) ^ 4 := by ring
      _ = (etaFactor (ZMod 4) 1 ^ 4) ^ 4 := by rw [← ha]
      _ = etaFactor (ZMod 4) 1 ^ 16 := by ring
  rw [hSeries_def, h14]
  calc etaFactor (ZMod 4) 1 ^ 16 * invEtaFactor (ZMod 4) 1 ^ 4 * CPhi (ZMod 4) 9
      = etaFactor (ZMod 4) 1 ^ 3 * (etaFactor (ZMod 4) 1 ^ 4 * invEtaFactor (ZMod 4) 1 ^ 4) *
          (etaFactor (ZMod 4) 1 ^ 9 * CPhi (ZMod 4) 9) := by ring
    _ = ramanujanPsi (ZMod 4) * (expand 3 (NeZero.ne 3) (borweinCubicA (ZMod 4)) ^ 4 +
          2 * X ^ 4 * etaFactor (ZMod 4) 9 ^ 12 * invEtaFactor (ZMod 4) 3 ^ 4) := by
        rw [etaFactor_pow_mul_invEtaFactor_pow, mul_one, etaFactor_one_cube_zmod_four,
          etaFactor_one_pow_nine_mul_CPhi_nine_zmod_four]
    _ = _ := by ring

/-- Final congruence (`eq:H-final`, `frobenius.tex:615-619`) for $H(q)$ modulo $4$:
$H(q) \equiv \psi(q) + 2 q^4 \psi(q) \frac{f_9^{12}}{f_3^4} \pmod{4}$. -/
theorem hSeries_zmod_four :
    hSeries (ZMod 4) =
      ramanujanPsi (ZMod 4) +
        2 * X ^ 4 * ramanujanPsi (ZMod 4) *
          etaFactor (ZMod 4) 9 ^ 12 * invEtaFactor (ZMod 4) 3 ^ 4 := by
  rw [hSeries_zmod_four_via_psi, ← map_pow, borweinCubicA_pow_four_zmod_four, map_one, mul_one]

/-- **Theorem `thm:odd18`** (`eq:odd18`, `frobenius.tex:180-187, 620-627`) in `(ZMod 16)⟦X⟧`:
$\sum_{n \ge 0} c\phi_{18}(2n + 1) q^n \equiv 4 \psi(q) + 8 q^4 \psi(q) \frac{f_9^{12}}{f_3^4}
\pmod{16}$. -/
theorem odd_part_cphi_18_zmod_16 :
    dissect 2 1 (CPhi (ZMod 16) 18) =
      4 * ramanujanPsi (ZMod 16) +
        8 * X ^ 4 * ramanujanPsi (ZMod 16) *
          etaFactor (ZMod 16) 9 ^ 12 * invEtaFactor (ZMod 16) 3 ^ 4 := by
  let g : ℤ⟦X⟧ := ramanujanPsi ℤ + 2 * X ^ 4 * ramanujanPsi ℤ * etaFactor ℤ 9 ^ 12 *
    invEtaFactor ℤ 3 ^ 4
  have hg4 : map (Int.castRingHom (ZMod 4)) (hSeries ℤ) = map (Int.castRingHom (ZMod 4)) g := by
    simp only [g, map_hSeries, map_add, map_mul, map_pow, map_ofNat, map_X, map_ramanujanPsi,
      map_etaFactor, map_invEtaFactor]
    exact hSeries_zmod_four
  have hg16 := mul_eq_mul_of_zmod 4 rfl hg4
  simp only [g, map_hSeries, map_add, map_mul, map_pow, map_ofNat, map_X, map_ramanujanPsi,
    map_etaFactor, map_invEtaFactor] at hg16
  rw [odd_part_cphi_18_eq_four_mul_hSeries, show (4 : (ZMod 16)⟦X⟧) = ((4 : ℕ) : (ZMod 16)⟦X⟧)
    from rfl, hg16]
  norm_cast; ring

/-- Coefficientwise `Int.ModEq` form of **Theorem `thm:odd18`** (`eq:odd18`). -/
theorem coeff_cphi_18_two_mul_add_one_mod_16 (n : ℕ) :
    (cphi 18 (2 * n + 1) : ℤ) ≡
      coeff n (4 * ramanujanPsi ℤ +
        8 * X ^ 4 * ramanujanPsi ℤ * etaFactor ℤ 9 ^ 12 * invEtaFactor ℤ 3 ^ 4) [ZMOD 16] := by
  have h := int_modEq_of_map_zmod (f := dissect 2 1 (CPhi ℤ 18))
    (g := 4 * ramanujanPsi ℤ +
      8 * X ^ 4 * ramanujanPsi ℤ * etaFactor ℤ 9 ^ 12 * invEtaFactor ℤ 3 ^ 4)
    (k := 16) ?_ n
  · rwa [coeff_dissect, coeff_CPhi] at h
  · rw [← dissect_map, map_CPhi, odd_part_cphi_18_zmod_16]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_X, map_ramanujanPsi, map_etaFactor,
      map_invEtaFactor]

end OddPartEighteen

/-! ### Series $R(q)$, `unsignedPentagonalSeries`, and Theorem `thm:strong` -/

section StrongTheorem

/-- Auxiliary series $R(q) := \frac{f_2 f_3^2}{f_1 f_6}$ (`frobenius.tex:632`). -/
@[expose] noncomputable def rSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  etaFactor R 2 * etaFactor R 3 ^ 2 * invEtaFactor R 1 * invEtaFactor R 6

lemma rSeries_def (R : Type*) [CommRing R] :
    rSeries R = etaFactor R 2 * etaFactor R 3 ^ 2 * invEtaFactor R 1 * invEtaFactor R 6 := rfl

@[simp] lemma map_rSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (rSeries R) = rSeries S := by
  simp [rSeries_def]

/-- $3$-dissection of $\psi(q)$ (`eq:psi-RS`, `frobenius.tex:635-638`):
$\psi(q) = R(q^3) + q\,\psi(q^9)$. -/
theorem ramanujanPsi_eq_rSeries_expand_three (R : Type*) [CommRing R] :
    ramanujanPsi R =
      expand 3 (NeZero.ne 3) (rSeries R) + X * expand 9 (NeZero.ne 9) (ramanujanPsi R) := by
  have h1 : expand 3 (NeZero.ne 3) (rSeries R) =
      etaFactor R 6 * etaFactor R 9 ^ 2 * invEtaFactor R 3 * invEtaFactor R 18 := by
    simp only [rSeries_def, map_mul, map_pow, expand_etaFactor (NeZero.ne 3),
      expand_invEtaFactor (NeZero.ne 3)]
  have h2 : expand 9 (NeZero.ne 9) (ramanujanPsi R) = etaFactor R 18 ^ 2 * invEtaFactor R 9 := by
    rw [ramanujanPsi_eq_etaFactor_sq_mul_invEtaFactor, map_mul, map_pow,
      expand_etaFactor (NeZero.ne 9), expand_invEtaFactor (NeZero.ne 9)]
  rw [h1, h2, ramanujanPsi_three_dissect_eta]; ring

/-- Action of $U_3$ on $\psi(q)$ (`frobenius.tex:640`): $U_3 \psi(q) = R(q)$. -/
theorem u3Op_ramanujanPsi_eq_rSeries (R : Type*) [CommRing R] :
    u3Op (ramanujanPsi R) = rSeries R := by
  rw [u3Op_def]
  refine dissect_three_zero_of_eq (g₁ := expand 3 (NeZero.ne 3) (ramanujanPsi R)) (g₂ := 0) ?_
  conv_lhs => rw [ramanujanPsi_eq_rSeries_expand_three]
  rw [expand_mul 3 (NeZero.ne 3) 3 (NeZero.ne 3), map_zero, mul_zero, add_zero]

/-- Vanishing of the $3n + 2$ coefficients of $\psi(q)$ (`frobenius.tex:639-640`). -/
theorem dissect_three_two_ramanujanPsi_eq_zero (R : Type*) [CommRing R] :
    dissect 3 2 (ramanujanPsi R) = 0 :=
  dissect_three_two_ramanujanPsi R

private lemma u3Op_X_mul_ramanujanPsi (R : Type*) [CommRing R] :
    u3Op (X * ramanujanPsi R) = 0 := by
  ext n; rcases n with _ | n
  · simp [coeff_u3Op]
  · rw [coeff_u3Op, show 3 * (n + 1) = (3 * n + 2) + 1 by omega, coeff_succ_X_mul,
      ← coeff_dissect 3 2 n (ramanujanPsi R), dissect_three_two_ramanujanPsi_eq_zero, map_zero,
      map_zero]

/-- Product formula (`eq:C18-6n1-product`, `frobenius.tex:658-661`) for the $6n + 1$ subsequence:
$U_3\bigl(\sum_{n \ge 0} c\phi_{18}(2n + 1) q^n\bigr) \equiv 4 R(q) \pmod{16}$. -/
theorem u3Op_odd_part_cphi_18_zmod_16 :
    u3Op (dissect 2 1 (CPhi (ZMod 16) 18)) = 4 * rSeries (ZMod 16) := by
  rw [odd_part_cphi_18_zmod_16, u3Op_add]
  have h1 : u3Op (4 * ramanujanPsi (ZMod 16)) = 4 * rSeries (ZMod 16) := by
    rw [show (4 : ((ZMod 16)⟦X⟧)) = C 4 from rfl, u3Op_C_mul, u3Op_ramanujanPsi_eq_rSeries]
  have h2 : u3Op (8 * X ^ 4 * ramanujanPsi (ZMod 16) *
      etaFactor (ZMod 16) 9 ^ 12 * invEtaFactor (ZMod 16) 3 ^ 4) = 0 := by
    have hrew : 8 * X ^ 4 * ramanujanPsi (ZMod 16) *
          etaFactor (ZMod 16) 9 ^ 12 * invEtaFactor (ZMod 16) 3 ^ 4 =
        C (8 : ZMod 16) * ((X * ramanujanPsi (ZMod 16)) *
          expand 3 (NeZero.ne 3) (X * etaFactor (ZMod 16) 3 ^ 12 *
            invEtaFactor (ZMod 16) 1 ^ 4)) := by
      simp only [map_mul, map_pow, expand_X, expand_etaFactor (NeZero.ne 3),
        expand_invEtaFactor (NeZero.ne 3), mul_one]
      change _ = (8 : (ZMod 16)⟦X⟧) * _; ring
    rw [hrew, u3Op_C_mul, u3Op_mul_expand_three, u3Op_X_mul_ramanujanPsi, zero_mul, mul_zero]
  rw [h1, h2, add_zero]

private lemma isSquare_nat_iff_sqrt (n : ℕ) : IsSquare n ↔ Nat.sqrt n ^ 2 = n :=
  ⟨fun ⟨m, hm⟩ ↦ by rw [hm, Nat.sqrt_eq, sq], fun h ↦ ⟨Nat.sqrt n, by rw [← sq]; exact h.symm⟩⟩

/-- Characterization of generalized pentagonal numbers (`frobenius.tex:679-684`):
$24 n + 1$ is a perfect square if and only if $n = r (3 r - 1) / 2$ for some $r \in \mathbb{Z}$. -/
theorem isSquare_twentyFour_mul_add_one_iff_mem_range_pentagonal (n : ℕ) :
    IsSquare (24 * n + 1) ↔ n ∈ Set.range pentagonal := by
  constructor
  · rintro ⟨m, hm⟩
    have hm2 : (m * m) % 6 = 1 := by omega
    rw [Nat.mul_mod] at hm2
    have hlt : m % 6 < 6 := Nat.mod_lt m (by decide)
    interval_cases hmod : m % 6 <;> (try exact absurd hm2 (by decide))
    · set k : ℕ := m / 6; have hmk : m = 6 * k + 1 := by omega
      refine ⟨-(k : ℤ), Nat.cast_inj (R := ℤ) |>.mp ?_⟩
      have h2 := two_mul_natCast_pentagonal (-(k : ℤ))
      have hsq : (24 * (n : ℤ) + 1) = (6 * (k : ℤ) + 1) ^ 2 := by
        exact_mod_cast (by rw [hm, hmk]; ring : 24 * n + 1 = (6 * k + 1) ^ 2)
      linarith
    · set k : ℕ := m / 6; have hmk : m = 6 * k + 5 := by omega
      refine ⟨(k : ℤ) + 1, Nat.cast_inj (R := ℤ) |>.mp ?_⟩
      have h2 := two_mul_natCast_pentagonal ((k : ℤ) + 1)
      have hsq : (24 * (n : ℤ) + 1) = (6 * (k : ℤ) + 5) ^ 2 := by
        exact_mod_cast (by rw [hm, hmk]; ring : 24 * n + 1 = (6 * k + 5) ^ 2)
      linarith
  · rintro ⟨r, rfl⟩
    refine ⟨(6 * r - 1).natAbs, Nat.cast_inj (R := ℤ) |>.mp ?_⟩
    have h2 := two_mul_natCast_pentagonal r
    push_cast; rw [← sq, sq_abs]; linarith

/-- Unsigned generalized pentagonal generating series
$\sum_{r \in \mathbb{Z}} q^{r(3r-1)/2} \in R[\![q]\!]$ (`frobenius.tex:195`). -/
@[expose] noncomputable def unsignedPentagonalSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  mk fun n ↦ if Nat.sqrt (24 * n + 1) ^ 2 = 24 * n + 1 then 1 else 0

lemma unsignedPentagonalSeries_def (R : Type*) [Semiring R] :
    unsignedPentagonalSeries R =
      mk fun n ↦ if Nat.sqrt (24 * n + 1) ^ 2 = 24 * n + 1 then 1 else 0 := rfl

lemma coeff_unsignedPentagonalSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (unsignedPentagonalSeries R) =
      if Nat.sqrt (24 * n + 1) ^ 2 = 24 * n + 1 then 1 else 0 :=
  coeff_mk n _

@[simp] theorem coeff_unsignedPentagonalSeries_pentagonal (R : Type*) [Semiring R] (r : ℤ) :
    coeff (pentagonal r) (unsignedPentagonalSeries R) = 1 := by
  have hsq : Nat.sqrt (24 * pentagonal r + 1) ^ 2 = 24 * pentagonal r + 1 :=
    (isSquare_nat_iff_sqrt _).mp
      ((isSquare_twentyFour_mul_add_one_iff_mem_range_pentagonal (pentagonal r)).mpr ⟨r, rfl⟩)
  simp [coeff_unsignedPentagonalSeries, hsq]

@[simp] theorem coeff_unsignedPentagonalSeries_eq_zero (R : Type*) [Semiring R] {n : ℕ}
    (hn : n ∉ Set.range pentagonal) :
    coeff n (unsignedPentagonalSeries R) = 0 := by
  have hnsq : Nat.sqrt (24 * n + 1) ^ 2 ≠ 24 * n + 1 := fun h ↦
    hn ((isSquare_twentyFour_mul_add_one_iff_mem_range_pentagonal n).mp
      ((isSquare_nat_iff_sqrt _).mpr h))
  simp [coeff_unsignedPentagonalSeries, hnsq]

@[simp] theorem map_unsignedPentagonalSeries {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) :
    map φ (unsignedPentagonalSeries R) = unsignedPentagonalSeries S := by
  ext n; rw [coeff_map, coeff_unsignedPentagonalSeries, coeff_unsignedPentagonalSeries]
  split_ifs <;> simp

/-- Bilateral series expansion $\sum'_{r \in \mathbb{Z}} q^{r(3r-1)/2}$ for
`unsignedPentagonalSeries`. -/
theorem hasSum_unsignedPentagonalSeries (R : Type*) [Semiring R] [TopologicalSpace R] :
    HasSum (fun r : ℤ ↦ (X : R⟦X⟧) ^ pentagonal r) (unsignedPentagonalSeries R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hfin : ∑ r ∈ Finset.Icc (-(n : ℤ)) n, coeff n ((X : R⟦X⟧) ^ pentagonal r) =
      coeff n (unsignedPentagonalSeries R) := by
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨r, rfl⟩ := hn
      rw [coeff_unsignedPentagonalSeries_pentagonal, Finset.sum_eq_single r]
      · simp [coeff_X_pow]
      · intro s _ hsr; simp only [coeff_X_pow]
        split_ifs with heq <;> [exact False.elim (hsr (pentagonal_injective heq.symm)); rfl]
      · exact fun hm ↦ False.elim (hm (Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le le_rfl)))
    · rw [coeff_unsignedPentagonalSeries_eq_zero R hn]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp only [coeff_X_pow]
      split_ifs with heq <;> [exact False.elim (hn ⟨s, heq.symm⟩); rfl]
  rw [← hfin]
  refine hasSum_sum_of_ne_finset_zero fun r hr ↦ ?_
  simp only [coeff_X_pow]
  split_ifs with heq
  · exact False.elim (hr (Finset.mem_Icc.mpr (neg_le_and_le_of_pentagonal_le (le_of_eq heq.symm))))
  · rfl

private lemma jacobiTerm_X_X_sq {R : Type*} [CommRing R] (k : ℤ) :
    jacobiTerm (X : R⟦X⟧) (X ^ 2) k = (X : R⟦X⟧) ^ pentagonal k := by
  have htwo : ∀ m : ℕ, 2 * (m * (m + 1) / 2) = m * (m + 1) := fun m ↦
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
  have htwo' : ∀ m : ℕ, 2 * (m * (m - 1) / 2) = m * (m - 1) := fun m ↦ by
    rcases m with _ | m
    · rfl
    · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m, htwo m]
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]; congr 1
    have h1 := htwo n; have h2 := htwo' n; have h3 := two_mul_natCast_pentagonal (n : ℤ)
    have hle : (n : ℤ) * (3 * (n : ℤ) - 1) = (n : ℤ) * ((n : ℤ) + 1) +
        2 * ((n : ℤ) * ((n : ℤ) - 1)) := by rcases n with _ | m <;> [simp; (push_cast; ring)]
    have h3' : 2 * ((pentagonal (n : ℤ) : ℕ) : ℤ) =
        ((n * (n + 1) + 2 * (n * (n - 1)) : ℕ) : ℤ) := by
      rw [h3, hle]; rcases n with _ | m <;> [simp; (push_cast; simp)]
    omega
  | negSucc n =>
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]; congr 1
    have h1 := htwo n; have h2 := htwo (n + 1)
    have h3 := two_mul_natCast_pentagonal (Int.negSucc n)
    have hid : Int.negSucc n * (3 * Int.negSucc n - 1) =
        ((n * (n + 1) + 2 * ((n + 1) * (n + 2)) : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [hid] at h3
    have h3' : 2 * pentagonal (Int.negSucc n) = n * (n + 1) + 2 * ((n + 1) * (n + 2)) := by
      exact_mod_cast h3
    have h2' : 2 * ((n + 1) * (n + 1 + 1) / 2) = (n + 1) * (n + 2) := by
      simpa only [show n + 1 + 1 = n + 2 by omega] using h2
    omega

/-- Jacobi triple-product identity (`eq:pentagonal-theta`, `frobenius.tex:663-671`):
$R(q) = \frac{f_2 f_3^2}{f_1 f_6} = \sum_{r \in \mathbb{Z}} q^{r(3r-1)/2}$. -/
theorem rSeries_eq_unsignedPentagonalSeries (R : Type*) [CommRing R] :
    rSeries R = unsignedPentagonalSeries R := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hj := jacobi_triple_product (a := (X : R⟦X⟧)) (b := X ^ 2)
    (constantCoeff_X (R := R)) (by rw [map_pow, constantCoeff_X]; simp)
  have hj_rhs : ∑' k : ℤ, jacobiTerm (X : R⟦X⟧) (X ^ 2) k = unsignedPentagonalSeries R := by
    rw [(hasSum_unsignedPentagonalSeries R).tsum_eq.symm]
    exact congrArg tsum (funext jacobiTerm_X_X_sq)
  have hj_prod : unsignedPentagonalSeries R =
      etaFactor R 3 * (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1))) *
        (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2))) := by
    rw [← hj_rhs, ← hj, show (X : R⟦X⟧) * X ^ 2 = X ^ 3 by ring, etaFactor_eq_expand (NeZero.ne 3),
      expand_pentagonalSeries_eq_tprod (R := R) (NeZero.ne 3)]
    congr 1
    · congr 1
      · exact congrArg tprod (funext fun n ↦ by rw [← pow_mul])
      · exact congrArg tprod (funext fun n ↦ by rw [← pow_mul, ← pow_succ', add_comm 1])
    · exact congrArg tprod (funext fun n ↦ by rw [← pow_mul, ← pow_add, add_comm 2])
  have hsplit := tprod_eq_prod_range_tprod_mul_add (R := R) (NeZero.ne 3)
    (g := fun i : ℕ ↦ 1 + (X : R⟦X⟧) ^ (i + 1)) (fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩)
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  have hm1 : Multipliable fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (n + 1)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (d + 1)) fun d i hi ↦ by
      rw [add_sub_cancel_left]
      exact pow_dvd_pow (X : R⟦X⟧) (by have := Finset.mem_range.not.mp hi; omega)).multipliable
  have hexp3 := congrArg (expand 3 (NeZero.ne 3)) (tprod_one_add_succ_mul_pentagonalSeries (R := R))
  rw [map_mul, expand_tprod hm1, ← expand_mul 3 (NeZero.ne 3) 2 (NeZero.ne 2),
    ← etaFactor_eq_expand (NeZero.ne 6), ← etaFactor_eq_expand (NeZero.ne 3)] at hexp3
  have h3_1 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 0 + 1))) =
      ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1)) := congrArg tprod (funext fun n ↦ by rw [add_zero])
  have h3_0 : (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2 + 1))) =
      ∏' n : ℕ, expand 3 (NeZero.ne 3) (1 + (X : R⟦X⟧) ^ (n + 1)) :=
    congrArg tprod (funext fun n ↦ by
      rw [map_add, map_one, map_pow, expand_X, ← pow_mul]; ring_nf)
  rw [h3_1, h3_0] at hsplit
  have hprod : unsignedPentagonalSeries R * etaFactor R 1 * etaFactor R 6 =
      etaFactor R 2 * etaFactor R 3 ^ 2 := by
    calc unsignedPentagonalSeries R * etaFactor R 1 * etaFactor R 6
        = etaFactor R 3 * ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1))) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2))) * etaFactor R 6) *
            etaFactor R 1 := by rw [hj_prod]; ring
      _ = etaFactor R 3 * ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1))) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 2))) *
            ((∏' i : ℕ, expand 3 (NeZero.ne 3) (1 + (X : R⟦X⟧) ^ (i + 1))) *
              etaFactor R 3)) * etaFactor R 1 := by rw [hexp3]
      _ = etaFactor R 3 ^ 2 * (((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1))) *
            (∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (3 * n + 1 + 1))) *
            (∏' n : ℕ, expand 3 (NeZero.ne 3) (1 + (X : R⟦X⟧) ^ (n + 1)))) *
            pentagonalSeries R) := by rw [← etaFactor_one]; ring
      _ = etaFactor R 2 * etaFactor R 3 ^ 2 := by
          rw [← hsplit, tprod_one_add_succ_mul_pentagonalSeries,
            ← etaFactor_eq_expand (NeZero.ne 2)]; ring
  calc rSeries R = (etaFactor R 2 * etaFactor R 3 ^ 2) * invEtaFactor R 1 * invEtaFactor R 6 :=
        rSeries_def R
    _ = (unsignedPentagonalSeries R * etaFactor R 1 * etaFactor R 6) *
          invEtaFactor R 1 * invEtaFactor R 6 := by rw [hprod]
    _ = unsignedPentagonalSeries R * (etaFactor R 1 * invEtaFactor R 1) *
          (etaFactor R 6 * invEtaFactor R 6) := by ring
    _ = unsignedPentagonalSeries R := by
        rw [etaFactor_mul_invEtaFactor, etaFactor_mul_invEtaFactor, mul_one, mul_one]

/-- **Theorem `thm:strong`** (`eq:strong`, `frobenius.tex:191-198`), dissected series form in
`(ZMod 16)⟦X⟧`:
$\mathrm{dissect}_{6, 1}(\mathrm{C}\Phi_{18}(q)) =
4 \sum_{r \in \mathbb{Z}} q^{r(3r-1)/2}$. -/
theorem dissect_six_one_cphi_18_zmod_16 :
    dissect 6 1 (CPhi (ZMod 16) 18) = 4 * unsignedPentagonalSeries (ZMod 16) := by
  have h6 : dissect 6 1 (CPhi (ZMod 16) 18) = u3Op (dissect 2 1 (CPhi (ZMod 16) 18)) := by
    ext n; rw [coeff_u3Op, coeff_dissect, coeff_dissect]; ring_nf
  rw [h6, u3Op_odd_part_cphi_18_zmod_16, rSeries_eq_unsignedPentagonalSeries]

/-- **Theorem `thm:strong`**, pointwise form in `ZMod 16`. -/
theorem cphi_18_6n_add_1_zmod_16 (n : ℕ) :
    (cphi 18 (6 * n + 1) : ZMod 16) = 4 * coeff n (unsignedPentagonalSeries (ZMod 16)) := by
  have h := congrArg (coeff n) dissect_six_one_cphi_18_zmod_16
  rwa [coeff_dissect, coeff_CPhi, show (4 : (ZMod 16)⟦X⟧) = C 4 from rfl, coeff_C_mul] at h

/-- **Theorem `thm:strong`**, coefficientwise `Int.ModEq` form (`eq:strong`). -/
theorem coeff_cphi_18_six_mul_add_one_mod_16 (n : ℕ) :
    (cphi 18 (6 * n + 1) : ℤ) ≡ coeff n (4 * unsignedPentagonalSeries ℤ) [ZMOD 16] := by
  have h := int_modEq_of_map_zmod (f := dissect 6 1 (CPhi ℤ 18))
    (g := 4 * unsignedPentagonalSeries ℤ) (k := 16) ?_ n
  · rwa [coeff_dissect, coeff_CPhi] at h
  · rw [← dissect_map, map_CPhi, dissect_six_one_cphi_18_zmod_16,
      show (4 : ℤ⟦X⟧) = C 4 from rfl, map_mul, map_C, map_unsignedPentagonalSeries]; rfl

end StrongTheorem

/-! ### Corollaries `cor:sharp`, `conj:DNS`, `cor:mod8`, and Concluding Remark 1 -/

section CorollariesAndRemark

/-- **Corollary `cor:sharp`**, first part (`frobenius.tex:208-216, 676-685`):
$c\phi_{18}(6n + 1) \equiv 4 \pmod{16}$ if $24n + 1$ is a square, and $\equiv 0 \pmod{16}$
otherwise. -/
theorem cphi_18_6n_add_1_mod_16 (n : ℕ) :
    (cphi 18 (6 * n + 1) : ℤ) ≡ (if IsSquare (24 * n + 1) then 4 else 0) [ZMOD 16] := by
  have h := coeff_cphi_18_six_mul_add_one_mod_16 n
  rw [show (4 : ℤ⟦X⟧) = C 4 from rfl, coeff_C_mul] at h
  split_ifs with hsq
  · obtain ⟨r, hr⟩ := (isSquare_twentyFour_mul_add_one_iff_mem_range_pentagonal n).mp hsq
    have hc : coeff n (unsignedPentagonalSeries ℤ) = 1 := by
      rw [← hr, coeff_unsignedPentagonalSeries_pentagonal]
    rw [hc, mul_one] at h; exact h
  · have hmem : n ∉ Set.range pentagonal :=
      fun hm ↦ hsq ((isSquare_twentyFour_mul_add_one_iff_mem_range_pentagonal n).mpr hm)
    rwa [coeff_unsignedPentagonalSeries_eq_zero ℤ hmem, mul_zero] at h

/-- **Corollary `cor:sharp`**, quadratic non-residue criterion (`frobenius.tex:217-218, 686-687`):
for any prime $p$, if $\bigl(\frac{24 n + 1}{p}\bigr) = -1$, then
$c\phi_{18}(6 n + 1) \equiv 0 \pmod{16}$. -/
theorem cphi_18_6n_add_1_mod_16_of_legendreSym_eq_neg_one {p : ℕ} [Fact p.Prime] {n : ℕ}
    (h : legendreSym p (24 * (n : ℤ) + 1) = -1) :
    (cphi 18 (6 * n + 1) : ℤ) ≡ 0 [ZMOD 16] := by
  rw [legendreSym.eq_neg_one_iff] at h
  have hnsq : ¬ IsSquare (24 * n + 1) := by
    rintro ⟨m, hm⟩; apply h; refine ⟨(m : ZMod p), ?_⟩
    have hm' := congrArg (Nat.cast : ℕ → ZMod p) hm
    push_cast at hm'; exact_mod_cast hm'
  have h16 := cphi_18_6n_add_1_mod_16 n
  rwa [ite_eq_right (fun hs ↦ False.elim (hnsq hs))] at h16

private lemma cphi_18_24_mod_16_helper (p a r : ℕ)
    (hr : ∀ x : ZMod p, x * x ≠ r) (h24 : ((24 * a + 1 : ℕ) : ZMod p) = r) (n : ℕ) :
    (cphi 18 (6 * (p * n + a) + 1) : ℤ) ≡ 0 [ZMOD 16] := by
  have hnsq : ¬ IsSquare (24 * (p * n + a) + 1) := by
    rintro ⟨m, hm⟩; apply hr (m : ZMod p)
    have hm' := congrArg (Nat.cast : ℕ → ZMod p) hm
    rw [show 24 * (p * n + a) + 1 = p * (24 * n) + (24 * a + 1) by ring] at hm'
    push_cast at hm'; rw [ZMod.natCast_self, zero_mul, zero_add] at hm'
    exact hm'.symm.trans (by exact_mod_cast h24)
  have h16 := cphi_18_6n_add_1_mod_16 (p * n + a)
  rwa [ite_eq_right (fun hs ↦ False.elim (hnsq hs))] at h16

/-- **Corollary `cor:sharp`** (`eq:cor-p5`) and **Conjecture `conj:DNS`** (`eq:conjecture`):
$c\phi_{18}(30 n + 19) \equiv 0 \pmod{16}$ (`frobenius.tex:168, 221, 689-692`). -/
theorem cphi_18_30n_add_19_mod_16 (n : ℕ) :
    (cphi 18 (30 * n + 19) : ℤ) ≡ 0 [ZMOD 16] := by
  simpa only [show 6 * (5 * n + 3) + 1 = 30 * n + 19 by omega] using
    cphi_18_24_mod_16_helper 5 3 3 (by decide) (by decide) n

/-- **Corollary `cor:sharp`** (`eq:cor-p5`) and **Conjecture `conj:DNS`** (`eq:conjecture`):
$c\phi_{18}(30 n + 25) \equiv 0 \pmod{16}$ (`frobenius.tex:169, 221, 689-692`). -/
theorem cphi_18_30n_add_25_mod_16 (n : ℕ) :
    (cphi 18 (30 * n + 25) : ℤ) ≡ 0 [ZMOD 16] := by
  simpa only [show 6 * (5 * n + 4) + 1 = 30 * n + 25 by omega] using
    cphi_18_24_mod_16_helper 5 4 2 (by decide) (by decide) n

/-- **Conjecture `conj:DNS`** (Das--Nath--Sarma Conjecture 5.1, `eq:conjecture`,
`frobenius.tex:164-172`): for every $n \ge 0$,
$c\phi_{18}(30 n + 19) \equiv 0 \pmod{16}$ and $c\phi_{18}(30 n + 25) \equiv 0 \pmod{16}$. -/
theorem conj_DNS (n : ℕ) :
    (cphi 18 (30 * n + 19) : ℤ) ≡ 0 [ZMOD 16] ∧ (cphi 18 (30 * n + 25) : ℤ) ≡ 0 [ZMOD 16] :=
  ⟨cphi_18_30n_add_19_mod_16 n, cphi_18_30n_add_25_mod_16 n⟩

/-- **Corollary `cor:sharp`** (`eq:cor-p7`, `frobenius.tex:223, 694-697`):
$c\phi_{18}(42 n + 19) \equiv 0 \pmod{16}$. -/
theorem cphi_18_42n_add_19_mod_16 (n : ℕ) :
    (cphi 18 (42 * n + 19) : ℤ) ≡ 0 [ZMOD 16] := by
  simpa only [show 6 * (7 * n + 3) + 1 = 42 * n + 19 by omega] using
    cphi_18_24_mod_16_helper 7 3 3 (by decide) (by decide) n

/-- **Corollary `cor:sharp`** (`eq:cor-p7`, `frobenius.tex:223, 694-697`):
$c\phi_{18}(42 n + 25) \equiv 0 \pmod{16}$. -/
theorem cphi_18_42n_add_25_mod_16 (n : ℕ) :
    (cphi 18 (42 * n + 25) : ℤ) ≡ 0 [ZMOD 16] := by
  simpa only [show 6 * (7 * n + 4) + 1 = 42 * n + 25 by omega] using
    cphi_18_24_mod_16_helper 7 4 6 (by decide) (by decide) n

/-- **Corollary `cor:sharp`** (`eq:cor-p7`, `frobenius.tex:223, 694-697`):
$c\phi_{18}(42 n + 37) \equiv 0 \pmod{16}$. -/
theorem cphi_18_42n_add_37_mod_16 (n : ℕ) :
    (cphi 18 (42 * n + 37) : ℤ) ≡ 0 [ZMOD 16] := by
  simpa only [show 6 * (7 * n + 6) + 1 = 42 * n + 37 by omega] using
    cphi_18_24_mod_16_helper 7 6 5 (by decide) (by decide) n

/-- Characterization of triangular numbers (`frobenius.tex:703-704`):
$8 n + 1$ is a perfect square if and only if $n = r (r + 1) / 2$ for some $r \in \mathbb{N}$. -/
theorem isSquare_eight_mul_add_one_iff (n : ℕ) :
    IsSquare (8 * n + 1) ↔ ∃ r : ℕ, r * (r + 1) / 2 = n := by
  constructor
  · rintro ⟨m, hm⟩
    have hm2 : (m * m) % 2 = 1 := by omega
    rw [Nat.mul_mod] at hm2
    have hm_odd : m % 2 = 1 := by
      have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
      interval_cases hmod : m % 2
      · exact absurd hm2 (by decide)
      · rfl
    refine ⟨m / 2, ?_⟩
    have h2 : 2 * ((m / 2) * (m / 2 + 1) / 2) = (m / 2) * (m / 2 + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m / 2)))
    have hsq : 4 * ((m / 2) * (m / 2 + 1)) + 1 = 8 * n + 1 := by
      have hm_eq : m = 2 * (m / 2) + 1 := by omega
      nlinarith
    omega
  · rintro ⟨r, rfl⟩
    have h2 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
    refine ⟨2 * r + 1, ?_⟩; linarith

/-- **Corollary `cor:mod8`**, first part (`frobenius.tex:239-247, 700-705`):
$c\phi_{18}(2 n + 1) \equiv 4 \pmod{8}$ if $8 n + 1$ is a square, and $\equiv 0 \pmod{8}$
otherwise. -/
theorem cphi_18_2n_add_1_mod_8 (n : ℕ) :
    (cphi 18 (2 * n + 1) : ℤ) ≡ (if IsSquare (8 * n + 1) then 4 else 0) [ZMOD 8] := by
  have h16 := (coeff_cphi_18_two_mul_add_one_mod_16 n).of_dvd (by decide : (8 : ℤ) ∣ 16)
  rw [map_add, show (4 : ℤ⟦X⟧) = C 4 from rfl, coeff_C_mul,
    show 8 * X ^ 4 * ramanujanPsi ℤ * etaFactor ℤ 9 ^ 12 * invEtaFactor ℤ 3 ^ 4 =
      C 8 * (X ^ 4 * ramanujanPsi ℤ * etaFactor ℤ 9 ^ 12 * invEtaFactor ℤ 3 ^ 4) from by
        change _ = (8 : ℤ⟦X⟧) * _; ring,
    coeff_C_mul] at h16
  have h0 : 4 * coeff n (ramanujanPsi ℤ) +
      8 * coeff n (X ^ 4 * ramanujanPsi ℤ * etaFactor ℤ 9 ^ 12 * invEtaFactor ℤ 3 ^ 4) ≡
      4 * coeff n (ramanujanPsi ℤ) [ZMOD 8] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-coeff n (X ^ 4 * ramanujanPsi ℤ * etaFactor ℤ 9 ^ 12 * invEtaFactor ℤ 3 ^ 4), by ring⟩
  have h8 := h16.trans h0
  split_ifs with hsq
  · obtain ⟨r, hr⟩ := (isSquare_eight_mul_add_one_iff n).mp hsq
    have hc : coeff n (ramanujanPsi ℤ) = 1 := by rw [← hr, coeff_ramanujanPsi_tri]
    rw [hc, mul_one] at h8; exact h8
  · have hntri : ∀ r : ℕ, r * (r + 1) / 2 ≠ n :=
      fun r hr ↦ hsq ((isSquare_eight_mul_add_one_iff n).mpr ⟨r, hr⟩)
    rwa [coeff_ramanujanPsi_eq_zero ℤ hntri, mul_zero] at h8

/-- **Corollary `cor:mod8`**, quadratic non-residue criterion (`frobenius.tex:706-707`):
for any prime $p$, if $\bigl(\frac{8 n + 1}{p}\bigr) = -1$, then
$c\phi_{18}(2 n + 1) \equiv 0 \pmod{8}$. -/
theorem cphi_18_2n_add_1_mod_8_of_legendreSym_eq_neg_one {p : ℕ} [Fact p.Prime] {n : ℕ}
    (h : legendreSym p (8 * (n : ℤ) + 1) = -1) :
    (cphi 18 (2 * n + 1) : ℤ) ≡ 0 [ZMOD 8] := by
  rw [legendreSym.eq_neg_one_iff] at h
  have hnsq : ¬ IsSquare (8 * n + 1) := by
    rintro ⟨m, hm⟩; apply h; refine ⟨(m : ZMod p), ?_⟩
    have hm' := congrArg (Nat.cast : ℕ → ZMod p) hm
    push_cast at hm'; exact_mod_cast hm'
  have h8 := cphi_18_2n_add_1_mod_8 n
  rwa [ite_eq_right (fun hs ↦ False.elim (hnsq hs))] at h8

private lemma cphi_18_8_mod_8_helper (p a r : ℕ)
    (hr : ∀ x : ZMod p, x * x ≠ r) (h8a : ((8 * a + 1 : ℕ) : ZMod p) = r) (n : ℕ) :
    (cphi 18 (2 * (p * n + a) + 1) : ℤ) ≡ 0 [ZMOD 8] := by
  have hnsq : ¬ IsSquare (8 * (p * n + a) + 1) := by
    rintro ⟨m, hm⟩; apply hr (m : ZMod p)
    have hm' := congrArg (Nat.cast : ℕ → ZMod p) hm
    rw [show 8 * (p * n + a) + 1 = p * (8 * n) + (8 * a + 1) by ring] at hm'
    push_cast at hm'; rw [ZMod.natCast_self, zero_mul, zero_add] at hm'
    exact hm'.symm.trans (by exact_mod_cast h8a)
  have h8 := cphi_18_2n_add_1_mod_8 (p * n + a)
  rwa [ite_eq_right (fun hs ↦ False.elim (hnsq hs))] at h8

/-- **Corollary `cor:mod8`** (`eq:cor-mod8`, `frobenius.tex:250, 707-708`):
$c\phi_{18}(6 n + 5) \equiv 0 \pmod{8}$. -/
theorem cphi_18_6n_add_5_mod_8 (n : ℕ) :
    (cphi 18 (6 * n + 5) : ℤ) ≡ 0 [ZMOD 8] := by
  simpa only [show 2 * (3 * n + 2) + 1 = 6 * n + 5 by omega] using
    cphi_18_8_mod_8_helper 3 2 2 (by decide) (by decide) n

/-- **Corollary `cor:mod8`** (`eq:cor-mod8`, `frobenius.tex:250, 708-711`):
$c\phi_{18}(10 n + 5) \equiv 0 \pmod{8}$. -/
theorem cphi_18_10n_add_5_mod_8 (n : ℕ) :
    (cphi 18 (10 * n + 5) : ℤ) ≡ 0 [ZMOD 8] := by
  simpa only [show 2 * (5 * n + 2) + 1 = 10 * n + 5 by omega] using
    cphi_18_8_mod_8_helper 5 2 2 (by decide) (by decide) n

/-- **Corollary `cor:mod8`** (`eq:cor-mod8`, `frobenius.tex:250, 708-711`):
$c\phi_{18}(10 n + 9) \equiv 0 \pmod{8}$. -/
theorem cphi_18_10n_add_9_mod_8 (n : ℕ) :
    (cphi 18 (10 * n + 9) : ℤ) ≡ 0 [ZMOD 8] := by
  simpa only [show 2 * (5 * n + 4) + 1 = 10 * n + 9 by omega] using
    cphi_18_8_mod_8_helper 5 4 3 (by decide) (by decide) n

/-- Concluding Remark 1 (`frobenius.tex:783-787`): simplified form of `thm:odd18` using
$f_r^2 \equiv f_{2r} \pmod{2}$:
$\sum_{n \ge 0} c\phi_{18}(2 n + 1) q^n \equiv 4 \psi(q) + 8 q^4 \psi(q) \frac{f_{36}^3}{f_{12}}
\pmod{16}$. -/
theorem odd_part_cphi_18_zmod_16_simplified :
    dissect 2 1 (CPhi (ZMod 16) 18) =
      4 * ramanujanPsi (ZMod 16) +
        8 * X ^ 4 * ramanujanPsi (ZMod 16) *
          etaFactor (ZMod 16) 36 ^ 3 * invEtaFactor (ZMod 16) 12 := by
  let f : ℤ⟦X⟧ := X ^ 4 * ramanujanPsi ℤ * etaFactor ℤ 9 ^ 12 * invEtaFactor ℤ 3 ^ 4
  let g : ℤ⟦X⟧ := X ^ 4 * ramanujanPsi ℤ * etaFactor ℤ 36 ^ 3 * invEtaFactor ℤ 12
  have h2 : map (Int.castRingHom (ZMod 2)) f = map (Int.castRingHom (ZMod 2)) g := by
    simp only [f, g, map_mul, map_pow, map_X, map_ramanujanPsi, map_etaFactor, map_invEtaFactor]
    have ha : etaFactor (ZMod 2) 9 ^ 2 = etaFactor (ZMod 2) 18 := by
      simpa using etaFactor_pow_two_pow_zmod (m := 1) le_rfl 9
    have hb : etaFactor (ZMod 2) 18 ^ 2 = etaFactor (ZMod 2) 36 := by
      simpa using etaFactor_pow_two_pow_zmod (m := 1) le_rfl 18
    have hc : invEtaFactor (ZMod 2) 3 ^ 2 = invEtaFactor (ZMod 2) 6 := by
      simpa using invEtaFactor_pow_two_pow_zmod (m := 1) le_rfl 3
    have hd : invEtaFactor (ZMod 2) 6 ^ 2 = invEtaFactor (ZMod 2) 12 := by
      simpa using invEtaFactor_pow_two_pow_zmod (m := 1) le_rfl 6
    rw [show etaFactor (ZMod 2) 9 ^ 12 = ((etaFactor (ZMod 2) 9 ^ 2) ^ 2) ^ 3 by ring, ha, hb,
      show invEtaFactor (ZMod 2) 3 ^ 4 = (invEtaFactor (ZMod 2) 3 ^ 2) ^ 2 by ring, hc, hd]
  have h8 := mul_eq_mul_of_zmod 8 rfl h2
  simp only [f, g, map_mul, map_pow, map_X, map_ramanujanPsi, map_etaFactor, map_invEtaFactor] at h8
  rw [show ((8 : ℕ) : (ZMod 16)⟦X⟧) = 8 from rfl] at h8
  rw [odd_part_cphi_18_zmod_16]
  calc 4 * ramanujanPsi (ZMod 16) +
        8 * X ^ 4 * ramanujanPsi (ZMod 16) *
          etaFactor (ZMod 16) 9 ^ 12 * invEtaFactor (ZMod 16) 3 ^ 4
      = 4 * ramanujanPsi (ZMod 16) + (8 : (ZMod 16)⟦X⟧) *
          (X ^ 4 * ramanujanPsi (ZMod 16) *
            etaFactor (ZMod 16) 9 ^ 12 * invEtaFactor (ZMod 16) 3 ^ 4) := by ring
    _ = 4 * ramanujanPsi (ZMod 16) + (8 : (ZMod 16)⟦X⟧) *
          (X ^ 4 * ramanujanPsi (ZMod 16) *
            etaFactor (ZMod 16) 36 ^ 3 * invEtaFactor (ZMod 16) 12) := by rw [h8]
    _ = _ := by ring

/-- Coefficientwise `Int.ModEq` form of Concluding Remark 1 for odd indices. -/
theorem coeff_cphi_18_two_mul_add_one_simplified_mod_16 (n : ℕ) :
    (cphi 18 (2 * n + 1) : ℤ) ≡
      coeff n (4 * ramanujanPsi ℤ +
        8 * X ^ 4 * ramanujanPsi ℤ * etaFactor ℤ 36 ^ 3 * invEtaFactor ℤ 12) [ZMOD 16] := by
  have h := int_modEq_of_map_zmod (f := dissect 2 1 (CPhi ℤ 18))
    (g := 4 * ramanujanPsi ℤ +
      8 * X ^ 4 * ramanujanPsi ℤ * etaFactor ℤ 36 ^ 3 * invEtaFactor ℤ 12)
    (k := 16) ?_ n
  · rwa [coeff_dissect, coeff_CPhi] at h
  · rw [← dissect_map, map_CPhi, odd_part_cphi_18_zmod_16_simplified]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_X, map_ramanujanPsi, map_etaFactor,
      map_invEtaFactor]

/-- Concluding Remark 1 (`frobenius.tex:787-789`), even-part congruence for $k = 18$ modulo $16$:
$\sum_{n \ge 0} c\phi_{18}(2 n) q^n \equiv \frac{f_2^{12}}{f_1^8 f_4^4} \mathrm{C}\Phi_9(q)
\pmod{16}$. -/
theorem even_part_cphi_18_zmod_16 :
    dissect 2 0 (CPhi (ZMod 16) 18) =
      etaFactor (ZMod 16) 2 ^ 12 * invEtaFactor (ZMod 16) 1 ^ 8 *
        invEtaFactor (ZMod 16) 4 ^ 4 * CPhi (ZMod 16) 9 := by
  simpa using even_part_cphi_mod_two_pow_zmod (m := 4) (k := 18) (by decide) (by decide)

/-- Coefficientwise `Int.ModEq` form of Concluding Remark 1 for even indices. -/
theorem coeff_cphi_18_two_mul_mod_16 (n : ℕ) :
    (cphi 18 (2 * n) : ℤ) ≡
      coeff n (etaFactor ℤ 2 ^ 12 * invEtaFactor ℤ 1 ^ 8 *
        invEtaFactor ℤ 4 ^ 4 * CPhi ℤ 9) [ZMOD 16] := by
  simpa using coeff_cphi_two_mul_modEq (m := 4) (k := 18) (by decide) (by decide) n

end CorollariesAndRemark

end Papers.arxiv_2609_11813
