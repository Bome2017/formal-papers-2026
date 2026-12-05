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

public import Papers.arxiv_2609_11813.Basic

/-!
# General Modulo-$2^m$ Reduction for $k \equiv 2 \pmod{2^m}$

This module formalizes Section 3 (`frobenius.tex:138-156, 373-513`) of Manjil P. Saikia,
*Generalized Frobenius Partitions Modulo Powers of $2$* (`arXiv:2609.11813`).

Canonical Andrews-type identities already established in `PaperLib` are used directly:
* `eq:row-generating-function`: `PowerSeries.rowGenFun` (`FrobeniusPartition`).
* `eq:general-principle-specialized`: `PowerSeries.CPhi_eq_constantTermZ_rowGenFun`
  (`FrobeniusPartition`).
* `eq:Andrews-CT`: `PowerSeries.CPhi_eq_constantTermZ_jSeries_pow` (`FrobeniusPartition`).
* `eq:J-theta`: `PowerSeries.pentagonalSeries_mul_jSeries_eq_thetaZ` (`FrobeniusPartition`).

## Main declarations

* `Papers.arxiv_2609_11813.jSeries_pow_two_pow_zmod`:
  $J(z, q)^{2^m} \equiv J(z^2, q^2)^{2^{m - 1}} \pmod{2^m}$.
* `Papers.arxiv_2609_11813.cphi_generating_mod_two_pow_zmod` &
  `coeff_cphi_generating_mod_two_pow` (`thm:general`, `eq:general`).
* `Papers.arxiv_2609_11813.prefactor_two_dissect` (`eq:prefactor`).
* `Papers.arxiv_2609_11813.odd_part_cphi_mod_two_pow_zmod`,
  `coeff_cphi_two_mul_add_one_modEq`, `even_part_cphi_mod_two_pow_zmod`,
  `coeff_cphi_two_mul_modEq` (`thm:general`, `eq:general-parts`).
* `Papers.arxiv_2609_11813.cphi_generating_mod_four_of_mod_four`,
  `cphi_two_mul_add_one_mod_four`, `cphi_two_mul_mod_four` (`rem:general` (i)).
* `Papers.arxiv_2609_11813.coeffZ_two_mul_thetaZ`, `thetaZEvenZ`,
  `even_z_thetaZ_not_scalar_mul_thetaZ_two`, `coeff_one_constantTermZ_thetaZ_cube`,
  `coeff_one_constantTermZ_thetaZ_sq_even_mul`, `coeff_one_constantTermZ_thetaZ_sq_odd_mul_ne_zero`,
  `cphi_pow_two_mod_two_pow_zmod`, `two_pow_lt_two_pow_two_mul` (`rem:general` (ii)).

## Source correspondence

* `frobenius.tex:138-156`, `373-500`: `thm:general`, `eq:general`, `eq:prefactor`,
  `eq:general-parts`.
* `frobenius.tex:501-513`: `rem:general` (i) and (ii).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11813

open PowerSeries Combinatorics _root_.PaperLib.PowerSeries

/-! ### Truncation and Mapping Helpers -/

section Helpers

private lemma x_pow_dvd_pow_sub_pow {A : Type*} [CommRing A] {n : ℕ} {a b : A⟦X⟧}
    (h : (X : A⟦X⟧) ^ (n + 1) ∣ a - b) (k : ℕ) :
    (X : A⟦X⟧) ^ (n + 1) ∣ a ^ k - b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ a k, pow_succ b k,
      show a ^ k * a - b ^ k * b = (a ^ k - b ^ k) * a + b ^ k * (a - b) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right h _)

private lemma x_pow_dvd_jSeries_sub_trunc {R : Type*} [CommRing R] {n N : ℕ}
    (hN : 2 * n + 2 ≤ N) :
    (X : (LaurentPolynomial R)⟦X⟧) ^ (n + 1) ∣
      jSeries R -
        (∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T 1) * X ^ (i + 1))) *
          (∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T (-1 : ℤ)) * X ^ i)) := by
  rw [X_pow_dvd_iff]; intro k hk
  rw [map_sub, sub_eq_zero]
  exact jSeries_eq_prod_trunc (R := R) (n := k) (N := N) (by omega)

private lemma x_pow_dvd_expand_sub {A : Type*} [CommRing A] {n : ℕ} {f g : A⟦X⟧}
    (h : (X : A⟦X⟧) ^ (n + 1) ∣ f - g) :
    (X : A⟦X⟧) ^ (n + 1) ∣ expand 2 (NeZero.ne 2) f - expand 2 (NeZero.ne 2) g := by
  rw [X_pow_dvd_iff] at h ⊢
  intro k hk
  by_cases hk2 : 2 ∣ k
  · obtain ⟨q, rfl⟩ := hk2
    rw [← map_sub, coeff_expand_mul]
    exact h q (by omega)
  · rw [← map_sub, coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hk2]

private lemma x_pow_dvd_map_sub {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    {n : ℕ} {f g : A⟦X⟧} (h : (X : A⟦X⟧) ^ (n + 1) ∣ f - g) :
    (X : B⟦X⟧) ^ (n + 1) ∣ map φ f - map φ g := by
  rw [X_pow_dvd_iff] at h ⊢
  intro k hk
  rw [← map_sub, coeff_map, h k hk, map_zero]

private lemma map_expand_series {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {p : ℕ} (hp : p ≠ 0) (f : R⟦X⟧) :
    map φ (expand p hp f) = expand p hp (map φ f) := by
  ext n
  rw [coeff_map]
  by_cases hpn : p ∣ n
  · obtain ⟨q, rfl⟩ := hpn
    rw [coeff_expand_mul, coeff_expand_mul, coeff_map]
  · rw [coeff_expand_of_not_dvd p hp _ hpn, coeff_expand_of_not_dvd p hp _ hpn, map_zero]

private lemma map_laurentMulPow_map_C {R : Type*} [CommRing R] (k : ℤ) (g : R⟦X⟧) :
    map (laurentMulPow R k) (map LaurentPolynomial.C g) = map LaurentPolynomial.C g := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_map, coeff_map, laurentMulPow_C]

private lemma map_laurentMulPow_expand_map_C {R : Type*} [CommRing R] (k : ℤ) {p : ℕ} (hp : p ≠ 0)
    (f : R⟦X⟧) :
    map (laurentMulPow R k) (expand p hp (map LaurentPolynomial.C f)) =
      map LaurentPolynomial.C (expand p hp f) := by
  rw [map_expand_series _ hp, map_laurentMulPow_map_C, ← map_expand_series LaurentPolynomial.C hp]

private lemma map_C_series {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B) (c : A) :
    map φ (C c) = C (φ c) := by
  ext n; rcases n with _ | n <;> simp

end Helpers

/-! ### Theorem `thm:general`: General Modulo-$2^m$ Reduction -/

section GeneralTheorem

/-- Factorwise congruence $J(z, q)^{2^m} \equiv J(z^2, q^2)^{2^{m - 1}} \pmod{2^m}$
(`frobenius.tex:454-457`). -/
theorem jSeries_pow_two_pow_zmod {m : ℕ} (hm : 1 ≤ m) :
    jSeries (ZMod (2 ^ m)) ^ 2 ^ m =
      map (laurentMulPow (ZMod (2 ^ m)) 2) (expand 2 (NeZero.ne 2) (jSeries (ZMod (2 ^ m)))) ^
        2 ^ (m - 1) := by
  refine PowerSeries.ext fun n ↦ ?_
  set N : ℕ := 2 * n + 2
  set P1 : (LaurentPolynomial (ZMod (2 ^ m)))⟦X⟧ :=
    ∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T 1) * X ^ (i + 1))
  set P2 : (LaurentPolynomial (ZMod (2 ^ m)))⟦X⟧ :=
    ∏ i ∈ Finset.range N, (1 + C (LaurentPolynomial.T (-1 : ℤ)) * X ^ i)
  have hj : (X : (LaurentPolynomial (ZMod (2 ^ m)))⟦X⟧) ^ (n + 1) ∣
      jSeries (ZMod (2 ^ m)) - P1 * P2 :=
    x_pow_dvd_jSeries_sub_trunc (R := ZMod (2 ^ m)) le_rfl
  have hlhs : coeff n (jSeries (ZMod (2 ^ m)) ^ 2 ^ m) = coeff n ((P1 * P2) ^ 2 ^ m) := by
    have hpow := X_pow_dvd_iff.mp (x_pow_dvd_pow_sub_pow hj (2 ^ m)) n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at hpow
  have hrhs : coeff n (map (laurentMulPow (ZMod (2 ^ m)) 2)
        (expand 2 (NeZero.ne 2) (jSeries (ZMod (2 ^ m)))) ^ 2 ^ (m - 1)) =
      coeff n (map (laurentMulPow (ZMod (2 ^ m)) 2)
        (expand 2 (NeZero.ne 2) (P1 * P2)) ^ 2 ^ (m - 1)) := by
    have hpow := X_pow_dvd_iff.mp
      (x_pow_dvd_pow_sub_pow (x_pow_dvd_map_sub (laurentMulPow (ZMod (2 ^ m)) 2)
        (x_pow_dvd_expand_sub hj)) (2 ^ (m - 1)))
      n (Nat.lt_succ_self n)
    rwa [map_sub, sub_eq_zero] at hpow
  have h2m : (2 : (LaurentPolynomial (ZMod (2 ^ m)))⟦X⟧) ^ m = 0 := by
    change ((2 : ℕ) : (LaurentPolynomial (ZMod (2 ^ m)))⟦X⟧) ^ m = 0
    rw [← Nat.cast_pow, show ((2 ^ m : ℕ) : (LaurentPolynomial (ZMod (2 ^ m)))⟦X⟧) =
      C (LaurentPolynomial.C ((2 ^ m : ℕ) : ZMod (2 ^ m))) from by
        simp only [map_natCast],
      ZMod.natCast_self, map_zero, map_zero]
  have hfactor : ∀ (a : ℤ) (d : ℕ),
      (1 + C (LaurentPolynomial.T a : LaurentPolynomial (ZMod (2 ^ m))) * X ^ d) ^ 2 ^ m =
        (map (laurentMulPow (ZMod (2 ^ m)) 2)
          (expand 2 (NeZero.ne 2)
            (1 + C (LaurentPolynomial.T a : LaurentPolynomial (ZMod (2 ^ m))) * X ^ d))) ^
          2 ^ (m - 1) := by
    intro a d
    rw [add_pow_two_pow_of_two_pow_eq_zero hm h2m, one_pow, mul_pow, ← map_pow,
      LaurentPolynomial.T_pow, ← pow_mul]
    have hT : (LaurentPolynomial.T (((2 : ℕ) : ℤ) * a) : LaurentPolynomial (ZMod (2 ^ m))) =
        LaurentPolynomial.T (a * 2) := by
      congr 1; push_cast; ring
    rw [hT]
    congr 1
    rw [map_add, map_add, map_one, map_one, map_mul, map_mul, expand_C, map_C_series,
      laurentMulPow_T, map_pow, expand_X, map_pow, map_pow, map_X, ← pow_mul, mul_comm d 2]
  have hmapProd : ∀ f : ℕ → (LaurentPolynomial (ZMod (2 ^ m)))⟦X⟧,
      (∏ i ∈ Finset.range N,
          map (laurentMulPow (ZMod (2 ^ m)) 2) (expand 2 (NeZero.ne 2) (f i))) =
        map (laurentMulPow (ZMod (2 ^ m)) 2)
          (expand 2 (NeZero.ne 2) (∏ i ∈ Finset.range N, f i)) := fun f ↦ by
    simp only [map_prod]
  have hexact : (P1 * P2) ^ 2 ^ m =
      map (laurentMulPow (ZMod (2 ^ m)) 2) (expand 2 (NeZero.ne 2) (P1 * P2)) ^ 2 ^ (m - 1) := by
    dsimp only [P1, P2]
    rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    simp_rw [hfactor]
    rw [Finset.prod_pow, Finset.prod_pow, hmapProd, hmapProd, ← mul_pow, ← map_mul, ← map_mul]
  rw [hlhs, hrhs, hexact]

/-- **Theorem 1.1 (`thm:general`, `eq:general`)** in `(ZMod (2 ^ m))⟦X⟧`:
for $m \ge 2$ and $k \equiv 2 \pmod{2^m}$,
$\mathrm{C}\Phi_k(q) \equiv \frac{\varphi(q) f_2}{f_1^2}\,\mathrm{C}\Phi_{k/2}(q^2) \pmod{2^m}$. -/
theorem cphi_generating_mod_two_pow_zmod {m k : ℕ} (hm : 2 ≤ m) (hk : k ≡ 2 [MOD 2 ^ m]) :
    CPhi (ZMod (2 ^ m)) k =
      ramanujanPhi (ZMod (2 ^ m)) * etaFactor (ZMod (2 ^ m)) 2 *
          invEtaFactor (ZMod (2 ^ m)) 1 ^ 2 *
        expand 2 (NeZero.ne 2) (CPhi (ZMod (2 ^ m)) (k / 2)) := by
  have h4 : 2 < 2 ^ m := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    omega
  have hk_mod : k % 2 ^ m = 2 := by
    have := hk
    rw [Nat.ModEq, Nat.mod_eq_of_lt h4] at this
    exact this
  have hk2 : 2 ≤ k := by
    have hmod_le := Nat.mod_le k (2 ^ m)
    omega
  have hdvd : 2 ^ m ∣ k - 2 := (Nat.modEq_iff_dvd' hk2).mp hk.symm
  obtain ⟨t, ht⟩ := hdvd
  have hk_eq : k = 2 + 2 ^ m * t := by omega
  set N : ℕ := 2 ^ (m - 1) * t
  have hm1 : 1 ≤ m := by omega
  have hpow2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
  have hk_half : k / 2 = N + 1 := by
    have : k = 2 * (N + 1) := by
      dsimp [N]
      rw [hk_eq, hpow2]
      ring
    omega
  rw [hk_half, CPhi_eq_constantTermZ_jSeries_pow]
  have hj_pow : jSeries (ZMod (2 ^ m)) ^ k =
      jSeries (ZMod (2 ^ m)) ^ 2 *
        map (laurentMulPow (ZMod (2 ^ m)) 2)
          (expand 2 (NeZero.ne 2) (jSeries (ZMod (2 ^ m)))) ^ N := by
    rw [hk_eq, pow_add, pow_mul, jSeries_pow_two_pow_zmod hm1, ← pow_mul]
  rw [hj_pow]
  have hj_exp : map (laurentMulPow (ZMod (2 ^ m)) 2)
        (expand 2 (NeZero.ne 2) (jSeries (ZMod (2 ^ m)))) =
      map LaurentPolynomial.C (invEtaFactor (ZMod (2 ^ m)) 2) *
        map (laurentMulPow (ZMod (2 ^ m)) 2) (expand 2 (NeZero.ne 2) (thetaZ (ZMod (2 ^ m)))) := by
    rw [jSeries_def, map_mul, map_mul, map_laurentMulPow_expand_map_C,
      expand_invEtaFactor (NeZero.ne 2)]
  rw [hj_exp, mul_pow, jSeries_def, mul_pow]
  have hreorg : (map LaurentPolynomial.C (invEtaFactor (ZMod (2 ^ m)) 1) ^ 2 *
        thetaZ (ZMod (2 ^ m)) ^ 2) *
      (map LaurentPolynomial.C (invEtaFactor (ZMod (2 ^ m)) 2) ^ N *
        map (laurentMulPow (ZMod (2 ^ m)) 2)
          (expand 2 (NeZero.ne 2) (thetaZ (ZMod (2 ^ m)))) ^ N) =
      map LaurentPolynomial.C
          (invEtaFactor (ZMod (2 ^ m)) 1 ^ 2 * invEtaFactor (ZMod (2 ^ m)) 2 ^ N) *
        (thetaZ (ZMod (2 ^ m)) ^ 2 *
          map (laurentMulPow (ZMod (2 ^ m)) 2)
            (expand 2 (NeZero.ne 2) (thetaZ (ZMod (2 ^ m))) ^ N)) := by
    rw [← map_pow, ← map_pow, ← map_pow (PowerSeries.map (laurentMulPow (ZMod (2 ^ m)) 2))]
    have hC : map LaurentPolynomial.C (invEtaFactor (ZMod (2 ^ m)) 1 ^ 2) *
          map LaurentPolynomial.C (invEtaFactor (ZMod (2 ^ m)) 2 ^ N) =
        map LaurentPolynomial.C
          (invEtaFactor (ZMod (2 ^ m)) 1 ^ 2 * invEtaFactor (ZMod (2 ^ m)) 2 ^ N) := by
      rw [← map_mul]
    rw [← hC]
    ring
  rw [hreorg]
  change coeffZ 0 _ = _
  rw [coeffZ_map_C_mul]
  change (invEtaFactor (ZMod (2 ^ m)) 1 ^ 2 * invEtaFactor (ZMod (2 ^ m)) 2 ^ N) *
      constantTermZ (thetaZ (ZMod (2 ^ m)) ^ 2 *
        map (laurentMulPow (ZMod (2 ^ m)) 2)
          (expand 2 (NeZero.ne 2) (thetaZ (ZMod (2 ^ m))) ^ N)) = _
  rw [constantTermZ_thetaZ_sq_mul_laurentMulPow_two]
  have hexp_pow : expand 2 (NeZero.ne 2) (thetaZ (ZMod (2 ^ m))) *
        expand 2 (NeZero.ne 2) (thetaZ (ZMod (2 ^ m))) ^ N =
      expand 2 (NeZero.ne 2) (thetaZ (ZMod (2 ^ m)) ^ (N + 1)) := by
    rw [← map_pow, ← map_mul, ← pow_succ']
  rw [hexp_pow]
  change _ * (_ * coeffZ 0 (expand 2 (NeZero.ne 2) (thetaZ (ZMod (2 ^ m)) ^ (N + 1)))) = _
  rw [coeffZ_expand]
  have htheta_pow : thetaZ (ZMod (2 ^ m)) ^ (N + 1) =
      map LaurentPolynomial.C (etaFactor (ZMod (2 ^ m)) 1 ^ (N + 1)) *
        jSeries (ZMod (2 ^ m)) ^ (N + 1) := by
    rw [← pentagonalSeries_mul_jSeries_eq_thetaZ, mul_pow, etaFactor_one, map_pow]
  rw [htheta_pow, coeffZ_map_C_mul]
  change _ * (_ * expand 2 (NeZero.ne 2)
      (etaFactor (ZMod (2 ^ m)) 1 ^ (N + 1) * constantTermZ (jSeries (ZMod (2 ^ m)) ^ (N + 1)))) =
    _
  rw [← CPhi_eq_constantTermZ_jSeries_pow, map_mul, map_pow, expand_etaFactor (NeZero.ne 2)]
  calc (invEtaFactor (ZMod (2 ^ m)) 1 ^ 2 * invEtaFactor (ZMod (2 ^ m)) 2 ^ N) *
        (ramanujanPhi (ZMod (2 ^ m)) *
          (etaFactor (ZMod (2 ^ m)) 2 ^ (N + 1) *
            expand 2 (NeZero.ne 2) (CPhi (ZMod (2 ^ m)) (N + 1))))
      = ramanujanPhi (ZMod (2 ^ m)) * etaFactor (ZMod (2 ^ m)) 2 *
          invEtaFactor (ZMod (2 ^ m)) 1 ^ 2 *
          (etaFactor (ZMod (2 ^ m)) 2 * invEtaFactor (ZMod (2 ^ m)) 2) ^ N *
          expand 2 (NeZero.ne 2) (CPhi (ZMod (2 ^ m)) (N + 1)) := by ring
    _ = ramanujanPhi (ZMod (2 ^ m)) * etaFactor (ZMod (2 ^ m)) 2 *
          invEtaFactor (ZMod (2 ^ m)) 1 ^ 2 *
          expand 2 (NeZero.ne 2) (CPhi (ZMod (2 ^ m)) (N + 1)) := by
        rw [etaFactor_mul_invEtaFactor, one_pow, mul_one]

/-- Coefficientwise `Int.ModEq` form of **Theorem 1.1 (`thm:general`, `eq:general`)**. -/
theorem coeff_cphi_generating_mod_two_pow {m k : ℕ} (hm : 2 ≤ m) (hk : k ≡ 2 [MOD 2 ^ m])
    (n : ℕ) :
    (cphi k n : ℤ) ≡
      coeff n (ramanujanPhi ℤ * etaFactor ℤ 2 * invEtaFactor ℤ 1 ^ 2 *
        expand 2 (NeZero.ne 2) (CPhi ℤ (k / 2))) [ZMOD (2 : ℤ) ^ m] := by
  have h := congrArg (coeff n) (cphi_generating_mod_two_pow_zmod hm hk)
  have hrhs : ramanujanPhi (ZMod (2 ^ m)) * etaFactor (ZMod (2 ^ m)) 2 *
        invEtaFactor (ZMod (2 ^ m)) 1 ^ 2 *
        expand 2 (NeZero.ne 2) (CPhi (ZMod (2 ^ m)) (k / 2)) =
      map (Int.castRingHom (ZMod (2 ^ m)))
        (ramanujanPhi ℤ * etaFactor ℤ 2 * invEtaFactor ℤ 1 ^ 2 *
          expand 2 (NeZero.ne 2) (CPhi ℤ (k / 2))) := by
    simp only [map_mul, map_pow, map_ramanujanPhi, map_etaFactor, map_invEtaFactor, map_CPhi,
      map_expand_series _ (NeZero.ne 2)]
  rw [← map_CPhi (Int.castRingHom (ZMod (2 ^ m))), hrhs, coeff_map, coeff_map, coeff_CPhi] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ (2 ^ m)).mp h

/-- Exact $2$-dissection of the prefactor (`eq:prefactor`, `frobenius.tex:489-494`):
$\frac{\varphi(q) f_2}{f_1^2} = \frac{f_4^{12}}{f_2^8 f_8^4} + 4 q \frac{f_8^4}{f_2^4}$. -/
theorem prefactor_two_dissect (R : Type*) [CommRing R] :
    ramanujanPhi R * etaFactor R 2 * invEtaFactor R 1 ^ 2 =
      expand 2 (NeZero.ne 2) (etaFactor R 2 ^ 12 * invEtaFactor R 1 ^ 8 * invEtaFactor R 4 ^ 4) +
        X * expand 2 (NeZero.ne 2) (4 * (etaFactor R 4 ^ 4 * invEtaFactor R 1 ^ 4)) := by
  have h1 : expand 2 (NeZero.ne 2)
      (etaFactor R 2 ^ 12 * invEtaFactor R 1 ^ 8 * invEtaFactor R 4 ^ 4) =
      etaFactor R 4 ^ 12 * invEtaFactor R 2 ^ 8 * invEtaFactor R 8 ^ 4 := by
    simp only [map_mul, map_pow, expand_etaFactor (NeZero.ne 2),
      expand_invEtaFactor (NeZero.ne 2)]
  have h2 : expand 2 (NeZero.ne 2) (4 * (etaFactor R 4 ^ 4 * invEtaFactor R 1 ^ 4)) =
      4 * (etaFactor R 8 ^ 4 * invEtaFactor R 2 ^ 4) := by
    simp only [map_mul, map_pow, map_ofNat, expand_etaFactor (NeZero.ne 2),
      expand_invEtaFactor (NeZero.ne 2)]
  rw [h1, h2, prefactor_eq_etaQuotient, invEtaFactor_pow_four_eq]
  calc etaFactor R 2 ^ 6 *
        (etaFactor R 4 ^ 14 * invEtaFactor R 2 ^ 14 * invEtaFactor R 8 ^ 4 +
          4 * X * (etaFactor R 4 ^ 2 * etaFactor R 8 ^ 4 * invEtaFactor R 2 ^ 10)) *
        invEtaFactor R 4 ^ 2
      = (etaFactor R 2 * invEtaFactor R 2) ^ 6 * (etaFactor R 4 * invEtaFactor R 4) ^ 2 *
          (etaFactor R 4 ^ 12 * invEtaFactor R 2 ^ 8 * invEtaFactor R 8 ^ 4) +
        X * ((etaFactor R 2 * invEtaFactor R 2) ^ 6 * (etaFactor R 4 * invEtaFactor R 4) ^ 2 *
          (4 * (etaFactor R 8 ^ 4 * invEtaFactor R 2 ^ 4))) := by ring
    _ = etaFactor R 4 ^ 12 * invEtaFactor R 2 ^ 8 * invEtaFactor R 8 ^ 4 +
        X * (4 * (etaFactor R 8 ^ 4 * invEtaFactor R 2 ^ 4)) := by
        rw [etaFactor_mul_invEtaFactor, etaFactor_mul_invEtaFactor]
        ring

/-- Odd part of **Theorem 1.1 (`thm:general`, `eq:general-parts`)** in `(ZMod (2 ^ m))⟦X⟧`:
$\sum_{n \ge 0} c\phi_k(2n+1) q^n \equiv 4 \frac{f_4^4}{f_1^4} \mathrm{C}\Phi_{k/2}(q)
\pmod{2^m}$. -/
theorem odd_part_cphi_mod_two_pow_zmod {m k : ℕ} (hm : 2 ≤ m) (hk : k ≡ 2 [MOD 2 ^ m]) :
    dissect 2 1 (CPhi (ZMod (2 ^ m)) k) =
      4 * (etaFactor (ZMod (2 ^ m)) 4 ^ 4 * invEtaFactor (ZMod (2 ^ m)) 1 ^ 4) *
        CPhi (ZMod (2 ^ m)) (k / 2) := by
  refine dissect_two_one_of_eq
    (g := etaFactor (ZMod (2 ^ m)) 2 ^ 12 * invEtaFactor (ZMod (2 ^ m)) 1 ^ 8 *
      invEtaFactor (ZMod (2 ^ m)) 4 ^ 4 * CPhi (ZMod (2 ^ m)) (k / 2)) ?_
  rw [cphi_generating_mod_two_pow_zmod hm hk, prefactor_two_dissect]
  simp only [add_mul, map_mul, mul_assoc]

/-- Even part of **Theorem 1.1 (`thm:general`, `eq:general-parts`)** in `(ZMod (2 ^ m))⟦X⟧`:
$\sum_{n \ge 0} c\phi_k(2n) q^n \equiv \frac{f_2^{12}}{f_1^8 f_4^4} \mathrm{C}\Phi_{k/2}(q)
\pmod{2^m}$. -/
theorem even_part_cphi_mod_two_pow_zmod {m k : ℕ} (hm : 2 ≤ m) (hk : k ≡ 2 [MOD 2 ^ m]) :
    dissect 2 0 (CPhi (ZMod (2 ^ m)) k) =
      etaFactor (ZMod (2 ^ m)) 2 ^ 12 * invEtaFactor (ZMod (2 ^ m)) 1 ^ 8 *
        invEtaFactor (ZMod (2 ^ m)) 4 ^ 4 * CPhi (ZMod (2 ^ m)) (k / 2) := by
  refine dissect_two_zero_of_eq
    (h := 4 * (etaFactor (ZMod (2 ^ m)) 4 ^ 4 * invEtaFactor (ZMod (2 ^ m)) 1 ^ 4) *
      CPhi (ZMod (2 ^ m)) (k / 2)) ?_
  rw [cphi_generating_mod_two_pow_zmod hm hk, prefactor_two_dissect]
  simp only [add_mul, map_mul, mul_assoc]

/-- Coefficientwise `Int.ModEq` form of the odd part in `eq:general-parts`. -/
theorem coeff_cphi_two_mul_add_one_modEq {m k : ℕ} (hm : 2 ≤ m) (hk : k ≡ 2 [MOD 2 ^ m])
    (n : ℕ) :
    (cphi k (2 * n + 1) : ℤ) ≡
      coeff n (4 * (etaFactor ℤ 4 ^ 4 * invEtaFactor ℤ 1 ^ 4) * CPhi ℤ (k / 2))
        [ZMOD (2 : ℤ) ^ m] := by
  have h := congrArg (coeff n) (odd_part_cphi_mod_two_pow_zmod hm hk)
  have hlhs : dissect 2 1 (CPhi (ZMod (2 ^ m)) k) =
      map (Int.castRingHom (ZMod (2 ^ m))) (dissect 2 1 (CPhi ℤ k)) := by
    rw [← map_CPhi (Int.castRingHom (ZMod (2 ^ m))), dissect_map]
  have hrhs : 4 * (etaFactor (ZMod (2 ^ m)) 4 ^ 4 * invEtaFactor (ZMod (2 ^ m)) 1 ^ 4) *
        CPhi (ZMod (2 ^ m)) (k / 2) =
      map (Int.castRingHom (ZMod (2 ^ m)))
        (4 * (etaFactor ℤ 4 ^ 4 * invEtaFactor ℤ 1 ^ 4) * CPhi ℤ (k / 2)) := by
    simp only [map_mul, map_pow, map_ofNat, map_etaFactor, map_invEtaFactor, map_CPhi]
  rw [hlhs, hrhs, coeff_map, coeff_map, coeff_dissect, coeff_CPhi] at h
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ZMod.intCast_eq_intCast_iff _ _ (2 ^ m)).mp h

/-- Coefficientwise `Int.ModEq` form of the even part in `eq:general-parts`. -/
theorem coeff_cphi_two_mul_modEq {m k : ℕ} (hm : 2 ≤ m) (hk : k ≡ 2 [MOD 2 ^ m]) (n : ℕ) :
    (cphi k (2 * n) : ℤ) ≡
      coeff n (etaFactor ℤ 2 ^ 12 * invEtaFactor ℤ 1 ^ 8 * invEtaFactor ℤ 4 ^ 4 *
        CPhi ℤ (k / 2)) [ZMOD (2 : ℤ) ^ m] := by
  have h := congrArg (coeff n) (even_part_cphi_mod_two_pow_zmod hm hk)
  have hlhs : dissect 2 0 (CPhi (ZMod (2 ^ m)) k) =
      map (Int.castRingHom (ZMod (2 ^ m))) (dissect 2 0 (CPhi ℤ k)) := by
    rw [← map_CPhi (Int.castRingHom (ZMod (2 ^ m))), dissect_map]
  have hrhs : etaFactor (ZMod (2 ^ m)) 2 ^ 12 * invEtaFactor (ZMod (2 ^ m)) 1 ^ 8 *
        invEtaFactor (ZMod (2 ^ m)) 4 ^ 4 * CPhi (ZMod (2 ^ m)) (k / 2) =
      map (Int.castRingHom (ZMod (2 ^ m)))
        (etaFactor ℤ 2 ^ 12 * invEtaFactor ℤ 1 ^ 8 * invEtaFactor ℤ 4 ^ 4 * CPhi ℤ (k / 2)) := by
    simp only [map_mul, map_pow, map_etaFactor, map_invEtaFactor, map_CPhi]
  rw [hlhs, hrhs, coeff_map, coeff_map, coeff_dissect, coeff_CPhi] at h
  simpa only [mul_zero, add_zero, Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.intCast_eq_intCast_iff _ _ (2 ^ m)).mp h

end GeneralTheorem

/-! ### Remark `rem:general`: $m = 2$ Specialization and Non-Extension Boundaries -/

section GeneralRemarks

/-- **Remark `rem:general` (i)** (`frobenius.tex:154-156, 501-505`): for $m = 2$ and
$k \equiv 2 \pmod{4}$, $\mathrm{C}\Phi_k(q) \equiv \mathrm{C}\Phi_{k/2}(q^2) \pmod{4}$. -/
theorem cphi_generating_mod_four_of_mod_four {k : ℕ} (hk : k ≡ 2 [MOD 4]) :
    CPhi (ZMod 4) k = expand 2 (NeZero.ne 2) (CPhi (ZMod 4) (k / 2)) := by
  have hk' : k ≡ 2 [MOD 2 ^ 2] := hk
  change CPhi (ZMod (2 ^ 2)) k = expand 2 (NeZero.ne 2) (CPhi (ZMod (2 ^ 2)) (k / 2))
  rw [cphi_generating_mod_two_pow_zmod (m := 2) le_rfl hk']
  change ramanujanPhi (ZMod 4) * etaFactor (ZMod 4) 2 * invEtaFactor (ZMod 4) 1 ^ 2 * _ = _
  rw [prefactor_zmod_four, one_mul]

/-- Remark `rem:general` (i), odd indices: $c\phi_k(2n+1) \equiv 0 \pmod{4}$ when
$k \equiv 2 \pmod{4}$. -/
theorem cphi_two_mul_add_one_mod_four {k : ℕ} (hk : k ≡ 2 [MOD 4]) (n : ℕ) :
    (cphi k (2 * n + 1) : ℤ) ≡ 0 [ZMOD 4] := by
  have h := congrArg (coeff (2 * n + 1)) (cphi_generating_mod_four_of_mod_four hk)
  rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega : ¬ 2 ∣ 2 * n + 1), coeff_CPhi] at h
  have hz := (ZMod.intCast_eq_intCast_iff (cphi k (2 * n + 1) : ℤ) 0 4).mp
  exact hz (by simpa using h)

/-- Remark `rem:general` (i), even indices: $c\phi_k(2n) \equiv c\phi_{k/2}(n) \pmod{4}$ when
$k \equiv 2 \pmod{4}$. -/
theorem cphi_two_mul_mod_four {k : ℕ} (hk : k ≡ 2 [MOD 4]) (n : ℕ) :
    (cphi k (2 * n) : ℤ) ≡ (cphi (k / 2) n : ℤ) [ZMOD 4] := by
  have h := congrArg (coeff (2 * n)) (cphi_generating_mod_four_of_mod_four hk)
  rw [coeff_expand_mul, coeff_CPhi, coeff_CPhi] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ 4).mp (by simpa using h)

/-- In **Remark `rem:general` (ii)** for $j = 1$ (`frobenius.tex:508-510`), extracting the
even-$z$ power coefficients of $\Theta(z, q)$ gives $[z^{2r}]\Theta(z, q) = q^{r(2r+1)}$,
matching $\Theta(z^2 q^{-1}, q^4) = \sum_{r \in \mathbb{Z}} z^{2r} q^{2r(r+1) - r}$. -/
theorem coeffZ_two_mul_thetaZ (R : Type*) [CommRing R] (r : ℤ) :
    coeffZ (2 * r) (thetaZ R) = X ^ (r * (2 * r + 1)).toNat := by
  rw [coeffZ_thetaZ]
  congr 1
  have h2 : (2 * r) * (2 * r + 1) / 2 = r * (2 * r + 1) := by
    rw [mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
  rw [h2]

/-- The even-$z$ part of $\Theta(z, q)$, representing $\Theta(z^2 q^{-1}, q^4)$. -/
noncomputable def thetaZEvenZ (R : Type*) [Semiring R] : (LaurentPolynomial R)⟦X⟧ :=
  mk fun n ↦
    ∑ r ∈ Finset.Icc (-(n : ℤ) - 1) n,
      if (2 * r) * (2 * r + 1) / 2 = (n : ℤ) then LaurentPolynomial.T (2 * r) else 0

lemma coeff_coeff_thetaZEvenZ (R : Type*) [Semiring R] (n : ℕ) (m : ℤ) :
    (coeff n (thetaZEvenZ R)).coeff m =
      if 2 ∣ m ∧ (m / 2) * (m + 1) = (n : ℤ) then 1 else 0 := by
  rw [thetaZEvenZ, coeff_mk]
  have hf : ∀ (s : Finset ℤ) (f : ℤ → LaurentPolynomial R),
      (∑ r ∈ s, f r).coeff m = ∑ r ∈ s, (f r).coeff m := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  rw [hf]
  by_cases hm2 : 2 ∣ m
  · obtain ⟨k, rfl⟩ := hm2
    have hq : 2 * k / 2 = k := Int.mul_ediv_cancel_left k (by decide)
    by_cases hn : k * (2 * k + 1) = (n : ℤ)
    · have hk_mem : k ∈ Finset.Icc (-(n : ℤ) - 1) n := by
        rw [Finset.mem_Icc]
        rcases le_or_gt 0 k with hk0 | hk0
        · constructor <;> nlinarith
        · constructor <;> nlinarith
      rw [Finset.sum_eq_single k]
      · have h2k : (2 * k) * (2 * k + 1) / 2 = (n : ℤ) := by
          rw [mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]; exact hn
        have hc : 2 ∣ 2 * k ∧ (2 * k / 2) * (2 * k + 1) = (n : ℤ) :=
          ⟨⟨k, rfl⟩, by rw [hq]; exact hn⟩
        simp only [h2k, hc, ↓reduceIte, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        simp
      · intro r _ hrk
        split_ifs with hr
        · rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          simp [show 2 * r ≠ 2 * k by omega]
        · rfl
      · intro hmem; exact False.elim (hmem hk_mem)
    · have hnot : ¬ (2 ∣ 2 * k ∧ (2 * k / 2) * (2 * k + 1) = (n : ℤ)) := by
        intro h; apply hn; rw [hq] at h; exact h.2
      simp only [hnot, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr
      · rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with heq
        · exfalso; apply hn
          have hrk : r = k := by omega
          subst hrk
          rw [mul_assoc, Int.mul_ediv_cancel_left _ (by decide)] at hr
          exact hr
        · rfl
      · rfl
  · have hnot : ¬ (2 ∣ m ∧ (m / 2) * (m + 1) = (n : ℤ)) := fun h ↦ hm2 h.1
    simp only [hnot, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with hr
    · rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with heq
      · exact False.elim (hm2 ⟨r, heq.symm⟩)
      · rfl
    · rfl

lemma coeffZ_two_mul_thetaZEvenZ (R : Type*) [CommRing R] (r : ℤ) :
    coeffZ (2 * r) (thetaZEvenZ R) = coeffZ (2 * r) (thetaZ R) := by
  ext n
  rw [coeff_coeffZ, coeff_coeffZ, coeff_coeff_thetaZEvenZ, coeff_coeff_thetaZ]
  have h1 : (2 ∣ 2 * r ∧ (2 * r / 2) * (2 * r + 1) = (n : ℤ)) ↔
      (2 * r) * (2 * r + 1) / 2 = (n : ℤ) := by
    rw [Int.mul_ediv_cancel_left _ (by decide), mul_assoc,
      Int.mul_ediv_cancel_left _ (by decide)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨r, rfl⟩, h⟩⟩
  rw [if_congr h1 rfl rfl]

/-- **Remark `rem:general` (ii)** ($j = 1$): `thetaZEvenZ ℤ` ($\Theta(z^2 q^{-1}, q^4)$) is not
of the form $g(q)\,\Theta(z^2, q^2)$ for any $g(q) \in \mathbb{Z}[\![q]\!]$. -/
theorem even_z_thetaZ_not_scalar_mul_thetaZ_two :
    ∀ g : ℤ⟦X⟧,
      thetaZEvenZ ℤ ≠
        map LaurentPolynomial.C g *
          map (laurentMulPow ℤ 2) (expand 2 (NeZero.ne 2) (thetaZ ℤ)) := by
  intro g hg
  have h0 := congrArg (coeffZ 0) hg
  rw [coeffZ_map_C_mul] at h0
  have he0 : coeffZ (2 * 0) (thetaZEvenZ ℤ) = 1 := by
    rw [coeffZ_two_mul_thetaZEvenZ, coeffZ_thetaZ]; simp
  have h0_rhs : coeffZ 0 (map (laurentMulPow ℤ 2) (expand 2 (NeZero.ne 2) (thetaZ ℤ))) = 1 := by
    change constantTermZ (map (laurentMulPow ℤ 2) (expand 2 (NeZero.ne 2) (thetaZ ℤ))) = 1
    rw [constantTermZ_map_laurentMulPow (by decide : (2 : ℤ) ≠ 0),
      show constantTermZ (expand 2 (NeZero.ne 2) (thetaZ ℤ)) =
        expand 2 (NeZero.ne 2) (constantTermZ (thetaZ ℤ)) from coeffZ_expand 0 (NeZero.ne 2) _,
      constantTermZ_thetaZ, map_one]
  rw [mul_zero] at he0
  rw [he0, h0_rhs, mul_one] at h0
  have hg1 : g = 1 := h0.symm
  subst hg1
  have h2 := congrArg (coeffZ 2) hg
  rw [map_one, one_mul] at h2
  have he2 : coeffZ (2 * 1) (thetaZEvenZ ℤ) = X ^ 3 := by
    rw [coeffZ_two_mul_thetaZEvenZ, coeffZ_two_mul_thetaZ]; norm_num
  have h2_rhs : coeffZ 2 (map (laurentMulPow ℤ 2) (expand 2 (NeZero.ne 2) (thetaZ ℤ))) = X ^ 2 := by
    ext n
    rw [coeff_coeffZ, coeff_map]
    by_cases hn2 : 2 ∣ n
    · obtain ⟨q, rfl⟩ := hn2
      rw [coeff_expand_mul]
      have hT : (laurentMulPow ℤ 2 (coeff q (thetaZ ℤ))).coeff 2 =
          (coeff q (thetaZ ℤ)).coeff 1 := by
        rw [thetaZ_def, coeff_mk]
        have hf : ∀ (s : Finset ℤ) (f : ℤ → LaurentPolynomial ℤ),
            (laurentMulPow ℤ 2 (∑ r ∈ s, f r)).coeff 2 =
              ∑ r ∈ s, (laurentMulPow ℤ 2 (f r)).coeff 2 := by
          intro s f; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, AddMonoidAlgebra.coeff_add,
              Finsupp.add_apply, ih]
        have hf2 : ∀ (s : Finset ℤ) (f : ℤ → LaurentPolynomial ℤ),
            (∑ r ∈ s, f r).coeff 1 = ∑ r ∈ s, (f r).coeff 1 := by
          intro s f; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
              Finsupp.add_apply, ih]
        rw [hf, hf2]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs
        · rw [laurentMulPow_T, LaurentPolynomial.T, LaurentPolynomial.T,
            AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply, Finsupp.single_apply]
          have hiff : r * 2 = 2 ↔ r = 1 := by omega
          rw [if_congr hiff rfl rfl]
        · simp
      rw [hT, coeff_coeff_thetaZ, coeff_X_pow]
      have hiff : (1 : ℤ) * (1 + 1) / 2 = (q : ℤ) ↔ 2 * q = 2 := by omega
      simp only [hiff]
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hn2, map_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, coeff_X_pow]
      split_ifs with hn
      · exact False.elim (hn2 ⟨1, by omega⟩)
      · rfl
  rw [mul_one] at he2
  rw [he2, h2_rhs] at h2
  have h3 := congrArg (coeff 3) h2
  simp [coeff_X_pow] at h3

/-- Exact evaluation $[q^1]\mathrm{CT}_z(\Theta(z, q)^3) = 6$, used in Remark `rem:general` (ii)
for $j \ge 3$. -/
theorem coeff_one_constantTermZ_thetaZ_cube :
    coeff 1 (constantTermZ (thetaZ ℤ ^ 3)) = 6 := by
  have hcube : constantTermZ (thetaZ ℤ ^ 3) = borweinCubicA ℤ := by
    change coeffZ 0 (thetaZ ℤ ^ 3) = _
    rw [thetaZ_cube_eq, coeffZ_add, coeffZ_map_C_mul, coeffZ_map_C_mul]
    change borweinCubicA ℤ * constantTermZ (borweinCubicS0 ℤ) +
        borweinCubicCZero ℤ *
          (constantTermZ (borweinCubicS1 ℤ) + constantTermZ (borweinCubicS2 ℤ)) = _
    rw [constantTermZ_borweinCubicS0, constantTermZ_borweinCubicS1, constantTermZ_borweinCubicS2,
      add_zero, mul_zero, add_zero, mul_one]
  rw [hcube, coeff_borweinCubicA]
  decide

/-- Contribution of the even-$z$ part of $\Theta(z, q)^2$ to $[q^1]\mathrm{CT}_z(\Theta(z, q)^3)$
is $2 \neq 6$ (`rem:general` (ii) for $j \ge 3$). -/
theorem coeff_one_constantTermZ_thetaZ_sq_even_mul :
    coeff 1 (constantTermZ (map LaurentPolynomial.C (ramanujanPhi ℤ) *
      map (laurentMulPow ℤ 2) (expand 2 (NeZero.ne 2) (thetaZ ℤ)) * thetaZ ℤ)) = 2 := by
  rw [mul_assoc]
  change coeff 1 (coeffZ 0 _) = 2
  have ha0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [coeffZ_map_C_mul, coeff_mul, ha1, Finset.sum_pair (by decide)]
  dsimp only
  have hphi0 : coeff 0 (ramanujanPhi ℤ) = 1 := coeff_ramanujanPhi_zero ℤ
  have hphi1 : coeff 1 (ramanujanPhi ℤ) = 2 := by
    simpa using coeff_ramanujanPhi_sq (R := ℤ) (m := 1) one_ne_zero
  have hth0 : coeff 0 (thetaZ ℤ) = LaurentPolynomial.T 0 + LaurentPolynomial.T (-1) := by
    simpa using coeff_thetaZ_eq_add_of_tri (R := ℤ) 0
  have hth1 : coeff 1 (thetaZ ℤ) = LaurentPolynomial.T 1 + LaurentPolynomial.T (-2) := by
    simpa using coeff_thetaZ_eq_add_of_tri (R := ℤ) 1
  have hc0 : coeff 0 (coeffZ 0 (map (laurentMulPow ℤ 2)
      (expand 2 (NeZero.ne 2) (thetaZ ℤ)) * thetaZ ℤ)) = 1 := by
    rw [coeff_coeffZ, coeff_mul, ha0, Finset.sum_singleton]
    dsimp only
    rw [coeff_map, show (0 : ℕ) = 2 * 0 from rfl, coeff_expand_mul, hth0]
    simp only [map_add, laurentMulPow_T, mul_add, add_mul, ← LaurentPolynomial.T_add]
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_apply]
    norm_num
  have hc1 : coeff 1 (coeffZ 0 (map (laurentMulPow ℤ 2)
      (expand 2 (NeZero.ne 2) (thetaZ ℤ)) * thetaZ ℤ)) = 0 := by
    rw [coeff_coeffZ, coeff_mul, ha1, Finset.sum_pair (by decide)]
    dsimp only
    rw [coeff_map, show (0 : ℕ) = 2 * 0 from rfl, coeff_expand_mul, hth0, hth1,
      coeff_map, coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by decide : ¬ 2 ∣ 1),
      RingHom.map_zero, zero_mul, add_zero]
    simp only [map_add, laurentMulPow_T, mul_add, add_mul, ← LaurentPolynomial.T_add]
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
      Finsupp.add_apply, Finsupp.single_apply]
    norm_num
  rw [hphi0, hphi1, hc0, hc1]; norm_num

/-- **Remark `rem:general` (ii)** ($j \ge 3$): the odd-$z$ part of $\Theta(z, q)^2$ gives a nonzero
contribution ($4 \neq 0$) at $[q^1]\mathrm{CT}_z(\Theta(z, q)^3)$. -/
theorem coeff_one_constantTermZ_thetaZ_sq_odd_mul_ne_zero :
    coeff 1 (constantTermZ ((2 • (map LaurentPolynomial.C (expand 2 (NeZero.ne 2)
      (ramanujanPsi ℤ)) * thetaZSqOdd ℤ)) * thetaZ ℤ)) = 4 := by
  have h3 : thetaZ ℤ ^ 3 =
      map LaurentPolynomial.C (ramanujanPhi ℤ) *
          map (laurentMulPow ℤ 2) (expand 2 (NeZero.ne 2) (thetaZ ℤ)) * thetaZ ℤ +
        (2 • (map LaurentPolynomial.C (expand 2 (NeZero.ne 2) (ramanujanPsi ℤ)) *
          thetaZSqOdd ℤ)) * thetaZ ℤ := by
    rw [pow_succ, thetaZ_sq, add_mul]
  have hc := congrArg (fun f ↦ coeff 1 (constantTermZ f)) h3
  change coeff 1 (constantTermZ (thetaZ ℤ ^ 3)) =
      coeff 1 (coeffZ 0 (_ + _)) at hc
  rw [coeffZ_add, map_add] at hc
  change _ = coeff 1 (constantTermZ _) + coeff 1 (constantTermZ _) at hc
  rw [coeff_one_constantTermZ_thetaZ_cube, coeff_one_constantTermZ_thetaZ_sq_even_mul] at hc
  omega

/-- **Remark `rem:general` (ii)** ($j = 0$): applying the constant-term reduction to $k = 2^m$
yields $\mathrm{C}\Phi_{2^m}(q) \equiv \mathrm{C}\Phi_{2^{m-1}}(q^2) \pmod{2^m}$, whereas the
Chan--Wang--Yang congruence (`eq:CWY53`) holds modulo $2^{2m}$, which is strictly stronger. -/
theorem cphi_pow_two_mod_two_pow_zmod {m : ℕ} (hm : 1 ≤ m) :
    CPhi (ZMod (2 ^ m)) (2 ^ m) =
      expand 2 (NeZero.ne 2) (CPhi (ZMod (2 ^ m)) (2 ^ (m - 1))) := by
  rw [CPhi_eq_constantTermZ_jSeries_pow, jSeries_pow_two_pow_zmod hm]
  have h1 : map (laurentMulPow (ZMod (2 ^ m)) 2)
        (expand 2 (NeZero.ne 2) (jSeries (ZMod (2 ^ m)))) ^ 2 ^ (m - 1) =
      map (laurentMulPow (ZMod (2 ^ m)) 2)
        (expand 2 (NeZero.ne 2) (jSeries (ZMod (2 ^ m)) ^ 2 ^ (m - 1))) := by
    rw [map_pow, map_pow]
  rw [h1, constantTermZ_map_laurentMulPow (by decide : (2 : ℤ) ≠ 0),
    show constantTermZ (expand 2 (NeZero.ne 2) (jSeries (ZMod (2 ^ m)) ^ 2 ^ (m - 1))) =
      expand 2 (NeZero.ne 2) (constantTermZ (jSeries (ZMod (2 ^ m)) ^ 2 ^ (m - 1))) from
      coeffZ_expand 0 (NeZero.ne 2) _,
    ← CPhi_eq_constantTermZ_jSeries_pow]

/-- Modulus comparison for `rem:general` (ii) ($j = 0$): for $m \ge 1$, $2^m < 2^{2m}$. -/
theorem two_pow_lt_two_pow_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ m < 2 ^ (2 * m) :=
  Nat.pow_lt_pow_right one_lt_two (by omega)

end GeneralRemarks

end Papers.arxiv_2609_11813
