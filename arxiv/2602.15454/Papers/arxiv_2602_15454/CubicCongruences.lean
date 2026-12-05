module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Relations
   for partitions with distinct even parts except the largest part which is even",
   arXiv:2602.15454, https://arxiv.org/abs/2602.15454. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15454.Congruences

/-!
# Modulo-4 and Modulo-8 Congruences via Cubic Partitions (Theorems 14 and 15)

Formalization of the functional equation `\eqref{he1}`, the modulo-4 and modulo-8 theta-series
expansions `\eqref{pt14e1}` and `\eqref{pt15e1}`, and the repaired versions of **Theorem 14
(`\ref{t14}`)** and **Theorem 15 (`\ref{t15}`)** of Bardhan--Saikia (`arXiv:2602.15454`).

## Main declarations

- `regSeries_mul_cubicSeries_eq_expand_two`: functional equation `\eqref{he1}`,
  `A(q) = φ(q) φ(q^2) A(q^2)^2` for `A(q) = regSeries R 4 * cubicSeries R`.
- `regSeries_mul_cubicSeries_zmod_four`: modulo-4 expansion `\eqref{pt14e1}` in `(ZMod 4)⟦X⟧`.
- `regSeries_mul_cubicSeries_zmod_eight`: modulo-8 expansion `\eqref{pt15e1}` in `(ZMod 8)⟦X⟧`.
- `theorem_fourteen_i_repaired`, `theorem_fourteen_ii_repaired`: repaired Theorem 14 (`\ref{t14}`)
  modulo `4` (including the missing boundary terms `a(n - 1) + a(n)` and `a(n)`).
- `theorem_fifteen_i_repaired`, `theorem_fifteen_ii_repaired`: repaired Theorem 15 (`\ref{t15}`)
  modulo `8` (including the boundary terms and the sign coefficient `7 ≡ -1 (mod 8)`).
-/

@[expose] public section

open PowerSeries

namespace Papers.arxiv_2602_15454

/-! ### Functional Equation `\eqref{he1}` for `A(q) = regSeries R 4 * cubicSeries R` -/

private lemma expand_expand_eq {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (f : R⟦X⟧) :
    expand a ha (expand b hb f) = expand (b * a) (mul_ne_zero hb ha) f := by
  ext n
  by_cases ha_dvd : a ∣ n
  · obtain ⟨k, rfl⟩ := ha_dvd
    rw [coeff_expand_mul]
    by_cases hb_dvd : b ∣ k
    · obtain ⟨m, rfl⟩ := hb_dvd
      rw [coeff_expand_mul, show a * (b * m) = b * a * m by ring, coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd b hb _ hb_dvd,
        coeff_expand_of_not_dvd (b * a) (mul_ne_zero hb ha) _ (fun ⟨m, hm⟩ ↦ hb_dvd ⟨m, by
          have : b * a * m = a * (b * m) := by ring
          rw [this] at hm
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hm⟩)]
  · rw [coeff_expand_of_not_dvd a ha _ ha_dvd,
      coeff_expand_of_not_dvd (b * a) (mul_ne_zero hb ha) _ (fun ⟨m, hm⟩ ↦ ha_dvd ⟨b * m, by
        linarith⟩)]

private lemma he1_ring_identity {R : Type*} [CommRing R]
    (P E2 E4 E8 R4 C phi1 phi2 R4_2 C2 : R)
    (hR4 : P * R4 = E4) (hC : P * E2 * C = 1)
    (hphi1 : phi1 * P ^ 2 * E4 ^ 2 = E2 ^ 5)
    (hphi2 : phi2 * E2 ^ 2 * E8 ^ 2 = E4 ^ 5)
    (hR4_2 : E2 * R4_2 = E8) (hC2 : E2 * E4 * C2 = 1) :
    P ^ 2 * E2 ^ 2 * E4 ^ 2 * E8 ^ 2 * (R4 * C) =
      P ^ 2 * E2 ^ 2 * E4 ^ 2 * E8 ^ 2 * (phi1 * phi2 * (R4_2 * C2) ^ 2) := by
  calc P ^ 2 * E2 ^ 2 * E4 ^ 2 * E8 ^ 2 * (R4 * C)
      = (P * R4) * (P * E2 * C) * (E2 * E4 ^ 2 * E8 ^ 2) := by ring
    _ = E4 * 1 * (E2 * E4 ^ 2 * E8 ^ 2) := by rw [hR4, hC]
    _ = E2 * E4 ^ 3 * (E8 ^ 2 * 1 ^ 2) := by ring
    _ = E2 * E4 ^ 3 * ((E2 * R4_2) ^ 2 * (E2 * E4 * C2) ^ 2) := by rw [hR4_2, hC2]
    _ = (phi1 * P ^ 2 * E4 ^ 2) * (phi2 * E2 ^ 2 * E8 ^ 2) * (R4_2 * C2) ^ 2 := by
        rw [hphi1, hphi2]; ring
    _ = P ^ 2 * E2 ^ 2 * E4 ^ 2 * E8 ^ 2 * (phi1 * phi2 * (R4_2 * C2) ^ 2) := by ring

/-- **Equation `\eqref{he1}`**: setting `A(q) = regSeries R 4 * cubicSeries R`, we have
`A(q) = ramanujanPhi R * expand 2 (ramanujanPhi R) * (expand 2 A(q))^2` in `R⟦X⟧`. -/
theorem regSeries_mul_cubicSeries_eq_expand_two (R : Type*) [CommRing R] :
    regSeries R 4 * cubicSeries R =
      ramanujanPhi R * expand 2 (NeZero.ne 2) (ramanujanPhi R) *
        (expand 2 (NeZero.ne 2) (regSeries R 4 * cubicSeries R)) ^ 2 := by
  have hunit : IsUnit ((pentagonalSeries R) ^ 2 *
      (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 *
      (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2 *
      (expand 8 (NeZero.ne 8) (pentagonalSeries R)) ^ 2) :=
    ((((isUnit_pentagonalSeries R).pow 2).mul
      ((isUnit_expand_pentagonalSeries R (m := 2) (by decide)).pow 2)).mul
      ((isUnit_expand_pentagonalSeries R (m := 4) (by decide)).pow 2)).mul
      ((isUnit_expand_pentagonalSeries R (m := 8) (by decide)).pow 2)
  refine hunit.mul_left_cancel ?_
  have hR4 : pentagonalSeries R * regSeries R 4 = expand 4 (NeZero.ne 4) (pentagonalSeries R) :=
    pentagonalSeries_mul_regSeries R (t := 4) (by decide)
  have hC : pentagonalSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R) * cubicSeries R = 1 :=
    pentagonalSeries_mul_expand_two_mul_cubicSeries R
  have hphi1 : ramanujanPhi R * (pentagonalSeries R) ^ 2 *
      (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 2 =
      (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 5 :=
    ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq
  have hphi2 : expand 2 (NeZero.ne 2) (ramanujanPhi R) *
      (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 *
      (expand 8 (NeZero.ne 8) (pentagonalSeries R)) ^ 2 =
      (expand 4 (NeZero.ne 4) (pentagonalSeries R)) ^ 5 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) hphi1
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, expand_expand_eq, expand_expand_eq] at h
    exact h
  have hR4_2 : expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      expand 2 (NeZero.ne 2) (regSeries R 4) = expand 8 (NeZero.ne 8) (pentagonalSeries R) := by
    have h := congrArg (expand 2 (NeZero.ne 2)) hR4
    rw [map_mul, expand_expand_eq] at h
    exact h
  have hC2 : expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) * expand 2 (NeZero.ne 2) (cubicSeries R) = 1 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) hC
    rw [map_mul, map_mul, map_one, expand_expand_eq] at h
    exact h
  rw [map_mul]
  exact he1_ring_identity (pentagonalSeries R) (expand 2 (NeZero.ne 2) (pentagonalSeries R))
    (expand 4 (NeZero.ne 4) (pentagonalSeries R)) (expand 8 (NeZero.ne 8) (pentagonalSeries R))
    (regSeries R 4) (cubicSeries R)
    (ramanujanPhi R) (expand 2 (NeZero.ne 2) (ramanujanPhi R))
    (expand 2 (NeZero.ne 2) (regSeries R 4)) (expand 2 (NeZero.ne 2) (cubicSeries R))
    hR4 hC hphi1 hphi2 hR4_2 hC2

/-! ### Iteration of `\eqref{he1}` and Power-Series Expansions Modulo `4` and `8` -/

/-- The indicator power series `∑_{k ≥ 1} X^{k^2}` of positive squares. -/
def sqSumSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n ≠ 0 ∧ IsSquare n then 1 else 0

/-- Coefficient formula for `sqSumSeries R`. -/
@[simp]
theorem coeff_sqSumSeries (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (sqSumSeries R) = if n ≠ 0 ∧ IsSquare n then 1 else 0 := by
  simp [sqSumSeries]

private lemma ramanujanPhi_eq_one_add_two_sqSumSeries (R : Type*) [CommRing R] :
    ramanujanPhi R = 1 + 2 * sqSumSeries R := by
  ext n
  rw [map_add, coeff_one]
  have h2 : coeff n (2 * sqSumSeries R) = 2 * coeff n (sqSumSeries R) := by
    rw [show (2 : R⟦X⟧) = C 2 from rfl, coeff_C_mul]
  rw [h2, coeff_sqSumSeries]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [ite_eq_right hn0, zero_add]
    by_cases hsq : IsSquare n
    · obtain ⟨k, rfl⟩ := hsq
      have hk0 : k ≠ 0 := by rintro rfl; simp at hn0
      rw [← sq, coeff_ramanujanPhi_sq R hk0, ite_eq_left ⟨by simp [hk0], ⟨k, sq k⟩⟩, mul_one]
    · rw [coeff_ramanujanPhi_eq_zero R hsq, ite_eq_right (fun h ↦ hsq h.2), mul_zero]

private lemma one_add_two_sq_zmod_four (T : (ZMod 4)⟦X⟧) :
    (1 + 2 * T) ^ 2 = 1 := by
  have h4 : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [show (4 : (ZMod 4)⟦X⟧) = C 4 from rfl, show (4 : ZMod 4) = 0 from rfl, map_zero]
  calc (1 + 2 * T) ^ 2 = 1 + 4 * (T + T ^ 2) := by ring
    _ = 1 + 0 * (T + T ^ 2) := by rw [h4]
    _ = 1 := by ring

private lemma one_add_two_cube_zmod_four (T : (ZMod 4)⟦X⟧) :
    (1 + 2 * T) ^ 3 = 1 + 2 * T := by
  calc (1 + 2 * T) ^ 3 = (1 + 2 * T) ^ 2 * (1 + 2 * T) := by ring
    _ = 1 * (1 + 2 * T) := by rw [one_add_two_sq_zmod_four]
    _ = 1 + 2 * T := one_mul _

private lemma one_add_two_pow_four_zmod_eight (T : (ZMod 8)⟦X⟧) :
    (1 + 2 * T) ^ 4 = 1 := by
  have h8 : (8 : (ZMod 8)⟦X⟧) = 0 := by
    rw [show (8 : (ZMod 8)⟦X⟧) = C 8 from rfl, show (8 : ZMod 8) = 0 from rfl, map_zero]
  calc (1 + 2 * T) ^ 4 = 1 + 8 * (T + 3 * T ^ 2 + 4 * T ^ 3 + 2 * T ^ 4) := by ring
    _ = 1 + 0 * (T + 3 * T ^ 2 + 4 * T ^ 3 + 2 * T ^ 4) := by rw [h8]
    _ = 1 := by ring

private lemma pow_two_pow_add_two_eq_one (f : (ZMod 4)⟦X⟧) (hf : f ^ 2 = 1) (k : ℕ) :
    f ^ (2 ^ (k + 2)) = 1 := by
  rw [show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by ring, pow_mul, hf, one_pow]

private lemma pow_two_pow_add_three_eq_one (f : (ZMod 8)⟦X⟧) (hf : f ^ 4 = 1) (k : ℕ) :
    f ^ (2 ^ (k + 3)) = 1 := by
  rw [show 2 ^ (k + 3) = 4 * 2 ^ (k + 1) by ring, pow_mul, hf, one_pow]

private lemma coeff_expand_pow_two_pow_eq_coeff_one {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf0 : constantCoeff f = 1) {N k n : ℕ} (hn : n < 2 ^ N) :
    coeff n ((expand (2 ^ N) (pow_ne_zero N (NeZero.ne 2)) f) ^ k) = coeff n 1 := by
  have hdvdX : (X : R⟦X⟧) ∣ f - 1 := by
    rw [X_dvd_iff, map_sub, map_one, hf0, sub_self]
  obtain ⟨g, hg⟩ := hdvdX
  have hf : f = 1 + X * g := eq_add_of_sub_eq' hg
  have hexp : expand (2 ^ N) (pow_ne_zero N (NeZero.ne 2)) f =
      1 + (X : R⟦X⟧) ^ (2 ^ N) * expand (2 ^ N) (pow_ne_zero N (NeZero.ne 2)) g := by
    rw [hf, map_add, map_one, map_mul, expand_X]
  set B := expand (2 ^ N) (pow_ne_zero N (NeZero.ne 2)) g
  have hpow : (1 + (X : R⟦X⟧) ^ (2 ^ N) * B) ^ k - 1 =
      (X : R⟦X⟧) ^ (2 ^ N) * ∑ j ∈ Finset.range k, (1 + (X : R⟦X⟧) ^ (2 ^ N) * B) ^ j * B := by
    have hgeom := geom_sum₂_mul (1 + (X : R⟦X⟧) ^ (2 ^ N) * B) 1 k
    simp only [one_pow, mul_one, add_sub_cancel_left] at hgeom
    calc (1 + (X : R⟦X⟧) ^ (2 ^ N) * B) ^ k - 1
        = (∑ j ∈ Finset.range k, (1 + (X : R⟦X⟧) ^ (2 ^ N) * B) ^ j) *
            ((X : R⟦X⟧) ^ (2 ^ N) * B) := hgeom.symm
      _ = (X : R⟦X⟧) ^ (2 ^ N) *
            ∑ j ∈ Finset.range k, (1 + (X : R⟦X⟧) ^ (2 ^ N) * B) ^ j * B := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h0 : coeff n ((1 + (X : R⟦X⟧) ^ (2 ^ N) * B) ^ k - 1) = 0 := by
    rw [hpow, coeff_X_pow_mul' _ _ n, ite_eq_right (by omega)]
  rw [hexp]
  rwa [map_sub, sub_eq_zero] at h0

private lemma constantCoeff_regSeries_mul_cubicSeries (R : Type*) [CommRing R] :
    constantCoeff (regSeries R 4 * cubicSeries R) = 1 := by
  have h := congrArg constantCoeff (pentagonalSeries_mul_regSeries R (t := 4) (by decide))
  rw [map_mul, constantCoeff_pentagonalSeries, one_mul, constantCoeff_expand,
    constantCoeff_pentagonalSeries] at h
  have hc := congrArg constantCoeff (pentagonalSeries_mul_expand_two_mul_cubicSeries R)
  rw [map_mul, map_mul, constantCoeff_pentagonalSeries, one_mul, constantCoeff_expand,
    constantCoeff_pentagonalSeries, one_mul, map_one] at hc
  rw [map_mul, h, hc, mul_one]

private lemma iter_he1_zmod_four :
    ∀ k : ℕ,
      regSeries (ZMod 4) 4 * cubicSeries (ZMod 4) =
        ramanujanPhi (ZMod 4) *
          (expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 4))) ^ 3 *
          (expand (2 ^ (k + 2)) (pow_ne_zero (k + 2) (NeZero.ne 2))
            (regSeries (ZMod 4) 4 * cubicSeries (ZMod 4))) ^ (2 ^ (k + 2))
  | 0 => by
    have hstep1 := regSeries_mul_cubicSeries_eq_expand_two (ZMod 4)
    have hstep2 : expand 2 (NeZero.ne 2) (regSeries (ZMod 4) 4 * cubicSeries (ZMod 4)) =
        expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 4)) *
          expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 4)) *
          (expand 4 (NeZero.ne 4) (regSeries (ZMod 4) 4 * cubicSeries (ZMod 4))) ^ 2 := by
      have h := congrArg (expand 2 (NeZero.ne 2)) hstep1
      simpa only [map_mul, map_pow, expand_expand_eq] using h
    have hphi2_sq : (expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 4))) ^ 2 = 1 := by
      have hp : expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 4)) =
          1 + 2 * expand 4 (NeZero.ne 4) (sqSumSeries (ZMod 4)) := by
        rw [ramanujanPhi_eq_one_add_two_sqSumSeries, map_add, map_one, map_mul, map_ofNat]
      rw [hp]; exact one_add_two_sq_zmod_four _
    set A := regSeries (ZMod 4) 4 * cubicSeries (ZMod 4)
    set phi0 := ramanujanPhi (ZMod 4)
    set phi1 := expand 2 (NeZero.ne 2) phi0
    set phi2 := expand 4 (NeZero.ne 4) phi0
    set A2 := expand 4 (NeZero.ne 4) A
    calc A = phi0 * phi1 * (phi1 * phi2 * A2 ^ 2) ^ 2 := by rw [hstep1, hstep2]
      _ = phi0 * phi1 ^ 3 * phi2 ^ 2 * A2 ^ 4 := by ring
      _ = phi0 * phi1 ^ 3 * 1 * A2 ^ 4 := by rw [hphi2_sq]
      _ = phi0 * phi1 ^ 3 * A2 ^ 4 := by ring
  | k + 1 => by
    have ih := iter_he1_zmod_four k
    have hstep : expand (2 ^ (k + 2)) (pow_ne_zero (k + 2) (NeZero.ne 2))
          (regSeries (ZMod 4) 4 * cubicSeries (ZMod 4)) =
        expand (2 ^ (k + 2)) (pow_ne_zero (k + 2) (NeZero.ne 2)) (ramanujanPhi (ZMod 4)) *
        expand (2 ^ (k + 3)) (pow_ne_zero (k + 3) (NeZero.ne 2)) (ramanujanPhi (ZMod 4)) *
        (expand (2 ^ (k + 3)) (pow_ne_zero (k + 3) (NeZero.ne 2))
          (regSeries (ZMod 4) 4 * cubicSeries (ZMod 4))) ^ 2 := by
      have h := congrArg (expand (2 ^ (k + 2)) (pow_ne_zero (k + 2) (NeZero.ne 2)))
        (regSeries_mul_cubicSeries_eq_expand_two (ZMod 4))
      simp only [map_mul, map_pow, expand_expand_eq] at h
      simp only [map_mul]
      convert h using 2 <;> ring_nf
    have hphi_pow1 :
        (expand (2 ^ (k + 2)) (pow_ne_zero (k + 2) (NeZero.ne 2))
          (ramanujanPhi (ZMod 4))) ^ (2 ^ (k + 2)) = 1 := by
      refine pow_two_pow_add_two_eq_one _ ?_ k
      have hp : expand (2 ^ (k + 2)) (pow_ne_zero (k + 2) (NeZero.ne 2)) (ramanujanPhi (ZMod 4)) =
          1 + 2 * expand (2 ^ (k + 2)) (pow_ne_zero (k + 2) (NeZero.ne 2))
            (sqSumSeries (ZMod 4)) := by
        rw [ramanujanPhi_eq_one_add_two_sqSumSeries, map_add, map_one, map_mul, map_ofNat]
      rw [hp]; exact one_add_two_sq_zmod_four _
    have hphi_pow2 :
        (expand (2 ^ (k + 3)) (pow_ne_zero (k + 3) (NeZero.ne 2))
          (ramanujanPhi (ZMod 4))) ^ (2 ^ (k + 2)) = 1 := by
      refine pow_two_pow_add_two_eq_one _ ?_ k
      have hp : expand (2 ^ (k + 3)) (pow_ne_zero (k + 3) (NeZero.ne 2)) (ramanujanPhi (ZMod 4)) =
          1 + 2 * expand (2 ^ (k + 3)) (pow_ne_zero (k + 3) (NeZero.ne 2))
            (sqSumSeries (ZMod 4)) := by
        rw [ramanujanPhi_eq_one_add_two_sqSumSeries, map_add, map_one, map_mul, map_ofNat]
      rw [hp]; exact one_add_two_sq_zmod_four _
    conv_lhs =>
      rw [ih, hstep, mul_pow, mul_pow, hphi_pow1, hphi_pow2, one_mul, one_mul, ← pow_mul]
    congr 2
    ring

/-- **Equation `\eqref{pt14e1}`** in `(ZMod 4)⟦X⟧`:
`regSeries (ZMod 4) 4 * cubicSeries (ZMod 4) =
  1 + 2 * sqSumSeries (ZMod 4) + 2 * expand 2 (sqSumSeries (ZMod 4))`. -/
theorem regSeries_mul_cubicSeries_zmod_four :
    regSeries (ZMod 4) 4 * cubicSeries (ZMod 4) =
      1 + 2 * sqSumSeries (ZMod 4) + 2 * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 4)) := by
  ext n
  have hiter := congrArg (coeff n) (iter_he1_zmod_four n)
  have hlt : n < 2 ^ (n + 2) := by
    have : n + 2 ≤ 2 ^ (n + 2) := Nat.le_of_lt Nat.lt_two_pow_self
    omega
  have hprod : ramanujanPhi (ZMod 4) * (expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 4))) ^ 3 =
      1 + 2 * sqSumSeries (ZMod 4) + 2 * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 4)) := by
    set T0 := sqSumSeries (ZMod 4)
    set T1 := expand 2 (NeZero.ne 2) T0
    have hp0 : ramanujanPhi (ZMod 4) = 1 + 2 * T0 := ramanujanPhi_eq_one_add_two_sqSumSeries _
    have hp1 : expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 4)) = 1 + 2 * T1 := by
      rw [hp0, map_add, map_one, map_mul, map_ofNat]
    have h4 : (4 : (ZMod 4)⟦X⟧) = 0 := by
      rw [show (4 : (ZMod 4)⟦X⟧) = C 4 from rfl, show (4 : ZMod 4) = 0 from rfl, map_zero]
    rw [hp1, hp0, one_add_two_cube_zmod_four]
    calc (1 + 2 * T0) * (1 + 2 * T1)
        = 1 + 2 * T0 + 2 * T1 + 4 * (T0 * T1) := by ring
      _ = 1 + 2 * T0 + 2 * T1 + 0 * (T0 * T1) := by rw [h4]
      _ = 1 + 2 * T0 + 2 * T1 := by ring
  rw [hprod] at hiter
  have hm : coeff n ((1 + 2 * sqSumSeries (ZMod 4) +
      2 * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 4))) *
      (expand (2 ^ (n + 2)) (pow_ne_zero (n + 2) (NeZero.ne 2))
        (regSeries (ZMod 4) 4 * cubicSeries (ZMod 4))) ^ (2 ^ (n + 2))) =
      coeff n (1 + 2 * sqSumSeries (ZMod 4) +
        2 * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 4))) := by
    rw [coeff_mul, Finset.sum_eq_single (n, 0)]
    · dsimp only
      rw [coeff_expand_pow_two_pow_eq_coeff_one (constantCoeff_regSeries_mul_cubicSeries (ZMod 4))
        (Nat.two_pow_pos _), coeff_one, ite_eq_left rfl, mul_one]
    · intro p hp hpne
      rw [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ 0 := by intro h0; exact hpne (Prod.ext (by omega) h0)
      rw [coeff_expand_pow_two_pow_eq_coeff_one (constantCoeff_regSeries_mul_cubicSeries (ZMod 4))
        (by omega), coeff_one, ite_eq_right hp2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hnot
  rwa [hm] at hiter

private lemma iter_he1_zmod_eight :
    ∀ k : ℕ,
      regSeries (ZMod 8) 4 * cubicSeries (ZMod 8) =
        ramanujanPhi (ZMod 8) *
          (expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 8))) ^ 3 *
          (expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 8))) ^ 6 *
          (expand (2 ^ (k + 3)) (pow_ne_zero (k + 3) (NeZero.ne 2))
            (regSeries (ZMod 8) 4 * cubicSeries (ZMod 8))) ^ (2 ^ (k + 3))
  | 0 => by
    have hstep1 := regSeries_mul_cubicSeries_eq_expand_two (ZMod 8)
    have hstep2 : expand 2 (NeZero.ne 2) (regSeries (ZMod 8) 4 * cubicSeries (ZMod 8)) =
        expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 8)) *
          expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 8)) *
          (expand 4 (NeZero.ne 4) (regSeries (ZMod 8) 4 * cubicSeries (ZMod 8))) ^ 2 := by
      have h := congrArg (expand 2 (NeZero.ne 2)) hstep1
      simpa only [map_mul, map_pow, expand_expand_eq] using h
    have hstep3 : expand 4 (NeZero.ne 4) (regSeries (ZMod 8) 4 * cubicSeries (ZMod 8)) =
        expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 8)) *
          expand 8 (NeZero.ne 8) (ramanujanPhi (ZMod 8)) *
          (expand 8 (NeZero.ne 8) (regSeries (ZMod 8) 4 * cubicSeries (ZMod 8))) ^ 2 := by
      have h := congrArg (expand 4 (NeZero.ne 4)) hstep1
      simpa only [map_mul, map_pow, expand_expand_eq] using h
    have hphi3_pow : (expand 8 (NeZero.ne 8) (ramanujanPhi (ZMod 8))) ^ 4 = 1 := by
      have hp : expand 8 (NeZero.ne 8) (ramanujanPhi (ZMod 8)) =
          1 + 2 * expand 8 (NeZero.ne 8) (sqSumSeries (ZMod 8)) := by
        rw [ramanujanPhi_eq_one_add_two_sqSumSeries, map_add, map_one, map_mul, map_ofNat]
      rw [hp]; exact one_add_two_pow_four_zmod_eight _
    set A := regSeries (ZMod 8) 4 * cubicSeries (ZMod 8)
    set phi0 := ramanujanPhi (ZMod 8)
    set phi1 := expand 2 (NeZero.ne 2) phi0
    set phi2 := expand 4 (NeZero.ne 4) phi0
    set phi3 := expand 8 (NeZero.ne 8) phi0
    set A2 := expand 4 (NeZero.ne 4) A
    set A3 := expand 8 (NeZero.ne 8) A
    calc A = phi0 * phi1 * (phi1 * phi2 * (phi2 * phi3 * A3 ^ 2) ^ 2) ^ 2 := by
          rw [hstep1, hstep2, hstep3]
      _ = phi0 * phi1 ^ 3 * phi2 ^ 6 * phi3 ^ 4 * A3 ^ 8 := by ring
      _ = phi0 * phi1 ^ 3 * phi2 ^ 6 * 1 * A3 ^ 8 := by rw [hphi3_pow]
      _ = phi0 * phi1 ^ 3 * phi2 ^ 6 * A3 ^ 8 := by ring
  | k + 1 => by
    have ih := iter_he1_zmod_eight k
    have hstep : expand (2 ^ (k + 3)) (pow_ne_zero (k + 3) (NeZero.ne 2))
          (regSeries (ZMod 8) 4 * cubicSeries (ZMod 8)) =
        expand (2 ^ (k + 3)) (pow_ne_zero (k + 3) (NeZero.ne 2)) (ramanujanPhi (ZMod 8)) *
        expand (2 ^ (k + 4)) (pow_ne_zero (k + 4) (NeZero.ne 2)) (ramanujanPhi (ZMod 8)) *
        (expand (2 ^ (k + 4)) (pow_ne_zero (k + 4) (NeZero.ne 2))
          (regSeries (ZMod 8) 4 * cubicSeries (ZMod 8))) ^ 2 := by
      have h := congrArg (expand (2 ^ (k + 3)) (pow_ne_zero (k + 3) (NeZero.ne 2)))
        (regSeries_mul_cubicSeries_eq_expand_two (ZMod 8))
      simp only [map_mul, map_pow, expand_expand_eq] at h
      simp only [map_mul]
      convert h using 2 <;> ring_nf
    have hphi_pow1 :
        (expand (2 ^ (k + 3)) (pow_ne_zero (k + 3) (NeZero.ne 2))
          (ramanujanPhi (ZMod 8))) ^ (2 ^ (k + 3)) = 1 := by
      refine pow_two_pow_add_three_eq_one _ ?_ k
      have hp : expand (2 ^ (k + 3)) (pow_ne_zero (k + 3) (NeZero.ne 2)) (ramanujanPhi (ZMod 8)) =
          1 + 2 * expand (2 ^ (k + 3)) (pow_ne_zero (k + 3) (NeZero.ne 2))
            (sqSumSeries (ZMod 8)) := by
        rw [ramanujanPhi_eq_one_add_two_sqSumSeries, map_add, map_one, map_mul, map_ofNat]
      rw [hp]; exact one_add_two_pow_four_zmod_eight _
    have hphi_pow2 :
        (expand (2 ^ (k + 4)) (pow_ne_zero (k + 4) (NeZero.ne 2))
          (ramanujanPhi (ZMod 8))) ^ (2 ^ (k + 3)) = 1 := by
      refine pow_two_pow_add_three_eq_one _ ?_ k
      have hp : expand (2 ^ (k + 4)) (pow_ne_zero (k + 4) (NeZero.ne 2)) (ramanujanPhi (ZMod 8)) =
          1 + 2 * expand (2 ^ (k + 4)) (pow_ne_zero (k + 4) (NeZero.ne 2))
            (sqSumSeries (ZMod 8)) := by
        rw [ramanujanPhi_eq_one_add_two_sqSumSeries, map_add, map_one, map_mul, map_ofNat]
      rw [hp]; exact one_add_two_pow_four_zmod_eight _
    conv_lhs =>
      rw [ih, hstep, mul_pow, mul_pow, hphi_pow1, hphi_pow2, one_mul, one_mul, ← pow_mul]
    congr 2
    ring

private lemma four_sqSumSeries_sq_zmod_eight :
    4 * (sqSumSeries (ZMod 8)) ^ 2 = 4 * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 8)) := by
  ext n
  have h4 : ∀ f : (ZMod 8)⟦X⟧, coeff n (4 * f) = 4 * coeff n f := fun f ↦ by
    rw [show (4 : (ZMod 8)⟦X⟧) = C 4 from rfl, coeff_C_mul]
  rw [h4, h4, sq, coeff_mul]
  have hsymm : (∑ p ∈ Finset.antidiagonal n,
      coeff p.1 (sqSumSeries (ZMod 8)) * coeff p.2 (sqSumSeries (ZMod 8))) =
      (if Even n then coeff (n / 2) (sqSumSeries (ZMod 8)) ^ 2 else 0) +
      2 * ∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 < p.2) (Finset.antidiagonal n),
        coeff p.1 (sqSumSeries (ZMod 8)) * coeff p.2 (sqSumSeries (ZMod 8)) := by
    have hsplit : Finset.antidiagonal n =
        (Finset.filter (fun p : ℕ × ℕ ↦ p.1 = p.2) (Finset.antidiagonal n)) ∪
        ((Finset.filter (fun p : ℕ × ℕ ↦ p.1 < p.2) (Finset.antidiagonal n)) ∪
         (Finset.filter (fun p : ℕ × ℕ ↦ p.2 < p.1) (Finset.antidiagonal n))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_antidiagonal]
      omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union, Finset.sum_union]
    · have hdiag : (∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 = p.2) (Finset.antidiagonal n),
          coeff p.1 (sqSumSeries (ZMod 8)) * coeff p.2 (sqSumSeries (ZMod 8))) =
          if Even n then coeff (n / 2) (sqSumSeries (ZMod 8)) ^ 2 else 0 := by
        split_ifs with hev
        · obtain ⟨m, rfl⟩ := hev
          have hset : Finset.filter (fun p : ℕ × ℕ ↦ p.1 = p.2) (Finset.antidiagonal (m + m)) =
              {(m, m)} := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton,
              Prod.mk.injEq]
            omega
          rw [hset, Finset.sum_singleton, sq, show (m + m) / 2 = m by omega]
        · have hset : Finset.filter (fun p : ℕ × ℕ ↦ p.1 = p.2) (Finset.antidiagonal n) = ∅ := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.notMem_empty, iff_false]
            rintro ⟨hab, rfl⟩
            exact hev ⟨a, hab.symm⟩
          rw [hset, Finset.sum_empty]
      have hswap : (∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.2 < p.1) (Finset.antidiagonal n),
          coeff p.1 (sqSumSeries (ZMod 8)) * coeff p.2 (sqSumSeries (ZMod 8))) =
          ∑ p ∈ Finset.filter (fun p : ℕ × ℕ ↦ p.1 < p.2) (Finset.antidiagonal n),
            coeff p.1 (sqSumSeries (ZMod 8)) * coeff p.2 (sqSumSeries (ZMod 8)) := by
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro ⟨a, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
          exact ⟨by omega, hp.2⟩
        · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 h.1
        · intro ⟨a, b⟩ hp
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
          refine ⟨(b, a), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_antidiagonal]
          exact ⟨by omega, hp.2⟩
        · intro ⟨a, b⟩ _
          exact mul_comm _ _
      rw [hdiag, hswap, two_mul]
    · rw [Finset.disjoint_filter]; intro ⟨a, b⟩ _ h1 h2; omega
    · rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_filter.mpr fun ⟨a, b⟩ _ h1 h2 ↦ by omega,
        Finset.disjoint_filter.mpr fun ⟨a, b⟩ _ h1 h2 ↦ by omega⟩
  rw [hsymm, mul_add, ← mul_assoc, show (4 : ZMod 8) * 2 = 0 by decide, zero_mul, add_zero]
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    rw [ite_eq_left ⟨m, two_mul m⟩, coeff_expand_mul, show 2 * m / 2 = m by omega,
      coeff_sqSumSeries]
    split_ifs <;> decide
  · have hnev : ¬ Even n := fun ⟨m, hm⟩ ↦ h2 ⟨m, by omega⟩
    rw [ite_eq_right hnev, coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2, mul_zero]

/-- **Equation `\eqref{pt15e1}`** in `(ZMod 8)⟦X⟧`:
`regSeries (ZMod 8) 4 * cubicSeries (ZMod 8) =
  1 + 2 * T_0 + 6 * T_1 + 4 * T_3 + 4 * T_0 * T_1` where `T_r = expand (2^r) sqSumSeries`. -/
theorem regSeries_mul_cubicSeries_zmod_eight :
    regSeries (ZMod 8) 4 * cubicSeries (ZMod 8) =
      1 + 2 * sqSumSeries (ZMod 8) + 6 * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 8)) +
        4 * expand 8 (NeZero.ne 8) (sqSumSeries (ZMod 8)) +
        4 * sqSumSeries (ZMod 8) * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 8)) := by
  ext n
  have hiter := congrArg (coeff n) (iter_he1_zmod_eight n)
  have hprod : ramanujanPhi (ZMod 8) *
      (expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 8))) ^ 3 *
      (expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 8))) ^ 6 =
      1 + 2 * sqSumSeries (ZMod 8) + 6 * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 8)) +
        4 * expand 8 (NeZero.ne 8) (sqSumSeries (ZMod 8)) +
        4 * sqSumSeries (ZMod 8) * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 8)) := by
    set T0 := sqSumSeries (ZMod 8)
    set T1 := expand 2 (NeZero.ne 2) T0
    set T2 := expand 4 (NeZero.ne 4) T0
    set T3 := expand 8 (NeZero.ne 8) T0
    have hp0 : ramanujanPhi (ZMod 8) = 1 + 2 * T0 := ramanujanPhi_eq_one_add_two_sqSumSeries _
    have hp1 : expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 8)) = 1 + 2 * T1 := by
      rw [hp0, map_add, map_one, map_mul, map_ofNat]
    have hp2 : expand 4 (NeZero.ne 4) (ramanujanPhi (ZMod 8)) = 1 + 2 * T2 := by
      rw [hp0, map_add, map_one, map_mul, map_ofNat]
    have h4T1 : 4 * T1 ^ 2 = 4 * T2 := by
      have h := congrArg (expand 2 (NeZero.ne 2)) four_sqSumSeries_sq_zmod_eight
      rw [map_mul, map_mul, map_pow, map_ofNat, expand_expand_eq] at h
      exact h
    have h4T2 : 4 * T2 ^ 2 = 4 * T3 := by
      have h := congrArg (expand 4 (NeZero.ne 4)) four_sqSumSeries_sq_zmod_eight
      rw [map_mul, map_mul, map_pow, map_ofNat, expand_expand_eq] at h
      exact h
    have h8 : (8 : (ZMod 8)⟦X⟧) = 0 := by
      rw [show (8 : (ZMod 8)⟦X⟧) = C 8 from rfl, show (8 : ZMod 8) = 0 from rfl, map_zero]
    have h16 : (16 : (ZMod 8)⟦X⟧) = 0 := by
      rw [show (16 : (ZMod 8)⟦X⟧) = C 16 from rfl, show (16 : ZMod 8) = 0 from rfl, map_zero]
    have h24 : (24 : (ZMod 8)⟦X⟧) = 0 := by
      rw [show (24 : (ZMod 8)⟦X⟧) = C 24 from rfl, show (24 : ZMod 8) = 0 from rfl, map_zero]
    have h64 : (64 : (ZMod 8)⟦X⟧) = 0 := by
      rw [show (64 : (ZMod 8)⟦X⟧) = C 64 from rfl, show (64 : ZMod 8) = 0 from rfl, map_zero]
    have h160 : (160 : (ZMod 8)⟦X⟧) = 0 := by
      rw [show (160 : (ZMod 8)⟦X⟧) = C 160 from rfl, show (160 : ZMod 8) = 0 from rfl, map_zero]
    have h192 : (192 : (ZMod 8)⟦X⟧) = 0 := by
      rw [show (192 : (ZMod 8)⟦X⟧) = C 192 from rfl, show (192 : ZMod 8) = 0 from rfl, map_zero]
    have h240 : (240 : (ZMod 8)⟦X⟧) = 0 := by
      rw [show (240 : (ZMod 8)⟦X⟧) = C 240 from rfl, show (240 : ZMod 8) = 0 from rfl, map_zero]
    have h12 : (12 : (ZMod 8)⟦X⟧) = 4 := by
      rw [show (12 : (ZMod 8)⟦X⟧) = C 12 from rfl, show (4 : (ZMod 8)⟦X⟧) = C 4 from rfl]; rfl
    have h60 : (60 : (ZMod 8)⟦X⟧) = 4 := by
      rw [show (60 : (ZMod 8)⟦X⟧) = C 60 from rfl, show (4 : (ZMod 8)⟦X⟧) = C 4 from rfl]; rfl
    have hcube : (1 + 2 * T1) ^ 3 = 1 + 6 * T1 + 4 * T2 := by
      calc (1 + 2 * T1) ^ 3 = 1 + 6 * T1 + 12 * T1 ^ 2 + 8 * T1 ^ 3 := by ring
        _ = 1 + 6 * T1 + 4 * T1 ^ 2 + 0 * T1 ^ 3 := by rw [h12, h8]
        _ = 1 + 6 * T1 + 4 * T2 := by rw [h4T1]; ring
    have hsix : (1 + 2 * T2) ^ 6 = 1 + 4 * T2 + 4 * T3 := by
      calc (1 + 2 * T2) ^ 6
          = 1 + 12 * T2 + 60 * T2 ^ 2 + 160 * T2 ^ 3 + 240 * T2 ^ 4 +
              192 * T2 ^ 5 + 64 * T2 ^ 6 := by ring
        _ = 1 + 4 * T2 + 4 * T2 ^ 2 + 0 * T2 ^ 3 + 0 * T2 ^ 4 +
              0 * T2 ^ 5 + 0 * T2 ^ 6 := by rw [h12, h60, h160, h240, h192, h64]
        _ = 1 + 4 * T2 + 4 * T3 := by rw [h4T2]; ring
    have h23 : (1 + 6 * T1 + 4 * T2) * (1 + 4 * T2 + 4 * T3) = 1 + 6 * T1 + 4 * T3 := by
      calc (1 + 6 * T1 + 4 * T2) * (1 + 4 * T2 + 4 * T3)
          = 1 + 6 * T1 + 8 * T2 + 4 * T3 + 24 * (T1 * T2) + 24 * (T1 * T3) +
              16 * T2 ^ 2 + 16 * (T2 * T3) := by ring
        _ = 1 + 6 * T1 + 0 * T2 + 4 * T3 + 0 * (T1 * T2) + 0 * (T1 * T3) +
              0 * T2 ^ 2 + 0 * (T2 * T3) := by rw [h8, h24, h16]
        _ = 1 + 6 * T1 + 4 * T3 := by ring
    rw [hp2, hp1, hp0, hcube, hsix]
    calc (1 + 2 * T0) * (1 + 6 * T1 + 4 * T2) * (1 + 4 * T2 + 4 * T3)
        = (1 + 2 * T0) * ((1 + 6 * T1 + 4 * T2) * (1 + 4 * T2 + 4 * T3)) := by ring
      _ = (1 + 2 * T0) * (1 + 6 * T1 + 4 * T3) := by rw [h23]
      _ = 1 + 2 * T0 + 6 * T1 + 4 * T3 + 12 * (T0 * T1) + 8 * (T0 * T3) := by ring
      _ = 1 + 2 * T0 + 6 * T1 + 4 * T3 + 4 * (T0 * T1) + 0 * (T0 * T3) := by rw [h12, h8]
      _ = 1 + 2 * T0 + 6 * T1 + 4 * T3 + 4 * T0 * T1 := by ring
  rw [hprod] at hiter
  set RHS := 1 + 2 * sqSumSeries (ZMod 8) + 6 * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 8)) +
    4 * expand 8 (NeZero.ne 8) (sqSumSeries (ZMod 8)) +
    4 * sqSumSeries (ZMod 8) * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 8))
  have hlt : n < 2 ^ (n + 3) := lt_of_lt_of_le (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hm : coeff n (RHS * (expand (2 ^ (n + 3)) (pow_ne_zero (n + 3) (NeZero.ne 2))
      (regSeries (ZMod 8) 4 * cubicSeries (ZMod 8))) ^ (2 ^ (n + 3))) = coeff n RHS := by
    rw [coeff_mul, Finset.sum_eq_single (n, 0)]
    · dsimp only
      rw [coeff_expand_pow_two_pow_eq_coeff_one (constantCoeff_regSeries_mul_cubicSeries (ZMod 8))
        (Nat.two_pow_pos _), coeff_one, ite_eq_left rfl, mul_one]
    · intro p hp hpne
      rw [Finset.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ 0 := by intro h0; exact hpne (Prod.ext (by omega) h0)
      rw [coeff_expand_pow_two_pow_eq_coeff_one (constantCoeff_regSeries_mul_cubicSeries (ZMod 8))
        (by omega), coeff_one, ite_eq_right hp2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hnot
  rwa [hm] at hiter

/-! ### Repaired Theorem 14 (`\ref{t14}`) Modulo `4` -/

private lemma four_dvd_sum_regPartitionCount_mul_cubic {n : ℕ}
    (hk1 : ∀ k : ℤ, (n : ℤ) ≠ k ^ 2) (hk2 : ∀ k : ℤ, (n : ℤ) ≠ 2 * k ^ 2) :
    4 ∣ ∑ j ∈ Finset.range (n + 1), regPartitionCount 4 (n - j) * cubicPartitionCount j := by
  have hn0 : n ≠ 0 := fun h0 ↦ hk1 0 (by simp [h0])
  have hcoeff := congrArg (coeff n) regSeries_mul_cubicSeries_zmod_four
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ coeff a (regSeries (ZMod 4) 4) * coeff b (cubicSeries (ZMod 4))) n] at hcoeff
  have hlhs : (∑ j ∈ Finset.range n.succ,
      coeff j (regSeries (ZMod 4) 4) * coeff (n - j) (cubicSeries (ZMod 4))) =
      ((∑ j ∈ Finset.range (n + 1),
        regPartitionCount 4 (n - j) * cubicPartitionCount j : ℕ) : ZMod 4) := by
    rw [← Finset.sum_range_reflect (fun j ↦ regPartitionCount 4 (n - j) * cubicPartitionCount j)
      (n + 1), Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [coeff_regSeries, coeff_cubicSeries, Nat.cast_mul,
      show n - (n + 1 - 1 - j) = j by omega, show n + 1 - 1 - j = n - j by omega]
  have hrhs : coeff n (1 + 2 * sqSumSeries (ZMod 4) +
      2 * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 4))) = 0 := by
    rw [map_add, map_add, coeff_one, ite_eq_right hn0, zero_add]
    have h1 : coeff n (2 * sqSumSeries (ZMod 4)) = 0 := by
      rw [show (2 : (ZMod 4)⟦X⟧) = C 2 from rfl, coeff_C_mul, coeff_sqSumSeries]
      have hnot : ¬ (n ≠ 0 ∧ IsSquare n) := by
        rintro ⟨_, ⟨m, hm⟩⟩
        exact hk1 m (by exact_mod_cast hm.trans (sq m).symm)
      rw [ite_eq_right hnot, mul_zero]
    have h2 : coeff n (2 * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 4))) = 0 := by
      rw [show (2 : (ZMod 4)⟦X⟧) = C 2 from rfl, coeff_C_mul]
      by_cases hdvd : 2 ∣ n
      · obtain ⟨d, rfl⟩ := hdvd
        rw [coeff_expand_mul, coeff_sqSumSeries]
        have hnot : ¬ (d ≠ 0 ∧ IsSquare d) := by
          rintro ⟨_, ⟨m, hm⟩⟩
          exact hk2 m (by exact_mod_cast show 2 * d = 2 * m ^ 2 by rw [hm, sq])
        rw [ite_eq_right hnot, mul_zero]
      · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hdvd, mul_zero]
    rw [h1, h2, add_zero]
  rw [hlhs, hrhs, ZMod.natCast_eq_zero_iff] at hcoeff
  exact hcoeff

private lemma regPartitionCount_four_zero : regPartitionCount 4 0 = 1 := by
  have h0 := congrArg constantCoeff (pentagonalSeries_mul_regSeries ℤ (t := 4) (by decide))
  rw [map_mul, constantCoeff_pentagonalSeries, one_mul, constantCoeff_expand,
    constantCoeff_pentagonalSeries, ← coeff_zero_eq_constantCoeff, coeff_regSeries] at h0
  exact Nat.cast_injective (R := ℤ) (by simpa using h0)

private lemma regPartitionCount_four_one : regPartitionCount 4 1 = 1 := by
  have h := congrArg (coeff 1) (pentagonalSeries_mul_regSeries ℤ (t := 4) (by decide))
  rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide), coeff_regSeries, coeff_regSeries,
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by decide)] at h
  have hp0 : coeff 0 (pentagonalSeries ℤ) = 1 := by
    rw [coeff_zero_eq_constantCoeff, constantCoeff_pentagonalSeries]
  have hp1 : coeff 1 (pentagonalSeries ℤ) = -1 := by
    have h1 : pentagonal 1 = 1 := by simp [pentagonal_def]
    rw [← h1, coeff_pentagonalSeries_pentagonal]
    decide
  rw [hp0, hp1, regPartitionCount_four_zero] at h
  exact Nat.cast_injective (R := ℤ) (by norm_num at h ⊢; linarith)

/-- **Repaired Theorem 14 (`\ref{t14}`) `(i)`**: if `n` is not of the form `k^2` or `2 k^2`
(`k ∈ ℤ`), then including the boundary terms `a(n - 1) + a(n)` from `j = n - 1, n`,
$$\sum_{j + 2 \le n} DE_e(n - j + 1) a(j) + a(n - 1) + a(n) \equiv
  3 \sum_{j + 2 \le n} DE_e(n - j - 2) a(j) \pmod 4.$$ -/
theorem theorem_fourteen_i_repaired {n : ℕ}
    (hk1 : ∀ k : ℤ, (n : ℤ) ≠ k ^ 2) (hk2 : ∀ k : ℤ, (n : ℤ) ≠ 2 * k ^ 2) :
    (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
        deECount (n - j + 1) * cubicPartitionCount j) +
      cubicPartitionCount (n - 1) + cubicPartitionCount n ≡
      3 * (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
        deECount (n - j - 2) * cubicPartitionCount j) [MOD 4] := by
  have hn0 : n ≠ 0 := fun h0 ↦ hk1 0 (by simp [h0])
  have hn1 : n ≠ 1 := fun h1 ↦ hk1 1 (by simp [h1])
  have hdvd4 := four_dvd_sum_regPartitionCount_mul_cubic hk1 hk2
  have hsplit : (∑ j ∈ Finset.range (n + 1), regPartitionCount 4 (n - j) * cubicPartitionCount j) =
      (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
        regPartitionCount 4 (n - j) * cubicPartitionCount j) +
      cubicPartitionCount (n - 1) + cubicPartitionCount n := by
    rw [show n + 1 = (n - 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have hfilt : Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n - 1 + 1 + 1)) =
        Finset.range (n - 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, show n - 1 + 1 = n by omega, show n - (n - 1) = 1 by omega, Nat.sub_self,
      regPartitionCount_four_zero, regPartitionCount_four_one, one_mul, one_mul, add_assoc]
  have hsum : (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
      regPartitionCount 4 (n - j) * cubicPartitionCount j) =
      (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
        deECount (n - j + 1) * cubicPartitionCount j) +
      (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
        deECount (n - j - 2) * cubicPartitionCount j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hrec := deECount_add_deECount_sub_three (n := n - j + 1) (by omega)
    rw [show n - j + 1 - 1 = n - j by omega, show n - j + 1 - 3 = n - j - 2 by omega] at hrec
    rw [← hrec, add_mul]
  rw [hsplit, hsum] at hdvd4
  obtain ⟨m, hm⟩ := hdvd4
  have hm' : ((∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
      deECount (n - j + 1) * cubicPartitionCount j : ℕ) : ℤ) +
    ((∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
      deECount (n - j - 2) * cubicPartitionCount j : ℕ) : ℤ) +
    (cubicPartitionCount (n - 1) : ℤ) + (cubicPartitionCount n : ℤ) = 4 * (m : ℤ) := by
    exact_mod_cast hm
  rw [Nat.modEq_iff_dvd]
  exact ⟨((∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
    deECount (n - j - 2) * cubicPartitionCount j : ℕ) : ℤ) - (m : ℤ),
    by norm_num [Nat.cast_sum] at hm' ⊢; linarith⟩

/-- **Repaired Theorem 14 (`\ref{t14}`) `(ii)`**: if `n` is not of the form `k^2` or `2 k^2`
(`k ∈ ℤ`), then including the boundary term `a(n)` from `j = n`,
$$\sum_{j + 1 \le n} DE_{e1}(n - j + 1) a(j) + a(n) \equiv
  3 \sum_{j + 1 \le n} DE_{e1}(n - j) a(j) \pmod 4.$$ -/
theorem theorem_fourteen_ii_repaired {n : ℕ}
    (hk1 : ∀ k : ℤ, (n : ℤ) ≠ k ^ 2) (hk2 : ∀ k : ℤ, (n : ℤ) ≠ 2 * k ^ 2) :
    (∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
        deEkCount 1 (n - j + 1) * cubicPartitionCount j) + cubicPartitionCount n ≡
      3 * (∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
        deEkCount 1 (n - j) * cubicPartitionCount j) [MOD 4] := by
  have hn0 : n ≠ 0 := fun h0 ↦ hk1 0 (by simp [h0])
  have hdvd4 := four_dvd_sum_regPartitionCount_mul_cubic hk1 hk2
  have hsplit : (∑ j ∈ Finset.range (n + 1), regPartitionCount 4 (n - j) * cubicPartitionCount j) =
      (∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
        regPartitionCount 4 (n - j) * cubicPartitionCount j) + cubicPartitionCount n := by
    rw [Finset.sum_range_succ]
    have hfilt : Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)) = Finset.range n := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, Nat.sub_self, regPartitionCount_four_zero, one_mul]
  have hsum : (∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
      regPartitionCount 4 (n - j) * cubicPartitionCount j) =
      (∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
        deEkCount 1 (n - j + 1) * cubicPartitionCount j) +
      (∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
        deEkCount 1 (n - j) * cubicPartitionCount j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hrec := deE1Count_succ_add_deE1Count (n := n - j) (by omega)
    rw [← hrec, add_mul]
  rw [hsplit, hsum] at hdvd4
  obtain ⟨m, hm⟩ := hdvd4
  have hm' : ((∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
      deEkCount 1 (n - j + 1) * cubicPartitionCount j : ℕ) : ℤ) +
    ((∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
      deEkCount 1 (n - j) * cubicPartitionCount j : ℕ) : ℤ) +
    (cubicPartitionCount n : ℤ) = 4 * (m : ℤ) := by
    exact_mod_cast hm
  rw [Nat.modEq_iff_dvd]
  exact ⟨((∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
    deEkCount 1 (n - j) * cubicPartitionCount j : ℕ) : ℤ) - (m : ℤ),
    by norm_num [Nat.cast_sum] at hm' ⊢; linarith⟩

/-! ### Repaired Theorem 15 (`\ref{t15}`) Modulo `8` -/

private lemma eight_dvd_sum_regPartitionCount_mul_cubic {n : ℕ}
    (hk1 : ∀ k : ℤ, (n : ℤ) ≠ k ^ 2) (hk2 : ∀ k : ℤ, (n : ℤ) ≠ 2 * k ^ 2)
    (hk4 : ∀ k : ℤ, (n : ℤ) ≠ 4 * k ^ 2) (hkl : ∀ k l : ℤ, (n : ℤ) ≠ k ^ 2 + 2 * l ^ 2) :
    8 ∣ ∑ j ∈ Finset.range (n + 1), regPartitionCount 4 (n - j) * cubicPartitionCount j := by
  have hn0 : n ≠ 0 := fun h0 ↦ hk1 0 (by simp [h0])
  have hcoeff := congrArg (coeff n) regSeries_mul_cubicSeries_zmod_eight
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ coeff a (regSeries (ZMod 8) 4) * coeff b (cubicSeries (ZMod 8))) n] at hcoeff
  have hlhs : (∑ j ∈ Finset.range n.succ,
      coeff j (regSeries (ZMod 8) 4) * coeff (n - j) (cubicSeries (ZMod 8))) =
      ((∑ j ∈ Finset.range (n + 1),
        regPartitionCount 4 (n - j) * cubicPartitionCount j : ℕ) : ZMod 8) := by
    rw [← Finset.sum_range_reflect (fun j ↦ regPartitionCount 4 (n - j) * cubicPartitionCount j)
      (n + 1), Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [coeff_regSeries, coeff_cubicSeries, Nat.cast_mul,
      show n - (n + 1 - 1 - j) = j by omega, show n + 1 - 1 - j = n - j by omega]
  have hrhs : coeff n (1 + 2 * sqSumSeries (ZMod 8) +
      6 * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 8)) +
      4 * expand 8 (NeZero.ne 8) (sqSumSeries (ZMod 8)) +
      4 * sqSumSeries (ZMod 8) * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 8))) = 0 := by
    rw [map_add, map_add, map_add, map_add, coeff_one, ite_eq_right hn0, zero_add]
    have h1 : coeff n (2 * sqSumSeries (ZMod 8)) = 0 := by
      rw [show (2 : (ZMod 8)⟦X⟧) = C 2 from rfl, coeff_C_mul, coeff_sqSumSeries]
      have hnot : ¬ (n ≠ 0 ∧ IsSquare n) := by
        rintro ⟨_, ⟨m, hm⟩⟩
        exact hk1 m (by exact_mod_cast hm.trans (sq m).symm)
      rw [ite_eq_right hnot, mul_zero]
    have h2 : coeff n (6 * expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 8))) = 0 := by
      rw [show (6 : (ZMod 8)⟦X⟧) = C 6 from rfl, coeff_C_mul]
      by_cases hdvd : 2 ∣ n
      · obtain ⟨d, rfl⟩ := hdvd
        rw [coeff_expand_mul, coeff_sqSumSeries]
        have hnot : ¬ (d ≠ 0 ∧ IsSquare d) := by
          rintro ⟨_, ⟨m, hm⟩⟩
          exact hk2 m (by exact_mod_cast show 2 * d = 2 * m ^ 2 by rw [hm, sq])
        rw [ite_eq_right hnot, mul_zero]
      · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hdvd, mul_zero]
    have h24 : coeff n (24 * expand 4 (NeZero.ne 4) (sqSumSeries (ZMod 8))) = 0 := by
      rw [show (24 : (ZMod 8)⟦X⟧) = C 24 from rfl, coeff_C_mul]
      by_cases hdvd : 4 ∣ n
      · obtain ⟨d, rfl⟩ := hdvd
        rw [coeff_expand_mul, coeff_sqSumSeries]
        have hnot : ¬ (d ≠ 0 ∧ IsSquare d) := by
          rintro ⟨_, ⟨m, hm⟩⟩
          exact hk4 m (by exact_mod_cast show 4 * d = 4 * m ^ 2 by rw [hm, sq])
        rw [ite_eq_right hnot, mul_zero]
      · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ hdvd, mul_zero]
    have h24_eq : (24 : (ZMod 8)⟦X⟧) * expand 4 (NeZero.ne 4) (sqSumSeries (ZMod 8)) = 0 := by
      have h0 : (24 : (ZMod 8)⟦X⟧) = 0 := by
        rw [show (24 : (ZMod 8)⟦X⟧) = C 24 from rfl, show (24 : ZMod 8) = 0 from rfl, map_zero]
      rw [h0, zero_mul]
    have h3 : coeff n (4 * expand 8 (NeZero.ne 8) (sqSumSeries (ZMod 8))) = 0 := by
      rw [show (4 : (ZMod 8)⟦X⟧) = C 4 from rfl, coeff_C_mul]
      by_cases hdvd : 8 ∣ n
      · obtain ⟨d, rfl⟩ := hdvd
        rw [coeff_expand_mul, coeff_sqSumSeries]
        have hnot : ¬ (d ≠ 0 ∧ IsSquare d) := by
          rintro ⟨_, ⟨m, hm⟩⟩
          exact hk2 (2 * m) (by
            exact_mod_cast show 8 * d = 2 * (2 * m) ^ 2 by rw [hm]; ring)
        rw [ite_eq_right hnot, mul_zero]
      · rw [coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ hdvd, mul_zero]
    have h4 : coeff n (4 * sqSumSeries (ZMod 8) *
        expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 8))) = 0 := by
      rw [mul_assoc, show (4 : (ZMod 8)⟦X⟧) = C 4 from rfl, coeff_C_mul, coeff_mul]
      have hzero : (∑ p ∈ Finset.antidiagonal n,
          coeff p.1 (sqSumSeries (ZMod 8)) *
            coeff p.2 (expand 2 (NeZero.ne 2) (sqSumSeries (ZMod 8)))) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        rw [coeff_sqSumSeries]
        split_ifs with hp1
        · obtain ⟨_, ⟨a, ha⟩⟩ := hp1
          by_cases hdvd : 2 ∣ p.2
          · obtain ⟨d, hd⟩ := hdvd
            rw [hd, coeff_expand_mul, coeff_sqSumSeries]
            split_ifs with hp2
            · obtain ⟨_, ⟨b, hb⟩⟩ := hp2
              exfalso
              exact hkl a b (by
                exact_mod_cast show n = a ^ 2 + 2 * b ^ 2 by
                  rw [← hp, ha, hd, hb]; ring)
            · rw [mul_zero]
          · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hdvd, mul_zero]
        · rw [zero_mul]
      rw [hzero, mul_zero]
    rw [h24_eq, map_zero] at h24
    rw [h1, h2, h3, h4, h24, add_zero, add_zero, add_zero]
  rw [hlhs, hrhs, ZMod.natCast_eq_zero_iff] at hcoeff
  exact hcoeff

/-- **Repaired Theorem 15 (`\ref{t15}`) `(i)`**: if `n` is not of the form `k^2`, `2 k^2`,
`4 k^2`, or `k^2 + 2 l^2` (`k, l ∈ ℤ`), then including the boundary terms `a(n - 1) + a(n)` and
with coefficient `7 ≡ -1 (mod 8)`,
$$\sum_{j + 2 \le n} DE_e(n - j + 1) a(j) + a(n - 1) + a(n) \equiv
  7 \sum_{j + 2 \le n} DE_e(n - j - 2) a(j) \pmod 8.$$ -/
theorem theorem_fifteen_i_repaired {n : ℕ}
    (hk1 : ∀ k : ℤ, (n : ℤ) ≠ k ^ 2) (hk2 : ∀ k : ℤ, (n : ℤ) ≠ 2 * k ^ 2)
    (hk4 : ∀ k : ℤ, (n : ℤ) ≠ 4 * k ^ 2) (hkl : ∀ k l : ℤ, (n : ℤ) ≠ k ^ 2 + 2 * l ^ 2) :
    (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
        deECount (n - j + 1) * cubicPartitionCount j) +
      cubicPartitionCount (n - 1) + cubicPartitionCount n ≡
      7 * (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
        deECount (n - j - 2) * cubicPartitionCount j) [MOD 8] := by
  have hn0 : n ≠ 0 := fun h0 ↦ hk1 0 (by simp [h0])
  have hn1 : n ≠ 1 := fun h1 ↦ hk1 1 (by simp [h1])
  have hdvd8 := eight_dvd_sum_regPartitionCount_mul_cubic hk1 hk2 hk4 hkl
  have hsplit : (∑ j ∈ Finset.range (n + 1), regPartitionCount 4 (n - j) * cubicPartitionCount j) =
      (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
        regPartitionCount 4 (n - j) * cubicPartitionCount j) +
      cubicPartitionCount (n - 1) + cubicPartitionCount n := by
    rw [show n + 1 = (n - 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    have hfilt : Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n - 1 + 1 + 1)) =
        Finset.range (n - 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, show n - 1 + 1 = n by omega, show n - (n - 1) = 1 by omega, Nat.sub_self,
      regPartitionCount_four_zero, regPartitionCount_four_one, one_mul, one_mul, add_assoc]
  have hsum : (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
      regPartitionCount 4 (n - j) * cubicPartitionCount j) =
      (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
        deECount (n - j + 1) * cubicPartitionCount j) +
      (∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
        deECount (n - j - 2) * cubicPartitionCount j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hrec := deECount_add_deECount_sub_three (n := n - j + 1) (by omega)
    rw [show n - j + 1 - 1 = n - j by omega, show n - j + 1 - 3 = n - j - 2 by omega] at hrec
    rw [← hrec, add_mul]
  rw [hsplit, hsum] at hdvd8
  obtain ⟨m, hm⟩ := hdvd8
  have hm' : ((∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
      deECount (n - j + 1) * cubicPartitionCount j : ℕ) : ℤ) +
    ((∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
      deECount (n - j - 2) * cubicPartitionCount j : ℕ) : ℤ) +
    (cubicPartitionCount (n - 1) : ℤ) + (cubicPartitionCount n : ℤ) = 8 * (m : ℤ) := by
    exact_mod_cast hm
  rw [Nat.modEq_iff_dvd]
  exact ⟨((∑ j ∈ Finset.filter (fun j ↦ j + 2 ≤ n) (Finset.range (n + 1)),
    deECount (n - j - 2) * cubicPartitionCount j : ℕ) : ℤ) - (m : ℤ),
    by norm_num [Nat.cast_sum] at hm' ⊢; linarith⟩

/-- **Repaired Theorem 15 (`\ref{t15}`) `(ii)`**: if `n` is not of the form `k^2`, `2 k^2`,
`4 k^2`, or `k^2 + 2 l^2` (`k, l ∈ ℤ`), then including the boundary term `a(n)` and with
coefficient `7 ≡ -1 (mod 8)`,
$$\sum_{j + 1 \le n} DE_{e1}(n - j + 1) a(j) + a(n) \equiv
  7 \sum_{j + 1 \le n} DE_{e1}(n - j) a(j) \pmod 8.$$ -/
theorem theorem_fifteen_ii_repaired {n : ℕ}
    (hk1 : ∀ k : ℤ, (n : ℤ) ≠ k ^ 2) (hk2 : ∀ k : ℤ, (n : ℤ) ≠ 2 * k ^ 2)
    (hk4 : ∀ k : ℤ, (n : ℤ) ≠ 4 * k ^ 2) (hkl : ∀ k l : ℤ, (n : ℤ) ≠ k ^ 2 + 2 * l ^ 2) :
    (∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
        deEkCount 1 (n - j + 1) * cubicPartitionCount j) + cubicPartitionCount n ≡
      7 * (∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
        deEkCount 1 (n - j) * cubicPartitionCount j) [MOD 8] := by
  have hn0 : n ≠ 0 := fun h0 ↦ hk1 0 (by simp [h0])
  have hdvd8 := eight_dvd_sum_regPartitionCount_mul_cubic hk1 hk2 hk4 hkl
  have hsplit : (∑ j ∈ Finset.range (n + 1), regPartitionCount 4 (n - j) * cubicPartitionCount j) =
      (∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
        regPartitionCount 4 (n - j) * cubicPartitionCount j) + cubicPartitionCount n := by
    rw [Finset.sum_range_succ]
    have hfilt : Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)) = Finset.range n := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, Nat.sub_self, regPartitionCount_four_zero, one_mul]
  have hsum : (∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
      regPartitionCount 4 (n - j) * cubicPartitionCount j) =
      (∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
        deEkCount 1 (n - j + 1) * cubicPartitionCount j) +
      (∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
        deEkCount 1 (n - j) * cubicPartitionCount j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hrec := deE1Count_succ_add_deE1Count (n := n - j) (by omega)
    rw [← hrec, add_mul]
  rw [hsplit, hsum] at hdvd8
  obtain ⟨m, hm⟩ := hdvd8
  have hm' : ((∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
      deEkCount 1 (n - j + 1) * cubicPartitionCount j : ℕ) : ℤ) +
    ((∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
      deEkCount 1 (n - j) * cubicPartitionCount j : ℕ) : ℤ) +
    (cubicPartitionCount n : ℤ) = 8 * (m : ℤ) := by
    exact_mod_cast hm
  rw [Nat.modEq_iff_dvd]
  exact ⟨((∑ j ∈ Finset.filter (fun j ↦ j + 1 ≤ n) (Finset.range (n + 1)),
    deEkCount 1 (n - j) * cubicPartitionCount j : ℕ) : ℤ) - (m : ℤ),
    by norm_num [Nat.cast_sum] at hm' ⊢; linarith⟩

end Papers.arxiv_2602_15454
