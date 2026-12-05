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

public import PaperLib.Combinatorics.Enumerative.FrobeniusPartition
public import PaperLib.NumberTheory.QSeries.BorweinCubicIdentities
public import PaperLib.NumberTheory.QSeries.JacobiThetaSquare
public import PaperLib.NumberTheory.QSeries.ThetaDissection

/-!
# Preliminaries for Generalized Frobenius Partitions Modulo Powers of $2$

This module formalizes Section 2 preliminaries of Manjil P. Saikia, *Generalized Frobenius
Partitions Modulo Powers of $2$* (`arXiv:2609.11813`, `frobenius.tex`), on top of the canonical
carriers in `PaperLib` (`PowerSeries.etaFactor`, `PowerSeries.invEtaFactor`,
`PowerSeries.ramanujanPhi`, `PowerSeries.ramanujanPsi`, `PowerSeries.thetaZ`,
`PowerSeries.borweinCubicA`, `Combinatorics.cphi`, `PowerSeries.CPhi`).

Canonical identities already established directly in `PaperLib` are used without re-wrapping:
* `eq:JTP-theta`: `PowerSeries.thetaZ_eq_tprod` (`JacobiThetaZ`).
* `eq:phi-product`: `PowerSeries.ramanujanPhi_eq_etaFactor_mul_invEtaFactor` and
  `PowerSeries.ramanujanPsi_eq_etaFactor_sq_mul_invEtaFactor` (`EtaQuotient.Dissection`).
* `eq:two-dissection`: `PowerSeries.invEtaFactor_pow_four_eq` (`EtaQuotient.Dissection`).
* `eq:cubic-dissection`: `PowerSeries.pentagonalSeries_cube_eq_borweinCubicA`
  (`BorweinCubicIdentities`).
* `lem:theta-square` (`eq:theta-square`): `PowerSeries.thetaZ_sq` and
  `PowerSeries.constantTermZ_thetaZ_sq_mul_laurentMulPow_two` (`JacobiThetaSquare`).

## Main declarations

* `Papers.arxiv_2609_11813.u3Op`: Atkin's $U_3$ operator $U_3 F(q) = \sum_{n \ge 0} a(3 n) q^n$
  together with `u3Op_mul_expand_three` and `u3Op_modEq`.
* `Papers.arxiv_2609_11813.ramanujanPsi_three_dissect_eta` (`eq:psi-3dissection`),
  `pentagonalSeries_cube_zmod_four`, `etaFactor_one_cube_zmod_four`,
  `coeff_pentagonalSeries_cube_modEq_ramanujanPsi` (`eq:f13-psi`).
* `Papers.arxiv_2609_11813.add_pow_two_pow_sub_dvd`, `add_pow_two_pow_of_two_pow_eq_zero`,
  `one_add_X_pow_two_pow_zmod`, `coeff_one_add_X_pow_two_pow_modEq` (`eq:bin2m`),
  `etaFactor_pow_two_pow_zmod`, `invEtaFactor_pow_two_pow_zmod`,
  `coeff_etaFactor_pow_two_pow_modEq`, `coeff_invEtaFactor_pow_two_pow_modEq` (`eq:fr2m`),
  `prefactor_eq_etaQuotient`, `etaQuotient_prefactor_zmod_four`, `prefactor_zmod_four`,
  `coeff_prefactor_modEq_one` (`eq:Eunit`).

## Source correspondence

* `frobenius.tex:294-297`: Atkin's $U_3$ operator (`u3Op`).
* `frobenius.tex:326-340` (`eq:psi-3dissection`, `eq:f13-psi`): `ramanujanPsi_three_dissect_eta`,
  `pentagonalSeries_cube_zmod_four`, `coeff_pentagonalSeries_cube_modEq_ramanujanPsi`.
* `frobenius.tex:343-354` (`lem:binomial`, `eq:bin2m`, `eq:fr2m`, `eq:Eunit`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11813

open PowerSeries QAnalogue Combinatorics _root_.PaperLib.PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Atkin's $U_3$ Operator -/

section AtkinU3

/-- Atkin's $U_3$ operator on formal power series:
$U_3\bigl(\sum_{n \ge 0} a(n) q^n\bigr) = \sum_{n \ge 0} a(3 n) q^n$ (`frobenius.tex:294-297`). -/
@[expose] noncomputable def u3Op {R : Type*} [Semiring R] (f : R⟦X⟧) : R⟦X⟧ :=
  dissect 3 0 f

lemma u3Op_def {R : Type*} [Semiring R] (f : R⟦X⟧) : u3Op f = dissect 3 0 f := rfl

@[simp] lemma coeff_u3Op {R : Type*} [Semiring R] (f : R⟦X⟧) (n : ℕ) :
    coeff n (u3Op f) = coeff (3 * n) f := by
  simp [u3Op_def]

@[simp] lemma u3Op_zero {R : Type*} [Semiring R] : u3Op (0 : R⟦X⟧) = 0 := by
  ext n; simp

@[simp] lemma u3Op_add {R : Type*} [Semiring R] (f g : R⟦X⟧) :
    u3Op (f + g) = u3Op f + u3Op g := by
  ext n; simp

@[simp] lemma u3Op_sub {R : Type*} [Ring R] (f g : R⟦X⟧) :
    u3Op (f - g) = u3Op f - u3Op g := by
  ext n; simp

lemma u3Op_nsmul {R : Type*} [Semiring R] (k : ℕ) (f : R⟦X⟧) :
    u3Op (k • f) = k • u3Op f := by
  ext n; simp

@[simp] lemma u3Op_C_mul {R : Type*} [CommRing R] (c : R) (f : R⟦X⟧) :
    u3Op (C c * f) = C c * u3Op f := by
  ext n; simp

lemma u3Op_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (f : R⟦X⟧) :
    u3Op (map φ f) = map φ (u3Op f) := by
  ext n; simp

private def mulThreeEmb : ℕ × ℕ ↪ ℕ × ℕ where
  toFun ab := (3 * ab.1, 3 * ab.2)
  inj' a b h := by
    simp only [Prod.mk.injEq] at h
    ext <;> omega

@[simp] private lemma mulThreeEmb_apply (ab : ℕ × ℕ) :
    mulThreeEmb ab = (3 * ab.1, 3 * ab.2) := rfl

/-- $U_3$ commutes with multiplication by a power series in $q^3$:
$U_3\bigl(f(q) g(q^3)\bigr) = (U_3 f)(q)\,g(q)$. -/
theorem u3Op_mul_expand_three {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    u3Op (f * expand 3 (NeZero.ne 3) g) = u3Op f * g := by
  ext n
  rw [coeff_u3Op, coeff_mul, coeff_mul]
  have hsum : (∑ x ∈ Finset.antidiagonal (3 * n),
      coeff x.1 f * coeff x.2 (expand 3 (NeZero.ne 3) g)) =
      ∑ x ∈ (Finset.antidiagonal n).map mulThreeEmb,
      coeff x.1 f * coeff x.2 (expand 3 (NeZero.ne 3) g) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨ab, hab, rfl⟩ := hx
      rw [Finset.mem_antidiagonal] at hab ⊢
      rw [mulThreeEmb_apply]
      omega
    · intro x hx hnx
      rw [Finset.mem_antidiagonal] at hx
      by_cases h3 : 3 ∣ x.2
      · exfalso; apply hnx; rw [Finset.mem_map]
        obtain ⟨b, hb⟩ := h3
        refine ⟨(x.1 / 3, b), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
        rw [mulThreeEmb_apply]
        exact Prod.ext (by omega) hb.symm
      · rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) g h3, mul_zero]
  rw [hsum, Finset.sum_map]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [mulThreeEmb_apply, coeff_u3Op, coeff_expand_mul]

/-- If $f$ and $g$ have congruent coefficients modulo $m$, then so do $U_3 f$ and $U_3 g$. -/
theorem u3Op_modEq {m : ℤ} {f g : ℤ⟦X⟧} (h : ∀ n, coeff n f ≡ coeff n g [ZMOD m])
    (n : ℕ) : coeff n (u3Op f) ≡ coeff n (u3Op g) [ZMOD m] := by
  simpa only [coeff_u3Op] using h (3 * n)

end AtkinU3

/-! ### Preliminary $q$-Series Identities (`eq:psi-3dissection`, `eq:f13-psi`) -/

section DissectionAndPsi

private lemma invOfUnit_expand_pentagonal_eq_invEtaFactor (R : Type*) [CommRing R] {m : ℕ}
    (hm : m ≠ 0) :
    invOfUnit (expand m hm (pentagonalSeries R)) 1 = invEtaFactor R m := by
  have hu : IsUnit (etaFactor R m) := isUnit_etaFactor R m
  refine hu.mul_left_cancel ?_
  rw [etaFactor_mul_invEtaFactor, etaFactor_eq_expand hm, mul_invOfUnit _ 1
    (by simp [constantCoeff_expand, constantCoeff_pentagonalSeries])]

/-- Standard $3$-dissection of $\psi(q)$ (`eq:psi-3dissection`):
$\psi(q) = \frac{f_6 f_9^2}{f_3 f_{18}} + q \frac{f_{18}^2}{f_9}$. -/
theorem ramanujanPsi_three_dissect_eta (R : Type*) [CommRing R] :
    ramanujanPsi R =
      etaFactor R 6 * etaFactor R 9 ^ 2 * invEtaFactor R 3 * invEtaFactor R 18 +
        X * etaFactor R 18 ^ 2 * invEtaFactor R 9 := by
  rw [ramanujanPsi_eq_invOfUnit_three_dissect,
    invOfUnit_expand_pentagonal_eq_invEtaFactor R (NeZero.ne 3),
    invOfUnit_expand_pentagonal_eq_invEtaFactor R (NeZero.ne 18),
    invOfUnit_expand_pentagonal_eq_invEtaFactor R (NeZero.ne 9),
    ← etaFactor_eq_expand (R := R) (NeZero.ne 6),
    ← etaFactor_eq_expand (R := R) (NeZero.ne 9),
    ← etaFactor_eq_expand (R := R) (NeZero.ne 18)]

private lemma tri_nat_inj {a b : ℕ} (h : a * (a + 1) / 2 = b * (b + 1) / 2) : a = b := by
  have h2 : a * (a + 1) = b * (b + 1) := by
    have ha : 2 ∣ a * (a + 1) := Nat.even_mul_succ_self a |>.two_dvd
    have hb : 2 ∣ b * (b + 1) := Nat.even_mul_succ_self b |>.two_dvd
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith

private lemma le_tri_nat (k : ℕ) : k ≤ k * (k + 1) / 2 := by
  rcases k with _ | k
  · simp
  · have h2 : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by nlinarith
    omega

/-- Congruence $f_1^3 \equiv \psi(q) \pmod{4}$ (`eq:f13-psi`) in `(ZMod 4)⟦X⟧`. -/
theorem pentagonalSeries_cube_zmod_four :
    pentagonalSeries (ZMod 4) ^ 3 = ramanujanPsi (ZMod 4) := by
  ext n
  rw [pentagonalSeries_cube_eq_sum]
  have h4 : ∀ r : ℕ, (-1 : ZMod 4) ^ r * ((2 * r + 1 : ℕ) : ZMod 4) = 1 := fun r ↦ by
    have hmod : ((-1 : ℤ) ^ r * ((2 * r + 1 : ℕ) : ℤ) : ℤ) ≡ (1 : ℤ) [ZMOD 4] := by
      rw [Int.modEq_iff_dvd]
      rcases Nat.even_or_odd r with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · refine ⟨-(j : ℤ), ?_⟩
        have he : (-1 : ℤ) ^ (j + j) = 1 := by
          rw [← two_mul, pow_mul, neg_one_sq, one_pow]
        rw [he]; push_cast; ring
      · refine ⟨(j : ℤ) + 1, ?_⟩
        have ho : (-1 : ℤ) ^ (2 * j + 1) = -1 := by
          rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
        rw [ho]; push_cast; ring
    have hz := (ZMod.intCast_eq_intCast_iff _ _ 4).mpr hmod
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] using hz
  by_cases h : ∃ k : ℕ, k * (k + 1) / 2 = n
  · obtain ⟨k, hk⟩ := h
    have hpsi : coeff n (ramanujanPsi (ZMod 4)) = 1 := hk ▸ coeff_ramanujanPsi_tri (R := ZMod 4) k
    rw [hpsi, Finset.sum_eq_single k]
    · split_ifs; exact h4 k
    · intro j _ hjk
      split_ifs with hj
      · exact False.elim (hjk (tri_nat_inj (hj.trans hk.symm)))
      · rfl
    · intro hmem
      exfalso; apply hmem
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (hk ▸ le_tri_nat k)
  · push Not at h
    rw [coeff_ramanujanPsi_eq_zero (R := ZMod 4) h]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hj
    · exact False.elim (h j hj)
    · rfl

/-- Congruence $f_1^3 \equiv \psi(q) \pmod{4}$ (`eq:f13-psi`) in terms of `etaFactor`. -/
theorem etaFactor_one_cube_zmod_four :
    etaFactor (ZMod 4) 1 ^ 3 = ramanujanPsi (ZMod 4) := by
  rw [etaFactor_one, pentagonalSeries_cube_zmod_four]

/-- Coefficientwise `Int.ModEq` form of `eq:f13-psi`:
$[q^n] f_1^3 \equiv [q^n] \psi(q) \pmod{4}$ for all $n \ge 0$. -/
theorem coeff_pentagonalSeries_cube_modEq_ramanujanPsi (n : ℕ) :
    coeff n (pentagonalSeries ℤ ^ 3) ≡ coeff n (ramanujanPsi ℤ) [ZMOD 4] := by
  have h := congrArg (coeff n) pentagonalSeries_cube_zmod_four
  rw [← map_pentagonalSeries (Int.castRingHom (ZMod 4)),
    ← map_ramanujanPsi (Int.castRingHom (ZMod 4)), ← map_pow, coeff_map, coeff_map] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ 4).mp h

end DissectionAndPsi

/-! ### Lemma `lem:binomial`: Formal Binomial and Eta-Quotient Congruences Modulo $2^m$ -/

section BinomialLemma

/-- Universal divisibility for `lem:binomial` (`eq:bin2m`) in any commutative ring $A$:
for $m \ge 1$ and $x, y \in A$, $2^m \mid (x + y)^{2^m} - (x^2 + y^2)^{2^{m - 1}}$. -/
theorem add_pow_two_pow_sub_dvd {A : Type*} [CommRing A] {m : ℕ} (hm : 1 ≤ m) (x y : A) :
    ((2 : A) ^ m) ∣ (x + y) ^ 2 ^ m - (x ^ 2 + y ^ 2) ^ 2 ^ (m - 1) := by
  have hm2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hdiff : (2 : A) ∣ (x + y) ^ 2 - (x ^ 2 + y ^ 2) :=
    ⟨x * y, by ring⟩
  simpa only [hm2, pow_mul, Nat.cast_ofNat] using
    pow_prime_pow_sub_dvd_of_dvd Nat.prime_two hm hdiff

/-- Congruence $(x + y)^{2^m} = (x^2 + y^2)^{2^{m - 1}}$ in any commutative ring where
$2^m = 0$. -/
theorem add_pow_two_pow_of_two_pow_eq_zero {A : Type*} [CommRing A] {m : ℕ} (hm : 1 ≤ m)
    (h2m : (2 : A) ^ m = 0) (x y : A) :
    (x + y) ^ 2 ^ m = (x ^ 2 + y ^ 2) ^ 2 ^ (m - 1) := by
  have hd := add_pow_two_pow_sub_dvd hm x y
  rw [h2m, zero_dvd_iff, sub_eq_zero] at hd
  exact hd

/-- Polynomial congruence $(1 + X)^{2^m} \equiv (1 + X^2)^{2^{m - 1}} \pmod{2^m}$ (`eq:bin2m`)
over `ZMod (2 ^ m)`. -/
theorem one_add_X_pow_two_pow_zmod {m : ℕ} (hm : 1 ≤ m) :
    (1 + Polynomial.X : Polynomial (ZMod (2 ^ m))) ^ 2 ^ m =
      (1 + Polynomial.X ^ 2) ^ 2 ^ (m - 1) := by
  have h2m : (2 : Polynomial (ZMod (2 ^ m))) ^ m = 0 := by
    rw [show (2 : Polynomial (ZMod (2 ^ m))) = Polynomial.C 2 from rfl, ← map_pow,
      show (2 : ZMod (2 ^ m)) ^ m = ((2 ^ m : ℕ) : ZMod (2 ^ m)) from by norm_cast,
      ZMod.natCast_self, map_zero]
  simpa only [one_pow] using add_pow_two_pow_of_two_pow_eq_zero hm h2m (1 : _) Polynomial.X

/-- Coefficientwise `Int.ModEq` form of `eq:bin2m`:
$[X^n](1 + X)^{2^m} \equiv [X^n](1 + X^2)^{2^{m - 1}} \pmod{2^m}$. -/
theorem coeff_one_add_X_pow_two_pow_modEq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ 2 ^ m).coeff n ≡
      ((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ 2 ^ (m - 1)).coeff n [ZMOD (2 : ℤ) ^ m] := by
  symm
  rw [Int.modEq_iff_dvd]
  obtain ⟨q, hq⟩ := add_pow_two_pow_sub_dvd hm (1 : Polynomial ℤ) Polynomial.X
  rw [one_pow] at hq
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff n) hq
  rw [Polynomial.coeff_sub,
    show (2 : Polynomial ℤ) ^ m = Polynomial.C ((2 : ℤ) ^ m) by
      rw [show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, ← map_pow],
    Polynomial.coeff_C_mul] at hcoeff
  exact ⟨q.coeff n, hcoeff⟩

/-- Euler-product congruence $f_r^{2^m} \equiv f_{2r}^{2^{m - 1}} \pmod{2^m}$ (`eq:fr2m`)
over `ZMod (2 ^ m)`. -/
theorem etaFactor_pow_two_pow_zmod {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    etaFactor (ZMod (2 ^ m)) r ^ 2 ^ m = etaFactor (ZMod (2 ^ m)) (2 * r) ^ 2 ^ (m - 1) := by
  rw [etaFactor_pow_prime_pow_zmod Nat.prime_two hm r, mul_comm r 2]

/-- Inverse Euler-product congruence $f_r^{-2^m} \equiv f_{2r}^{-2^{m - 1}} \pmod{2^m}$
over `ZMod (2 ^ m)`. -/
theorem invEtaFactor_pow_two_pow_zmod {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    invEtaFactor (ZMod (2 ^ m)) r ^ 2 ^ m =
      invEtaFactor (ZMod (2 ^ m)) (2 * r) ^ 2 ^ (m - 1) := by
  rw [invEtaFactor_pow_prime_pow_zmod Nat.prime_two hm r, mul_comm r 2]

/-- Coefficientwise `Int.ModEq` form of `eq:fr2m`:
$[q^n] f_r^{2^m} \equiv [q^n] f_{2r}^{2^{m - 1}} \pmod{2^m}$. -/
theorem coeff_etaFactor_pow_two_pow_modEq {m : ℕ} (hm : 1 ≤ m) (r n : ℕ) :
    coeff n (etaFactor ℤ r ^ 2 ^ m) ≡
      coeff n (etaFactor ℤ (2 * r) ^ 2 ^ (m - 1)) [ZMOD (2 : ℤ) ^ m] := by
  simpa only [mul_comm r 2, Nat.cast_ofNat] using
    coeff_etaFactor_pow_prime_pow_modEq Nat.prime_two hm r n

/-- Coefficientwise `Int.ModEq` form of the inverse of `eq:fr2m`:
$[q^n] f_r^{-2^m} \equiv [q^n] f_{2r}^{-2^{m - 1}} \pmod{2^m}$. -/
theorem coeff_invEtaFactor_pow_two_pow_modEq {m : ℕ} (hm : 1 ≤ m) (r n : ℕ) :
    coeff n (invEtaFactor ℤ r ^ 2 ^ m) ≡
      coeff n (invEtaFactor ℤ (2 * r) ^ 2 ^ (m - 1)) [ZMOD (2 : ℤ) ^ m] := by
  simpa only [mul_comm r 2, Nat.cast_ofNat] using
    coeff_invEtaFactor_pow_prime_pow_modEq Nat.prime_two hm r n

/-- Exact eta-quotient form of the prefactor (`eq:Eunit`):
$\frac{\varphi(q) f_2}{f_1^2} = \frac{f_2^6}{f_1^4 f_4^2}$. -/
theorem prefactor_eq_etaQuotient (R : Type*) [CommRing R] :
    ramanujanPhi R * etaFactor R 2 * invEtaFactor R 1 ^ 2 =
      etaFactor R 2 ^ 6 * invEtaFactor R 1 ^ 4 * invEtaFactor R 4 ^ 2 := by
  rw [ramanujanPhi_eq_etaFactor_mul_invEtaFactor]; ring

/-- Unit congruence $\frac{f_2^6}{f_1^4 f_4^2} \equiv 1 \pmod{4}$ (`eq:Eunit`) in `(ZMod 4)⟦X⟧`. -/
theorem etaQuotient_prefactor_zmod_four :
    etaFactor (ZMod 4) 2 ^ 6 * invEtaFactor (ZMod 4) 1 ^ 4 * invEtaFactor (ZMod 4) 4 ^ 2 = 1 := by
  have h1 : invEtaFactor (ZMod 4) 1 ^ 4 = invEtaFactor (ZMod 4) 2 ^ 2 := by
    simpa using invEtaFactor_pow_two_pow_zmod (m := 2) (by decide) 1
  have h4 : invEtaFactor (ZMod 4) 2 ^ 4 = invEtaFactor (ZMod 4) 4 ^ 2 := by
    simpa using invEtaFactor_pow_two_pow_zmod (m := 2) (by decide) 2
  rw [h1, ← h4]
  calc etaFactor (ZMod 4) 2 ^ 6 * invEtaFactor (ZMod 4) 2 ^ 2 * invEtaFactor (ZMod 4) 2 ^ 4
      = (etaFactor (ZMod 4) 2 * invEtaFactor (ZMod 4) 2) ^ 6 := by ring
    _ = 1 := by rw [etaFactor_mul_invEtaFactor, one_pow]

/-- Unit congruence $\frac{\varphi(q) f_2}{f_1^2} \equiv 1 \pmod{4}$ (`eq:Eunit`) in
`(ZMod 4)⟦X⟧`. -/
theorem prefactor_zmod_four :
    ramanujanPhi (ZMod 4) * etaFactor (ZMod 4) 2 * invEtaFactor (ZMod 4) 1 ^ 2 = 1 := by
  rw [prefactor_eq_etaQuotient, etaQuotient_prefactor_zmod_four]

/-- Coefficientwise `Int.ModEq` form of `eq:Eunit`:
$[q^n]\bigl(\frac{\varphi(q) f_2}{f_1^2}\bigr) \equiv [q^n] 1 \pmod{4}$. -/
theorem coeff_prefactor_modEq_one (n : ℕ) :
    coeff n (ramanujanPhi ℤ * etaFactor ℤ 2 * invEtaFactor ℤ 1 ^ 2) ≡
      coeff n (1 : ℤ⟦X⟧) [ZMOD 4] := by
  have h := congrArg (coeff n) prefactor_zmod_four
  rw [← map_ramanujanPhi (Int.castRingHom (ZMod 4)),
    ← map_etaFactor (Int.castRingHom (ZMod 4)),
    ← map_invEtaFactor (Int.castRingHom (ZMod 4)),
    ← map_pow, ← map_mul, ← map_mul, ← map_one (map (Int.castRingHom (ZMod 4))),
    coeff_map, coeff_map] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ 4).mp h

end BinomialLemma

end Papers.arxiv_2609_11813
