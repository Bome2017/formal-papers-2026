module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurab Bardhan, Nipen Saikia, "Analytic
   proofs of Andrews-Bachraoui identities related to two-color partitions with evens in one
   color", arXiv:2607.07079, https://arxiv.org/abs/2607.07079. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Prime
import Mathlib.Algebra.QuadraticAlgebra.Basic
import TauCeti.Algebra.QuadraticDiscriminant

/-!
# Preliminaries: Theta Products, Dissections, Lambert Series, and Quadratic Forms

Formal power series and analytic $q$-series preliminaries for `Papers/arxiv-2607.07079`:

1. **Ramanujan theta product and $2$-dissection identities**:
   formal power series and analytic `TauCeti.qPochhammerInf` bridges for $\varphi(q)$,
   $\varphi(-q)$, and $\psi(q)$, the $2$-dissections of $\varphi(q)$ and $\varphi(q)^2$, the
   $2$-dissections of $1 / f_1^2$ and $1 / f_1^4$ (denominator-free, `Ring.inverse`, field
   inverse, and analytic `TauCeti.qPochhammerInf` forms), and the binomial congruence
   $f_1^{2^t} \equiv f_2^{2^{t-1}} \pmod{2^t}$ for all $t \ge 1$.
2. **Formal Lambert series modulo $2$**:
   divisor-sum coefficients of `PowerSeries.lambertSeries` for $\sigma(n) = \sigma_1(n)$ and the
   mod-$2$ congruence equating the odd-index Lambert series with the full $\sigma(n)$ Lambert series
   in `(ZMod 2)⟦X⟧`.
3. **Two-square representation count $r_2(n)$**:
   `r2 n` as `#{(u, v) ∈ ℤ^2 | u^2 + v^2 = n}`, its generating function $\varphi(q)^2$, its
   Kronecker-symbol and mod-$4$ divisor-congruence formulas, and its Jacobi-symbol formula on
   $4n + 1$.
4. **Binary form $u^2 + 2v^2$ representation count $r_{1,2}(n)$**:
   `r12 n` as `#{(u, v) ∈ ℤ^2 | u^2 + 2v^2 = n}`, its generating function $\varphi(q)\varphi(q^2)$,
   its Kronecker-symbol and mod-$8$ divisor-congruence formulas via Euclidean factorization in
   $\mathbb{Z}[\sqrt{-2}]$, and its Jacobi-symbol formula on $4n + 1$.

## Main declarations

* Theta product and dissection bridges: `ramanujanPhi_neg_mul_expand_two`,
  `ramanujanPhi_neg_eq_mul_inverse`, `ramanujanPhi_neg_eq_mul_inv`,
  `tsum_pow_natAbs_sq_eq_qPochhammerInf_div`, `tsum_pow_tri_eq_qPochhammerInf_div`,
  `tsum_neg_pow_natAbs_sq_eq_qPochhammerInf_div`, `ramanujanPhi_two_dissection`,
  `ramanujanPhi_tsum_two_dissection`, `ramanujanPhi_sq_two_dissection`,
  `ramanujanPhi_tsum_sq_two_dissection`, `inv_f1_sq_dissection`, `inv_f1_sq_dissection_inverse`,
  `inv_f1_sq_dissection_field`, `qPochhammerInf_inv_sq_dissection`, `inv_f1_pow_four_dissection`,
  `inv_f1_pow_four_dissection_inverse`, `inv_f1_pow_four_dissection_field`,
  `qPochhammerInf_inv_pow_four_dissection`, `expand_two_eq_sq_zmod_two`,
  `exists_pentagonalSeries_sq_eq_expand_two_add_two_mul`, `pentagonalSeries_pow_two_pow_congr`,
  `pentagonalSeries_pow_two_pow_zmod`.
* Lambert series modulo $2$: `coeff_lambertSeries_sigma`, `oddLambert_eq_lambertSeries_odd`,
  `oddLambert_congr_sigma`, `oddLambert_invOneSubXPow_congr_sigma`.
* Two-square representation count: `r2`, `r2_eq_card_Icc`, `coeff_ramanujanPhi_sq_eq_r2`,
  `hasSum_r2_eq_ramanujanPhi_sq`, `tsum_r2_eq_ramanujanPhi_sq`, `divisorCongrCount`,
  `r2_eq_four_sum_kroneckerSym`, `r2_eq_four_sub_divisorCongrCount`, `r2_four_mul_add_one`.
* Form $u^2 + 2v^2$ representation count: `r12`, `r12_eq_card_Icc`,
  `coeff_ramanujanPhi_mul_expand_two_eq_r12`, `hasSum_r12_eq_ramanujanPhi_mul`,
  `tsum_r12_eq_ramanujanPhi_mul`, `r12_eq_two_sum_kroneckerSym`,
  `r12_eq_two_sum_divisorCongrCount`, `r12_four_mul_add_one`.

## Source correspondence

Section 2 of `2-color-ident.tex` (`arXiv:2607.07079`):
product representations `(2.1)`--`(2.3)` (`ramanujanPhi_neg_mul_expand_two`,
`tsum_pow_natAbs_sq_eq_qPochhammerInf_div`, `tsum_pow_tri_eq_qPochhammerInf_div`,
`tsum_neg_pow_natAbs_sq_eq_qPochhammerInf_div`), Lambert series mod $2$
(`coeff_lambertSeries_sigma`, `oddLambert_congr_sigma`), two-square formulas `(2.4)`--`(2.9)`
(Lemma 2.1: `hasSum_r2_eq_ramanujanPhi_sq`, `r2_eq_four_sum_kroneckerSym`,
`r2_eq_four_sub_divisorCongrCount`, `r2_four_mul_add_one`), $u^2 + 2v^2$ formulas `(2.10)`--`(2.13)`
(Lemma 2.2: `r12`, `r12_eq_card_Icc`, `r12_eq_two_sum_kroneckerSym`,
`r12_eq_two_sum_divisorCongrCount`, `r12_four_mul_add_one`), $2$-dissections `(2.14)`--`(2.16)`
(Lemmas 2.3--2.4: `ramanujanPhi_two_dissection`, `inv_f1_sq_dissection*`,
`inv_f1_pow_four_dissection*`, `qPochhammerInf_inv_*`), and binomial $2^t$-congruence `(2.17)`
(Lemma 2.5: `pentagonalSeries_pow_two_pow_congr`, `pentagonalSeries_pow_two_pow_zmod`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_07079

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Theta Product Identities, $2$-Dissections, and Binomial $2^t$-Congruences -/

section FormalThetaProducts

private lemma rescale_rescale_eq {R : Type*} [CommRing R] (a b : R) (f : R⟦X⟧) :
    rescale a (rescale b f) = rescale (a * b) f := by
  ext n; rw [coeff_rescale, coeff_rescale, coeff_rescale, mul_pow, ← mul_assoc, mul_comm (a ^ n)]
private lemma rescale_one_eq {R : Type*} [CommRing R] (f : R⟦X⟧) : rescale 1 f = f := by
  ext n; rw [coeff_rescale, one_pow, one_mul]
private lemma rescale_expand_eq {R : Type*} [CommRing R] (a : R) {m : ℕ} (hm : m ≠ 0)
    (f : R⟦X⟧) : rescale a (expand m hm f) = expand m hm (rescale (a ^ m) f) := by
  ext n; rw [coeff_rescale, coeff_expand, coeff_expand, coeff_rescale]; split_ifs with h
  · obtain ⟨k, rfl⟩ := h; rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm), pow_mul]
  · rw [mul_zero]
private lemma expand_expand_eq {R : Type*} [CommRing R] {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : a * b = c) (f : R⟦X⟧) :
    expand a ha (expand b hb f) = expand c hc f := by subst hab; exact (expand_mul a ha b hb f).symm
private lemma map_pentagonalSeries_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]; by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal, map_intCast]
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]
private lemma eq_mul_inverse_of_mul_eq {A : Type*} [CommRing A] {a u b : A} (hu : IsUnit u)
    (h : a * u = b) : a = b * Ring.inverse u := by
  rw [← h, mul_assoc, Ring.mul_inverse_cancel u hu, mul_one]
private lemma inverse_eq_mul_inverse_of_mul_eq {A : Type*} [CommRing A] {u v b : A}
    (hu : IsUnit u) (hv : IsUnit v) (h : u * b = v) : Ring.inverse u = b * Ring.inverse v :=
  eq_mul_inverse_of_mul_eq hv (by rw [← h, ← mul_assoc, Ring.inverse_mul_cancel u hu, one_mul])
private lemma ring_inverse_eq_inv {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : constantCoeff φ ≠ 0) : Ring.inverse φ = φ⁻¹ :=
  (PowerSeries.eq_inv_iff_mul_eq_one hφ).mpr
    (Ring.inverse_mul_cancel φ (isUnit_iff_constantCoeff.mpr (Ne.isUnit hφ)))
private lemma constantCoeff_expand_pow_ne_zero (K : Type*) [Field K] {m : ℕ}
    (hm : m ≠ 0) (k : ℕ) : constantCoeff (expand m hm (pentagonalSeries K) ^ k) ≠ 0 := by
  rw [map_pow, constantCoeff_expand, constantCoeff_pentagonalSeries, one_pow]; exact one_ne_zero

/-- Formal product identity $\varphi(-X) (X^2; X^2)_\infty = (X; X)_\infty^2$ in `R⟦X⟧`. -/
theorem ramanujanPhi_neg_mul_expand_two (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R ^ 2 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  rw [rescale_neg_one_ramanujanPhi_eq_tprod (R := R), mul_assoc, ← sq, ← mul_pow,
    tprod_one_sub_odd_mul_expand_two (R := R)]

/-- `Ring.inverse` form of $\varphi(-X) = (X; X)_\infty^2 / (X^2; X^2)_\infty$ in `R⟦X⟧`. -/
theorem ramanujanPhi_neg_eq_mul_inverse (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPhi R) =
      pentagonalSeries R ^ 2 * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) :=
  eq_mul_inverse_of_mul_eq (isUnit_expand_pentagonalSeries R (NeZero.ne 2))
    (ramanujanPhi_neg_mul_expand_two R)

/-- Field inverse form of $\varphi(-X) = (X; X)_\infty^2 / (X^2; X^2)_\infty$ in `K⟦X⟧`. -/
theorem ramanujanPhi_neg_eq_mul_inv (K : Type*) [Field K] :
    rescale (-1) (ramanujanPhi K) =
      pentagonalSeries K ^ 2 * (expand 2 (NeZero.ne 2) (pentagonalSeries K))⁻¹ := by
  have h := constantCoeff_expand_pow_ne_zero K (NeZero.ne 2) 1; rw [pow_one] at h
  exact (PowerSeries.eq_mul_inv_iff_mul_eq h).mpr (ramanujanPhi_neg_mul_expand_two K)

/-- Formal $2$-dissection $\varphi(X) = \varphi(X^4) + 2 X \psi(X^8)$ in `R⟦X⟧`. -/
theorem ramanujanPhi_two_dissection (R : Type*) [CommRing R] :
    ramanujanPhi R =
      expand 4 (NeZero.ne 4) (ramanujanPhi R) +
        2 * X * expand 8 (NeZero.ne 8) (ramanujanPsi R) := by
  nth_rw 1 [ramanujanPhi_eq_expand_four_add (R := R)]; rw [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

/-- Formal $2$-dissection of $\varphi(X)^2$:
$\varphi(X)^2 = \varphi(X^2)^2 + 4 X \psi(X^4)^2$ in `R⟦X⟧`. -/
theorem ramanujanPhi_sq_two_dissection (R : Type*) [CommRing R] :
    ramanujanPhi R ^ 2 =
      expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 +
        4 * X * expand 4 (NeZero.ne 4) (ramanujanPsi R) ^ 2 := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  set Φ := ramanujanPhi R; set Ψ := ramanujanPsi R
  set E2 := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  have hneg : rescale (-1) Φ = expand 4 (NeZero.ne 4) Φ - 2 * X * expand 8 (NeZero.ne 8) Ψ := by
    have h1 := congrArg (rescale (-1)) (ramanujanPhi_two_dissection R)
    rw [map_add, map_mul, map_mul, map_ofNat, rescale_X, map_neg, map_one,
      rescale_expand_eq (-1) (NeZero.ne 4), rescale_expand_eq (-1) (NeZero.ne 8),
      show (-1 : R) ^ 4 = 1 by norm_num, show (-1 : R) ^ 8 = 1 by norm_num,
      rescale_one_eq, rescale_one_eq] at h1
    rw [h1]; ring
  have hprod : Φ * rescale (-1) Φ = expand 2 (NeZero.ne 2) (rescale (-1) Φ) ^ 2 := by
    refine ((isUnit_expand_pentagonalSeries R (NeZero.ne 4)).pow 2).mul_right_cancel ?_
    calc Φ * rescale (-1) Φ * E4 ^ 2
        = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
            (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) * E4) ^ 2 * E2 ^ 2 := by
          dsimp only [Φ]; nth_rw 1 [ramanujanPhi_eq_tprod (R := R)]
          rw [rescale_neg_one_ramanujanPhi_eq_tprod (R := R)]; ring
      _ = E2 ^ 4 := by
          rw [tprod_one_add_odd_mul_tprod_one_sub_odd (R := R)]
          dsimp only [E2, E4]; rw [tprod_one_sub_four_add_two_mul_expand_four (R := R)]; ring
      _ = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) * E4) ^ 4 := by
          dsimp only [E2, E4]; rw [tprod_one_sub_four_add_two_mul_expand_four (R := R)]
      _ = expand 2 (NeZero.ne 2) (rescale (-1) Φ) ^ 2 * E4 ^ 2 := by
          dsimp only [Φ, E4]
          rw [expand_two_rescale_neg_one_ramanujanPhi_eq_tprod (R := R)]; ring
  have hexp_eq : expand 2 (NeZero.ne 2) (rescale (-1) Φ ^ 2) =
      expand 2 (NeZero.ne 2)
        (expand 2 (NeZero.ne 2) Φ ^ 2 - 4 * X * expand 4 (NeZero.ne 4) Ψ ^ 2) := by
    rw [map_pow, ← hprod, hneg]
    nth_rw 1 [show Φ = expand 4 (NeZero.ne 4) Φ + 2 * X * expand 8 (NeZero.ne 8) Ψ from
      ramanujanPhi_two_dissection R]
    rw [show (expand 4 (NeZero.ne 4) Φ + 2 * X * expand 8 (NeZero.ne 8) Ψ) *
        (expand 4 (NeZero.ne 4) Φ - 2 * X * expand 8 (NeZero.ne 8) Ψ) =
      expand 4 (NeZero.ne 4) Φ ^ 2 - 4 * X ^ 2 * expand 8 (NeZero.ne 8) Ψ ^ 2 by ring,
      (expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl Φ).symm,
      (expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl Ψ).symm,
      (expand_X 2 (NeZero.ne 2)).symm]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
  have hres := congrArg (rescale (-1)) (show rescale (-1) Φ ^ 2 =
      expand 2 (NeZero.ne 2) Φ ^ 2 - 4 * X * expand 4 (NeZero.ne 4) Ψ ^ 2 by
    simpa only [dissect_expand_zero] using congrArg (dissect 2 0) hexp_eq)
  rw [map_pow, rescale_rescale_eq, show (-1 : R) * -1 = 1 by norm_num, rescale_one_eq,
    map_sub, map_pow, rescale_expand_eq (-1) (NeZero.ne 2), show (-1 : R) ^ 2 = 1 by norm_num,
    rescale_one_eq, map_mul, map_mul, map_ofNat, rescale_X, map_neg, map_one, map_pow,
    rescale_expand_eq (-1) (NeZero.ne 4), show (-1 : R) ^ 4 = 1 by norm_num,
    rescale_one_eq] at hres
  rw [hres]; ring

private lemma constantCoeff_expand_mul_pow_ne_zero (K : Type*) [Field K] {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (j k : ℕ) :
    constantCoeff (expand a ha (pentagonalSeries K) ^ j *
      expand b hb (pentagonalSeries K) ^ k) ≠ 0 := by
  rw [map_mul]; exact mul_ne_zero (constantCoeff_expand_pow_ne_zero K ha j)
    (constantCoeff_expand_pow_ne_zero K hb k)

/-- Denominator-free $2$-dissection of $1 / f_1^2$:
$f_2^5 f_8 f_{16}^2 = f_1^2 (f_8^6 + 2 X f_4^2 f_{16}^4)$ in `R⟦X⟧`. -/
theorem inv_f1_sq_dissection (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) *
        expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2 =
      pentagonalSeries R ^ 2 *
        (expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 6 +
          2 * X * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 4) := by
  set f1 := pentagonalSeries R; set f2 := expand 2 (NeZero.ne 2) f1
  set f4 := expand 4 (NeZero.ne 4) f1; set f8 := expand 8 (NeZero.ne 8) f1
  set f16 := expand 16 (NeZero.ne 16) f1
  have hphi1 : ramanujanPhi R * f1 ^ 2 * f4 ^ 2 = f2 ^ 5 :=
    ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)
  have hphi4 : expand 4 (NeZero.ne 4) (ramanujanPhi R) * f4 ^ 2 * f16 ^ 2 = f8 ^ 5 := by
    have h := congrArg (expand 4 (NeZero.ne 4)) hphi1
    rw [map_mul, map_mul, map_pow, map_pow, map_pow,
      expand_expand_eq (NeZero.ne 4) (NeZero.ne 4) (NeZero.ne 16) rfl f1,
      expand_expand_eq (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl f1] at h; exact h
  have hpsi8 : f8 * expand 8 (NeZero.ne 8) (ramanujanPsi R) = f16 ^ 2 := by
    have h := congrArg (expand 8 (NeZero.ne 8)) (pentagonalSeries_mul_ramanujanPsi (R := R))
    rw [map_mul, map_pow, expand_expand_eq (NeZero.ne 8) (NeZero.ne 2) (NeZero.ne 16) rfl f1] at h
    exact h
  calc f2 ^ 5 * f8 * f16 ^ 2
      = ramanujanPhi R * (f1 ^ 2 * f4 ^ 2 * f8 * f16 ^ 2) := by rw [← hphi1]; ring
    _ = (expand 4 (NeZero.ne 4) (ramanujanPhi R) +
          2 * X * expand 8 (NeZero.ne 8) (ramanujanPsi R)) *
          (f1 ^ 2 * f4 ^ 2 * f8 * f16 ^ 2) := by rw [← ramanujanPhi_two_dissection R]
    _ = f1 ^ 2 * ((expand 4 (NeZero.ne 4) (ramanujanPhi R) * f4 ^ 2 * f16 ^ 2) * f8 +
          2 * X * f4 ^ 2 * (f8 * expand 8 (NeZero.ne 8) (ramanujanPsi R)) * f16 ^ 2) := by ring
    _ = f1 ^ 2 * (f8 ^ 6 + 2 * X * f4 ^ 2 * f16 ^ 4) := by rw [hphi4, hpsi8]; ring

/-- `Ring.inverse` $2$-dissection of $1 / f_1^2$ in `R⟦X⟧`. -/
theorem inv_f1_sq_dissection_inverse (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R ^ 2) =
      expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 5 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) +
        2 * X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries R) ^ 2) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 5 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R)) := by
  set f1 := pentagonalSeries R; set f2 := expand 2 (NeZero.ne 2) f1
  set f8 := expand 8 (NeZero.ne 8) f1; set f16 := expand 16 (NeZero.ne 16) f1
  have u2 := isUnit_expand_pentagonalSeries R (NeZero.ne 2)
  have u8 := isUnit_expand_pentagonalSeries R (NeZero.ne 8)
  have u16 := isUnit_expand_pentagonalSeries R (NeZero.ne 16)
  have uP := ((u2.pow 5).mul u8).mul (u16.pow 2)
  rw [inverse_eq_mul_inverse_of_mul_eq ((isUnit_pentagonalSeries R).pow 2) uP
      (inv_f1_sq_dissection R).symm,
    inverse_eq_mul_inverse_of_mul_eq ((u2.pow 5).mul (u16.pow 2)) uP (b := f8) (by ring),
    inverse_eq_mul_inverse_of_mul_eq ((u2.pow 5).mul u8) uP (b := f16 ^ 2) (by ring)]; ring

/-- Field $2$-dissection of $1 / f_1^2$ in `K⟦X⟧`. -/
theorem inv_f1_sq_dissection_field (K : Type*) [Field K] :
    (pentagonalSeries K ^ 2)⁻¹ =
      expand 8 (NeZero.ne 8) (pentagonalSeries K) ^ 5 *
          (expand 2 (NeZero.ne 2) (pentagonalSeries K) ^ 5 *
            expand 16 (NeZero.ne 16) (pentagonalSeries K) ^ 2)⁻¹ +
        2 * X * (expand 4 (NeZero.ne 4) (pentagonalSeries K) ^ 2 *
            expand 16 (NeZero.ne 16) (pentagonalSeries K) ^ 2) *
          (expand 2 (NeZero.ne 2) (pentagonalSeries K) ^ 5 *
            expand 8 (NeZero.ne 8) (pentagonalSeries K))⁻¹ := by
  have hinv := inv_f1_sq_dissection_inverse K
  have h28 : constantCoeff (expand 2 (NeZero.ne 2) (pentagonalSeries K) ^ 5 *
      expand 8 (NeZero.ne 8) (pentagonalSeries K)) ≠ 0 := by
    have h := constantCoeff_expand_mul_pow_ne_zero K (NeZero.ne 2) (NeZero.ne 8) 5 1
    rwa [pow_one] at h
  rw [ring_inverse_eq_inv <| by rw [map_pow, constantCoeff_pentagonalSeries]; norm_num,
    ring_inverse_eq_inv (constantCoeff_expand_mul_pow_ne_zero K (NeZero.ne 2) (NeZero.ne 16) 5 2),
    ring_inverse_eq_inv h28] at hinv
  exact hinv

/-- Denominator-free $2$-dissection of $1 / f_1^4$:
$f_2^{14} f_8^4 = f_1^4 (f_4^{14} + 4 X f_2^4 f_4^2 f_8^8)$ in `R⟦X⟧`. -/
theorem inv_f1_pow_four_dissection (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 14 *
        expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4 =
      pentagonalSeries R ^ 4 *
        (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 14 +
          4 * X * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 8) := by
  set f1 := pentagonalSeries R; set f2 := expand 2 (NeZero.ne 2) f1
  set f4 := expand 4 (NeZero.ne 4) f1; set f8 := expand 8 (NeZero.ne 8) f1
  have hphi1 : ramanujanPhi R * f1 ^ 2 * f4 ^ 2 = f2 ^ 5 :=
    ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := R)
  have hphi2 : expand 2 (NeZero.ne 2) (ramanujanPhi R) * f2 ^ 2 * f8 ^ 2 = f4 ^ 5 := by
    have h := congrArg (expand 2 (NeZero.ne 2)) hphi1
    rw [map_mul, map_mul, map_pow, map_pow, map_pow,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 4) (NeZero.ne 8) rfl f1,
      expand_expand_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl f1] at h; exact h
  have hpsi4 : f4 * expand 4 (NeZero.ne 4) (ramanujanPsi R) = f8 ^ 2 := by
    have h := congrArg (expand 4 (NeZero.ne 4)) (pentagonalSeries_mul_ramanujanPsi (R := R))
    rw [map_mul, map_pow, expand_expand_eq (NeZero.ne 4) (NeZero.ne 2) (NeZero.ne 8) rfl f1] at h
    exact h
  calc f2 ^ 14 * f8 ^ 4
      = (f2 ^ 5) ^ 2 * (f2 ^ 4 * f8 ^ 4) := by ring
    _ = ramanujanPhi R ^ 2 * (f1 ^ 4 * f2 ^ 4 * f4 ^ 4 * f8 ^ 4) := by rw [← hphi1]; ring
    _ = (expand 2 (NeZero.ne 2) (ramanujanPhi R) ^ 2 +
          4 * X * expand 4 (NeZero.ne 4) (ramanujanPsi R) ^ 2) *
          (f1 ^ 4 * f2 ^ 4 * f4 ^ 4 * f8 ^ 4) := by rw [← ramanujanPhi_sq_two_dissection R]
    _ = f1 ^ 4 * ((expand 2 (NeZero.ne 2) (ramanujanPhi R) * f2 ^ 2 * f8 ^ 2) ^ 2 * f4 ^ 4 +
          4 * X * f2 ^ 4 * f4 ^ 2 *
            (f4 * expand 4 (NeZero.ne 4) (ramanujanPsi R)) ^ 2 * f8 ^ 4) := by ring
    _ = f1 ^ 4 * (f4 ^ 14 + 4 * X * f2 ^ 4 * f4 ^ 2 * f8 ^ 8) := by rw [hphi2, hpsi4]; ring

/-- `Ring.inverse` $2$-dissection of $1 / f_1^4$ in `R⟦X⟧`. -/
theorem inv_f1_pow_four_dissection_inverse (R : Type*) [CommRing R] :
    Ring.inverse (pentagonalSeries R ^ 4) =
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 14 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 14 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4) +
        4 * X * (expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries R) ^ 4) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 10) := by
  set f1 := pentagonalSeries R; set f2 := expand 2 (NeZero.ne 2) f1
  set f8 := expand 8 (NeZero.ne 8) f1
  have u2 := isUnit_expand_pentagonalSeries R (NeZero.ne 2)
  have uA := (u2.pow 14).mul ((isUnit_expand_pentagonalSeries R (NeZero.ne 8)).pow 4)
  rw [inverse_eq_mul_inverse_of_mul_eq ((isUnit_pentagonalSeries R).pow 4) uA
      (inv_f1_pow_four_dissection R).symm,
    inverse_eq_mul_inverse_of_mul_eq (u2.pow 10) uA (b := f2 ^ 4 * f8 ^ 4) (by ring)]; ring

/-- Field $2$-dissection of $1 / f_1^4$ in `K⟦X⟧`. -/
theorem inv_f1_pow_four_dissection_field (K : Type*) [Field K] :
    (pentagonalSeries K ^ 4)⁻¹ =
      expand 4 (NeZero.ne 4) (pentagonalSeries K) ^ 14 *
          (expand 2 (NeZero.ne 2) (pentagonalSeries K) ^ 14 *
            expand 8 (NeZero.ne 8) (pentagonalSeries K) ^ 4)⁻¹ +
        4 * X * (expand 4 (NeZero.ne 4) (pentagonalSeries K) ^ 2 *
            expand 8 (NeZero.ne 8) (pentagonalSeries K) ^ 4) *
          (expand 2 (NeZero.ne 2) (pentagonalSeries K) ^ 10)⁻¹ := by
  have hinv := inv_f1_pow_four_dissection_inverse K
  rw [ring_inverse_eq_inv <| by rw [map_pow, constantCoeff_pentagonalSeries]; norm_num,
    ring_inverse_eq_inv (constantCoeff_expand_mul_pow_ne_zero K (NeZero.ne 2) (NeZero.ne 8) 14 4),
    ring_inverse_eq_inv (constantCoeff_expand_pow_ne_zero K (NeZero.ne 2) 10)] at hinv
  exact hinv

/-- Frobenius identity in `(ZMod 2)⟦X⟧`: `expand 2 _ f = f ^ 2`. -/
theorem expand_two_eq_sq_zmod_two (f : (ZMod 2)⟦X⟧) : expand 2 (NeZero.ne 2) f = f ^ 2 := by
  simpa using FiniteField.PowerSeries.expand_card f

/-- Mod-$2$ square congruence `pentagonalSeries ℤ ^ 2 = expand 2 _ (pentagonalSeries ℤ) + 2 • A`.
-/
theorem exists_pentagonalSeries_sq_eq_expand_two_add_two_mul :
    ∃ A : ℤ⟦X⟧,
      pentagonalSeries ℤ ^ 2 = expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) + (2 : ℤ) • A := by
  set P := pentagonalSeries ℤ; set E2 := expand 2 (NeZero.ne 2) P
  have hdvd : ∀ n : ℕ, ((2 : ℕ) : ℤ) ∣ coeff n (P ^ 2 - E2) := fun n ↦ by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod 2)) (coeff n (P ^ 2 - E2)) = 0
    rw [← coeff_map, map_sub, map_pow, map_expand, map_pentagonalSeries_eq,
      expand_two_eq_sq_zmod_two, sub_self, map_zero]
  refine ⟨mk fun n ↦ coeff n (P ^ 2 - E2) / 2, ?_⟩
  ext n; simpa [zsmul_eq_mul, add_sub_cancel] using
    congrArg (coeff n E2 + ·) (Int.mul_ediv_cancel' (hdvd n)).symm

/-- Binomial $2^t$-congruence in `ℤ⟦X⟧` for `1 ≤ t`. -/
theorem pentagonalSeries_pow_two_pow_congr {t : ℕ} (ht : 1 ≤ t) :
    ∃ Q : ℤ⟦X⟧,
      pentagonalSeries ℤ ^ (2 ^ t) -
          expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ (2 ^ (t - 1)) =
        (2 ^ t : ℤ) • Q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; clear ht
  induction k with
  | zero => simpa [sub_eq_iff_eq_add'] using exists_pentagonalSeries_sq_eq_expand_two_add_two_mul
  | succ k ih =>
    obtain ⟨Q, hQ⟩ := ih; set P := pentagonalSeries ℤ; set E2 := expand 2 (NeZero.ne 2) P
    have hP : P ^ (2 ^ (k + 1)) = E2 ^ (2 ^ k) + (2 ^ (k + 1) : ℤ) • Q := by
      rw [show k + 1 - 1 = k by omega] at hQ; exact sub_eq_iff_eq_add'.mp hQ
    refine ⟨E2 ^ (2 ^ k) * Q + (2 ^ k : ℤ) • Q ^ 2, ?_⟩
    rw [show k + 1 + 1 - 1 = k + 1 by omega, show 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 by ring,
      pow_mul P (2 ^ (k + 1)) 2, hP, show 2 ^ (k + 1) = 2 ^ k * 2 by ring, pow_mul E2 (2 ^ k) 2]
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat]; ring

/-- Mod-$2^t$ equality `f_1^(2^t) = f_2^(2^(t - 1))` in `(ZMod (2 ^ t))⟦X⟧` for `1 ≤ t`. -/
theorem pentagonalSeries_pow_two_pow_zmod {t : ℕ} (ht : 1 ≤ t) :
    pentagonalSeries (ZMod (2 ^ t)) ^ (2 ^ t) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod (2 ^ t))) ^ (2 ^ (t - 1)) := by
  obtain ⟨Q, hQ⟩ := pentagonalSeries_pow_two_pow_congr ht; rw [zsmul_eq_mul] at hQ
  have hmap := congrArg (PowerSeries.map (Int.castRingHom (ZMod (2 ^ t)))) hQ
  rw [map_sub, map_pow, map_pow, map_expand, map_pentagonalSeries_eq, map_mul] at hmap
  have h2t : (2 : ZMod (2 ^ t)) ^ t = 0 := by
    rw [show (2 : ZMod (2 ^ t)) = ((2 : ℕ) : ZMod (2 ^ t)) from rfl,
      ← Nat.cast_pow, ZMod.natCast_self]
  rw [show PowerSeries.map (Int.castRingHom (ZMod (2 ^ t))) ((2 ^ t : ℤ) : ℤ⟦X⟧) = 0 by
    rw [show ((2 ^ t : ℤ) : ℤ⟦X⟧) = C (2 ^ t : ℤ) by simp, PowerSeries.map_C,
      map_pow, map_ofNat, h2t, map_zero], zero_mul, sub_eq_zero] at hmap
  exact hmap

end FormalThetaProducts

section AnalyticThetaProducts

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

omit [CompleteSpace 𝕜] in
private lemma qPochhammerInf_pow_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    TauCeti.qPochhammerInf (q ^ m) (q ^ m) ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (norm_pow_lt_one hq hm) (norm_pow_lt_one hq hm)

/-- Denominator-free analytic product identity for $\varphi(q)$ on $\lVert q \rVert < 1$. -/
theorem tsum_pow_natAbs_sq_mul_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℤ, q ^ m.natAbs ^ 2) *
        TauCeti.qPochhammerInf q q ^ 2 *
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2 =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 := by
  have hf1 : TauCeti.qPochhammerInf q q ≠ 0 := by simpa using qPochhammerInf_pow_ne_zero hq one_pos
  have hf2 := qPochhammerInf_pow_ne_zero hq two_pos
  have hf4 := qPochhammerInf_pow_ne_zero hq (by decide : 0 < 4)
  have hn1 : TauCeti.qPochhammerInf (-q) q =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q q :=
    eq_div_of_mul_eq hf1 (by rw [mul_comm]; exact (QSeries.qPochhammerInf_sq_eq_mul_neg hq).symm)
  have hn2 : TauCeti.qPochhammerInf (-q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    have h := (QSeries.qPochhammerInf_sq_eq_mul_neg (norm_pow_lt_one hq two_pos)).symm
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h
    exact eq_div_of_mul_eq hf2 (by rw [mul_comm]; exact h)
  rw [QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf hq,
    QSeries.qPochhammerInf_neg_odd_eq_div hq, hn1, hn2]
  field_simp [hf1, hf2, hf4]

/-- Analytic product identity $\varphi(q) = \frac{f_2^5}{f_1^2 f_4^2}$ on $\lVert q \rVert < 1$. -/
theorem tsum_pow_natAbs_sq_eq_qPochhammerInf_div {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℤ, q ^ m.natAbs ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 /
        (TauCeti.qPochhammerInf q q ^ 2 * TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2) :=
  eq_div_of_mul_eq (mul_ne_zero
    (pow_ne_zero 2 (by simpa using qPochhammerInf_pow_ne_zero hq one_pos))
    (pow_ne_zero 2 (qPochhammerInf_pow_ne_zero hq (by decide : 0 < 4))))
    (by rw [← mul_assoc]; exact tsum_pow_natAbs_sq_mul_qPochhammerInf hq)

/-- Denominator-free analytic product identity for $\psi(q)$ on $\lVert q \rVert < 1$. -/
theorem qPochhammerInf_mul_tsum_pow_tri {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q * (∑' n : ℕ, q ^ (n * (n + 1) / 2)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 := by
  rw [QSeries.tsum_pow_tri_eq_qPochhammerInf hq, ← mul_assoc,
    ← QSeries.qPochhammerInf_sq_eq_mul_neg hq, ← sq]

/-- Analytic product identity $\psi(q) = \frac{f_2^2}{f_1}$ on $\lVert q \rVert < 1$. -/
theorem tsum_pow_tri_eq_qPochhammerInf_div {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (n * (n + 1) / 2)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / TauCeti.qPochhammerInf q q :=
  eq_div_of_mul_eq (by simpa using qPochhammerInf_pow_ne_zero hq one_pos)
    (by rw [mul_comm]; exact qPochhammerInf_mul_tsum_pow_tri hq)

/-- Denominator-free analytic product identity for $\varphi(-q)$ on $\lVert q \rVert < 1$. -/
theorem tsum_neg_pow_natAbs_sq_mul_qPochhammerInf {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℤ, (-q) ^ m.natAbs ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      TauCeti.qPochhammerInf q q ^ 2 := by
  have h := QSeries.tsum_pow_natAbs_sq_eq_qPochhammerInf (by rwa [norm_neg] : ‖-q‖ < 1)
  rw [neg_neg, neg_sq] at h; rw [h]
  rw [show TauCeti.qPochhammerInf q (q ^ 2) ^ 2 * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) =
      (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) ^ 2 by ring,
    QSeries.qPochhammerInf_odd_mul_even hq]

/-- Analytic product identity $\varphi(-q) = \frac{f_1^2}{f_2}$ on $\lVert q \rVert < 1$. -/
theorem tsum_neg_pow_natAbs_sq_eq_qPochhammerInf_div {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℤ, (-q) ^ m.natAbs ^ 2) =
      TauCeti.qPochhammerInf q q ^ 2 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  eq_div_of_mul_eq (qPochhammerInf_pow_ne_zero hq two_pos)
    (tsum_neg_pow_natAbs_sq_mul_qPochhammerInf hq)

private def HasEvalSum (q : 𝕜) (f : ℤ⟦X⟧) (s : 𝕜) : Prop :=
  Summable (fun n : ℕ ↦ ‖((coeff n f : ℤ) : 𝕜) * q ^ n‖) ∧
    (∑' n : ℕ, ((coeff n f : ℤ) : 𝕜) * q ^ n) = s
omit [CompleteSpace 𝕜] in
private lemma hasEvalSum_of_bdd {f : ℤ⟦X⟧} {C : ℝ}
    (hC : ∀ n : ℕ, ‖((coeff n f : ℤ) : 𝕜)‖ ≤ C) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalSum q f (∑' n : ℕ, ((coeff n f : ℤ) : 𝕜) * q ^ n) := by
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (max C 0)), rfl⟩
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0)) (pow_nonneg (norm_nonneg q) n)
private lemma hasEvalSum_add {q : 𝕜} {f g : ℤ⟦X⟧} {a b : 𝕜}
    (hf : HasEvalSum q f a) (hg : HasEvalSum q g b) : HasEvalSum q (f + g) (a + b) := by
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hf.1.add hg.1), ?_⟩
  · rw [map_add, Int.cast_add, add_mul]; exact norm_add_le _ _
  · rw [← hf.2, ← hg.2, ← hf.1.of_norm.tsum_add hg.1.of_norm]
    exact tsum_congr fun n ↦ by rw [map_add, Int.cast_add, add_mul]
private lemma hasEvalSum_mul {q : 𝕜} {f g : ℤ⟦X⟧} {a b : 𝕜}
    (hf : HasEvalSum q f a) (hg : HasEvalSum q g b) : HasEvalSum q (f * g) (a * b) := by
  have hsum : ∀ n : ℕ, ((coeff n (f * g) : ℤ) : 𝕜) * q ^ n =
      ∑ kl ∈ Finset.antidiagonal n,
        (((coeff kl.1 f : ℤ) : 𝕜) * q ^ kl.1) * (((coeff kl.2 g : ℤ) : 𝕜) * q ^ kl.2) := fun n ↦ by
    rw [coeff_mul, Int.cast_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [Finset.mem_antidiagonal] at hkl; rw [Int.cast_mul, ← hkl, pow_add]; ring
  refine ⟨(summable_norm_sum_mul_antidiagonal_of_summable_norm hf.1 hg.1).congr
    (fun n ↦ by rw [hsum n]), ?_⟩
  rw [← hf.2, ← hg.2, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.1 hg.1]
  exact tsum_congr hsum
private lemma hasEvalSum_X_mul {q : 𝕜} {f : ℤ⟦X⟧} {a : 𝕜} (hf : HasEvalSum q f a) :
    HasEvalSum q (X * f) (q * a) := by
  have hnorm : Summable fun n : ℕ ↦ ‖((coeff n (X * f) : ℤ) : 𝕜) * q ^ n‖ := by
    rw [← summable_nat_add_iff 1]; exact (hf.1.mul_left ‖q‖).congr fun n ↦ by
      rw [coeff_succ_X_mul, pow_succ', norm_mul, norm_mul, norm_mul]; ring
  refine ⟨hnorm, ?_⟩
  rw [← hf.2, ← hnorm.of_norm.sum_add_tsum_nat_add 1, Finset.sum_range_one, coeff_zero_X_mul,
    Int.cast_zero, zero_mul, zero_add, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [coeff_succ_X_mul, pow_succ']; ring
omit [CompleteSpace 𝕜] in
private lemma hasEvalSum_C_mul {q : 𝕜} {f : ℤ⟦X⟧} {a : 𝕜} (k : ℤ)
    (hf : HasEvalSum q f a) : HasEvalSum q (C k * f) ((k : 𝕜) * a) := by
  refine ⟨(hf.1.mul_left ‖(k : 𝕜)‖).congr (fun n ↦ ?_), ?_⟩
  · simp only [coeff_C_mul, Int.cast_mul, norm_mul]; ring
  · rw [← hf.2, ← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [coeff_C_mul, Int.cast_mul]; ring
private lemma hasEvalSum_expand {f : ℤ⟦X⟧} {C : ℝ}
    (hC : ∀ n : ℕ, ‖((coeff n f : ℤ) : 𝕜)‖ ≤ C)
    {m : ℕ} (hm : m ≠ 0) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalSum q (expand m hm f) (∑' k : ℕ, ((coeff k f : ℤ) : 𝕜) * (q ^ m) ^ k) := by
  have ha : HasEvalSum q (expand m hm f) _ := hasEvalSum_of_bdd (fun n ↦ by
    rw [coeff_expand]; split_ifs
    · exact hC _
    · rw [Int.cast_zero, norm_zero]; exact (norm_nonneg _).trans (hC 0)) hq
  refine ⟨ha.1, ?_⟩
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) :=
    fun a b h ↦ Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) h
  have hvan : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ m * k) →
      ((coeff n (expand m hm f) : ℤ) : 𝕜) * q ^ n = 0 := fun n hn ↦ by
    rw [coeff_expand_of_not_dvd m hm f fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩, Int.cast_zero, zero_mul]
  rw [← ((hinj.hasSum_iff hvan).mpr ha.1.of_norm.hasSum).tsum_eq]
  exact tsum_congr fun k ↦ by dsimp only [Function.comp_def]; rw [coeff_expand_mul, ← pow_mul]
omit [CompleteSpace 𝕜] in
private lemma coeff_ramanujanPhi_norm_le :
    ∀ n : ℕ, ‖((coeff n (ramanujanPhi ℤ) : ℤ) : 𝕜)‖ ≤ 2 := fun n ↦ by
  rw [coeff_ramanujanPhi]; split_ifs
  · simp
  · rw [show ((2 : ℤ) : 𝕜) = 1 + 1 by norm_num]; exact (norm_add_le _ _).trans (by norm_num)
  · simp
omit [CompleteSpace 𝕜] in
private lemma coeff_ramanujanPsi_norm_le :
    ∀ n : ℕ, ‖((coeff n (ramanujanPsi ℤ) : ℤ) : 𝕜)‖ ≤ 1 := fun n ↦ by
  rw [coeff_ramanujanPsi]; dsimp only; split_ifs <;> simp
private lemma hasEvalSum_ramanujanPhi {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalSum q (ramanujanPhi ℤ) (∑' m : ℤ, q ^ m.natAbs ^ 2) := by
  have ha := hasEvalSum_of_bdd (𝕜 := 𝕜) coeff_ramanujanPhi_norm_le hq; refine ⟨ha.1, ?_⟩
  have hz : Summable fun m : ℤ ↦ q ^ m.natAbs ^ 2 := by
    have hnat : Summable fun n : ℕ ↦ q ^ n ^ 2 := (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith))
      (summable_geometric_of_lt_one (norm_nonneg q) hq)).of_norm
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa [Int.natAbs_natCast] using hnat, by simpa [Int.natAbs_neg] using hnat⟩
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun g ↦ by simp [Int.natAbs_neg]) hz,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ q ^ (n : ℤ).natAbs ^ 2),
    ← ha.1.of_norm.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, pow_zero,
    Int.natAbs_natCast, nsmul_eq_mul, Nat.cast_ofNat, coeff_ramanujanPhi_zero, Int.cast_one,
    mul_one, add_right_inj]
  have hinj : Function.Injective (fun k : ℕ ↦ (k + 1) ^ 2 - 1) := fun a b hab ↦ by
    dsimp only at hab
    have hsq : (a + 1) ^ 2 = (b + 1) ^ 2 := by
      have := Nat.one_le_pow 2 (a + 1) (Nat.succ_pos a)
      have := Nat.one_le_pow 2 (b + 1) (Nat.succ_pos b); omega
    nlinarith
  have hvan : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ (k + 1) ^ 2 - 1) →
      ((coeff (n + 1) (ramanujanPhi ℤ) : ℤ) : 𝕜) * q ^ (n + 1) = 0 := fun n hn ↦ by
    have hnsq : ¬ IsSquare (n + 1) := by
      rintro ⟨m, hm⟩; rcases m with _ | k
      · simp at hm
      · exact hn ⟨k, by dsimp only; rw [← sq] at hm; omega⟩
    rw [coeff_ramanujanPhi_eq_zero ℤ hnsq, Int.cast_zero, zero_mul]
  rw [← ((hinj.hasSum_iff hvan).mpr ((summable_nat_add_iff 1).mpr ha.1.of_norm).hasSum).tsum_eq,
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_; dsimp only [Function.comp_def]
  rw [Nat.sub_add_cancel (Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)),
    coeff_ramanujanPhi_sq ℤ (Nat.succ_ne_zero k), Int.cast_ofNat]
private lemma hasEvalSum_ramanujanPsi {q : 𝕜} (hq : ‖q‖ < 1) :
    HasEvalSum q (ramanujanPsi ℤ) (∑' k : ℕ, q ^ (k * (k + 1) / 2)) := by
  have ha := hasEvalSum_of_bdd (𝕜 := 𝕜) coeff_ramanujanPsi_norm_le hq; refine ⟨ha.1, ?_⟩
  have hinj : Function.Injective (fun k : ℕ ↦ k * (k + 1) / 2) :=
    (strictMono_nat_of_lt_succ fun k ↦ by
      have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
      have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
      nlinarith).injective
  have hvan : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ k * (k + 1) / 2) →
      ((coeff n (ramanujanPsi ℤ) : ℤ) : 𝕜) * q ^ n = 0 := fun n hn ↦ by
    rw [coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ hn ⟨k, hk⟩, Int.cast_zero, zero_mul]
  rw [← ((hinj.hasSum_iff hvan).mpr ha.1.of_norm.hasSum).tsum_eq]
  refine tsum_congr fun k ↦ ?_; dsimp only [Function.comp_def]
  rw [coeff_ramanujanPsi_tri, Int.cast_one, one_mul]

/-- Analytic $2$-dissection of $\varphi(q)$ on $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_tsum_two_dissection {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℤ, q ^ m.natAbs ^ 2) =
      (∑' m : ℤ, (q ^ 4) ^ m.natAbs ^ 2) +
        2 * q * ∑' n : ℕ, (q ^ 8) ^ (n * (n + 1) / 2) := by
  have hPhi := hasEvalSum_ramanujanPhi hq
  have hE4 := hasEvalSum_expand (𝕜 := 𝕜) coeff_ramanujanPhi_norm_le (NeZero.ne 4) hq
  have hE8 := hasEvalSum_expand (𝕜 := 𝕜) coeff_ramanujanPsi_norm_le (NeZero.ne 8) hq
  rw [(hasEvalSum_ramanujanPhi (norm_pow_lt_one hq (by decide : 0 < 4))).2] at hE4
  rw [(hasEvalSum_ramanujanPsi (norm_pow_lt_one hq (by decide : 0 < 8))).2] at hE8
  have hR := hasEvalSum_add hE4 (hasEvalSum_X_mul (hasEvalSum_C_mul 2 hE8))
  rw [show expand 4 (NeZero.ne 4) (ramanujanPhi ℤ) +
      X * (C 2 * expand 8 (NeZero.ne 8) (ramanujanPsi ℤ)) = ramanujanPhi ℤ by
    rw [map_ofNat C 2, mul_left_comm X 2, ← mul_assoc, ← ramanujanPhi_two_dissection ℤ]] at hR
  rw [← hPhi.2, hR.2]; norm_num; ring

/-- Analytic $2$-dissection of $1 / (q; q)_\infty^2$ on $\lVert q \rVert < 1$. -/
theorem qPochhammerInf_inv_sq_dissection {q : 𝕜} (hq : ‖q‖ < 1) :
    1 / TauCeti.qPochhammerInf q q ^ 2 =
      TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ^ 5 /
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 *
            TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 2) +
        2 * q * (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2 *
            TauCeti.qPochhammerInf (q ^ 16) (q ^ 16) ^ 2) /
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 5 *
            TauCeti.qPochhammerInf (q ^ 8) (q ^ 8)) := by
  have hf1 : TauCeti.qPochhammerInf q q ≠ 0 := by simpa using qPochhammerInf_pow_ne_zero hq one_pos
  have hphi4 := tsum_pow_natAbs_sq_eq_qPochhammerInf_div (norm_pow_lt_one hq (by decide : 0 < 4))
  have hpsi8 := tsum_pow_tri_eq_qPochhammerInf_div (norm_pow_lt_one hq (by decide : 0 < 8))
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring, show (q ^ 4) ^ 4 = q ^ 16 by ring] at hphi4
  rw [show (q ^ 8) ^ 2 = q ^ 16 by ring] at hpsi8
  have hdis := ramanujanPhi_tsum_two_dissection hq
  rw [tsum_pow_natAbs_sq_eq_qPochhammerInf_div hq, hphi4, hpsi8] at hdis
  field_simp [hf1, qPochhammerInf_pow_ne_zero hq two_pos,
    qPochhammerInf_pow_ne_zero hq (by decide : 0 < 4),
    qPochhammerInf_pow_ne_zero hq (by decide : 0 < 8),
    qPochhammerInf_pow_ne_zero hq (by decide : 0 < 16)] at hdis ⊢
  linear_combination hdis

/-- Analytic $2$-dissection of $\varphi(q)^2$ on $\lVert q \rVert < 1$. -/
theorem ramanujanPhi_tsum_sq_two_dissection {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℤ, q ^ m.natAbs ^ 2) ^ 2 =
      (∑' m : ℤ, (q ^ 2) ^ m.natAbs ^ 2) ^ 2 +
        4 * q * (∑' n : ℕ, (q ^ 4) ^ (n * (n + 1) / 2)) ^ 2 := by
  have hPhi := hasEvalSum_ramanujanPhi hq
  have hE2 := hasEvalSum_expand (𝕜 := 𝕜) coeff_ramanujanPhi_norm_le (NeZero.ne 2) hq
  have hE4 := hasEvalSum_expand (𝕜 := 𝕜) coeff_ramanujanPsi_norm_le (NeZero.ne 4) hq
  rw [(hasEvalSum_ramanujanPhi (norm_pow_lt_one hq two_pos)).2] at hE2
  rw [(hasEvalSum_ramanujanPsi (norm_pow_lt_one hq (by decide : 0 < 4))).2] at hE4
  have hR := hasEvalSum_add (hasEvalSum_mul hE2 hE2)
    (hasEvalSum_X_mul (hasEvalSum_C_mul 4 (hasEvalSum_mul hE4 hE4)))
  rw [show expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) * expand 2 (NeZero.ne 2) (ramanujanPhi ℤ) +
      X * (C 4 * (expand 4 (NeZero.ne 4) (ramanujanPsi ℤ) *
        expand 4 (NeZero.ne 4) (ramanujanPsi ℤ))) = ramanujanPhi ℤ * ramanujanPhi ℤ by
    rw [map_ofNat C 4, ← sq, ← sq, mul_left_comm X 4, ← mul_assoc, ← sq,
      ← ramanujanPhi_sq_two_dissection ℤ, sq]] at hR
  rw [sq, ← (hasEvalSum_mul hPhi hPhi).2, hR.2]; norm_num; ring

/-- Analytic $2$-dissection of $1 / (q; q)_\infty^4$ on $\lVert q \rVert < 1$. -/
theorem qPochhammerInf_inv_pow_four_dissection {q : 𝕜} (hq : ‖q‖ < 1) :
    1 / TauCeti.qPochhammerInf q q ^ 4 =
      TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 14 /
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 14 *
            TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ^ 4) +
        4 * q * (TauCeti.qPochhammerInf (q ^ 4) (q ^ 4) ^ 2 *
            TauCeti.qPochhammerInf (q ^ 8) (q ^ 8) ^ 4) /
          TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 10 := by
  have hf1 : TauCeti.qPochhammerInf q q ≠ 0 := by simpa using qPochhammerInf_pow_ne_zero hq one_pos
  have hphi2 := tsum_pow_natAbs_sq_eq_qPochhammerInf_div (norm_pow_lt_one hq two_pos)
  have hpsi4 := tsum_pow_tri_eq_qPochhammerInf_div (norm_pow_lt_one hq (by decide : 0 < 4))
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 2) ^ 4 = q ^ 8 by ring] at hphi2
  rw [show (q ^ 4) ^ 2 = q ^ 8 by ring] at hpsi4
  have hdis := ramanujanPhi_tsum_sq_two_dissection hq
  rw [tsum_pow_natAbs_sq_eq_qPochhammerInf_div hq, hphi2, hpsi4] at hdis
  field_simp [hf1, qPochhammerInf_pow_ne_zero hq two_pos,
    qPochhammerInf_pow_ne_zero hq (by decide : 0 < 4),
    qPochhammerInf_pow_ne_zero hq (by decide : 0 < 8)] at hdis ⊢
  linear_combination hdis

end AnalyticThetaProducts

/-! ### Part 2: Formal Lambert Series for $\sigma(n)$ and Mod-$2$ Reduction -/

section LambertSeriesModTwo

open PaperLib.PowerSeries

/-- Scoped discrete topology on `ZMod n` for formal power-series infinite sums. -/
scoped instance instTopologicalSpaceZMod (n : ℕ) : TopologicalSpace (ZMod n) := ⊥
/-- Scoped `DiscreteTopology` witness for `instTopologicalSpaceZMod`. -/
scoped instance instDiscreteTopologyZMod (n : ℕ) : DiscreteTopology (ZMod n) := ⟨rfl⟩

/-- For every semiring `R` and `n : ℕ`, the `n`-th coefficient of the formal Lambert series
`lambertSeries (fun k ↦ (k : R))` is `(ArithmeticFunction.sigma 1 n : R)`. -/
theorem coeff_lambertSeries_sigma (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (lambertSeries (fun k ↦ (k : R))) = (ArithmeticFunction.sigma 1 n : R) := by
  rw [coeff_lambertSeries, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]

/-- Over any Hausdorff topological semiring `R`, the odd-indexed formal Lambert series
$\sum_{m=0}^{\infty} \frac{(2m+1) X^{2m+1}}{1 - X^{2m+1}}$ equals
`lambertSeries (fun k : ℕ ↦ if k % 2 = 1 then (k : R) else 0)`. -/
theorem oddLambert_eq_lambertSeries_odd (R : Type*) [Semiring R] [TopologicalSpace R] [T2Space R] :
    (∑' m : ℕ, lambertTerm ((2 * m + 1 : ℕ) : R) (2 * m + 1) (2 * m + 1)) =
      lambertSeries (fun k : ℕ ↦ if k % 2 = 1 then (k : R) else 0) := by
  let a : ℕ → R := fun k ↦ if k % 2 = 1 then (k : R) else 0
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j) := fun x y h ↦ by dsimp only at h; omega
  have hvan : ∀ m ∉ Set.range (fun j : ℕ ↦ 2 * j),
      lambertTerm (a (m + 1)) (m + 1) (m + 1) = 0 := fun m hm ↦ by
    have hmod : (m + 1) % 2 = 0 := by by_contra h; exact hm ⟨m / 2, by dsimp only; omega⟩
    rw [show a (m + 1) = 0 from ite_eq_right (by omega), lambertTerm_zero_left]
  simpa [a, show ∀ j : ℕ, (2 * j + 1) % 2 = 1 by omega] using
    ((hinj.hasSum_iff hvan).mpr (hasSum_lambertSeries a)).tsum_eq

/-- Modulo $2$, the odd-index formal Lambert series agrees with the full formal Lambert series for
$\sigma(n)$ in `(ZMod 2)⟦X⟧`. -/
theorem oddLambert_congr_sigma :
    (∑' m : ℕ, lambertTerm ((2 * m + 1 : ℕ) : ZMod 2) (2 * m + 1) (2 * m + 1)) =
      lambertSeries (fun k : ℕ ↦ (k : ZMod 2)) := by
  rw [oddLambert_eq_lambertSeries_odd (ZMod 2)]; congr 1; funext k
  have hk : k % 2 < 2 := Nat.mod_lt k two_pos
  split_ifs with h
  · rfl
  · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero (by omega : k % 2 = 0)
    rw [Nat.cast_mul]; exact (mul_eq_zero_of_left (by decide : ((2 : ℕ) : ZMod 2) = 0) _).symm

/-- Explicit `invOneSubXPow` form of the mod-$2$ odd Lambert series identity in `(ZMod 2)⟦X⟧`. -/
theorem oddLambert_invOneSubXPow_congr_sigma :
    (∑' m : ℕ, ((2 * m + 1 : ℕ) : ZMod 2) •
        (X ^ (2 * m + 1) * invOneSubXPow (ZMod 2) (2 * m + 1))) =
      lambertSeries (fun k : ℕ ↦ (k : ZMod 2)) := by
  rw [← oddLambert_congr_sigma]; exact tsum_congr fun m ↦ by
    rw [lambertTerm_def, smul_eq_C_mul, mul_assoc]

end LambertSeriesModTwo

/-! ### Part 3: Two-Square Representation Count $r_2(n)$ and Divisor Formulas -/

section TwoSquares

private lemma sq_le_sq_of_sq_add_nonneg {a c : ℤ} {n : ℕ} (hc : 0 ≤ c)
    (h : a ^ 2 + c = (n : ℤ)) : a ^ 2 ≤ (n : ℤ) ^ 2 := by
  have h1 : a ^ 2 ≤ (n : ℤ) := by linarith
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using h1
  · have hn1 : (1 : ℤ) ≤ n := by omega
    nlinarith
private lemma card_Icc_filter_mul_sq_eq_of_le (w : ℕ) (hw : 1 ≤ w) {n : ℕ} {B : ℤ}
    (hB : (n : ℤ) ≤ B) :
    Finset.card ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter
        (fun v ↦ v.1 ^ 2 + (w : ℤ) * v.2 ^ 2 = (n : ℤ))) =
      Finset.card ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
        (fun v ↦ v.1 ^ 2 + (w : ℤ) * v.2 ^ 2 = (n : ℤ))) := by
  congr 1; ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨fun ⟨_, hsq⟩ ↦ ?_, fun ⟨⟨hx, hy⟩, hsq⟩ ↦
    ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hsq⟩⟩
  have hw1 : (1 : ℤ) ≤ w := by omega
  have hx2 := sq_le_sq_of_sq_add_nonneg (mul_nonneg (by omega) (sq_nonneg y)) hsq
  have hy2 := sq_le_sq_of_sq_add_nonneg
    (add_nonneg (sq_nonneg x) (mul_nonneg (by omega : (0 : ℤ) ≤ (w : ℤ) - 1) (sq_nonneg y)))
    (by linear_combination hsq : y ^ 2 + (x ^ 2 + ((w : ℤ) - 1) * y ^ 2) = n)
  have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  exact ⟨⟨abs_le.mp (by simpa [abs_of_nonneg hn0] using sq_le_sq.mp hx2),
    abs_le.mp (by simpa [abs_of_nonneg hn0] using sq_le_sq.mp hy2)⟩, hsq⟩
private lemma card_filter_mul_sq_eq {n w : ℕ} (hw : 1 ≤ w) {m : ℕ} (hm : m ≤ n) :
    ((Finset.card ((Finset.Icc (-(n : ℤ)) n).filter
        (fun v : ℤ ↦ (w : ℤ) * v ^ 2 = (m : ℤ))) : ℕ) : ℤ) =
      if w ∣ m then
        if m / w = 0 then 1 else if Nat.sqrt (m / w) ^ 2 = m / w then 2 else 0
      else 0 := by
  set S := (Finset.Icc (-(n : ℤ)) n).filter (fun v : ℤ ↦ (w : ℤ) * v ^ 2 = (m : ℤ))
  by_cases hdvd : w ∣ m
  · simp only [hdvd, ↓reduceIte]; obtain ⟨k, rfl⟩ := hdvd; rw [Nat.mul_div_cancel_left k hw]
    have hv_iff : ∀ v : ℤ, (w : ℤ) * v ^ 2 = ((w * k : ℕ) : ℤ) ↔ v ^ 2 = (k : ℤ) := fun v ↦ by
      rw [Nat.cast_mul]; exact mul_right_inj' (by omega)
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte]
      have hS : S = {0} := by
        ext v; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, hv_iff,
          Nat.cast_zero, sq_eq_zero_iff]
        exact ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ h0 ▸ ⟨⟨by omega, by omega⟩, rfl⟩⟩
      rw [hS, Finset.card_singleton, Nat.cast_one]
    · simp only [hk0, ↓reduceIte]; by_cases hsq : Nat.sqrt k ^ 2 = k
      · simp only [hsq, ↓reduceIte]; set r := Nat.sqrt k
        have hrn : (r : ℤ) ≤ n := Int.ofNat_le.mpr
          ((Nat.sqrt_le_self k).trans ((Nat.le_mul_of_pos_left k hw).trans hm))
        have hrpos : (0 : ℤ) < r := by exact_mod_cast Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hk0)
        have hS : S = {(r : ℤ), -(r : ℤ)} := by
          ext v; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
            Finset.mem_singleton, hv_iff]
          refine ⟨fun ⟨_, hv⟩ ↦ sq_eq_sq_iff_eq_or_eq_neg.mp
            (by rw [hv]; exact_mod_cast hsq.symm), ?_⟩
          rintro (rfl | rfl)
          · exact ⟨⟨by linarith, hrn⟩, by exact_mod_cast hsq⟩
          · rw [neg_sq]; exact ⟨⟨neg_le_neg hrn, by linarith⟩, by exact_mod_cast hsq⟩
        rw [hS, Finset.card_pair (by linarith : (r : ℤ) ≠ -(r : ℤ)), Nat.cast_ofNat]
      · simp only [hsq, ↓reduceIte]
        have hS : S = ∅ := by
          ext v; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, hv_iff]
          intro _ hv; have habs : v.natAbs ^ 2 = k := by zify; rw [sq_abs, hv]
          exact hsq (by rw [← habs, show v.natAbs ^ 2 = v.natAbs * v.natAbs from sq _,
            Nat.sqrt_eq, sq])
        rw [hS, Finset.card_empty, Nat.cast_zero]
  · simp only [hdvd, ↓reduceIte]
    have hS : S = ∅ := by
      ext v; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hv; exact hdvd ⟨v.natAbs ^ 2, by zify; rw [sq_abs, hv]⟩
    rw [hS, Finset.card_empty, Nat.cast_zero]
private lemma card_Icc_filter_eq_coeff_ℤ (w : ℕ) (hw : 1 ≤ w) (n : ℕ) :
    ((Finset.card ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
        (fun v ↦ v.1 ^ 2 + (w : ℤ) * v.2 ^ 2 = (n : ℤ))) : ℕ) : ℤ) =
      coeff n (ramanujanPhi ℤ * expand w (by omega) (ramanujanPhi ℤ)) := by
  have hw0 : w ≠ 0 := by omega
  set B := Finset.Icc (-(n : ℤ)) n
  set T := (B ×ˢ B).filter (fun v ↦ v.1 ^ 2 + (w : ℤ) * v.2 ^ 2 = (n : ℤ))
  have hfib : T.card = ∑ kl ∈ Finset.antidiagonal n,
      (B.filter (fun u : ℤ ↦ u ^ 2 = (kl.1 : ℤ))).card *
        (B.filter (fun v : ℤ ↦ (w : ℤ) * v ^ 2 = (kl.2 : ℤ))).card := by
    have hmap : ∀ v ∈ T, (v.1.natAbs ^ 2, w * v.2.natAbs ^ 2) ∈ Finset.antidiagonal n := by
      intro v hv; rw [Finset.mem_filter] at hv; rw [Finset.mem_antidiagonal]
      zify; rw [sq_abs, sq_abs]; exact hv.2
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.card_product]; congr 1; ext ⟨u, v⟩
    simp only [T, Finset.mem_filter, Finset.mem_product]; constructor
    · rintro ⟨⟨⟨hu, hv⟩, _⟩, hpair⟩
      obtain ⟨hu1, hv2⟩ := Prod.ext_iff.mp hpair; dsimp only at hu1 hv2
      exact ⟨⟨hu, by rw [← Int.natAbs_sq u, ← Nat.cast_pow, hu1]⟩,
        ⟨hv, by rw [← Int.natAbs_sq v, ← Nat.cast_pow, ← Nat.cast_mul, hv2]⟩⟩
    · rintro ⟨⟨hu, hu1⟩, ⟨hv, hv2⟩⟩; rw [Finset.mem_antidiagonal] at hkl
      refine ⟨⟨⟨hu, hv⟩, by rw [hu1, hv2, ← Nat.cast_add, hkl]⟩, Prod.ext ?_ ?_⟩ <;> dsimp only
      · zify; rw [sq_abs, hu1]
      · zify; rw [sq_abs, hv2]
  rw [hfib, Nat.cast_sum, coeff_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hkl_sum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
  have h1 := card_filter_mul_sq_eq (n := n) (w := 1) le_rfl (by omega : kl.1 ≤ n)
  have h2 := card_filter_mul_sq_eq (n := n) hw (by omega : kl.2 ≤ n)
  rw [Nat.div_one] at h1; simp only [Nat.one_dvd, ↓reduceIte] at h1
  have hc1 : ((B.filter (fun u : ℤ ↦ u ^ 2 = (kl.1 : ℤ))).card : ℤ) =
      coeff kl.1 (ramanujanPhi ℤ) := by
    have h1' : (B.filter (fun u : ℤ ↦ u ^ 2 = (kl.1 : ℤ))).card =
        (B.filter (fun u : ℤ ↦ ((1 : ℕ) : ℤ) * u ^ 2 = (kl.1 : ℤ))).card := by
      congr 1; ext u; simp only [Nat.cast_one, one_mul]
    rw [h1', h1, coeff_ramanujanPhi]
  have hc2 : ((B.filter (fun v : ℤ ↦ (w : ℤ) * v ^ 2 = (kl.2 : ℤ))).card : ℤ) =
      coeff kl.2 (expand w hw0 (ramanujanPhi ℤ)) := by
    rw [h2, coeff_expand]; by_cases hdvd : w ∣ kl.2
    · simp only [hdvd, ↓reduceIte, coeff_ramanujanPhi]
    · simp only [hdvd, ↓reduceIte]
  rw [Nat.cast_mul, hc1, hc2]

/-- Number of integer representations $r_2(n) = \#\{(u, v) \in \mathbb{Z}^2 : u^2 + v^2 = n\}$. -/
def r2 (n : ℕ) : ℕ := (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n

/-- Defining formula for `r2`. -/
lemma r2_def (n : ℕ) :
    r2 n = (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n := rfl

@[simp, grind =] lemma r2_zero : r2 0 = 1 := by
  rw [r2_def, TauCeti.BinaryQuadraticForm.reprCount_zero_right]

/-- Explicit `Finset.Icc` box cardinality formula for `r2 n`. -/
theorem r2_eq_card_Icc (n : ℕ) :
    r2 n = Finset.card ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
      (fun v ↦ v.1 ^ 2 + v.2 ^ 2 = (n : ℤ))) := by
  rw [r2_def, TauCeti.BinaryQuadraticForm.reprCount_def, TauCeti.BinaryQuadraticForm.reprShell_def,
    TauCeti.BinaryQuadraticForm.searchBox_def, TauCeti.BinaryQuadraticForm.reprBound_mk]
  rw [show |1| * (1 + |0|) * (n : ℤ) = (n : ℤ) by norm_num]; congr 1; ext v
  simp only [Finset.mem_filter, TauCeti.BinaryQuadraticForm.eval_def]; ring_nf

/-- Any bounding box `Icc (-B) B ×ˢ Icc (-B) B` with `(n : ℤ) ≤ B` computes `r2 n`. -/
theorem r2_eq_card_Icc_of_le {n : ℕ} {B : ℤ} (hB : (n : ℤ) ≤ B) :
    r2 n = Finset.card ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter
      (fun v ↦ v.1 ^ 2 + v.2 ^ 2 = (n : ℤ))) := by
  rw [r2_eq_card_Icc]; simpa using (card_Icc_filter_mul_sq_eq_of_le 1 le_rfl hB).symm

/-- The `n`-th coefficient of `ramanujanPhi R ^ 2` equals `(r2 n : R)`. -/
theorem coeff_ramanujanPhi_sq_eq_r2 (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (ramanujanPhi R ^ 2) = (r2 n : R) := by
  have hZ : coeff n (ramanujanPhi ℤ ^ 2) = (r2 n : ℤ) := by
    have h := (card_Icc_filter_eq_coeff_ℤ 1 le_rfl n).symm
    rw [expand_one_apply, ← sq] at h; rw [h, r2_eq_card_Icc]; congr 2; ext v; simp
  have hmap : PowerSeries.map (Int.castRingHom R) (ramanujanPhi ℤ ^ 2) = ramanujanPhi R ^ 2 := by
    rw [map_pow]; congr 1; ext k
    rw [coeff_map, coeff_ramanujanPhi, coeff_ramanujanPhi]; split_ifs <;> simp
  have hc := congrArg (Int.castRingHom R) hZ; rw [← coeff_map, hmap] at hc; simpa using hc

/-- Generating function `HasSum` identity for `r2`. -/
theorem hasSum_r2_eq_ramanujanPhi_sq (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (r2 n : R) • (X : R⟦X⟧) ^ n) (ramanujanPhi R ^ 2) := by
  refine (ramanujanPhi R ^ 2).hasSum_of_monomials_self.congr_fun fun n ↦ ?_
  rw [monomial_eq_C_mul_X_pow, ← smul_eq_C_mul, coeff_ramanujanPhi_sq_eq_r2]

/-- Generating function `tsum` identity for `r2`. -/
theorem tsum_r2_eq_ramanujanPhi_sq (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' n : ℕ, (r2 n : R) • (X : R⟦X⟧) ^ n) = ramanujanPhi R ^ 2 :=
  (hasSum_r2_eq_ramanujanPhi_sq R).tsum_eq

/-- Number $d_{k, j}(n)$ of positive divisors $d \mid n$ with $d \equiv j \pmod k$. -/
def divisorCongrCount (k j n : ℕ) : ℕ := (n.divisors.filter (fun d ↦ d % k = j)).card

/-- Defining formula for `divisorCongrCount`. -/
lemma divisorCongrCount_def (k j n : ℕ) :
    divisorCongrCount k j n = (n.divisors.filter (fun d ↦ d % k = j)).card := rfl

@[simp, grind =] lemma divisorCongrCount_zero_right (k j : ℕ) :
    divisorCongrCount k j 0 = 0 := by simp [divisorCongrCount_def]

/-- Jacobi's two-square divisor-sum formula with `TauCeti.kroneckerSym (-4)` for `1 ≤ n`. -/
theorem r2_eq_four_sum_kroneckerSym {n : ℕ} (hn : 1 ≤ n) :
    (r2 n : ℤ) = 4 * ∑ d ∈ n.divisors, TauCeti.kroneckerSym (-4) d :=
  TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one hn

private lemma kroneckerSym_neg_four_natCast (d : ℕ) :
    TauCeti.kroneckerSym (-4) d =
      if d % 4 = 1 then 1 else if d % 4 = 3 then -1 else 0 := by
  by_cases hd2 : d % 2 = 0
  · have hgcd : (-4 : ℤ).gcd d ≠ 1 := fun h1 ↦ by
      have h2g : (2 : ℤ) ∣ ((-4 : ℤ).gcd d : ℤ) :=
        Int.dvd_coe_gcd ⟨-2, by norm_num⟩ (Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero hd2))
      rw [h1] at h2g; norm_num at h2g
    rw [TauCeti.kroneckerSym_eq_zero_iff.mpr hgcd]; split_ifs <;> first | rfl | omega
  · have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
    rw [TauCeti.kroneckerSym_eq_jacobiSym (-4) hd_odd,
      ← jacobiSym.div_four_left (a := -4) (by decide) (by omega),
      show (-4 : ℤ) / 4 = -1 by norm_num, jacobiSym.at_neg_one hd_odd,
      ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right hd2]
    split_ifs <;> first | rfl | omega

/-- Divisor-congruence form of $r_2(n)$ for `1 ≤ n`. -/
theorem r2_eq_four_sub_divisorCongrCount {n : ℕ} (hn : 1 ≤ n) :
    (r2 n : ℤ) = 4 * ((divisorCongrCount 4 1 n : ℤ) - (divisorCongrCount 4 3 n : ℤ)) := by
  rw [r2_eq_four_sum_kroneckerSym hn, divisorCongrCount_def, divisorCongrCount_def]
  congr 1; simp_rw [kroneckerSym_neg_four_natCast]
  rw [show (fun d : ℕ ↦ if d % 4 = 1 then (1 : ℤ) else if d % 4 = 3 then -1 else 0) =
    fun d : ℕ ↦ (if d % 4 = 1 then 1 else 0) - (if d % 4 = 3 then 1 else 0) by
    funext d; set r := d % 4; split_ifs <;> omega]
  simp_rw [Finset.sum_sub_distrib, ← Finset.sum_filter]; simp

/-- Odd-divisor alternating sum form of $r_2(n)$ for `1 ≤ n`. -/
theorem r2_eq_four_sum_odd_negOnePow {n : ℕ} (hn : 1 ≤ n) :
    (r2 n : ℤ) = 4 * ∑ d ∈ n.divisors with Odd d, (-1 : ℤ) ^ ((d - 1) / 2) := by
  rw [r2_eq_four_sum_kroneckerSym hn]; congr 1; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [kroneckerSym_neg_four_natCast]
  by_cases hd : Odd d
  · simp only [hd, ↓reduceIte]
    have hpow : (-1 : ℤ) ^ (d / 2) = (-1 : ℤ) ^ ((d - 1) / 2) := by
      obtain ⟨m, rfl⟩ := hd; simp [show (2 * m + 1) / 2 = m by omega]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hd) with h1 | h3
    · rw [ite_eq_left h1, ← hpow, ZMod.neg_one_pow_div_two_of_one_mod_four h1]
    · rw [ite_eq_right (by omega : d % 4 ≠ 1), ite_eq_left h3,
        ← hpow, ZMod.neg_one_pow_div_two_of_three_mod_four h3]
  · simp only [hd, ↓reduceIte]; obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hd; split_ifs <;> omega

private lemma odd_of_dvd_four_mul_add_one {n d : ℕ} (hd : d ∈ (4 * n + 1).divisors) : Odd d := by
  rw [Nat.odd_iff]; by_contra h
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (by omega : d % 2 = 0)
  obtain ⟨q, hq⟩ := Nat.dvd_of_mem_divisors hd; rw [hk, mul_assoc] at hq; omega

/-- Jacobi-symbol formula for $r_2(4n + 1)$. -/
theorem r2_four_mul_add_one (n : ℕ) :
    (r2 (4 * n + 1) : ℤ) = 4 * ∑ d ∈ (4 * n + 1).divisors, jacobiSym (-1) d := by
  rw [r2_eq_four_sum_kroneckerSym (by omega : 1 ≤ 4 * n + 1)]; congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_odd : Odd d := odd_of_dvd_four_mul_add_one hd
  rw [TauCeti.kroneckerSym_eq_jacobiSym (-4) hd_odd,
    ← jacobiSym.div_four_left (a := -4) (by decide) (Nat.odd_iff.mp hd_odd)]
  norm_num

end TwoSquares

/-! ### Part 4: Binary Form $u^2 + 2v^2$ Representation Count $r_{1,2}(n)$ and Divisor Formulas -/

section FormOneTwo

private abbrev QuadRing2 := QuadraticAlgebra ℤ (-2) 0
private abbrev form12 : TauCeti.BinaryQuadraticForm ℤ := ⟨1, 0, 2⟩
private lemma form12_discrim : form12.discrim = -8 := by
  norm_num [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]
private lemma quadRing2_norm_eq (z : QuadRing2) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring
private lemma quadRing2_norm_nonneg (z : QuadRing2) : 0 ≤ z.norm := by
  rw [quadRing2_norm_eq]; positivity
private lemma quadRing2_norm_eq_zero_iff {z : QuadRing2} : z.norm = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩; rw [quadRing2_norm_eq] at hz
  ext <;> simp [sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z.re, sq_nonneg z.im] : z.re ^ 2 = 0),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z.re, sq_nonneg z.im] : z.im ^ 2 = 0)]
private lemma quadRing2_eta (z : QuadRing2) : (⟨z.re, z.im⟩ : QuadRing2) = z := by ext <;> rfl
private lemma mem_reprShell_form12 {m : ℕ} {v : ℤ × ℤ} :
    v ∈ form12.reprShell m ↔ (⟨v.1, v.2⟩ : QuadRing2).norm = (m : ℤ) := by
  rw [TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef (by simp)
    (by rw [form12_discrim]; decide), quadRing2_norm_eq, TauCeti.BinaryQuadraticForm.eval_def]
  simp
private def nearDiv2 (m N : ℤ) : ℤ := (2 * m + N) / (2 * N)
private lemma two_mul_sub_nearDiv2_sq_le (m : ℤ) {N : ℤ} (hN : 0 < N) :
    (2 * (m - N * nearDiv2 m N)) ^ 2 ≤ N ^ 2 := by
  have hsub : 2 * (m - N * nearDiv2 m N) = (2 * m + N) % (2 * N) - N := by
    dsimp [nearDiv2]; linear_combination -Int.mul_ediv_add_emod (2 * m + N) (2 * N)
  rw [hsub]; nlinarith [Int.emod_nonneg (2 * m + N) (by omega : 2 * N ≠ 0),
    Int.emod_lt_of_pos (2 * m + N) (by omega : 0 < 2 * N)]
private def quadDiv2 (z w : QuadRing2) : QuadRing2 :=
  if w = 0 then 0 else ⟨nearDiv2 (z * star w).re w.norm, nearDiv2 (z * star w).im w.norm⟩
private def quadMod2 (z w : QuadRing2) : QuadRing2 := z - w * quadDiv2 z w
private lemma quadMod2_norm_lt (z : QuadRing2) {w : QuadRing2} (hw : w ≠ 0) :
    (quadMod2 z w).norm < w.norm := by
  have hN : 0 < w.norm := lt_of_le_of_ne (quadRing2_norm_nonneg w)
    (Ne.symm (quadRing2_norm_eq_zero_iff.not.mpr hw))
  set u := z * star w; set N := w.norm; set q : QuadRing2 := ⟨nearDiv2 u.re N, nearDiv2 u.im N⟩
  have hmul : quadMod2 z w * star w = ⟨u.re - N * q.re, u.im - N * q.im⟩ := by
    rw [show quadMod2 z w * star w = u - algebraMap ℤ QuadRing2 N * q by
      rw [quadMod2, quadDiv2, ite_eq_right hw, sub_mul, mul_right_comm,
        (QuadraticAlgebra.algebraMap_norm_eq_mul_star w).symm]]; ext <;> simp
  have hprod : (quadMod2 z w * star w).norm = (quadMod2 z w).norm * N := by
    rw [map_mul, QuadraticAlgebra.norm_star]
  have hbound : 4 * (quadMod2 z w * star w).norm ≤ 3 * N ^ 2 := by
    rw [hmul, quadRing2_norm_eq]; dsimp only
    nlinarith [two_mul_sub_nearDiv2_sq_le u.re hN, two_mul_sub_nearDiv2_sq_le u.im hN]
  nlinarith
private instance instQuadRing2EuclideanDomain : EuclideanDomain QuadRing2 where
  __ := (inferInstance : CommRing QuadRing2)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg QuadraticAlgebra.re h)⟩
  quotient := quadDiv2; quotient_zero z := by simp [quadDiv2]
  remainder := quadMod2; quotient_mul_add_remainder_eq z w := by simp [quadDiv2, quadMod2]
  r z w := z.norm.natAbs < w.norm.natAbs
  r_wellFounded := (measure (fun z : QuadRing2 ↦ z.norm.natAbs)).wf
  remainder_lt z {w} hw := by
    have := quadMod2_norm_lt z hw; have := quadRing2_norm_nonneg (quadMod2 z w)
    have := quadRing2_norm_nonneg w; omega
  mul_left_not_lt z {w} hw := by
    rw [not_lt]; have := lt_of_le_of_ne (quadRing2_norm_nonneg w)
      (Ne.symm (quadRing2_norm_eq_zero_iff.not.mpr hw))
    have hle : z.norm ≤ (z * w).norm := by
      rw [map_mul]; exact le_mul_of_one_le_right (quadRing2_norm_nonneg z) (by omega)
    have := quadRing2_norm_nonneg z; omega
private lemma quadDiv2_mul_cancel_left {w : QuadRing2} (hw : w ≠ 0) (q : QuadRing2) :
    quadDiv2 (w * q) w = q := by
  have hrem : quadMod2 (w * q) w = 0 := by
    by_contra hne0
    obtain ⟨c, hc⟩ : w ∣ quadMod2 (w * q) w := dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    have hc0 : c ≠ 0 := fun h ↦ hne0 (hc.trans (by simp [h]))
    have := lt_of_le_of_ne (quadRing2_norm_nonneg c)
      (Ne.symm (quadRing2_norm_eq_zero_iff.not.mpr hc0))
    have hlt := quadMod2_norm_lt (w * q) hw
    have hn : (quadMod2 (w * q) w).norm = w.norm * c.norm := by rw [hc, map_mul]
    nlinarith [quadRing2_norm_nonneg w]
  exact mul_left_cancel₀ hw (sub_eq_zero.mp hrem).symm
private lemma reprCount_form12_mul_norm_of_forall_dvd {π : QuadRing2} {d : ℕ} (hd : 0 < d)
    (hπ_norm : π.norm = (d : ℤ))
    (hdvd_all : ∀ z : QuadRing2, (d : ℤ) ∣ z.norm → π ∣ z) (n' : ℕ) :
    form12.reprCount (d * n') = form12.reprCount n' := by
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
  have hπ0 : π ≠ 0 := fun h ↦ hdZ (by simpa [h] using hπ_norm.symm)
  rw [TauCeti.BinaryQuadraticForm.reprCount_def, TauCeti.BinaryQuadraticForm.reprCount_def]
  refine Finset.card_nbij' (fun v ↦ let q := quadDiv2 ⟨v.1, v.2⟩ π; (q.re, q.im))
    (fun v ↦ let z := π * ⟨v.1, v.2⟩; (z.re, z.im)) ?_ ?_ ?_ ?_
  · intro v hv; rw [Finset.mem_coe, mem_reprShell_form12] at hv ⊢; dsimp only
    obtain ⟨q, hq⟩ := hdvd_all ⟨v.1, v.2⟩ ⟨n', by exact_mod_cast hv⟩
    rw [quadRing2_eta, hq, quadDiv2_mul_cancel_left hπ0]
    have hn := congrArg QuadraticAlgebra.norm hq
    rw [hv, map_mul, hπ_norm, Nat.cast_mul] at hn; exact mul_left_cancel₀ hdZ hn.symm
  · intro v hv; rw [Finset.mem_coe, mem_reprShell_form12] at hv ⊢
    dsimp only; rw [quadRing2_eta, map_mul, hπ_norm, hv, Nat.cast_mul]
  · intro v hv; rw [Finset.mem_coe, mem_reprShell_form12] at hv; dsimp only
    obtain ⟨q, hq⟩ := hdvd_all ⟨v.1, v.2⟩ ⟨n', by exact_mod_cast hv⟩
    have heq : π * quadDiv2 ⟨v.1, v.2⟩ π = ⟨v.1, v.2⟩ := by rw [hq, quadDiv2_mul_cancel_left hπ0]
    rw [quadRing2_eta]
    exact Prod.ext (congrArg QuadraticAlgebra.re heq) (congrArg QuadraticAlgebra.im heq)
  · intro v _; dsimp only; rw [quadRing2_eta, quadDiv2_mul_cancel_left hπ0]
private lemma prime_quadRing2_of_norm_eq_prime {π : QuadRing2} {p : ℕ} (hp : p.Prime)
    (hπ_norm : π.norm = (p : ℤ)) : Prime π := by
  refine _root_.irreducible_iff_prime.mp ⟨fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · rcases Int.isUnit_iff.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu) with h | h <;>
      { have := hp.two_le; omega }
  · have hn := congrArg QuadraticAlgebra.norm hxy; rw [hπ_norm, map_mul] at hn
    have hx0 := quadRing2_norm_nonneg x; have hy0 := quadRing2_norm_nonneg y
    have hnat : x.norm.natAbs * y.norm.natAbs = p := by
      simpa [Int.natAbs_mul] using (congrArg Int.natAbs hn).symm
    rcases hp.eq_one_or_self_of_dvd x.norm.natAbs ⟨y.norm.natAbs, hnat.symm⟩ with hx1 | hxp
    · left; exact QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
        ((by omega : x.norm = 1).symm ▸ isUnit_one)
    · right; have : y.norm.natAbs = 1 := by nlinarith [hp.pos]
      exact QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
        ((by omega : y.norm = 1).symm ▸ isUnit_one)
private lemma reprCount_form12_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (form12.reprCount p : ℤ) = 2 * (1 + TauCeti.kroneckerSym (-8) p) := by
  have hprf : TauCeti.primitiveReducedForms 8 = {form12} := by
    ext f; rw [TauCeti.mem_primitiveReducedForms (by decide), Finset.mem_singleton]
    refine ⟨fun ⟨hd, hr, _⟩ ↦ ?_, ?_⟩
    · rw [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim] at hd
      rw [TauCeti.isReducedForm_iff] at hr
      have ha : 0 < f.a := by
        by_contra h; have ha0 : f.a = 0 := by linarith [abs_nonneg f.b]
        rw [ha0] at hd; ring_nf at hd; nlinarith [sq_nonneg f.b]
      have hb2 : f.b ^ 2 ≤ f.a ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos ha] using hr.1)
      have hac : f.a ^ 2 ≤ f.a * f.c := by simpa [sq] using mul_le_mul_of_nonneg_left hr.2.1 ha.le
      have hd' : f.b ^ 2 - 4 * (f.a * f.c) = -8 := by linear_combination hd
      have hac2 : f.a * f.c ≤ 2 := by omega
      have hca : f.a ≤ f.c := hr.2.1
      have ha1 : f.a = 1 := by
        by_contra h
        have ha2 : 2 ≤ f.a := by omega
        have hc2 : 2 ≤ f.c := by omega
        nlinarith
      rw [ha1, one_mul] at hac2
      rcases (by omega : f.c = 1 ∨ f.c = 2) with hc | hc
      · rw [ha1, hc] at hd'; ring_nf at hd'; nlinarith [sq_nonneg f.b]
      · rw [ha1, hc] at hd'
        have hb0 : f.b = 0 := sq_eq_zero_iff.mp (by linear_combination hd'); ext <;> assumption
    · rintro rfl
      exact ⟨by norm_num [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim],
        TauCeti.isReducedForm_iff.mpr (by norm_num),
        TauCeti.BinaryQuadraticForm.isPrimitive_of_linearCombination_eq_one _ 1 0 0 (by simp)⟩
  have hndvd : ¬ (p : ℤ) ∣ (-8 : ℤ) := fun hd ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (n := 3) (by simpa using Int.natCast_dvd_natCast.mp (dvd_neg.mp hd))))
  have hsum := TauCeti.BinaryQuadraticForm.sum_primitiveReducedForms_reprCount_eq
    (n := 8) (by decide) (Or.inl rfl) hp hndvd
  rw [hprf, Finset.sum_singleton,
    TauCeti.BinaryQuadraticForm.orderUnitCount_of_lt_neg_four (by decide)] at hsum
  simpa using hsum
private lemma reprCount_form12_two_pow (k m : ℕ) :
    form12.reprCount (2 ^ k * m) = form12.reprCount m := by
  set π : QuadRing2 := ⟨0, 1⟩
  have hπ_norm : π.norm = 2 := by simp [π, quadRing2_norm_eq]
  have hdvd_all : ∀ z : QuadRing2, (2 : ℤ) ∣ z.norm → π ∣ z := fun z hzn ↦ by
    have hre2 : (2 : ℤ) ∣ z.re ^ 2 := by
      have hnorm : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := quadRing2_norm_eq z
      obtain ⟨t, ht⟩ := hzn; exact ⟨t - z.im ^ 2, by linarith⟩
    obtain ⟨t, ht⟩ : (2 : ℤ) ∣ z.re := Int.prime_two.dvd_of_dvd_pow hre2
    exact ⟨⟨z.im, -t⟩, by ext <;> simp [π, ht]⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, reprCount_form12_mul_norm_of_forall_dvd two_pos hπ_norm hdvd_all, ih]
private lemma reprCount_form12_inert {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm1 : TauCeti.kroneckerSym (-8) p = -1) {m : ℕ} (hndvd_m : ¬ p ∣ m) (k : ℕ) :
    (form12.reprCount (p ^ k * m) : ℤ) =
      (∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i) * (form12.reprCount m : ℤ) := by
  have ha : 0 < form12.a := by decide
  have hD : form12.discrim < 0 := by rw [form12_discrim]; decide
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hno_p : form12.reprCount p = 0 := by have := reprCount_form12_prime hp hp2; omega
  have hprime_p : Prime (p : QuadRing2) := by
    refine _root_.irreducible_iff_prime.mp ⟨fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
    · have hn := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hu
      rw [QuadraticAlgebra.norm_natCast] at hn
      rcases Int.isUnit_iff.mp hn with h | h <;> nlinarith [hp.two_le]
    · by_contra! hnu; rcases hnu with ⟨hx, hy⟩
      have hnu_abs {z : QuadRing2} (hz : ¬ IsUnit z) : z.norm.natAbs ≠ 1 := fun h1 ↦ hz <|
        QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
          ((by have := quadRing2_norm_nonneg z; omega : z.norm = 1).symm ▸ isUnit_one)
      have hn := congrArg (Int.natAbs ∘ QuadraticAlgebra.norm) hxy
      simp only [Function.comp_apply, QuadraticAlgebra.norm_natCast, map_mul, Int.natAbs_pow,
        Int.natAbs_natCast, Int.natAbs_mul] at hn
      obtain ⟨j, hj2, hjeq⟩ := (Nat.dvd_prime_pow hp).mp ⟨y.norm.natAbs, hn⟩
      have hj1 : j = 1 := by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · exact absurd hjeq (hnu_abs hx)
        · rfl
        · exact absurd (by nlinarith [pow_pos hp.pos 2] : y.norm.natAbs = 1) (hnu_abs hy)
      refine (TauCeti.BinaryQuadraticForm.reprCount_eq_zero_iff_of_posDef ha hD).mp hno_p
        x.re x.im ?_
      have hnorm : form12.eval x.re x.im = x.norm := by
        rw [TauCeti.BinaryQuadraticForm.eval_def, quadRing2_norm_eq]; simp
      rw [hnorm, ← Int.natAbs_of_nonneg (quadRing2_norm_nonneg x), hjeq, hj1, pow_one]
  have hdvd_p (z : QuadRing2) (hd : (p : ℤ) ∣ z.norm) : (p : QuadRing2) ∣ z := by
    obtain ⟨q, hq⟩ := hd
    have hpzz : (p : QuadRing2) ∣ z * star z := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hq, map_mul]; simp
    exact (hprime_p.dvd_or_dvd hpzz).elim id fun ⟨w, hw⟩ ↦
      ⟨star w, by simpa [mul_comm] using congrArg star hw⟩
  have hstep2 (n' : ℕ) := reprCount_form12_mul_norm_of_forall_dvd (pow_pos hp.pos 2)
    (by simp [QuadraticAlgebra.norm_natCast])
    (fun z hzn ↦ hdvd_p z ((dvd_pow_self (p : ℤ) two_ne_zero).trans (by simpa using hzn))) n'
  have hbase1 : form12.reprCount (p * m) = 0 := by
    rw [TauCeti.BinaryQuadraticForm.reprCount_eq_zero_iff_of_posDef ha hD]; intro x y hxy
    rw [TauCeti.BinaryQuadraticForm.eval_def] at hxy; dsimp only at hxy
    have hnorm : (⟨x, y⟩ : QuadRing2).norm = (p : ℤ) * (m : ℤ) := by
      rw [quadRing2_norm_eq]; push_cast at hxy; linarith
    obtain ⟨c, hc⟩ := hdvd_p ⟨x, y⟩ ⟨m, hnorm⟩
    have hn := congrArg QuadraticAlgebra.norm hc
    rw [hnorm, map_mul, QuadraticAlgebra.norm_natCast] at hn
    exact hndvd_m (Int.natCast_dvd_natCast.mp ⟨c.norm, mul_left_cancel₀ hpZ (by linarith)⟩)
  have hpow2 (j n' : ℕ) : form12.reprCount (p ^ (2 * j) * n') = form12.reprCount n' := by
    induction j with
    | zero => simp
    | succ j ih => rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add, mul_assoc, hstep2, ih]
  have hsum_even (j : ℕ) : ∑ i ∈ Finset.range (2 * j + 1), (-1 : ℤ) ^ i = 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Odd.neg_one_pow ⟨j, rfl⟩, Even.neg_one_pow ⟨j + 1, by omega⟩]
      norm_num
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [hpow2 j m, hsum_even j, one_mul]
  · rw [pow_succ, mul_assoc, hpow2 j (p * m), hbase1, Finset.sum_range_succ, hsum_even j,
      Odd.neg_one_pow ⟨j, rfl⟩]; norm_num

private lemma not_dvd_star_of_prime_norm {π : QuadRing2} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hπ_norm : π.norm = (p : ℤ)) : ¬ (π ∣ star π) := fun ⟨u, hu⟩ ↦ by
  have hu_norm : u.norm = 1 := by
    have hn := congrArg QuadraticAlgebra.norm hu
    rw [QuadraticAlgebra.norm_star, map_mul, hπ_norm] at hn
    have : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos; nlinarith
  rw [quadRing2_norm_eq] at hu_norm
  have hu_im : u.im = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  rw [hu_im] at hu_norm
  rcases sq_eq_one_iff.mp (by nlinarith : u.re ^ 2 = 1) with h1 | hm1
  · have him := congrArg QuadraticAlgebra.im hu
    rw [QuadraticAlgebra.im_star, QuadraticAlgebra.im_mul, hu_im, h1] at him
    exact hp.not_isSquare ⟨π.re.natAbs, Int.ofNat.inj (by
      change (p : ℤ) = ((π.re.natAbs * π.re.natAbs : ℕ) : ℤ)
      rw [Nat.cast_mul, ← sq, Int.natAbs_sq, ← hπ_norm, quadRing2_norm_eq, (by omega : π.im = 0)]
      ring)⟩
  · have hre := congrArg QuadraticAlgebra.re hu
    rw [QuadraticAlgebra.re_star, QuadraticAlgebra.re_mul, hm1, hu_im] at hre; ring_nf at hre
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Int.natCast_dvd_natCast.mp
      ⟨π.im ^ 2, by rw [← hπ_norm, quadRing2_norm_eq, (by omega : π.re = 0)]; ring⟩)).symm
private lemma eq_pow_mul_star_pow_of_mem_reprShell {π : QuadRing2} {p m : ℕ} (hp : p.Prime)
    (hπ_norm : π.norm = (p : ℤ)) (hprime : Prime π) :
    ∀ (t : ℕ) (v : ℤ × ℤ), v ∈ form12.reprShell (p ^ t * m) →
      ∃ i ≤ t, ∃ u ∈ form12.reprShell m,
        (⟨v.1, v.2⟩ : QuadRing2) = π ^ i * (star π) ^ (t - i) * ⟨u.1, u.2⟩ := by
  intro t v hv; induction t generalizing v with
  | zero => exact ⟨0, le_rfl, v, by simpa using hv, by simp⟩
  | succ t ih =>
    set z : QuadRing2 := ⟨v.1, v.2⟩
    have hznorm : z.norm = (p : ℤ) ^ (t + 1) * (m : ℤ) := by
      have h := mem_reprShell_form12.mp hv; push_cast at h; exact h
    have hp_elem : π * star π = (p : QuadRing2) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hπ_norm]; simp
    have hπ_dvd_zz : π ∣ z * star z := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hznorm, pow_succ', mul_assoc, map_mul]
      exact ⟨star π * algebraMap ℤ QuadRing2 ((p : ℤ) ^ t * (m : ℤ)),
        by simp [← hp_elem, mul_assoc]⟩
    have hpZ0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    by_cases hπz : π ∣ z
    · obtain ⟨z', hz'⟩ := hπz
      obtain ⟨i, hit, u, hu, hzeq⟩ := ih (z'.re, z'.im) (mem_reprShell_form12.mpr (by
        rw [quadRing2_eta]; have hn := congrArg QuadraticAlgebra.norm hz'
        rw [hznorm, map_mul, hπ_norm, pow_succ', mul_assoc] at hn
        exact mul_left_cancel₀ hpZ0 hn.symm))
      exact ⟨i + 1, Nat.succ_le_succ hit, u, hu, by
        rw [quadRing2_eta] at hzeq; rw [hz', hzeq, Nat.succ_sub_succ_eq_sub, pow_succ']; ring⟩
    · obtain ⟨w₀, hw₀⟩ := (hprime.dvd_or_dvd hπ_dvd_zz).resolve_left hπz
      set z' : QuadRing2 := star w₀
      have hz' : z = star π * z' := by simpa [z', star_mul, mul_comm] using congrArg star hw₀
      obtain ⟨i, hit, u, hu, hzeq⟩ := ih (z'.re, z'.im) (mem_reprShell_form12.mpr (by
        rw [quadRing2_eta]; have hn := congrArg QuadraticAlgebra.norm hz'
        rw [hznorm, map_mul, QuadraticAlgebra.norm_star, hπ_norm, pow_succ', mul_assoc] at hn
        exact mul_left_cancel₀ hpZ0 hn.symm))
      exact ⟨i, Nat.le_succ_of_le hit, u, hu, by
        rw [hz', (quadRing2_eta z').symm.trans hzeq, show t + 1 - i = (t - i) + 1 by omega,
          pow_succ]; ring⟩
private lemma reprCount_form12_split {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp1 : TauCeti.kroneckerSym (-8) p = 1) {m : ℕ} (hndvd_m : ¬ p ∣ m) (k : ℕ) :
    form12.reprCount (p ^ k * m) = (k + 1) * form12.reprCount m := by
  have ha : 0 < form12.a := by decide
  have hD : form12.discrim < 0 := by rw [form12_discrim]; decide
  obtain ⟨x₀, y₀, hx₀y₀⟩ := (TauCeti.BinaryQuadraticForm.reprCount_pos_iff_of_posDef ha hD).mp
    (by have := reprCount_form12_prime hp hp2; omega : 0 < form12.reprCount p)
  set π : QuadRing2 := ⟨x₀, y₀⟩
  have hπ_norm : π.norm = (p : ℤ) := by
    rw [quadRing2_norm_eq]; rw [TauCeti.BinaryQuadraticForm.eval_def] at hx₀y₀; linarith
  have hprime : Prime π := prime_quadRing2_of_norm_eq_prime hp hπ_norm
  have hπ0 : π ≠ 0 := fun h ↦ hp.ne_zero (by simpa [h] using hπ_norm.symm)
  have hnot_dvd_prod (t : ℕ) (v : ℤ × ℤ) (hv : v ∈ form12.reprShell m) :
      ¬ (π ∣ (star π) ^ t * (⟨v.1, v.2⟩ : QuadRing2)) := fun hdvd ↦ by
    rcases hprime.dvd_or_dvd hdvd with h1 | ⟨q, hq⟩
    · exact not_dvd_star_of_prime_norm hp hp2 hπ_norm (hprime.dvd_of_dvd_pow h1)
    · have hn := congrArg QuadraticAlgebra.norm hq
      rw [mem_reprShell_form12.mp hv, map_mul, hπ_norm] at hn
      exact hndvd_m (Int.natCast_dvd_natCast.mp ⟨q.norm, hn⟩)
  rw [TauCeti.BinaryQuadraticForm.reprCount_def, TauCeti.BinaryQuadraticForm.reprCount_def,
    ← Finset.card_range (k + 1), ← Finset.card_product]; symm
  refine Finset.card_bij (fun x _ ↦
    let z : QuadRing2 := π ^ x.1 * (star π) ^ (k - x.1) * ⟨x.2.1, x.2.2⟩; (z.re, z.im)) ?_ ?_ ?_
  · rintro ⟨i, u⟩ hiu; obtain ⟨hi, hu⟩ := Finset.mem_product.mp hiu
    rw [mem_reprShell_form12]; dsimp only
    rw [quadRing2_eta, map_mul, map_mul, map_pow, map_pow, QuadraticAlgebra.norm_star, hπ_norm,
      mem_reprShell_form12.mp hu, ← pow_add,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; push_cast; rfl
  · rintro ⟨i₁, u₁⟩ h₁ ⟨i₂, u₂⟩ h₂ heq
    obtain ⟨_, hu₁⟩ := Finset.mem_product.mp h₁; obtain ⟨_, hu₂⟩ := Finset.mem_product.mp h₂
    have hz_eq : π ^ i₁ * ((star π) ^ (k - i₁) * ⟨u₁.1, u₁.2⟩) =
        π ^ i₂ * ((star π) ^ (k - i₂) * ⟨u₂.1, u₂.2⟩) := by
      have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2; dsimp only at h1 h2
      simpa only [mul_assoc] using QuadraticAlgebra.ext h1 h2
    have hlt_abs {a c : ℕ} (hac : a < c) {v₁ v₂ : ℤ × ℤ} (hv₁ : v₁ ∈ form12.reprShell m)
        (he : π ^ a * ((star π) ^ (k - a) * ⟨v₁.1, v₁.2⟩) =
          π ^ c * ((star π) ^ (k - c) * ⟨v₂.1, v₂.2⟩)) : False := by
      rw [show π ^ c = π ^ a * (π * π ^ (c - a - 1)) by
        rw [← pow_succ', ← pow_add, show a + (c - a - 1 + 1) = c by omega], mul_assoc] at he
      exact hnot_dvd_prod (k - a) v₁ hv₁ ⟨π ^ (c - a - 1) * ((star π) ^ (k - c) * ⟨v₂.1, v₂.2⟩),
        by rw [mul_left_cancel₀ (pow_ne_zero a hπ0) he]; ring⟩
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact False.elim (hlt_abs hlt hu₁ hz_eq)
      · rfl
      · exact False.elim (hlt_abs hgt hu₂ hz_eq.symm)
    subst hi_eq
    have hu_eq := mul_left_cancel₀ (pow_ne_zero (k - i₁) (star_ne_zero.mpr hπ0))
      (mul_left_cancel₀ (pow_ne_zero i₁ hπ0) hz_eq)
    exact Prod.ext rfl (Prod.ext (congrArg QuadraticAlgebra.re hu_eq)
      (congrArg QuadraticAlgebra.im hu_eq))
  · intro v hv
    obtain ⟨i, hik, u, hu, hzeq⟩ := eq_pow_mul_star_pow_of_mem_reprShell hp hπ_norm hprime k v hv
    exact ⟨(i, u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hik), hu⟩,
      by dsimp only; rw [← hzeq]⟩
private lemma reprCount_form12_one : form12.reprCount 1 = 2 := by
  have heq : form12.reprShell 1 = (Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1).filter
      (fun v ↦ (⟨v.1, v.2⟩ : QuadRing2).norm = 1) := by
    ext ⟨x, y⟩
    rw [mem_reprShell_form12, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    dsimp only; refine ⟨fun h ↦ ?_, fun h ↦ h.2⟩
    have hxy : x ^ 2 + 2 * y ^ 2 = 1 := by rw [quadRing2_norm_eq] at h; exact h
    exact ⟨⟨⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩,
      ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩⟩, h⟩
  rw [TauCeti.BinaryQuadraticForm.reprCount_def, heq]; decide
private def kroneckerNegEightArith : ArithmeticFunction ℤ where
  toFun n := TauCeti.kroneckerSym (-8) n
  map_zero' := by simp [TauCeti.kroneckerSym_zero_right]
private lemma sum_divisors_kronecker_neg_eight_mul {m n : ℕ} (hcop : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, TauCeti.kroneckerSym (-8) d) =
      (∑ d ∈ m.divisors, TauCeti.kroneckerSym (-8) d) *
        (∑ d ∈ n.divisors, TauCeti.kroneckerSym (-8) d) := by
  let F : ArithmeticFunction ℤ :=
    kroneckerNegEightArith * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  have hF : F.IsMultiplicative := ArithmeticFunction.IsMultiplicative.mul
    ⟨by simp [kroneckerNegEightArith], fun {_ _} _ ↦ by
      simp [kroneckerNegEightArith, Nat.cast_mul,
        TauCeti.kroneckerSym_mul_right_of_ne_neg_one (by decide : (-8 : ℤ) ≠ -1)]⟩
    ArithmeticFunction.isMultiplicative_zeta.natCast
  have hval (x : ℕ) : F x = ∑ d ∈ x.divisors, TauCeti.kroneckerSym (-8) d := by
    rw [show F = _ from rfl, ArithmeticFunction.coe_mul_zeta_apply]; rfl
  simpa only [hval] using hF.map_mul_of_coprime hcop

/-- Number of representations $r_{1,2}(n) = \#\{(u, v) \in \mathbb{Z}^2 : u^2 + 2v^2 = n\}$. -/
def r12 (n : ℕ) : ℕ := (⟨1, 0, 2⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n

/-- Defining formula for `r12`. -/
lemma r12_def (n : ℕ) :
    r12 n = (⟨1, 0, 2⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n := rfl

@[simp, grind =] lemma r12_zero : r12 0 = 1 := by
  rw [r12_def, TauCeti.BinaryQuadraticForm.reprCount_zero_right]

/-- Explicit `Finset.Icc` box cardinality formula for `r12 n`. -/
theorem r12_eq_card_Icc (n : ℕ) :
    r12 n = Finset.card ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter
      (fun v ↦ v.1 ^ 2 + 2 * v.2 ^ 2 = (n : ℤ))) := by
  rw [r12_def, TauCeti.BinaryQuadraticForm.reprCount_def, TauCeti.BinaryQuadraticForm.reprShell_def,
    TauCeti.BinaryQuadraticForm.searchBox_def, TauCeti.BinaryQuadraticForm.reprBound_mk,
    show |1| * (1 + |0|) * (n : ℤ) = (n : ℤ) by norm_num]
  congr 1; ext v; simp only [Finset.mem_filter, TauCeti.BinaryQuadraticForm.eval_def]; ring_nf

/-- Any bounding box `Icc (-B) B ×ˢ Icc (-B) B` with `(n : ℤ) ≤ B` computes `r12 n`. -/
theorem r12_eq_card_Icc_of_le {n : ℕ} {B : ℤ} (hB : (n : ℤ) ≤ B) :
    r12 n = Finset.card ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter
      (fun v ↦ v.1 ^ 2 + 2 * v.2 ^ 2 = (n : ℤ))) := by
  rw [r12_eq_card_Icc]; exact (card_Icc_filter_mul_sq_eq_of_le 2 (by decide) hB).symm

/-- The `n`-th coefficient of `ramanujanPhi R * expand 2 _ (ramanujanPhi R)` equals `(r12 n : R)`.
-/
theorem coeff_ramanujanPhi_mul_expand_two_eq_r12 (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (ramanujanPhi R * expand 2 (NeZero.ne 2) (ramanujanPhi R)) = (r12 n : R) := by
  have hZ : coeff n (ramanujanPhi ℤ * expand 2 (NeZero.ne 2) (ramanujanPhi ℤ)) = (r12 n : ℤ) := by
    rw [← card_Icc_filter_eq_coeff_ℤ 2 (by decide) n, r12_eq_card_Icc]; rfl
  have hmap : PowerSeries.map (Int.castRingHom R)
      (ramanujanPhi ℤ * expand 2 (NeZero.ne 2) (ramanujanPhi ℤ)) =
      ramanujanPhi R * expand 2 (NeZero.ne 2) (ramanujanPhi R) := by
    have hphi : PowerSeries.map (Int.castRingHom R) (ramanujanPhi ℤ) = ramanujanPhi R := by
      ext k; rw [coeff_map, coeff_ramanujanPhi, coeff_ramanujanPhi]; split_ifs <;> simp
    rw [map_mul, map_expand, hphi]
  have hc := congrArg (Int.castRingHom R) hZ; rw [← coeff_map, hmap] at hc; simpa using hc

/-- Generating function `HasSum` identity for `r12`. -/
theorem hasSum_r12_eq_ramanujanPhi_mul (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℕ ↦ (r12 n : R) • (X : R⟦X⟧) ^ n)
      (ramanujanPhi R * expand 2 (NeZero.ne 2) (ramanujanPhi R)) := by
  refine (ramanujanPhi R *
    expand 2 (NeZero.ne 2) (ramanujanPhi R)).hasSum_of_monomials_self.congr_fun fun n ↦ ?_
  rw [monomial_eq_C_mul_X_pow, ← smul_eq_C_mul, coeff_ramanujanPhi_mul_expand_two_eq_r12]

/-- Generating function `tsum` identity for `r12`. -/
theorem tsum_r12_eq_ramanujanPhi_mul (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' n : ℕ, (r12 n : R) • (X : R⟦X⟧) ^ n) =
      ramanujanPhi R * expand 2 (NeZero.ne 2) (ramanujanPhi R) :=
  (hasSum_r12_eq_ramanujanPhi_mul R).tsum_eq

/-- Divisor-sum formula for $r_{1,2}(n)$ via `TauCeti.kroneckerSym (-8)` for `1 ≤ n`. -/
theorem r12_eq_two_sum_kroneckerSym {n : ℕ} (hn : 1 ≤ n) :
    (r12 n : ℤ) = 2 * ∑ d ∈ n.divisors, TauCeti.kroneckerSym (-8) d := by
  rw [r12_def]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [reprCount_form12_one, Nat.divisors_one, Finset.sum_singleton, Nat.cast_one,
        TauCeti.kroneckerSym_one_right, mul_one]; norm_num
    · set p := n.minFac; have hp : p.Prime := Nat.minFac_prime (by omega)
      have hn0 : n ≠ 0 := by omega
      set k := n.factorization p; set m := ordCompl[p] n
      have hdecomp : n = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      have hk : 0 < k := hp.factorization_pos_of_dvd hn0 (Nat.minFac_dvd n)
      have hndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
      have hm_pos : 1 ≤ m := Nat.ordCompl_pos p hn0
      have hm_lt : m < n := by
        rw [hdecomp]; exact lt_mul_of_one_lt_left hm_pos (Nat.one_lt_pow hk.ne' hp.one_lt)
      rw [show (∑ d ∈ n.divisors, TauCeti.kroneckerSym (-8) d) =
          (∑ i ∈ Finset.range (k + 1), TauCeti.kroneckerSym (-8) p ^ i) *
            ∑ d ∈ m.divisors, TauCeti.kroneckerSym (-8) d by
        rw [hdecomp, sum_divisors_kronecker_neg_eight_mul
          ((hp.coprime_iff_not_dvd.mpr hndvd_m).pow_left k), Nat.sum_divisors_prime_pow hp]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_pow, TauCeti.kroneckerSym_pow_right]]
      obtain hp2 | hp2 := eq_or_ne p 2
      · rw [hdecomp, hp2, reprCount_form12_two_pow k m, ih m hm_lt hm_pos,
          TauCeti.kroneckerSym_eq_zero_iff.mpr (by decide : (-8 : ℤ).gcd (2 : ℕ) ≠ 1),
          Finset.sum_eq_single 0 (fun i _ hi ↦ zero_pow hi)
            (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), pow_zero, one_mul]
      · rcases TauCeti.kroneckerSym_trichotomy (-8) p with hk0 | hk1 | hkm1
        · exfalso; have hgcd := TauCeti.kroneckerSym_eq_zero_iff.mp hk0
          have h8 : p ∣ 8 := Int.natCast_dvd_natCast.mp (dvd_neg.mp (by
            by_contra hnd; exact hgcd (Int.isCoprime_iff_gcd_eq_one.mp
              ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnd).symm)))
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            (hp.dvd_of_dvd_pow (n := 3) (by simpa using h8)))
        · rw [hdecomp, reprCount_form12_split hp hp2 hk1 hndvd_m k, Nat.cast_mul, ih m hm_lt hm_pos,
            hk1]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]; ring
        · rw [hdecomp, reprCount_form12_inert hp hp2 hkm1 hndvd_m k, ih m hm_lt hm_pos, hkm1]; ring

private lemma kroneckerSym_neg_eight_natCast (d : ℕ) :
    TauCeti.kroneckerSym (-8) d =
      if d % 8 = 1 then 1 else if d % 8 = 3 then 1
      else if d % 8 = 5 then -1 else if d % 8 = 7 then -1 else 0 := by
  by_cases hd2 : d % 2 = 0
  · have hgcd : (-8 : ℤ).gcd d ≠ 1 := fun h1 ↦ by
      have h2g : (2 : ℤ) ∣ ((-8 : ℤ).gcd d : ℤ) :=
        Int.dvd_coe_gcd ⟨-4, by norm_num⟩ (Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero hd2))
      rw [h1] at h2g; norm_num at h2g
    rw [TauCeti.kroneckerSym_eq_zero_iff.mpr hgcd]; split_ifs <;> first | rfl | omega
  · have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
    rw [TauCeti.kroneckerSym_eq_jacobiSym (-8) hd_odd,
      ← jacobiSym.div_four_left (a := -8) (by decide) (by omega),
      show (-8 : ℤ) / 4 = -2 by norm_num, jacobiSym.at_neg_two hd_odd,
      ZMod.χ₈'_nat_eq_if_mod_eight, ite_eq_right hd2]
    split_ifs <;> first | rfl | omega

/-- Divisor-congruence form of $r_{1,2}(n)$ for `1 ≤ n`. -/
theorem r12_eq_two_sum_divisorCongrCount {n : ℕ} (hn : 1 ≤ n) :
    (r12 n : ℤ) =
      2 * ((divisorCongrCount 8 1 n : ℤ) + (divisorCongrCount 8 3 n : ℤ) -
        (divisorCongrCount 8 5 n : ℤ) - (divisorCongrCount 8 7 n : ℤ)) := by
  rw [r12_eq_two_sum_kroneckerSym hn, divisorCongrCount_def, divisorCongrCount_def,
    divisorCongrCount_def, divisorCongrCount_def]; congr 1; simp_rw [kroneckerSym_neg_eight_natCast]
  rw [show (fun d : ℕ ↦ if d % 8 = 1 then (1 : ℤ) else if d % 8 = 3 then 1
      else if d % 8 = 5 then -1 else if d % 8 = 7 then -1 else 0) =
    fun d : ℕ ↦ (if d % 8 = 1 then 1 else 0) + (if d % 8 = 3 then 1 else 0) -
      (if d % 8 = 5 then 1 else 0) - (if d % 8 = 7 then 1 else 0) by
    funext d; set r := d % 8; split_ifs <;> omega]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]; simp

/-- Jacobi-symbol formula for $r_{1,2}(4n + 1)$. -/
theorem r12_four_mul_add_one (n : ℕ) :
    (r12 (4 * n + 1) : ℤ) = 2 * ∑ d ∈ (4 * n + 1).divisors, jacobiSym (-2) d := by
  rw [r12_eq_two_sum_kroneckerSym (by omega : 1 ≤ 4 * n + 1)]; congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_odd : Odd d := odd_of_dvd_four_mul_add_one hd
  rw [TauCeti.kroneckerSym_eq_jacobiSym (-8) hd_odd,
    ← jacobiSym.div_four_left (a := -8) (by decide) (Nat.odd_iff.mp hd_odd)]
  norm_num

end FormOneTwo

end Papers.arxiv_2607_07079
