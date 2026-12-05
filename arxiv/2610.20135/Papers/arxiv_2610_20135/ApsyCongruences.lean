module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20135.Defs
public import Papers.arxiv_2610_20135.GeneratingFunctions
public import Papers.arxiv_2610_20135.MockThetaIdentities

/-!
# Andrews--Passary--Sellers--Yee Congruences for $c_\omega(n)$

Proof of the Andrews--Passary--Sellers--Yee congruences (`\label{thm:apsy}`):
$c_\omega(8n + 4) \equiv c_\omega(8n + 6) \equiv 0 \pmod{4}$ for all $n \in \mathbb{N}$,
obtained by combining Watson's identity `\eqref{W1}` (`watson_W1`) with the $4$-dissection
`\label{lem:phi4a}` (`lem_phi4a`) and reducing the $q$-series components $F_0(q)$ and $F_2(q)$
modulo $8$ via Frobenius power congruences `(q)_\infty^8 \equiv (q^2; q^2)_\infty^4 \pmod 8` and
`(q)_\infty^2 \equiv (q^2; q^2)_\infty \pmod 2`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `thm_apsy`: $4 \mid c_\omega(8n + 4)$ and $4 \mid c_\omega(8n + 6)$ for all $n \in \mathbb{N}$
  (`\label{thm:apsy}`).

## Source correspondence

Section 2 (`\label{thm:apsy}`) of `UnimodalcongruenceBL.tex`
(`arXiv:2610.20135`).
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries
open scoped PowerSeries.WithPiTopology

private lemma exists_eq_add_nsmul_of_map_zmod {m : ℕ} {f g : ℤ⟦X⟧}
    (h : PowerSeries.map (Int.castRingHom (ZMod m)) f =
      PowerSeries.map (Int.castRingHom (ZMod m)) g) :
    ∃ H : ℤ⟦X⟧, f = g + m • H := by
  have hdvd : ∀ k : ℕ, (m : ℤ) ∣ coeff k f - coeff k g := by
    intro k
    have hc := congrArg (coeff k) h
    rw [coeff_map, coeff_map, ← sub_eq_zero, ← map_sub] at hc
    change ((coeff k f - coeff k g : ℤ) : ZMod m) = 0 at hc
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
  refine ⟨PowerSeries.mk fun k ↦ Classical.choose (hdvd k), ?_⟩
  ext k
  rw [map_add, map_nsmul, coeff_mk, nsmul_eq_mul, ← Classical.choose_spec (hdvd k)]
  ring

private lemma expand_one_apply {R : Type*} [CommRing R] (f : R⟦X⟧) :
    expand 1 (NeZero.ne 1) f = f :=
  DFunLike.congr_fun expand_one f

private lemma expand_two_mul_one_apply {R : Type*} [CommRing R] (f : R⟦X⟧) :
    expand (2 * 1) (mul_ne_zero (NeZero.ne 2) (NeZero.ne 1)) f = expand 2 (NeZero.ne 2) f := by
  congr 1

private lemma pentagonalSeries_pow_eight_eq_add_eight_nsmul :
    ∃ H : ℤ⟦X⟧, pentagonalSeries ℤ ^ 8 =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 4 + (8 : ℕ) • H := by
  refine exists_eq_add_nsmul_of_map_zmod ?_
  rw [map_pow, map_pow, map_expand, map_pentagonalSeries]
  simpa only [expand_one_apply, expand_two_mul_one_apply, mul_one] using
    expand_pentagonalSeries_pow_eight_zmod8 (NeZero.ne 1) 1

private lemma pentagonalSeries_sq_eq_add_two_nsmul :
    ∃ H : ℤ⟦X⟧, pentagonalSeries ℤ ^ 2 =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) + (2 : ℕ) • H := by
  refine exists_eq_add_nsmul_of_map_zmod ?_
  rw [map_pow, map_expand, map_pentagonalSeries]
  simpa only [expand_one_apply, expand_two_mul_one_apply, mul_one, pow_one] using
    expand_pentagonalSeries_sq_zmod2 (NeZero.ne 1) 1

private lemma zmod8_dissectF0_lift {R : Type*} [CommRing R] (E1 E2 E4 H : R⟦X⟧)
    (hu1 : IsUnit E1) (hu2 : IsUnit E2) (hu4 : IsUnit E4)
    (h8 : E1 ^ 8 = E2 ^ 4 + (8 : ℕ) • H) :
    ∃ Q : R⟦X⟧, E2 ^ 15 * Ring.inverse (E1 ^ 8 * E4 ^ 6) =
      E2 ^ 11 * Ring.inverse (E4 ^ 6) + (8 : ℕ) • Q := by
  refine ⟨-(E2 ^ 15 * H * E4 ^ 6 * Ring.inverse (E1 ^ 8 * E4 ^ 6) *
    Ring.inverse (E2 ^ 4 * E4 ^ 6)), ?_⟩
  have huA : IsUnit (E1 ^ 8 * E4 ^ 6) := (hu1.pow 8).mul (hu4.pow 6)
  have huB : IsUnit (E2 ^ 4 * E4 ^ 6) := (hu2.pow 4).mul (hu4.pow 6)
  refine (huA.mul huB).mul_left_cancel ?_
  have hL : (E1 ^ 8 * E4 ^ 6 * (E2 ^ 4 * E4 ^ 6)) *
      (E2 ^ 15 * Ring.inverse (E1 ^ 8 * E4 ^ 6)) = E2 ^ 15 * (E2 ^ 4 * E4 ^ 6) := by
    calc (E1 ^ 8 * E4 ^ 6 * (E2 ^ 4 * E4 ^ 6)) * (E2 ^ 15 * Ring.inverse (E1 ^ 8 * E4 ^ 6))
        = (E2 ^ 15 * (E2 ^ 4 * E4 ^ 6)) * ((E1 ^ 8 * E4 ^ 6) * Ring.inverse (E1 ^ 8 * E4 ^ 6)) := by
            ring
      _ = E2 ^ 15 * (E2 ^ 4 * E4 ^ 6) := by rw [Ring.mul_inverse_cancel _ huA, mul_one]
  have hR1 : (E1 ^ 8 * E4 ^ 6 * (E2 ^ 4 * E4 ^ 6)) * (E2 ^ 11 * Ring.inverse (E4 ^ 6)) =
      E1 ^ 8 * E2 ^ 15 * E4 ^ 6 := by
    calc (E1 ^ 8 * E4 ^ 6 * (E2 ^ 4 * E4 ^ 6)) * (E2 ^ 11 * Ring.inverse (E4 ^ 6))
        = (E1 ^ 8 * E2 ^ 15 * E4 ^ 6) * (E4 ^ 6 * Ring.inverse (E4 ^ 6)) := by ring
      _ = E1 ^ 8 * E2 ^ 15 * E4 ^ 6 := by rw [Ring.mul_inverse_cancel _ (hu4.pow 6), mul_one]
  have hR2 : (E1 ^ 8 * E4 ^ 6 * (E2 ^ 4 * E4 ^ 6)) *
      (-(E2 ^ 15 * H * E4 ^ 6 * Ring.inverse (E1 ^ 8 * E4 ^ 6) *
        Ring.inverse (E2 ^ 4 * E4 ^ 6))) = -(E2 ^ 15 * H * E4 ^ 6) := by
    calc (E1 ^ 8 * E4 ^ 6 * (E2 ^ 4 * E4 ^ 6)) *
          (-(E2 ^ 15 * H * E4 ^ 6 * Ring.inverse (E1 ^ 8 * E4 ^ 6) *
            Ring.inverse (E2 ^ 4 * E4 ^ 6)))
        = -(E2 ^ 15 * H * E4 ^ 6) *
            ((E1 ^ 8 * E4 ^ 6) * Ring.inverse (E1 ^ 8 * E4 ^ 6)) *
            ((E2 ^ 4 * E4 ^ 6) * Ring.inverse (E2 ^ 4 * E4 ^ 6)) := by ring
      _ = -(E2 ^ 15 * H * E4 ^ 6) := by
            rw [Ring.mul_inverse_cancel _ huA, Ring.mul_inverse_cancel _ huB, mul_one, mul_one]
  rw [mul_add]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [hL, ← mul_assoc _ (8 : R⟦X⟧), mul_comm _ (8 : R⟦X⟧), mul_assoc (8 : R⟦X⟧), hR2, hR1, h8]
  ring

private lemma not_two_dvd_two_mul_add_one (n : ℕ) : ¬ (2 ∣ 2 * n + 1) := by
  rintro ⟨k, hk⟩
  omega

private lemma dissectF0_eq_prod (R : Type*) [CommRing R] :
    dissectF0 R = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 15 *
      Ring.inverse (pentagonalSeries R ^ 8 * expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 6) :=
  rfl

private lemma expand_comp_eq {R : Type*} [CommRing R] {m n k : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hk : k ≠ 0) (h : m * n = k) (f : R⟦X⟧) :
    expand m hm (expand n hn f) = expand k hk f := by
  subst h; exact (expand_mul m hm n hn f).symm

private lemma expand_four_eq_expand_two_two {R : Type*} [CommRing R] (P : R⟦X⟧) :
    expand 4 (NeZero.ne 4) P = expand 2 (NeZero.ne 2) (expand 2 (NeZero.ne 2) P) :=
  (expand_comp_eq (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl P).symm

private lemma eight_dvd_coeff_odd_dissectF0_aux (P H : ℤ⟦X⟧) (hu1 : IsUnit P)
    (h8 : P ^ 8 = expand 2 (NeZero.ne 2) P ^ 4 + (8 : ℕ) • H) (n : ℕ) :
    (8 : ℤ) ∣ coeff (2 * n + 1) (expand 2 (NeZero.ne 2) P ^ 15 *
      Ring.inverse (P ^ 8 * expand 4 (NeZero.ne 4) P ^ 6)) := by
  have hu2 : IsUnit (expand 2 (NeZero.ne 2) P) := hu1.map _
  have hu4 : IsUnit (expand 4 (NeZero.ne 4) P) := hu1.map _
  obtain ⟨Q, hQ⟩ := zmod8_dissectF0_lift
    P (expand 2 (NeZero.ne 2) P) (expand 4 (NeZero.ne 4) P) H hu1 hu2 hu4 h8
  rw [hQ, expand_four_eq_expand_two_two, ← map_pow (expand 2 (NeZero.ne 2)) _ 6,
    ← expand_ringInverse_of_isUnit (NeZero.ne 2) (hu2.pow 6), ← map_pow, ← map_mul,
    map_add, map_nsmul, nsmul_eq_mul,
    coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (not_two_dvd_two_mul_add_one n), zero_add]
  exact ⟨coeff (2 * n + 1) Q, by norm_num⟩

private lemma eight_dvd_coeff_odd_dissectF0 (n : ℕ) :
    (8 : ℤ) ∣ coeff (2 * n + 1) (dissectF0 ℤ) := by
  obtain ⟨H, h8⟩ := pentagonalSeries_pow_eight_eq_add_eight_nsmul
  rw [dissectF0_eq_prod]
  exact eight_dvd_coeff_odd_dissectF0_aux (pentagonalSeries ℤ) H (isUnit_pentagonalSeries ℤ) h8 n

private lemma zmod2_dissectF2_lift {R : Type*} [CommRing R] (E1 E2 E4 H : R⟦X⟧)
    (hu1 : IsUnit E1) (hu2 : IsUnit E2) (h2 : E1 ^ 2 = E2 + (2 : ℕ) • H) :
    ∃ Q : R⟦X⟧, E2 ^ 3 * E4 ^ 2 * Ring.inverse (E1 ^ 4) = E2 * E4 ^ 2 + (2 : ℕ) • Q := by
  have h4 : E1 ^ 4 = E2 ^ 2 + (2 : ℕ) • (2 * E2 * H + 2 * H ^ 2) := by
    calc E1 ^ 4 = (E1 ^ 2) ^ 2 := by ring
      _ = (E2 + (2 : ℕ) • H) ^ 2 := by rw [h2]
      _ = E2 ^ 2 + (2 : ℕ) • (2 * E2 * H + 2 * H ^ 2) := by
            simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  set K := 2 * E2 * H + 2 * H ^ 2
  refine ⟨-(E2 ^ 3 * E4 ^ 2 * K * Ring.inverse (E1 ^ 4) * Ring.inverse (E2 ^ 2)), ?_⟩
  have huA : IsUnit (E1 ^ 4) := hu1.pow 4
  have huB : IsUnit (E2 ^ 2) := hu2.pow 2
  refine (huA.mul huB).mul_left_cancel ?_
  have hL : (E1 ^ 4 * E2 ^ 2) * (E2 ^ 3 * E4 ^ 2 * Ring.inverse (E1 ^ 4)) =
      E2 ^ 5 * E4 ^ 2 := by
    calc (E1 ^ 4 * E2 ^ 2) * (E2 ^ 3 * E4 ^ 2 * Ring.inverse (E1 ^ 4))
        = (E2 ^ 5 * E4 ^ 2) * (E1 ^ 4 * Ring.inverse (E1 ^ 4)) := by ring
      _ = E2 ^ 5 * E4 ^ 2 := by rw [Ring.mul_inverse_cancel _ huA, mul_one]
  have hR1 : (E1 ^ 4 * E2 ^ 2) * (E2 * E4 ^ 2) = E1 ^ 4 * E2 ^ 3 * E4 ^ 2 := by ring
  have hR2 : (E1 ^ 4 * E2 ^ 2) *
      (-(E2 ^ 3 * E4 ^ 2 * K * Ring.inverse (E1 ^ 4) * Ring.inverse (E2 ^ 2))) =
      -(E2 ^ 3 * E4 ^ 2 * K) := by
    calc (E1 ^ 4 * E2 ^ 2) *
          (-(E2 ^ 3 * E4 ^ 2 * K * Ring.inverse (E1 ^ 4) * Ring.inverse (E2 ^ 2)))
        = -(E2 ^ 3 * E4 ^ 2 * K) * (E1 ^ 4 * Ring.inverse (E1 ^ 4)) *
            (E2 ^ 2 * Ring.inverse (E2 ^ 2)) := by ring
      _ = -(E2 ^ 3 * E4 ^ 2 * K) := by
            rw [Ring.mul_inverse_cancel _ huA, Ring.mul_inverse_cancel _ huB, mul_one, mul_one]
  rw [mul_add]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [hL, ← mul_assoc _ (2 : R⟦X⟧), mul_comm _ (2 : R⟦X⟧), mul_assoc (2 : R⟦X⟧), hR2, hR1, h4]
  ring

private lemma dissectF2_eq_prod (R : Type*) [CommRing R] :
    dissectF2 R = (4 : ℕ) • (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
      expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
      Ring.inverse (pentagonalSeries R ^ 4)) :=
  rfl

private lemma eight_dvd_coeff_odd_dissectF2_aux (P H : ℤ⟦X⟧) (hu1 : IsUnit P)
    (h2 : P ^ 2 = expand 2 (NeZero.ne 2) P + (2 : ℕ) • H) (n : ℕ) :
    (8 : ℤ) ∣ coeff (2 * n + 1) ((4 : ℕ) • (expand 2 (NeZero.ne 2) P ^ 3 *
      expand 4 (NeZero.ne 4) P ^ 2 * Ring.inverse (P ^ 4))) := by
  have hu2 : IsUnit (expand 2 (NeZero.ne 2) P) := hu1.map _
  obtain ⟨Q, hQ⟩ := zmod2_dissectF2_lift
    P (expand 2 (NeZero.ne 2) P) (expand 4 (NeZero.ne 4) P) H hu1 hu2 h2
  rw [hQ, expand_four_eq_expand_two_two, ← map_pow, ← map_mul, smul_add, smul_smul,
    map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
    coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (not_two_dvd_two_mul_add_one n), mul_zero, zero_add]
  exact ⟨coeff (2 * n + 1) Q, by norm_num⟩

private lemma eight_dvd_coeff_odd_dissectF2 (n : ℕ) :
    (8 : ℤ) ∣ coeff (2 * n + 1) (dissectF2 ℤ) := by
  obtain ⟨H, h2⟩ := pentagonalSeries_sq_eq_add_two_nsmul
  rw [dissectF2_eq_prod]
  exact eight_dvd_coeff_odd_dissectF2_aux (pentagonalSeries ℤ) H (isUnit_pentagonalSeries ℤ) h2 n

private lemma coeff_X_mul' {R : Type*} [Semiring R] (f : R⟦X⟧) (n : ℕ) :
    coeff (n + 1) (X * f) = coeff n f := by
  rw [← pow_one (X : R⟦X⟧), coeff_X_pow_mul]

private lemma coeff_eight_add_four_rhs (f0 f1 f2 f3 : ℤ⟦X⟧) (n : ℕ) :
    coeff (8 * n + 4) (expand 4 (NeZero.ne 4) f0 + X * expand 4 (NeZero.ne 4) f1 +
      X ^ 2 * expand 4 (NeZero.ne 4) f2 + X ^ 3 * expand 4 (NeZero.ne 4) f3) =
    coeff (2 * n + 1) f0 := by
  rw [map_add, map_add, map_add,
    show 8 * n + 4 = 4 * (2 * n + 1) by omega, coeff_expand_mul,
    show 4 * (2 * n + 1) = (8 * n + 3) + 1 by omega, coeff_X_mul',
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), add_zero,
    show (8 * n + 3) + 1 = (8 * n + 2) + 2 by omega, coeff_X_pow_mul,
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), add_zero,
    show (8 * n + 2) + 2 = (8 * n + 1) + 3 by omega, coeff_X_pow_mul,
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), add_zero]

private lemma coeff_eight_add_six_rhs (f0 f1 f2 f3 : ℤ⟦X⟧) (n : ℕ) :
    coeff (8 * n + 6) (expand 4 (NeZero.ne 4) f0 + X * expand 4 (NeZero.ne 4) f1 +
      X ^ 2 * expand 4 (NeZero.ne 4) f2 + X ^ 3 * expand 4 (NeZero.ne 4) f3) =
    coeff (2 * n + 1) f2 := by
  rw [map_add, map_add, map_add,
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), zero_add,
    show 8 * n + 6 = (8 * n + 5) + 1 by omega, coeff_X_mul',
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), zero_add,
    show (8 * n + 5) + 1 = 4 * (2 * n + 1) + 2 by omega, coeff_X_pow_mul, coeff_expand_mul,
    show 4 * (2 * n + 1) + 2 = (8 * n + 3) + 3 by omega, coeff_X_pow_mul,
    coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), add_zero]

/-- Andrews--Passary--Sellers--Yee congruences (`\label{thm:apsy}`):
$c_\omega(8n + 4) \equiv c_\omega(8n + 6) \equiv 0 \pmod{4}$ for all $n \in \mathbb{N}$. -/
theorem thm_apsy (n : ℕ) : (4 : ℤ) ∣ cOmega (8 * n + 4) ∧ (4 : ℤ) ∣ cOmega (8 * n + 6) := by
  let _ : TopologicalSpace ℤ := ⊥
  have hcomb := (watson_W1 ℤ).trans (lem_phi4a ℤ)
  have h4 : 2 * cOmega (8 * n + 4) = coeff (2 * n + 1) (dissectF0 ℤ) := by
    have hc := congrArg (coeff (8 * n + 4)) hcomb
    rw [map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
      coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ (by omega), zero_add,
      show 8 * n + 4 = (8 * n + 1) + 3 by omega, coeff_X_pow_mul,
      coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), mul_zero, add_zero,
      coeff_eight_add_four_rhs] at hc
    rw [cOmega_def]
    simpa [show (8 * n + 1) + 3 = 8 * n + 4 by omega] using hc
  have h6 : 2 * cOmega (8 * n + 6) = coeff (2 * n + 1) (dissectF2 ℤ) := by
    have hc := congrArg (coeff (8 * n + 6)) hcomb
    rw [map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
      coeff_expand_of_not_dvd 8 (NeZero.ne 8) _ (by omega), zero_add,
      show 8 * n + 6 = (8 * n + 3) + 3 by omega, coeff_X_pow_mul,
      coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ (by omega), mul_zero, add_zero,
      coeff_eight_add_six_rhs] at hc
    rw [cOmega_def]
    simpa [show (8 * n + 3) + 3 = 8 * n + 6 by omega] using hc
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := eight_dvd_coeff_odd_dissectF0 n
    exact ⟨k, by omega⟩
  · obtain ⟨k, hk⟩ := eight_dvd_coeff_odd_dissectF2 n
    exact ⟨k, by omega⟩

end Papers.arxiv_2610_20135
