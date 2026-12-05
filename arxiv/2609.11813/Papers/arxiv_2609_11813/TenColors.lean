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

public import Papers.arxiv_2609_11813.GeneralModPowTwo
public import PaperLib.Combinatorics.Partition.Restricted

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Odd-Part Congruences for $10$-Colored Frobenius Partitions and Concluding Remarks

This module formalizes Section 5 (`frobenius.tex:263-272, 716-777`) and Remark 2 of Section 6
(`frobenius.tex:791-797`) of Manjil P. Saikia, *Generalized Frobenius Partitions Modulo Powers of
$2$* (`arXiv:2609.11813`):

1. Odd-part reduction for $k = 10$ (`eq:ten-odd`), evaluation of
   $\mathrm{CT}_z(\Theta(z, q) \Theta(z^4, q^4)) = \varphi(q^{10})$ and $\varphi \bmod 2$, Lemma
   `lem:C5mod2` (`eq:C5mod2`), and Theorem `thm:ten` (`eq:ten`).
2. Concluding Remark 2: generating series $f_d / f_1$ for partitions with no part divisible by $d$
   (`Nat.Partition.restricted` and `Nat.Partition.restrictedCount`), parity characterization of
   $c\phi_{10}(2n + 1) \pmod{8}$, and $k = 26 \pmod{8}$, $k = 34 \pmod{16}$ reductions.

## Main declarations

* `Papers.arxiv_2609_11813.odd_part_cphi_10_zmod_8`,
  `coeff_cphi_10_two_mul_add_one_mod_8_of_cphi_5` (`eq:ten-odd`).
* `ramanujanPhi_eq_one_of_two_eq_zero`, `ramanujanPhi_zmod_two`,
  `constantTermZ_thetaZ_mul_laurentMulPow_four_thetaZ`.
* `cphi_5_zmod_two`, `coeff_cphi_5_mod_two` (`lem:C5mod2`).
* `odd_part_cphi_10_zmod_8_eq`, `coeff_cphi_10_two_mul_add_one_mod_8` (`thm:ten`).
* `powerSeriesMk_card_restricted_not_dvd_eq`, `powerSeriesMk_restrictedCount_not_dvd_eq`,
  `cphi_10_two_mul_add_one_mod_eight_eq_four_iff`,
  `cphi_10_two_mul_add_one_mod_eight_eq_zero_iff`,
  `cphi_10_two_mul_add_one_mod_eight_eq_four_iff_restrictedCount`,
  `cphi_10_two_mul_add_one_mod_eight_eq_zero_iff_restrictedCount`, `odd_part_cphi_26_zmod_8`,
  `coeff_cphi_26_two_mul_add_one_mod_8`, `odd_part_cphi_26_zmod_8_of_mod_two`,
  `coeff_cphi_26_two_mul_add_one_mod_8_of_mod_two`, `odd_part_cphi_34_zmod_16`,
  `coeff_cphi_34_two_mul_add_one_mod_16`, `odd_part_cphi_34_zmod_16_of_mod_four`,
  `coeff_cphi_34_two_mul_add_one_mod_16_of_mod_four`.

## Source correspondence

* `frobenius.tex:718-722` (`eq:ten-odd`), `725-766` (`lem:C5mod2`), `266-272, 768-777` (`thm:ten`),
  `791-797` (Section 6, Remark 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11813

open PowerSeries Combinatorics _root_.PaperLib.PowerSeries
open scoped Finset PowerSeries.WithPiTopology

/-! ### Private Algebraic and Modular Lifting Helpers -/

section Helpers

private lemma laurent_coeff_finset_sum_ten {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma coeff_T_apply_ten {R : Type*} [Semiring R] (a b : ℤ) :
    (LaurentPolynomial.T a : LaurentPolynomial R).coeff b = if a = b then 1 else 0 := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma two_dvd_int_mul_succ_ten (r : ℤ) : 2 ∣ r * (r + 1) := by
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma int_tri_nonneg_ten (r : ℤ) : 0 ≤ r * (r + 1) / 2 := by
  rcases le_or_gt 0 r with hr | hr <;> exact Int.ediv_nonneg (by nlinarith) (by omega)

private lemma mem_Icc_of_tri_le_ten {r : ℤ} {n : ℕ} (h : r * (r + 1) / 2 ≤ (n : ℤ)) :
    r ∈ Finset.Icc (-(n : ℤ) - 1) n := by
  have h2 := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_ten r)
  have hmul : r * (r + 1) ≤ 2 * (n : ℤ) := by linarith
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [Finset.mem_Icc]; constructor <;> by_contra hlt <;> nlinarith

private lemma map_expand_ten {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {p : ℕ} (hp : p ≠ 0) (f : R⟦X⟧) :
    map φ (expand p hp f) = expand p hp (map φ f) := by
  ext n; rw [coeff_map]
  by_cases hpn : p ∣ n
  · obtain ⟨q, rfl⟩ := hpn; rw [coeff_expand_mul, coeff_expand_mul, coeff_map]
  · rw [coeff_expand_of_not_dvd p hp _ hpn, coeff_expand_of_not_dvd p hp _ hpn, map_zero]

private lemma mapRingHom_single_ten {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (a : ℤ) (b : R) :
    AddMonoidAlgebra.mapRingHom ℤ φ (AddMonoidAlgebra.single a b) =
      AddMonoidAlgebra.single a (φ b) := by
  ext m
  rw [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

private lemma mapRingHom_laurentMulPow_ten {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℤ) (p : LaurentPolynomial R) :
    AddMonoidAlgebra.mapRingHom ℤ φ (laurentMulPow R k p) =
      laurentMulPow S k (AddMonoidAlgebra.mapRingHom ℤ φ p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single a b =>
    rw [laurentMulPow_def, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, mapRingHom_single_ten, mapRingHom_single_ten,
      laurentMulPow_def, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]

private lemma laurentMulPow_comp_ten {R : Type*} [CommSemiring R] (a b : ℤ)
    (p : LaurentPolynomial R) :
    laurentMulPow R a (laurentMulPow R b p) = laurentMulPow R (b * a) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single m r =>
    simp only [laurentMulPow_def, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidHom.mulRight_apply, mul_assoc]

private lemma map_laurentMulPow_expand_map_C_ten {R : Type*} [CommRing R] (k : ℤ) {p : ℕ}
    (hp : p ≠ 0) (f : R⟦X⟧) :
    map (laurentMulPow R k) (expand p hp (map LaurentPolynomial.C f)) =
      map LaurentPolynomial.C (expand p hp f) := by
  rw [map_expand_ten _ hp, map_expand_ten LaurentPolynomial.C hp]
  congr 1
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_map, coeff_map, laurentMulPow_C]

private lemma nsmul_eq_of_map_zmod_ten {d m : ℕ} [NeZero m] (hd : d ∣ m)
    {f g : (ZMod m)⟦X⟧}
    (h : map (ZMod.castHom hd (ZMod d)) f = map (ZMod.castHom hd (ZMod d)) g) :
    (m / d) • f = (m / d) • g := by
  ext n; rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  have hn := congrArg (coeff n) h
  rw [coeff_map, coeff_map, ← ZMod.natCast_zmod_val (coeff n f),
    ← ZMod.natCast_zmod_val (coeff n g), map_natCast, map_natCast,
    ZMod.natCast_eq_natCast_iff] at hn
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hn.symm
  have hmul : ((m / d : ℕ) : ℤ) * ((coeff n f).val - (coeff n g).val) = (m : ℤ) * t := by
    rw [ht, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd]
  have hcast := congrArg (Int.cast : ℤ → ZMod m) hmul
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sub, ZMod.natCast_self, zero_mul] at hcast
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_sub, sub_eq_zero] at hcast

private lemma four_mul_modEq_of_modEq_mul_ten {k : ℤ} {a f g : ℤ⟦X⟧}
    (h : ∀ r, coeff r f ≡ coeff r g [ZMOD k]) (n : ℕ) :
    coeff n ((4 : ℤ⟦X⟧) * (a * f)) ≡ coeff n ((4 : ℤ⟦X⟧) * (a * g)) [ZMOD 4 * k] := by
  change coeff n (C (4 : ℤ) * (a * f)) ≡ coeff n (C (4 : ℤ) * (a * g)) [ZMOD 4 * k]
  rw [coeff_C_mul, coeff_C_mul, coeff_mul, coeff_mul, Int.modEq_iff_dvd, ← mul_sub,
    ← Finset.sum_sub_distrib]
  have hdvd : k ∣ ∑ x ∈ Finset.antidiagonal n,
      (coeff x.1 a * coeff x.2 g - coeff x.1 a * coeff x.2 f) := by
    refine Finset.dvd_sum fun x _ ↦ ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (h x.2)) _
  obtain ⟨t, ht⟩ := hdvd
  exact ⟨t, by linear_combination 4 * ht⟩

end Helpers

/-! ### Odd-Part Reduction for $k = 10$ (`eq:ten-odd`) -/

section TenOddReduction

/-- Odd-part reduction for $k = 10$ (`eq:ten-odd`, `frobenius.tex:718-722`) in `(ZMod 8)⟦X⟧`:
$\sum_{n \ge 0} c\phi_{10}(2n + 1) q^n \equiv
4 \frac{f_4^4}{f_1^4} \mathrm{C}\Phi_5(q) \pmod{8}$. -/
theorem odd_part_cphi_10_zmod_8 :
    dissect 2 1 (CPhi (ZMod 8) 10) =
      4 * (etaFactor (ZMod 8) 4 ^ 4 * invEtaFactor (ZMod 8) 1 ^ 4) * CPhi (ZMod 8) 5 :=
  odd_part_cphi_mod_two_pow_zmod (m := 3) (k := 10) (by decide) (by decide)

/-- Coefficientwise `Int.ModEq` form of `eq:ten-odd`:
$c\phi_{10}(2n + 1) \equiv [q^n]\bigl(4 \frac{f_4^4}{f_1^4} \mathrm{C}\Phi_5(q)\bigr) \pmod{8}$. -/
theorem coeff_cphi_10_two_mul_add_one_mod_8_of_cphi_5 (n : ℕ) :
    (cphi 10 (2 * n + 1) : ℤ) ≡
      coeff n (4 * (etaFactor ℤ 4 ^ 4 * invEtaFactor ℤ 1 ^ 4) * CPhi ℤ 5) [ZMOD 8] := by
  simpa using coeff_cphi_two_mul_add_one_modEq (m := 3) (k := 10) (by decide) (by decide) n

end TenOddReduction

/-! ### Evaluation of $\mathrm{CT}_z(\Theta(z, q)\Theta(z^4, q^4))$ and $\varphi \bmod 2$ -/

section ThetaConstantTerm

/-- Over any semiring $R$ with $2 = 0$, Ramanujan's theta series $\varphi(q)$ equals $1$
(`frobenius.tex:763`). -/
theorem ramanujanPhi_eq_one_of_two_eq_zero {R : Type*} [Semiring R] (h2 : (2 : R) = 0) :
    ramanujanPhi R = 1 := by
  ext n; rw [coeff_ramanujanPhi, coeff_one]
  split_ifs <;> first | rfl | exact h2

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $\varphi(q) = 1$ (`frobenius.tex:763`). -/
theorem ramanujanPhi_zmod_two : ramanujanPhi (ZMod 2) = 1 :=
  ramanujanPhi_eq_one_of_two_eq_zero (by decide)

private lemma coeff_laurentMulPow_four_expand_thetaZ_int (m n : ℕ) (hm : m ≤ n) :
    coeff m (map (laurentMulPow ℤ 4) (expand 4 (NeZero.ne 4) (thetaZ ℤ))) =
      ∑ r ∈ Finset.Icc (-(n : ℤ) - 1) n,
        if 2 * r * (r + 1) = (m : ℤ) then LaurentPolynomial.T (4 * r) else 0 := by
  rw [coeff_map]
  by_cases hm4 : 4 ∣ m
  · obtain ⟨b, rfl⟩ := hm4
    rw [coeff_expand_mul, thetaZ_def, coeff_mk, map_sum,
      ← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
        Finset.Icc (-(b : ℤ) - 1) b ⊆ Finset.Icc (-(n : ℤ) - 1) n)]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h2 := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_ten r)
      have hiff : r * (r + 1) / 2 = (b : ℤ) ↔ 2 * r * (r + 1) = ((4 * b : ℕ) : ℤ) := by
        push_cast; constructor <;> intro h <;> linarith
      rw [if_congr hiff rfl rfl]
      split_ifs <;> simp [laurentMulPow_T, mul_comm r 4]
    · intro r _ hr; split_ifs with hr2
      · exfalso; apply hr; apply mem_Icc_of_tri_le_ten
        have h2 := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_ten r)
        push_cast at hr2; linarith
      · rfl
  · rw [coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ hm4, map_zero]
    symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with hr
    · obtain ⟨k, hk⟩ := two_dvd_int_mul_succ_ten r
      exact False.elim (hm4 (Int.natCast_dvd_natCast.mp ⟨k, by push_cast; linarith⟩))
    · rfl

private lemma coeff_expand_ten_ramanujanPhi_int (n : ℕ) :
    coeff n (expand 10 (NeZero.ne 10) (ramanujanPhi ℤ)) =
      ∑ r ∈ Finset.Icc (-(n : ℤ) - 1) n, if 10 * r ^ 2 = (n : ℤ) then (1 : ℤ) else 0 := by
  by_cases hn10 : 10 ∣ n
  · obtain ⟨q, rfl⟩ := hn10
    rw [coeff_expand_mul]
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [mul_zero, coeff_ramanujanPhi_zero, Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro r _ hr0; split_ifs with hr
        · simp only [Nat.cast_zero] at hr; exact False.elim (hr0 (sq_eq_zero_iff.mp (by omega)))
        · rfl
      · intro hmem; exact False.elim (hmem (by decide))
    · by_cases hsq : IsSquare q
      · obtain ⟨m, rfl⟩ := hsq
        have hm0 : m ≠ 0 := fun h ↦ hq0 (by simp [h])
        have hmle : (m : ℤ) ≤ ((10 * (m * m) : ℕ) : ℤ) := by
          exact_mod_cast (Nat.le_mul_self m).trans (Nat.le_mul_of_pos_left (m * m) (by decide))
        have hpair : (∑ r ∈ Finset.Icc (-((10 * (m * m) : ℕ) : ℤ) - 1) ((10 * (m * m) : ℕ) : ℤ),
            if 10 * r ^ 2 = ((10 * (m * m) : ℕ) : ℤ) then (1 : ℤ) else 0) =
            (if 10 * (m : ℤ) ^ 2 = ((10 * (m * m) : ℕ) : ℤ) then 1 else 0) +
              (if 10 * (-(m : ℤ)) ^ 2 = ((10 * (m * m) : ℕ) : ℤ) then 1 else 0) := by
          refine Finset.sum_eq_add (m : ℤ) (-(m : ℤ)) (by omega) ?_
            (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨by omega, hmle⟩)))
            (fun h ↦ False.elim (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
          intro r _ ⟨hr1, hr2⟩; split_ifs with hr
          · exfalso; have hsq' : r ^ 2 = (m : ℤ) ^ 2 := by push_cast at hr; linarith
            rcases eq_or_eq_neg_of_sq_eq_sq r m hsq' with h | h <;> [exact hr1 h; exact hr2 h]
          · rfl
        have hm_eq : 10 * (m : ℤ) ^ 2 = ((10 * (m * m) : ℕ) : ℤ) := by push_cast; ring
        have hnegm_eq : 10 * (-(m : ℤ)) ^ 2 = ((10 * (m * m) : ℕ) : ℤ) := by push_cast; ring
        rw [← sq, coeff_ramanujanPhi_sq ℤ hm0, sq, hpair, hm_eq, hnegm_eq]; norm_num
      · rw [coeff_ramanujanPhi_eq_zero ℤ hsq]
        symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
        split_ifs with hr
        · exfalso; refine hsq ⟨r.natAbs, (Int.natCast_inj.mp ?_).symm⟩
          rw [Nat.cast_mul, ← sq, Int.natAbs_sq]; push_cast at hr; linarith
        · rfl
  · rw [coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ hn10]
    symm; refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with hr
    · exact False.elim (hn10 (Int.natCast_dvd_natCast.mp ⟨r ^ 2, hr.symm⟩))
    · rfl

private lemma constantTermZ_thetaZ_mul_laurentMulPow_four_thetaZ_int :
    constantTermZ (thetaZ ℤ *
      map (laurentMulPow ℤ 4) (expand 4 (NeZero.ne 4) (thetaZ ℤ))) =
      expand 10 (NeZero.ne 10) (ramanujanPhi ℤ) := by
  ext n
  rw [coeff_coeffZ, coeff_mul, laurent_coeff_finset_sum_ten]
  have hwiden : ∀ x ∈ Finset.antidiagonal n,
      (coeff x.1 (thetaZ ℤ) *
        coeff x.2 (map (laurentMulPow ℤ 4) (expand 4 (NeZero.ne 4) (thetaZ ℤ)))).coeff 0 =
        ∑ s ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ r ∈ Finset.Icc (-(n : ℤ) - 1) n,
          if s + 4 * r = 0 ∧ s * (s + 1) / 2 = (x.1 : ℤ) ∧ 2 * r * (r + 1) = (x.2 : ℤ)
          then (1 : ℤ) else 0 := by
    intro x hx
    have hx1 : x.1 ≤ n := Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_right x.1 x.2
    have hx2 : x.2 ≤ n := Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_left x.2 x.1
    rw [coeff_laurentMulPow_four_expand_thetaZ_int x.2 n hx2, thetaZ_def, coeff_mk,
      Finset.sum_mul, laurent_coeff_finset_sum_ten,
      Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
        Finset.Icc (-(x.1 : ℤ) - 1) x.1 ⊆ Finset.Icc (-(n : ℤ) - 1) n)]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum, laurent_coeff_finset_sum_ten]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hs : s * (s + 1) / 2 = (x.1 : ℤ) <;>
        by_cases hr : 2 * r * (r + 1) = (x.2 : ℤ)
      · simp only [hs, hr, ↓reduceIte, and_true]
        rw [← LaurentPolynomial.T_add, coeff_T_apply_ten]
      · simp [hs, hr]
      · simp [hs, hr]
      · simp [hs, hr]
    · intro s _ hs
      have hne : s * (s + 1) / 2 ≠ (x.1 : ℤ) :=
        fun h1 ↦ hs (mem_Icc_of_tri_le_ten (le_of_eq h1))
      simp [hne]
  have hcollapse : (∑ s ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ x ∈ Finset.antidiagonal n,
        ∑ r ∈ Finset.Icc (-(n : ℤ) - 1) n,
          if s + 4 * r = 0 ∧ s * (s + 1) / 2 = (x.1 : ℤ) ∧ 2 * r * (r + 1) = (x.2 : ℤ)
          then (1 : ℤ) else 0) =
      ∑ s ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ r ∈ Finset.Icc (-(n : ℤ) - 1) n,
        if s + 4 * r = 0 ∧ s * (s + 1) / 2 + 2 * r * (r + 1) = (n : ℤ) then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hsum : s + 4 * r = 0 ∧ s * (s + 1) / 2 + 2 * r * (r + 1) = (n : ℤ)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsum)]
      have hs0 := int_tri_nonneg_ten s
      have hr0 : 0 ≤ 2 * r * (r + 1) := by rcases le_or_gt 0 r with hr | hr <;> nlinarith
      rw [Finset.sum_eq_single ((s * (s + 1) / 2).toNat, (2 * r * (r + 1)).toNat)]
      · exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hsum.1, by omega, by omega⟩)
      · intro x _ hx; split_ifs with h1
        · exact False.elim (hx (Prod.ext (by omega) (by omega)))
        · rfl
      · intro hmem; exact False.elim (hmem (Finset.mem_antidiagonal.mpr (by omega)))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsum)]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      split_ifs with h1
      · have hxn := Finset.mem_antidiagonal.mp hx
        exact False.elim (hsum ⟨h1.1, by omega⟩)
      · rfl
  rw [Finset.sum_congr rfl hwiden, Finset.sum_comm, hcollapse, Finset.sum_comm,
    coeff_expand_ten_ramanujanPhi_int]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have htri4 : (-4 * r) * (-4 * r + 1) / 2 = 8 * r ^ 2 - 2 * r := by
    rw [show (-4 * r) * (-4 * r + 1) = 2 * (8 * r ^ 2 - 2 * r) by ring,
      Int.mul_ediv_cancel_left _ (by decide)]
  by_cases h10 : 10 * r ^ 2 = (n : ℤ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h10)]
    have hmem : -4 * r ∈ Finset.Icc (-(n : ℤ) - 1) n := by
      rw [Finset.mem_Icc]
      rcases lt_trichotomy r 0 with hr | rfl | hr <;> constructor <;> nlinarith
    rw [Finset.sum_eq_single (-4 * r)]
    · exact ite_eq_left_of_eq_true _ _ (eq_true ⟨by ring, by rw [htri4]; linarith⟩)
    · intro s _ hs; split_ifs with h1
      · exact False.elim (hs (by omega))
      · rfl
    · intro hmem'; exact False.elim (hmem' hmem)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h10)]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with h1
    · have hs : s = -4 * r := by omega
      subst hs; rw [htri4] at h1; exact False.elim (h10 (by linarith))
    · rfl

/-- Exact evaluation $\mathrm{CT}_z(\Theta(z, q)\,\Theta(z^4, q^4)) = \varphi(q^{10})$ over any
commutative ring $R$ (`frobenius.tex:746-758`). -/
theorem constantTermZ_thetaZ_mul_laurentMulPow_four_thetaZ (R : Type*) [CommRing R] :
    constantTermZ (thetaZ R * map (laurentMulPow R 4) (expand 4 (NeZero.ne 4) (thetaZ R))) =
      expand 10 (NeZero.ne 10) (ramanujanPhi R) := by
  have h := congrArg (map (Int.castRingHom R))
    constantTermZ_thetaZ_mul_laurentMulPow_four_thetaZ_int
  rw [← coeffZ_map (Int.castRingHom R), map_mul, map_thetaZ, map_expand_ten _ (NeZero.ne 10),
    map_ramanujanPhi] at h
  have hright : map (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom R))
        (map (laurentMulPow ℤ 4) (expand 4 (NeZero.ne 4) (thetaZ ℤ))) =
      map (laurentMulPow R 4) (expand 4 (NeZero.ne 4) (thetaZ R)) := by
    ext m
    rw [coeff_map, coeff_map, coeff_map, mapRingHom_laurentMulPow_ten, ← coeff_map,
      map_expand_ten _ (NeZero.ne 4), map_thetaZ]
  rwa [hright] at h

end ThetaConstantTerm

/-! ### Lemma `lem:C5mod2` (`eq:C5mod2`) -/

section CPhi5Mod2

/-- **Lemma `lem:C5mod2` (`eq:C5mod2`, `frobenius.tex:725-766`)** in `(ZMod 2)⟦X⟧`:
$\mathrm{C}\Phi_5(q) \equiv \frac{1}{f_1 f_4} \pmod{2}$. -/
theorem cphi_5_zmod_two :
    CPhi (ZMod 2) 5 = invEtaFactor (ZMod 2) 1 * invEtaFactor (ZMod 2) 4 := by
  rw [CPhi_eq_constantTermZ_jSeries_pow]
  have hj2 : jSeries (ZMod 2) ^ 2 =
      map (laurentMulPow (ZMod 2) 2) (expand 2 (NeZero.ne 2) (jSeries (ZMod 2))) := by
    simpa using jSeries_pow_two_pow_zmod (m := 1) le_rfl
  have hj4 : jSeries (ZMod 2) ^ 4 =
      map (laurentMulPow (ZMod 2) 2) (expand 2 (NeZero.ne 2) (jSeries (ZMod 2))) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hj2]
  have hj_exp : map (laurentMulPow (ZMod 2) 2)
        (expand 2 (NeZero.ne 2) (jSeries (ZMod 2))) =
      map LaurentPolynomial.C (invEtaFactor (ZMod 2) 2) *
        map (laurentMulPow (ZMod 2) 2) (expand 2 (NeZero.ne 2) (thetaZ (ZMod 2))) := by
    rw [jSeries_def, map_mul, map_mul, map_laurentMulPow_expand_map_C_ten,
      expand_invEtaFactor (NeZero.ne 2)]
  rw [show (5 : ℕ) = 1 + 4 from rfl, pow_add, pow_one, hj4, hj_exp, mul_pow, jSeries_def]
  have hreorg : (map LaurentPolynomial.C (invEtaFactor (ZMod 2) 1) * thetaZ (ZMod 2)) *
        (map LaurentPolynomial.C (invEtaFactor (ZMod 2) 2) ^ 2 *
          map (laurentMulPow (ZMod 2) 2) (expand 2 (NeZero.ne 2) (thetaZ (ZMod 2))) ^ 2) =
      map LaurentPolynomial.C (invEtaFactor (ZMod 2) 1 * invEtaFactor (ZMod 2) 2 ^ 2) *
        (thetaZ (ZMod 2) *
          map (laurentMulPow (ZMod 2) 2) (expand 2 (NeZero.ne 2) (thetaZ (ZMod 2))) ^ 2) := by
    simp only [map_mul, map_pow]; ring
  rw [hreorg]
  change coeffZ 0 _ = _
  rw [coeffZ_map_C_mul]
  change invEtaFactor (ZMod 2) 1 * invEtaFactor (ZMod 2) 2 ^ 2 *
      constantTermZ (thetaZ (ZMod 2) *
        map (laurentMulPow (ZMod 2) 2) (expand 2 (NeZero.ne 2) (thetaZ (ZMod 2))) ^ 2) = _
  have hth_sq : map (laurentMulPow (ZMod 2) 2)
        (expand 2 (NeZero.ne 2) (thetaZ (ZMod 2))) ^ 2 =
      map LaurentPolynomial.C (expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 2))) *
        map (laurentMulPow (ZMod 2) 4) (expand 4 (NeZero.ne 4) (thetaZ (ZMod 2))) := by
    rw [← map_pow, ← map_pow, thetaZ_sq_of_two_eq_zero (R := ZMod 2) (by decide),
      map_mul, map_mul, map_laurentMulPow_expand_map_C_ten,
      ← map_expand_ten (laurentMulPow (ZMod 2) 2) (NeZero.ne 2),
      ← expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2)]
    congr 1; ext n; rw [coeff_map, coeff_map, laurentMulPow_comp_ten]; rfl
  rw [hth_sq, show thetaZ (ZMod 2) *
      (map LaurentPolynomial.C (expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 2))) *
        map (laurentMulPow (ZMod 2) 4) (expand 4 (NeZero.ne 4) (thetaZ (ZMod 2)))) =
      map LaurentPolynomial.C (expand 2 (NeZero.ne 2) (ramanujanPhi (ZMod 2))) *
        (thetaZ (ZMod 2) *
          map (laurentMulPow (ZMod 2) 4) (expand 4 (NeZero.ne 4) (thetaZ (ZMod 2)))) by ring]
  change _ * coeffZ 0 _ = _
  rw [coeffZ_map_C_mul]
  change _ * (_ * constantTermZ (thetaZ (ZMod 2) *
      map (laurentMulPow (ZMod 2) 4) (expand 4 (NeZero.ne 4) (thetaZ (ZMod 2))))) = _
  rw [constantTermZ_thetaZ_mul_laurentMulPow_four_thetaZ, ramanujanPhi_zmod_two, map_one, map_one,
    mul_one, mul_one]
  congr 1
  simpa using invEtaFactor_pow_two_pow_zmod (m := 1) le_rfl 2

/-- Coefficientwise `Int.ModEq` form of **Lemma `lem:C5mod2` (`eq:C5mod2`)**:
$c\phi_5(n) \equiv [q^n]\bigl(\frac{1}{f_1 f_4}\bigr) \pmod{2}$. -/
theorem coeff_cphi_5_mod_two (n : ℕ) :
    (cphi 5 n : ℤ) ≡ coeff n (invEtaFactor ℤ 1 * invEtaFactor ℤ 4) [ZMOD 2] := by
  have h := congrArg (coeff n) cphi_5_zmod_two
  rw [← map_CPhi (Int.castRingHom (ZMod 2)), ← map_invEtaFactor (Int.castRingHom (ZMod 2)) 1,
    ← map_invEtaFactor (Int.castRingHom (ZMod 2)) 4, ← map_mul, coeff_map, coeff_map,
    coeff_CPhi] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ 2).mp h

end CPhi5Mod2

/-! ### Theorem `thm:ten` (`eq:ten`) -/

section TheoremTen

/-- **Theorem `thm:ten` (`eq:ten`, `frobenius.tex:266-272, 768-777`)** in `(ZMod 8)⟦X⟧`:
$\sum_{n \ge 0} c\phi_{10}(2n + 1) q^n \equiv 4 \frac{f_8}{f_1} \pmod{8}$. -/
theorem odd_part_cphi_10_zmod_8_eq :
    dissect 2 1 (CPhi (ZMod 8) 10) =
      4 * (etaFactor (ZMod 8) 8 * invEtaFactor (ZMod 8) 1) := by
  rw [odd_part_cphi_10_zmod_8, mul_assoc (4 : (ZMod 8)⟦X⟧)]
  simp_rw [show ∀ x : (ZMod 8)⟦X⟧, (4 : (ZMod 8)⟦X⟧) * x = (4 : ℕ) • x from
    fun x ↦ (nsmul_eq_mul 4 x).symm]
  refine four_nsmul_eq_of_map_zmod2_zmod8 ?_
  simp only [map_mul, map_pow, map_etaFactor, map_invEtaFactor, map_CPhi]
  rw [cphi_5_zmod_two]
  have h1 : invEtaFactor (ZMod 2) 1 ^ 4 = invEtaFactor (ZMod 2) 4 := by
    have ha : invEtaFactor (ZMod 2) 1 ^ 2 = invEtaFactor (ZMod 2) 2 := by
      simpa using invEtaFactor_pow_two_pow_zmod (m := 1) le_rfl 1
    have hb : invEtaFactor (ZMod 2) 2 ^ 2 = invEtaFactor (ZMod 2) 4 := by
      simpa using invEtaFactor_pow_two_pow_zmod (m := 1) le_rfl 2
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ha, hb]
  have h8 : etaFactor (ZMod 2) 4 ^ 2 = etaFactor (ZMod 2) 8 := by
    simpa using etaFactor_pow_two_pow_zmod (m := 1) le_rfl 4
  calc etaFactor (ZMod 2) 4 ^ 4 * invEtaFactor (ZMod 2) 1 ^ 4 *
        (invEtaFactor (ZMod 2) 1 * invEtaFactor (ZMod 2) 4)
      = etaFactor (ZMod 2) 4 ^ 2 * (etaFactor (ZMod 2) 4 * invEtaFactor (ZMod 2) 4) *
          (etaFactor (ZMod 2) 4 * invEtaFactor (ZMod 2) 1 ^ 4) * invEtaFactor (ZMod 2) 1 := by
        ring
    _ = etaFactor (ZMod 2) 8 * invEtaFactor (ZMod 2) 1 := by
        rw [h1, h8, etaFactor_mul_invEtaFactor, mul_one, mul_one]

/-- Coefficientwise `Int.ModEq` form of **Theorem `thm:ten` (`eq:ten`)**:
$c\phi_{10}(2n + 1) \equiv [q^n]\bigl(4 \frac{f_8}{f_1}\bigr) \pmod{8}$ for all $n \ge 0$. -/
theorem coeff_cphi_10_two_mul_add_one_mod_8 (n : ℕ) :
    (cphi 10 (2 * n + 1) : ℤ) ≡ coeff n (4 * (etaFactor ℤ 8 * invEtaFactor ℤ 1)) [ZMOD 8] := by
  have h := congrArg (coeff n) odd_part_cphi_10_zmod_8_eq
  rw [← map_CPhi (Int.castRingHom (ZMod 8)), dissect_map,
    ← map_etaFactor (Int.castRingHom (ZMod 8)) 8,
    ← map_invEtaFactor (Int.castRingHom (ZMod 8)) 1,
    ← map_mul, ← map_ofNat (map (Int.castRingHom (ZMod 8))) 4, ← map_mul,
    coeff_map, coeff_map, coeff_dissect, coeff_CPhi] at h
  exact (ZMod.intCast_eq_intCast_iff _ _ 8).mp h

end TheoremTen

/-! ### Concluding Remark 2: Restricted Partitions and $k = 26, 34$ Reductions -/

section ConcludingRemarkTwo

private lemma powerSeriesMk_card_restricted_not_dvd_eq_int {d : ℕ} (hd : 0 < d) :
    PowerSeries.mk (fun n ↦ (#(Nat.Partition.restricted n (¬ d ∣ ·)) : ℤ)) =
      etaFactor ℤ d * invEtaFactor ℤ 1 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  rw [Nat.Partition.powerSeriesMk_card_restricted_eq_powerSeriesMk_card_countRestricted ℤ hd]
  refine (isUnit_etaFactor ℤ 1).mul_right_cancel ?_
  rw [mul_assoc, invEtaFactor_mul_etaFactor, mul_one,
    etaFactor_eq_expand hd.ne', expand_pentagonalSeries_eq_tprod hd.ne', etaFactor_one]
  have hmul := (Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ hd).mul
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ)
  have hprod : (fun i : ℕ ↦ (∑ j ∈ Finset.range d, (X : ℤ⟦X⟧) ^ ((i + 1) * j)) *
      (1 - (X : ℤ⟦X⟧) ^ (i + 1))) = fun i : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (d * (i + 1)) := by
    ext1 i; simp_rw [pow_mul, geom_sum_mul_neg, ← pow_mul, mul_comm (i + 1) d]
  rw [hprod] at hmul
  exact hmul.tprod_eq.symm

/-- Generating function for partitions into parts not divisible by $d > 0$
(`frobenius.tex:791-792`):
$\sum_{n \ge 0} \#\mathrm{restricted}(n, d \nmid \cdot)\, q^n = \frac{f_d}{f_1}$ over any
commutative ring $R$. -/
theorem powerSeriesMk_card_restricted_not_dvd_eq (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d) :
    PowerSeries.mk (fun n ↦ (#(Nat.Partition.restricted n (¬ d ∣ ·)) : R)) =
      etaFactor R d * invEtaFactor R 1 := by
  have h := congrArg (map (Int.castRingHom R)) (powerSeriesMk_card_restricted_not_dvd_eq_int hd)
  have hlhs : map (Int.castRingHom R)
        (PowerSeries.mk (fun n ↦ (#(Nat.Partition.restricted n (¬ d ∣ ·)) : ℤ))) =
      PowerSeries.mk (fun n ↦ (#(Nat.Partition.restricted n (¬ d ∣ ·)) : R)) := by
    ext n; simp
  rwa [hlhs, map_mul, map_etaFactor, map_invEtaFactor] at h

private lemma restrictedCount_not_dvd_eq_card_restricted (d n : ℕ) :
    Nat.Partition.restrictedCount {a : ℕ | ¬ d ∣ a} n =
      #(Nat.Partition.restricted n (¬ d ∣ ·)) := by
  classical
  rw [Nat.Partition.restrictedCount_eq_card_restricted, Fintype.card_coe]
  congr 1

/-- `Nat.Partition.restrictedCount` form of the generating function for partitions into parts not
divisible by $d > 0$: $\sum_{n \ge 0} p_{\{a \mid d \nmid a\}}(n)\, q^n = \frac{f_d}{f_1}$. -/
theorem powerSeriesMk_restrictedCount_not_dvd_eq (R : Type*) [CommRing R] {d : ℕ} (hd : 0 < d) :
    PowerSeries.mk (fun n ↦ (Nat.Partition.restrictedCount {a : ℕ | ¬ d ∣ a} n : R)) =
      etaFactor R d * invEtaFactor R 1 := by
  simp_rw [restrictedCount_not_dvd_eq_card_restricted]
  exact powerSeriesMk_card_restricted_not_dvd_eq R hd

private lemma coeff_four_mul_etaFactor_eight_inv_one (n : ℕ) :
    coeff n (4 * (etaFactor ℤ 8 * invEtaFactor ℤ 1)) =
      4 * (#(Nat.Partition.restricted n (¬ 8 ∣ ·)) : ℤ) := by
  rw [← powerSeriesMk_card_restricted_not_dvd_eq ℤ (d := 8) (by decide)]
  change coeff n (C (4 : ℤ) * _) = _; rw [coeff_C_mul, coeff_mk]

/-- Concluding Remark 2 (`frobenius.tex:791-793`), odd case:
$c\phi_{10}(2n + 1) \equiv 4 \pmod{8}$ if and only if the number of partitions of $n$ with no
part divisible by $8$ is odd. -/
theorem cphi_10_two_mul_add_one_mod_eight_eq_four_iff (n : ℕ) :
    (cphi 10 (2 * n + 1) : ℤ) ≡ 4 [ZMOD 8] ↔ Odd (#(Nat.Partition.restricted n (¬ 8 ∣ ·))) := by
  have h := coeff_cphi_10_two_mul_add_one_mod_8 n
  rw [coeff_four_mul_etaFactor_eight_inv_one] at h
  have hiff : 4 * (#(Nat.Partition.restricted n (¬ 8 ∣ ·)) : ℤ) ≡ 4 [ZMOD 8] ↔
      Odd (#(Nat.Partition.restricted n (¬ 8 ∣ ·))) := by
    rw [Int.modEq_iff_dvd]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨-(k : ℤ), by rw [hk]; push_cast; ring⟩⟩
    rcases Nat.even_or_odd (#(Nat.Partition.restricted n (¬ 8 ∣ ·))) with ⟨k, hk⟩ | ho
    · rw [hk] at ht; push_cast at ht; omega
    · exact ho
  exact ⟨fun hc ↦ hiff.mp (h.symm.trans hc), fun ho ↦ h.trans (hiff.mpr ho)⟩

/-- Concluding Remark 2 (`frobenius.tex:791-793`), even case:
$c\phi_{10}(2n + 1) \equiv 0 \pmod{8}$ if and only if the number of partitions of $n$ with no
part divisible by $8$ is even. -/
theorem cphi_10_two_mul_add_one_mod_eight_eq_zero_iff (n : ℕ) :
    (cphi 10 (2 * n + 1) : ℤ) ≡ 0 [ZMOD 8] ↔ Even (#(Nat.Partition.restricted n (¬ 8 ∣ ·))) := by
  have h := coeff_cphi_10_two_mul_add_one_mod_8 n
  rw [coeff_four_mul_etaFactor_eight_inv_one] at h
  have hiff : 4 * (#(Nat.Partition.restricted n (¬ 8 ∣ ·)) : ℤ) ≡ 0 [ZMOD 8] ↔
      Even (#(Nat.Partition.restricted n (¬ 8 ∣ ·))) := by
    rw [Int.modEq_iff_dvd]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨-(k : ℤ), by rw [hk]; push_cast; ring⟩⟩
    rcases Nat.even_or_odd (#(Nat.Partition.restricted n (¬ 8 ∣ ·))) with he | ⟨k, hk⟩
    · exact he
    · rw [hk] at ht; push_cast at ht; omega
  exact ⟨fun hc ↦ hiff.mp (h.symm.trans hc), fun he ↦ h.trans (hiff.mpr he)⟩

/-- `Nat.Partition.restrictedCount` form of `cphi_10_two_mul_add_one_mod_eight_eq_four_iff`:
$c\phi_{10}(2n + 1) \equiv 4 \pmod{8}$ if and only if $p_{\{a \mid 8 \nmid a\}}(n)$ is odd. -/
theorem cphi_10_two_mul_add_one_mod_eight_eq_four_iff_restrictedCount (n : ℕ) :
    (cphi 10 (2 * n + 1) : ℤ) ≡ 4 [ZMOD 8] ↔
      Odd (Nat.Partition.restrictedCount {a : ℕ | ¬ 8 ∣ a} n) := by
  rw [restrictedCount_not_dvd_eq_card_restricted]
  exact cphi_10_two_mul_add_one_mod_eight_eq_four_iff n

/-- `Nat.Partition.restrictedCount` form of `cphi_10_two_mul_add_one_mod_eight_eq_zero_iff`:
$c\phi_{10}(2n + 1) \equiv 0 \pmod{8}$ if and only if $p_{\{a \mid 8 \nmid a\}}(n)$ is even. -/
theorem cphi_10_two_mul_add_one_mod_eight_eq_zero_iff_restrictedCount (n : ℕ) :
    (cphi 10 (2 * n + 1) : ℤ) ≡ 0 [ZMOD 8] ↔
      Even (Nat.Partition.restrictedCount {a : ℕ | ¬ 8 ∣ a} n) := by
  rw [restrictedCount_not_dvd_eq_card_restricted]
  exact cphi_10_two_mul_add_one_mod_eight_eq_zero_iff n

/-- Concluding Remark 2 (`frobenius.tex:793-797`), $k = 26 \pmod{8}$ reduction in `(ZMod 8)⟦X⟧`:
$\sum_{n \ge 0} c\phi_{26}(2n + 1) q^n \equiv 4 \frac{f_4^4}{f_1^4} \mathrm{C}\Phi_{13}(q)
\pmod{8}$. -/
theorem odd_part_cphi_26_zmod_8 :
    dissect 2 1 (CPhi (ZMod 8) 26) =
      4 * (etaFactor (ZMod 8) 4 ^ 4 * invEtaFactor (ZMod 8) 1 ^ 4) * CPhi (ZMod 8) 13 :=
  odd_part_cphi_mod_two_pow_zmod (m := 3) (k := 26) (by decide) (by decide)

/-- Coefficientwise `Int.ModEq` form of `odd_part_cphi_26_zmod_8`:
$c\phi_{26}(2n + 1) \equiv [q^n]\bigl(4 \frac{f_4^4}{f_1^4} \mathrm{C}\Phi_{13}(q)\bigr)
\pmod{8}$. -/
theorem coeff_cphi_26_two_mul_add_one_mod_8 (n : ℕ) :
    (cphi 26 (2 * n + 1) : ℤ) ≡
      coeff n (4 * (etaFactor ℤ 4 ^ 4 * invEtaFactor ℤ 1 ^ 4) * CPhi ℤ 13) [ZMOD 8] := by
  simpa using coeff_cphi_two_mul_add_one_modEq (m := 3) (k := 26) (by decide) (by decide) n

/-- Modulo-$2$ dependence for $k = 26$ (`frobenius.tex:793-797`) in `(ZMod 8)⟦X⟧`: replacing
$\mathrm{C}\Phi_{13}(q)$ by any series $g$ with the same reduction modulo $2$ leaves
$4 \frac{f_4^4}{f_1^4} g(q)$ unchanged modulo $8$. -/
theorem odd_part_cphi_26_zmod_8_of_mod_two {g : (ZMod 8)⟦X⟧}
    (hg : map (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) (CPhi (ZMod 8) 13) =
      map (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) g) :
    dissect 2 1 (CPhi (ZMod 8) 26) =
      4 * (etaFactor (ZMod 8) 4 ^ 4 * invEtaFactor (ZMod 8) 1 ^ 4) * g := by
  rw [odd_part_cphi_26_zmod_8, mul_assoc (4 : (ZMod 8)⟦X⟧), mul_assoc (4 : (ZMod 8)⟦X⟧)]
  simp_rw [show ∀ x : (ZMod 8)⟦X⟧, (4 : (ZMod 8)⟦X⟧) * x = (4 : ℕ) • x from
    fun x ↦ (nsmul_eq_mul 4 x).symm]
  refine four_nsmul_eq_of_map_zmod2_zmod8 ?_
  simp only [map_mul]; congr 1

/-- Coefficientwise `Int.ModEq` form of modulo-$2$ dependence for $k = 26$: any integer power
series $g$ congruent to $\mathrm{C}\Phi_{13}(q)$ modulo $2$ determines $c\phi_{26}(2n + 1)
\pmod{8}$. -/
theorem coeff_cphi_26_two_mul_add_one_mod_8_of_mod_two {g : ℤ⟦X⟧}
    (hg : ∀ k, (cphi 13 k : ℤ) ≡ coeff k g [ZMOD 2]) (n : ℕ) :
    (cphi 26 (2 * n + 1) : ℤ) ≡
      coeff n (4 * (etaFactor ℤ 4 ^ 4 * invEtaFactor ℤ 1 ^ 4) * g) [ZMOD 8] := by
  refine (coeff_cphi_26_two_mul_add_one_mod_8 n).trans ?_
  rw [mul_assoc (4 : ℤ⟦X⟧), mul_assoc (4 : ℤ⟦X⟧)]
  simpa using four_mul_modEq_of_modEq_mul_ten (k := 2)
    (a := etaFactor ℤ 4 ^ 4 * invEtaFactor ℤ 1 ^ 4) (f := CPhi ℤ 13) (g := g)
    (fun r ↦ by simpa only [coeff_CPhi] using hg r) n

/-- Concluding Remark 2 (`frobenius.tex:793-797`), $k = 34 \pmod{16}$ reduction in `(ZMod 16)⟦X⟧`:
$\sum_{n \ge 0} c\phi_{34}(2n + 1) q^n \equiv 4 \frac{f_4^4}{f_1^4} \mathrm{C}\Phi_{17}(q)
\pmod{16}$. -/
theorem odd_part_cphi_34_zmod_16 :
    dissect 2 1 (CPhi (ZMod 16) 34) =
      4 * (etaFactor (ZMod 16) 4 ^ 4 * invEtaFactor (ZMod 16) 1 ^ 4) * CPhi (ZMod 16) 17 :=
  odd_part_cphi_mod_two_pow_zmod (m := 4) (k := 34) (by decide) (by decide)

/-- Coefficientwise `Int.ModEq` form of `odd_part_cphi_34_zmod_16`:
$c\phi_{34}(2n + 1) \equiv [q^n]\bigl(4 \frac{f_4^4}{f_1^4} \mathrm{C}\Phi_{17}(q)\bigr)
\pmod{16}$. -/
theorem coeff_cphi_34_two_mul_add_one_mod_16 (n : ℕ) :
    (cphi 34 (2 * n + 1) : ℤ) ≡
      coeff n (4 * (etaFactor ℤ 4 ^ 4 * invEtaFactor ℤ 1 ^ 4) * CPhi ℤ 17) [ZMOD 16] := by
  simpa using coeff_cphi_two_mul_add_one_modEq (m := 4) (k := 34) (by decide) (by decide) n

/-- Modulo-$4$ dependence for $k = 34$ (`frobenius.tex:793-797`) in `(ZMod 16)⟦X⟧`: replacing
$\mathrm{C}\Phi_{17}(q)$ by any series $g$ with the same reduction modulo $4$ leaves
$4 \frac{f_4^4}{f_1^4} g(q)$ unchanged modulo $16$. -/
theorem odd_part_cphi_34_zmod_16_of_mod_four {g : (ZMod 16)⟦X⟧}
    (hg : map (ZMod.castHom (by decide : 4 ∣ 16) (ZMod 4)) (CPhi (ZMod 16) 17) =
      map (ZMod.castHom (by decide : 4 ∣ 16) (ZMod 4)) g) :
    dissect 2 1 (CPhi (ZMod 16) 34) =
      4 * (etaFactor (ZMod 16) 4 ^ 4 * invEtaFactor (ZMod 16) 1 ^ 4) * g := by
  rw [odd_part_cphi_34_zmod_16, mul_assoc (4 : (ZMod 16)⟦X⟧), mul_assoc (4 : (ZMod 16)⟦X⟧)]
  simp_rw [show ∀ x : (ZMod 16)⟦X⟧, (4 : (ZMod 16)⟦X⟧) * x = (16 / 4 : ℕ) • x from
    fun x ↦ by rw [nsmul_eq_mul]; norm_num]
  refine nsmul_eq_of_map_zmod_ten (by decide : 4 ∣ 16) ?_
  simp only [map_mul]; congr 1

/-- Coefficientwise `Int.ModEq` form of modulo-$4$ dependence for $k = 34$: any integer power
series $g$ congruent to $\mathrm{C}\Phi_{17}(q)$ modulo $4$ determines $c\phi_{34}(2n + 1)
\pmod{16}$. -/
theorem coeff_cphi_34_two_mul_add_one_mod_16_of_mod_four {g : ℤ⟦X⟧}
    (hg : ∀ k, (cphi 17 k : ℤ) ≡ coeff k g [ZMOD 4]) (n : ℕ) :
    (cphi 34 (2 * n + 1) : ℤ) ≡
      coeff n (4 * (etaFactor ℤ 4 ^ 4 * invEtaFactor ℤ 1 ^ 4) * g) [ZMOD 16] := by
  refine (coeff_cphi_34_two_mul_add_one_mod_16 n).trans ?_
  rw [mul_assoc (4 : ℤ⟦X⟧), mul_assoc (4 : ℤ⟦X⟧)]
  simpa using four_mul_modEq_of_modEq_mul_ten (k := 4)
    (a := etaFactor ℤ 4 ^ 4 * invEtaFactor ℤ 1 ^ 4) (f := CPhi ℤ 17) (g := g)
    (fun r ↦ by simpa only [coeff_CPhi] using hg r) n

end ConcludingRemarkTwo

end Papers.arxiv_2609_11813
