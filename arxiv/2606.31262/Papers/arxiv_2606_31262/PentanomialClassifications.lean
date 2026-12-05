module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, "Several classes of
   permutation pentanomials", arXiv:2606.31262, https://arxiv.org/abs/2606.31262. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31262.EightTermTools

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Classification of Permutation Pentanomials via Roots of Unity

This module formalizes the general root-of-unity permutation pentanomial classifications, formal
numerator/denominator support bounds, and reciprocal invariance results from Sections 1, 2, and 3
of Zhiguo Ding's *"Several classes of permutation pentanomials"* (`arXiv:2606.31262`), proved
under standard Lean axioms:

- Root-of-unity coefficient and subfield/norm-one circle characterizations for primitive $m$-th
  roots of unity ($m \ge 3$ and $m \in \{3, 4, 6\}$), together with existence in $F_{q^2}$ when
  $q \equiv \pm 1 \pmod m$.
- Support cardinality bounds `≤ 2 ^ l` for the formal numerator and denominator when $n$ is a sum
  of $l$ powers of $p$, reflection support preservation, `≤ 8` for `eightTermDPlus` and
  `eightTermDMinus`, and `≤ 5` for `pentanomialB1`, `pentanomialB2`, `pentanomialB3`, and both
  eight-term polynomials when $Q, R, S \equiv \pm 1 \pmod m$.
- Explicit polynomial scaling identities linking `pentanomialB1`, `pentanomialB2`, `pentanomialB3`
  and their degree-$(Q + R + S)$ reflections to `eightTermDPlus` and `eightTermDMinus`.
- Complete permutation classifications `isPermutation_mth_iff`, `isPermutation_mth_prime_iff`,
  `isPermutation_pp5`, and their reciprocal counterparts `isPermutation_mth_reflect_iff`,
  `isPermutation_mth_prime_reflect_iff`, and `isPermutation_pp5_reflect`.

## Source correspondence

- `powermapcoeffs1_followup.tex`:
  `\label{pp-5}` (`isPermutation_pp5_f1`, `isPermutation_pp5_f2`, `isPermutation_pp5`),
  `\label{mth}` (`isPermutation_mth_B1_iff`, `isPermutation_mth_B2_iff`, `isPermutation_mth_iff`),
  `\label{mth'}` (`isPermutation_mth_prime_B2_iff`, `isPermutation_mth_prime_B3_iff`,
  `isPermutation_mth_prime_B1_iff`, `isPermutation_mth_prime_iff`),
  Remark 115 (`isPermutation_mth_reflect_iff`, `isPermutation_mth_prime_reflect_iff`,
  `isPermutation_pp5_reflect`),
  Remark 327 (`support_card_formal_num_denom_le_two_pow`, `support_card_reflect`,
  `support_card_eightTermDPlus_le`, `support_card_eightTermDMinus_le`,
  `support_card_pentanomialB1_le`, `support_card_pentanomialB2_le`,
  `support_card_pentanomialB3_le`, `support_card_eightTermDPlus_le_five_of_modEqPM`,
  `support_card_eightTermDMinus_le_five_of_modEqPM`).
-/

public section

namespace Papers.arxiv_2606_31262

open Polynomial

/-! ### 1. Root-of-Unity Helpers and Existence in $F_{q^2}$ -/

section RootOfUnityHelpers

/-- A primitive $m$-th root of unity with $m \ge 3$ satisfies $v^2 \neq 1$. -/
theorem isPrimitiveRoot_pow_two_ne_one {K : Type*} [Field K] {v : K} {m : ℕ}
    (hv : IsPrimitiveRoot v m) (hm : 3 ≤ m) : v ^ 2 ≠ 1 := fun h ↦ by
  have := Nat.le_of_dvd (by omega) (hv.dvd_of_pow_eq_one 2 h); omega

/-- For $v \neq 0$ with $v^2 \neq 1$, `rootUnityCoeff v = -(v + v⁻¹)`. -/
theorem rootUnityCoeff_eq_neg_add_inv {K : Type*} [Field K] {v : K}
    (hv0 : v ≠ 0) (hv2 : v ^ 2 ≠ 1) : rootUnityCoeff v = -(v + v⁻¹) := by
  have hden : v ^ 3 - v ≠ 0 := by
    rw [show v ^ 3 - v = v * (v ^ 2 - 1) by ring]; exact mul_ne_zero hv0 (sub_ne_zero.mpr hv2)
  rw [rootUnityCoeff_def, div_eq_iff hden]; field_simp [hv0]; ring

/-- For a primitive cube root of unity $v$, `rootUnityCoeff v = 1`. -/
theorem rootUnityCoeff_eq_one_of_three {K : Type*} [Field K] {v : K}
    (hv : IsPrimitiveRoot v 3) : rootUnityCoeff v = 1 := by
  have hden : v ^ 3 - v ≠ 0 := by
    rw [show v ^ 3 - v = v * (v ^ 2 - 1) by ring]
    exact mul_ne_zero (hv.ne_zero (by decide))
      (sub_ne_zero.mpr (isPrimitiveRoot_pow_two_ne_one hv (by decide)))
  rw [rootUnityCoeff_def, div_eq_one_iff_eq hden, show (4 : ℕ) = 3 + 1 from rfl,
    pow_add, hv.pow_eq_one, pow_one, one_mul]

/-- For a primitive fourth root of unity $v$, `rootUnityCoeff v = 0`. -/
theorem rootUnityCoeff_eq_zero_of_four {K : Type*} [Field K] {v : K}
    (hv : IsPrimitiveRoot v 4) : rootUnityCoeff v = 0 := by
  rw [rootUnityCoeff_def, hv.pow_eq_one, sub_self, zero_div]

/-- For a primitive sixth root of unity $v$, `rootUnityCoeff v = -1`. -/
theorem rootUnityCoeff_eq_neg_one_of_six {K : Type*} [Field K] {v : K}
    (hv : IsPrimitiveRoot v 6) : rootUnityCoeff v = -1 := by
  have hden : v ^ 3 - v ≠ 0 := by
    rw [show v ^ 3 - v = v * (v ^ 2 - 1) by ring]
    exact mul_ne_zero (hv.ne_zero (by decide))
      (sub_ne_zero.mpr (isPrimitiveRoot_pow_two_ne_one hv (by decide)))
  have hv3 : v ^ 3 = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
    (by linear_combination hv.pow_eq_one : (v ^ 3 - 1) * (v ^ 3 + 1) = 0)).resolve_left
    (sub_ne_zero.mpr fun h ↦ by
      have := Nat.le_of_dvd (by decide) (hv.dvd_of_pow_eq_one 3 h); omega))
  rw [rootUnityCoeff_def, div_eq_iff hden, show (4 : ℕ) = 3 + 1 from rfl, pow_add, hv3, pow_one]
  ring

private lemma dvd_natCard_sub_one_iff_modEq_one {Fq : Type*} [Field Fq] [Finite Fq] (m : ℕ) :
    m ∣ Nat.card Fq - 1 ↔ (Nat.card Fq : ℤ) ≡ 1 [ZMOD m] := by
  have hq_gt : 1 < Nat.card Fq := Finite.one_lt_card
  rw [Int.modEq_comm, Int.modEq_iff_dvd,
    show (Nat.card Fq : ℤ) - 1 = ((Nat.card Fq - 1 : ℕ) : ℤ) by omega, Int.natCast_dvd_natCast]

private lemma dvd_natCard_add_one_iff_modEq_neg_one {Fq : Type*} (m : ℕ) :
    m ∣ Nat.card Fq + 1 ↔ (Nat.card Fq : ℤ) ≡ -1 [ZMOD m] := by
  rw [Int.modEq_comm, Int.modEq_iff_dvd,
    show (Nat.card Fq : ℤ) - -1 = ((Nat.card Fq + 1 : ℕ) : ℤ) by omega, Int.natCast_dvd_natCast]

/-- If $v \in F_{q^2}$ is a primitive $m$-th root of unity and $q \equiv 1 \pmod m$, then
$v \in F_q$. -/
theorem mem_range_of_isPrimitiveRoot_of_modEq_one
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2] {v : Fq2} {m : ℕ}
    (hv : IsPrimitiveRoot v m) (hq1 : (Nat.card Fq : ℤ) ≡ 1 [ZMOD m]) :
    v ∈ Set.range (algebraMap Fq Fq2) := by
  have hq_gt : 1 < Nat.card Fq := Finite.one_lt_card
  obtain ⟨t, ht⟩ := (dvd_natCard_sub_one_iff_modEq_one (Fq := Fq) m).mpr hq1
  rw [← TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap,
    show Nat.card Fq = m * t + 1 by omega, pow_add, pow_mul, hv.pow_eq_one, one_pow, one_mul,
    pow_one]

/-- If $v \in F_{q^2}$ is a primitive $m$-th root of unity and $q \equiv -1 \pmod m$, then
$v \in \mu_{q+1}$. -/
theorem mem_muSet_of_isPrimitiveRoot_of_modEq_neg_one
    {Fq Fq2 : Type*} [CommMonoid Fq2] {v : Fq2} {m : ℕ}
    (hv : IsPrimitiveRoot v m) (hqm1 : (Nat.card Fq : ℤ) ≡ -1 [ZMOD m]) :
    v ∈ muSet Fq Fq2 := by
  obtain ⟨t, ht⟩ := (dvd_natCard_add_one_iff_modEq_neg_one (Fq := Fq) m).mpr hqm1
  rw [mem_muSet, ht, pow_mul, hv.pow_eq_one, one_pow]

/-- For $m > 0$ and a primitive $m$-th root of unity $v \in F_{q^2}$, $v \in F_q$ if and only if
$q \equiv 1 \pmod m$. -/
theorem mem_range_iff_modEq_one_of_isPrimitiveRoot
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2] {v : Fq2} {m : ℕ}
    (hm : 0 < m) (hv : IsPrimitiveRoot v m) :
    v ∈ Set.range (algebraMap Fq Fq2) ↔ (Nat.card Fq : ℤ) ≡ 1 [ZMOD m] := by
  refine ⟨fun hmem ↦ ?_, mem_range_of_isPrimitiveRoot_of_modEq_one hv⟩
  have hq_gt : 1 < Nat.card Fq := Finite.one_lt_card
  have hvq := (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap v).mpr hmem
  have hv_qm1 : v ^ (Nat.card Fq - 1) = 1 := mul_right_cancel₀ (hv.ne_zero hm.ne')
    (by rw [← pow_succ, Nat.sub_add_cancel (by omega), hvq, one_mul])
  exact (dvd_natCard_sub_one_iff_modEq_one m).mp (hv.dvd_of_pow_eq_one _ hv_qm1)

/-- For a primitive $m$-th root of unity $v \in F_{q^2}$, $v \in \mu_{q+1}$ if and only if
$q \equiv -1 \pmod m$. -/
theorem mem_muSet_iff_modEq_neg_one_of_isPrimitiveRoot
    {Fq Fq2 : Type*} [CommMonoid Fq2] {v : Fq2} {m : ℕ} (hv : IsPrimitiveRoot v m) :
    v ∈ muSet Fq Fq2 ↔ (Nat.card Fq : ℤ) ≡ -1 [ZMOD m] :=
  ⟨fun hmu ↦ (dvd_natCard_add_one_iff_modEq_neg_one m).mp
    (hv.dvd_of_pow_eq_one _ (mem_muSet.mp hmu)),
    mem_muSet_of_isPrimitiveRoot_of_modEq_neg_one hv⟩

/-- For $m \ge 3$, an integer cannot be simultaneously congruent to $1$ and $-1$ modulo $m$. -/
theorem not_modEq_one_and_neg_one {m : ℕ} (hm : 3 ≤ m) (a : ℤ) :
    ¬ (a ≡ 1 [ZMOD m] ∧ a ≡ -1 [ZMOD m]) := by
  rintro ⟨h1, hm1⟩
  have hdvd : (m : ℤ) ∣ -1 - 1 := Int.modEq_iff_dvd.mp (h1.symm.trans hm1)
  have hle : m ≤ 2 := Nat.le_of_dvd (by decide)
    (Int.natCast_dvd_natCast.mp (dvd_neg.mp (by simpa using hdvd)))
  omega

/-- Over a quadratic extension $F_{q^2} / F_q$, if $v \in F_{q^2}$ is a primitive $m$-th root of
unity with $m > 0$, then $q^2 \equiv 1 \pmod m$. -/
theorem natCard_sq_modEq_one_of_isPrimitiveRoot
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {v : Fq2} {m : ℕ} (hm : 0 < m)
    (hv : IsPrimitiveRoot v m) : Nat.card Fq ^ 2 ≡ 1 [MOD m] := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  let _ : Fintype Fq2ˣ := Fintype.ofFinite Fq2ˣ
  have hq_gt : 1 < Nat.card Fq := Finite.one_lt_card
  have hcard_u : Fintype.card Fq2ˣ = Nat.card Fq ^ 2 - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units,
      Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2), hdeg]
  have hv_pow : v ^ (Nat.card Fq ^ 2 - 1) = 1 := by
    rw [← hcard_u]
    simpa only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
      (pow_card_eq_one : Units.mk0 v (hv.ne_zero hm.ne') ^ Fintype.card Fq2ˣ = 1)
  obtain ⟨t, ht⟩ := hv.dvd_of_pow_eq_one _ hv_pow
  have h1 : 1 ≤ Nat.card Fq ^ 2 := by nlinarith
  rw [show Nat.card Fq ^ 2 = 1 + m * t by omega]
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr ⟨t, rfl⟩ : m * t ≡ 0 [MOD m]).add_left 1

/-- Over a quadratic extension $F_{q^2} / F_q$, if $q \equiv \pm 1 \pmod m$, then $F_{q^2}$
contains a primitive $m$-th root of unity. -/
theorem exists_isPrimitiveRoot_fq2_of_modEqPM
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {m : ℕ} (hqm : modEqPM m (Nat.card Fq) 1) :
    ∃ v : Fq2, IsPrimitiveRoot v m := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  have hq_gt : 1 < Nat.card Fq := Finite.one_lt_card
  have hdvd_sq : m ∣ Nat.card Fq ^ 2 - 1 := by
    rw [show Nat.card Fq ^ 2 - 1 = (Nat.card Fq - 1) * (Nat.card Fq + 1) by
      zify [show 1 ≤ Nat.card Fq by omega, show 1 ≤ Nat.card Fq ^ 2 by nlinarith]; ring]
    rcases (modEqPM_iff m (Nat.card Fq) 1).mp hqm with h1 | hm1
    · exact dvd_mul_of_dvd_left ((dvd_natCard_sub_one_iff_modEq_one m).mpr h1) _
    · exact dvd_mul_of_dvd_right ((dvd_natCard_add_one_iff_modEq_neg_one m).mpr hm1) _
  rw [← hdeg, ← Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2)] at hdvd_sq
  exact TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one hdvd_sq

end RootOfUnityHelpers

/-! ### 2. Formal Numerator, Denominator, and Pentanomial Support Bounds -/

section SupportBounds

private lemma support_subset_of_coeff_eq_zero {K : Type*} [Semiring K] (p : K[X]) (S : Finset ℕ)
    (h : ∀ m, m ∉ S → p.coeff m = 0) : p.support ⊆ S := fun m hm ↦ by
  by_contra hmS; exact Polynomial.mem_support_iff.mp hm (h m hmS)

private lemma support_card_le_of_coeff_eq_zero {K : Type*} [Semiring K] (p : K[X]) (S : Finset ℕ)
    (h : ∀ m, m ∉ S → p.coeff m = 0) : p.support.card ≤ S.card :=
  Finset.card_le_card (support_subset_of_coeff_eq_zero p S h)

private lemma coeff_finset_sum {K ι : Type*} [Semiring K] (s : Finset ι) (f : ι → K[X])
    (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.cons_induction <;> simp [*]

private lemma support_linear_pow_sum_prime_pow_subset {K : Type*} [CommRing K] {p : ℕ}
    (hp : p.Prime) [CharP K p] (a b : K) (l : ℕ) (e : Fin l → ℕ) :
    ((C a * X + C b : K[X]) ^ (∑ j : Fin l, p ^ e j)).support ⊆
      (Finset.univ : Finset (Fin l)).powerset.image (fun t ↦ ∑ j ∈ t, p ^ e j) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have hpow : (C a * X + C b : K[X]) ^ (∑ j : Fin l, p ^ e j) =
      ∏ j : Fin l, (C (a ^ p ^ e j) * X ^ p ^ e j + C (b ^ p ^ e j)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [add_pow_char_pow, mul_pow, ← C_pow, ← C_pow]
  rw [hpow, Finset.prod_add]
  refine support_subset_of_coeff_eq_zero _ _ fun m hm ↦ ?_
  rw [coeff_finset_sum]; refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod C, ← map_prod C,
    show (∏ j ∈ t, (X : K[X]) ^ p ^ e j) = X ^ (∑ j ∈ t, p ^ e j) from
      Finset.prod_pow_eq_pow_sum _ _ _,
    show C (∏ j ∈ t, a ^ p ^ e j) * X ^ (∑ j ∈ t, p ^ e j) *
      C (∏ j ∈ Finset.univ \ t, b ^ p ^ e j) =
      C ((∏ j ∈ t, a ^ p ^ e j) * (∏ j ∈ Finset.univ \ t, b ^ p ^ e j)) *
        X ^ (∑ j ∈ t, p ^ e j) by rw [C_mul]; ring,
    coeff_C_mul, coeff_X_pow]
  have hne : m ≠ ∑ j ∈ t, p ^ e j := fun heq ↦ hm (Finset.mem_image.mpr ⟨t, ht, heq.symm⟩)
  simp [hne]

/-- Over a commutative ring of prime characteristic $p$, when $n = \sum_{j < l} p^{e_j}$ is a sum
of $l$ powers of $p$, both $-v (v X + 1)^n + (X + v)^n$ and $(v X + 1)^n - v (X + v)^n$ have at
most $2^l$ nonzero terms. -/
theorem support_card_formal_num_denom_le_two_pow {K : Type*} [CommRing K] {p : ℕ}
    (hp : p.Prime) [CharP K p] (l : ℕ) (e : Fin l → ℕ) (v : K) :
    let n : ℕ := ∑ j : Fin l, p ^ e j
    (-C v * (C v * X + 1) ^ n + (X + C v) ^ n).support.card ≤ 2 ^ l ∧
      ((C v * X + 1) ^ n - C v * (X + C v) ^ n).support.card ≤ 2 ^ l := by
  classical
  intro n
  set S := (Finset.univ : Finset (Fin l)).powerset.image (fun t ↦ ∑ j ∈ t, p ^ e j)
  have hS_card : S.card ≤ 2 ^ l :=
    Finset.card_image_le.trans (by rw [Finset.card_powerset, Finset.card_fin])
  have hA : ((C v * X + 1 : K[X]) ^ n).support ⊆ S := by
    simpa only [C_1] using support_linear_pow_sum_prime_pow_subset hp v 1 l e
  have hB : ((X + C v : K[X]) ^ n).support ⊆ S := by
    simpa only [C_1, one_mul] using support_linear_pow_sum_prime_pow_subset hp 1 v l e
  have hA0 (m : ℕ) (hm : m ∉ S) : ((C v * X + 1 : K[X]) ^ n).coeff m = 0 :=
    Polynomial.notMem_support_iff.mp fun h ↦ hm (hA h)
  have hB0 (m : ℕ) (hm : m ∉ S) : ((X + C v : K[X]) ^ n).coeff m = 0 :=
    Polynomial.notMem_support_iff.mp fun h ↦ hm (hB h)
  refine ⟨(support_card_le_of_coeff_eq_zero _ S fun m hm ↦ ?_).trans hS_card,
    (support_card_le_of_coeff_eq_zero _ S fun m hm ↦ ?_).trans hS_card⟩
  · rw [← C_neg, coeff_add, coeff_C_mul, hA0 m hm, hB0 m hm]; ring
  · rw [coeff_sub, coeff_C_mul, hA0 m hm, hB0 m hm]; ring

/-- Reflecting a polynomial at degree $N$ preserves the number of nonzero terms. -/
theorem support_card_reflect {K : Type*} [Semiring K] (p : K[X]) (N : ℕ) :
    (p.reflect N).support.card = p.support.card :=
  le_antisymm (by rw [reflect_support]; exact Finset.card_image_le)
    (by conv_lhs => rw [← reflect_reflect (N := N) (p := p), reflect_support]
        exact Finset.card_image_le)

/-- `eightTermDPlus Q R S v` has at most $8$ nonzero terms. -/
theorem support_card_eightTermDPlus_le {K : Type*} [Ring K] (Q R S : ℕ) (v : K) :
    (eightTermDPlus Q R S v).support.card ≤ 8 := by
  classical
  let T : Finset ℕ := {Q + R + S, Q + R, Q + S, R + S, Q, R, S, 0}
  refine (support_card_le_of_coeff_eq_zero _ T fun m hm ↦ ?_).trans ?_
  · simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; rw [eightTermDPlus_def]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, h1, h2, h3, h4, h5, h6, h7, h8,
      ↓reduceIte, mul_zero, add_zero]
  · repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp

/-- `eightTermDMinus Q R S v` has at most $8$ nonzero terms. -/
theorem support_card_eightTermDMinus_le {K : Type*} [Ring K] (Q R S : ℕ) (v : K) :
    (eightTermDMinus Q R S v).support.card ≤ 8 := by
  classical
  let T : Finset ℕ := {Q + R + S, Q + R, Q + S, R + S, Q, R, S, 0}
  refine (support_card_le_of_coeff_eq_zero _ T fun m hm ↦ ?_).trans ?_
  · simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; rw [eightTermDMinus_def]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, h1, h2, h3, h4, h5, h6, h7, h8,
      ↓reduceIte, mul_zero, add_zero]
  · repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp

/-- `pentanomialB1 Q R S b` has at most $5$ nonzero terms. -/
theorem support_card_pentanomialB1_le {K : Type*} [Ring K] (Q R S : ℕ) (b : K) :
    (pentanomialB1 Q R S b).support.card ≤ 5 := by
  classical
  let T : Finset ℕ := {Q + R + S, Q, R, S, 0}
  refine (support_card_le_of_coeff_eq_zero _ T fun m hm ↦ ?_).trans ?_
  · simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases hm with ⟨h1, h2, h3, h4, h5⟩
    rw [pentanomialB1_def]; simp [coeff_X_pow, coeff_C, h1, h2, h3, h4, h5]
  · repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp

/-- `pentanomialB2 Q R S b` has at most $5$ nonzero terms. -/
theorem support_card_pentanomialB2_le {K : Type*} [Ring K] (Q R S : ℕ) (b : K) :
    (pentanomialB2 Q R S b).support.card ≤ 5 := by
  classical
  let T : Finset ℕ := {Q + R, Q + S, R + S, S, 0}
  refine (support_card_le_of_coeff_eq_zero _ T fun m hm ↦ ?_).trans ?_
  · simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rcases hm with ⟨h1, h2, h3, h4, h5⟩
    rw [pentanomialB2_def]; simp [coeff_C_mul, coeff_X_pow, coeff_one, h1, h2, h3, h4, h5]
  · repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp

/-- `pentanomialB3 Q R S b` has at most $5$ nonzero terms. -/
theorem support_card_pentanomialB3_le {K : Type*} [Ring K] (Q R S : ℕ) (b : K) :
    (pentanomialB3 Q R S b).support.card ≤ 5 := by
  rw [pentanomialB3_eq_pentanomialB2]; exact support_card_pentanomialB2_le R S Q b

end SupportBounds

/-! ### 3. Polynomial Scaling Identities Connecting Pentanomials and Eight-Term Polynomials -/

section ScalingIdentities

/-- Permuting $(Q, R, S) \mapsto (S, R, Q)$ sends `pentanomialB3` to `pentanomialB2`. -/
theorem pentanomialB3_swap_eq_pentanomialB2 {K : Type*} [Ring K] (Q R S : ℕ) (b : K) :
    pentanomialB3 S R Q b = pentanomialB2 Q R S b := by
  rw [pentanomialB3_def, pentanomialB2_def, add_comm R Q, add_comm S R, add_comm S Q]; abel

private lemma reflect_X_pow_of_le {K : Type*} [CommSemiring K] {k N : ℕ} (hk : k ≤ N) :
    (X ^ k : K[X]).reflect N = X ^ (N - k) := by
  have hmul := reflect_mul (X ^ k : K[X]) 1 (natDegree_X_pow_le k)
    (by simp : (1 : K[X]).natDegree ≤ N - k)
  rw [mul_one, Nat.add_sub_of_le hk] at hmul
  have hXk : (X ^ k : K[X]).reflect k = 1 := by
    simpa only [Nat.mul_one, reflect_one_X, one_pow] using reflect_pow (X : K[X]) natDegree_X_le k
  rw [hmul, hXk, reflect_one, one_mul]

private lemma reflect_sub_local {K : Type*} [Ring K] (f g : K[X]) (N : ℕ) :
    (f - g).reflect N = f.reflect N - g.reflect N := by ext; simp

/-- Reflection of `pentanomialB1 Q R S b` at degree $Q + R + S$. -/
theorem reflect_pentanomialB1 {K : Type*} [CommRing K] (Q R S : ℕ) (b : K) :
    (pentanomialB1 Q R S b).reflect (Q + R + S) =
      C b * X ^ (Q + R + S) - X ^ (Q + R) - X ^ (Q + S) - X ^ (R + S) + 1 := by
  rw [pentanomialB1_def, reflect_add, reflect_sub_local, reflect_sub_local, reflect_sub_local,
    reflect_X_pow_of_le le_rfl, reflect_X_pow_of_le (by omega : Q ≤ Q + R + S),
    reflect_X_pow_of_le (by omega : R ≤ Q + R + S),
    reflect_X_pow_of_le (by omega : S ≤ Q + R + S), reflect_C, Nat.sub_self,
    show Q + R + S - Q = R + S by omega, show Q + R + S - R = Q + S by omega,
    show Q + R + S - S = Q + R by omega, pow_zero]
  ring

/-- Reflection of `pentanomialB2 Q R S b` at degree $Q + R + S$. -/
theorem reflect_pentanomialB2 {K : Type*} [CommRing K] (Q R S : ℕ) (b : K) :
    (pentanomialB2 Q R S b).reflect (Q + R + S) =
      -X ^ (Q + R + S) + C b * X ^ (Q + R) - X ^ Q - X ^ R + X ^ S := by
  rw [pentanomialB2_def, reflect_sub_local, reflect_add, reflect_sub_local, reflect_sub_local,
    reflect_C_mul, reflect_one, reflect_X_pow_of_le (by omega : Q + R ≤ Q + R + S),
    reflect_X_pow_of_le (by omega : Q + S ≤ Q + R + S),
    reflect_X_pow_of_le (by omega : R + S ≤ Q + R + S),
    reflect_X_pow_of_le (by omega : S ≤ Q + R + S), show Q + R + S - (Q + R) = S by omega,
    show Q + R + S - (Q + S) = R by omega, show Q + R + S - (R + S) = Q by omega,
    show Q + R + S - S = Q + R by omega]
  ring

/-- Reflection of `pentanomialB3 Q R S b` at degree $Q + R + S$. -/
theorem reflect_pentanomialB3 {K : Type*} [CommRing K] (Q R S : ℕ) (b : K) :
    (pentanomialB3 Q R S b).reflect (Q + R + S) =
      -X ^ (Q + R + S) + C b * X ^ (R + S) + X ^ Q - X ^ R - X ^ S := by
  rw [pentanomialB3_eq_pentanomialB2, show Q + R + S = R + S + Q by omega, reflect_pentanomialB2]
  ring

private lemma pow_eq_self_of_modEq_one {M : Type*} [Monoid M] {v : M} {m n : ℕ}
    (hv : v ^ m = 1) (hn : (n : ℤ) ≡ 1 [ZMOD m]) : v ^ n = v := by
  simpa only [pow_one] using pow_eq_pow_of_pow_eq_one_of_modEq hv (Int.natCast_modEq_iff.mp hn)

private lemma pow_eq_inv_of_modEq_neg_one {K : Type*} [Field K] {v : K} {m n : ℕ}
    (hv0 : v ≠ 0) (hv : v ^ m = 1) (hn : (n : ℤ) ≡ -1 [ZMOD m]) : v ^ n = v⁻¹ := by
  have hn1 : ((n + 1 : ℕ) : ℤ) ≡ ((0 : ℕ) : ℤ) [ZMOD m] := by simpa using hn.add_right (1 : ℤ)
  have hpow1 : v ^ (n + 1) = 1 := by
    simpa only [pow_zero] using
      pow_eq_pow_of_pow_eq_one_of_modEq hv (Int.natCast_modEq_iff.mp hn1)
  exact mul_right_cancel₀ hv0 (by rw [← pow_succ, hpow1, inv_mul_cancel₀ hv0])

private lemma v_cubed_sub_v_ne_zero {K : Type*} [Field K] {v : K}
    (hv0 : v ≠ 0) (hv2 : v ^ 2 ≠ 1) : v ^ 3 - v ≠ 0 := by
  rw [show v ^ 3 - v = v * (v ^ 2 - 1) by ring]; exact mul_ne_zero hv0 (sub_ne_zero.mpr hv2)

private lemma one_sub_inv_sq_ne_zero {K : Type*} [Field K] {v : K}
    (hv2 : v ^ 2 ≠ 1) : 1 - v⁻¹ ^ 2 ≠ 0 := by
  rw [inv_pow, sub_ne_zero]; exact fun h ↦ hv2 (inv_eq_one.mp h.symm)

private lemma inv_sub_self_ne_zero {K : Type*} [Field K] {v : K}
    (hv0 : v ≠ 0) (hv2 : v ^ 2 ≠ 1) : v⁻¹ - v ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ hv2 <| mul_right_cancel₀ (inv_ne_zero hv0) <| by
    rw [sq, mul_assoc, mul_inv_cancel₀ hv0, h]; simp

private lemma self_sub_inv_ne_zero {K : Type*} [Field K] {v : K}
    (hv0 : v ≠ 0) (hv2 : v ^ 2 ≠ 1) : v - v⁻¹ ≠ 0 :=
  sub_ne_zero.mpr fun h ↦ inv_sub_self_ne_zero hv0 hv2 (sub_eq_zero.mpr h.symm)

private lemma eq_eightTermDPlus_of_coeffs {K : Type*} [Field K] {Q R S : ℕ} {v d x y z : K}
    (hd : d ≠ 0) (hQ : v ^ Q = x) (hR : v ^ R = y) (hS : v ^ S = z) {P : K[X]}
    {c7 c6 c5 c4 c3 c2 c1 c0 : K}
    (hP : P = C c7 * X ^ (Q + R + S) + C c6 * X ^ (Q + R) + C c5 * X ^ (Q + S) +
      C c4 * X ^ (R + S) + C c3 * X ^ Q + C c2 * X ^ R + C c1 * X ^ S + C c0)
    (h7 : d * c7 = x * y * z - v) (h6 : d * c6 = x * y - z * v) (h5 : d * c5 = x * z - y * v)
    (h4 : d * c4 = y * z - x * v) (h3 : d * c3 = x - y * z * v) (h2 : d * c2 = y - x * z * v)
    (h1 : d * c1 = z - x * y * v) (h0 : d * c0 = 1 - x * y * z * v) :
    P = C d⁻¹ * eightTermDPlus Q R S v := by
  have hmul : C d * P = eightTermDPlus Q R S v := by
    rw [hP, eightTermDPlus_def]; simp only [pow_add, pow_one, hQ, hR, hS]
    rw [← h7, ← h6, ← h5, ← h4, ← h3, ← h2, ← h1, ← h0]; simp only [C_mul]; ring
  rw [← hmul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd, C_1, one_mul]

private lemma eq_eightTermDMinus_of_coeffs {K : Type*} [Field K] {Q R S : ℕ} {v d x y z : K}
    (hd : d ≠ 0) (hQ : v ^ Q = x) (hR : v ^ R = y) (hS : v ^ S = z) {P : K[X]}
    {c7 c6 c5 c4 c3 c2 c1 c0 : K}
    (hP : P = C c7 * X ^ (Q + R + S) + C c6 * X ^ (Q + R) + C c5 * X ^ (Q + S) +
      C c4 * X ^ (R + S) + C c3 * X ^ Q + C c2 * X ^ R + C c1 * X ^ S + C c0)
    (h7 : d * c7 = x * y - z * v) (h6 : d * c6 = x * y * z - v) (h5 : d * c5 = x - y * z * v)
    (h4 : d * c4 = y - x * z * v) (h3 : d * c3 = x * z - y * v) (h2 : d * c2 = y * z - x * v)
    (h1 : d * c1 = 1 - x * y * z * v) (h0 : d * c0 = z - x * y * v) :
    P = C d⁻¹ * eightTermDMinus Q R S v := by
  have hmul : C d * P = eightTermDMinus Q R S v := by
    rw [hP, eightTermDMinus_def]; simp only [pow_add, pow_one, hQ, hR, hS]
    rw [← h7, ← h6, ← h5, ← h4, ← h3, ← h2, ← h1, ← h0]; simp only [C_mul]; ring
  rw [← hmul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd, C_1, one_mul]

/-- When $(Q, R, S) \equiv (1, 1, 1) \pmod m$, `pentanomialB1 Q R S (rootUnityCoeff v)` equals
$(v^3 - v)^{-1} \cdot \mathrm{eightTermDPlus}\, Q\, R\, S\, v$. -/
theorem pentanomialB1_eq_eightTermDPlus_of_one_one_one {K : Type*} [Field K] {Q R S m : ℕ} {v : K}
    (hm : 3 ≤ m) (hv : IsPrimitiveRoot v m)
    (hQ : (Q : ℤ) ≡ 1 [ZMOD m]) (hR : (R : ℤ) ≡ 1 [ZMOD m]) (hS : (S : ℤ) ≡ 1 [ZMOD m]) :
    pentanomialB1 Q R S (rootUnityCoeff v) = C (v ^ 3 - v)⁻¹ * eightTermDPlus Q R S v := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  exact eq_eightTermDPlus_of_coeffs (v_cubed_sub_v_ne_zero hv0 hv2)
    (pow_eq_self_of_modEq_one hv.pow_eq_one hQ) (pow_eq_self_of_modEq_one hv.pow_eq_one hR)
    (pow_eq_self_of_modEq_one hv.pow_eq_one hS)
    (c7 := 1) (c6 := 0) (c5 := 0) (c4 := 0) (c3 := -1) (c2 := -1) (c1 := -1) (c0 := -(v + v⁻¹))
    (by rw [pentanomialB1_def, rootUnityCoeff_eq_neg_add_inv hv0 hv2]
        simp only [C_0, C_1, C_neg]; ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by field_simp [hv0]; ring)

/-- When $(Q, R, S) \equiv (-1, -1, -1) \pmod m$, the reflection of `pentanomialB1` equals
$(1 - v^{-2})^{-1} \cdot \mathrm{eightTermDPlus}\, Q\, R\, S\, v$. -/
theorem reflect_pentanomialB1_eq_eightTermDPlus_of_neg_one {K : Type*} [Field K] {Q R S m : ℕ}
    {v : K} (hm : 3 ≤ m) (hv : IsPrimitiveRoot v m)
    (hQ : (Q : ℤ) ≡ -1 [ZMOD m]) (hR : (R : ℤ) ≡ -1 [ZMOD m]) (hS : (S : ℤ) ≡ -1 [ZMOD m]) :
    (pentanomialB1 Q R S (rootUnityCoeff v)).reflect (Q + R + S) =
      C (1 - v⁻¹ ^ 2)⁻¹ * eightTermDPlus Q R S v := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  exact eq_eightTermDPlus_of_coeffs (one_sub_inv_sq_ne_zero hv2)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hQ)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hR)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hS)
    (c7 := -(v + v⁻¹)) (c6 := -1) (c5 := -1) (c4 := -1) (c3 := 0) (c2 := 0) (c1 := 0) (c0 := 1)
    (by rw [reflect_pentanomialB1, rootUnityCoeff_eq_neg_add_inv hv0 hv2]
        simp only [C_0, C_1, C_neg]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]; ring) (by field_simp [hv0]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]; ring) (by field_simp [hv0]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0])

/-- When $(Q, R, S) \equiv (1, 1, -1) \pmod m$, `pentanomialB2 Q R S (rootUnityCoeff v)` equals
$(v^2 - 1)^{-1} \cdot \mathrm{eightTermDPlus}\, Q\, R\, S\, v$. -/
theorem pentanomialB2_eq_eightTermDPlus_of_one_one_neg_one {K : Type*} [Field K] {Q R S m : ℕ}
    {v : K} (hm : 3 ≤ m) (hv : IsPrimitiveRoot v m)
    (hQ : (Q : ℤ) ≡ 1 [ZMOD m]) (hR : (R : ℤ) ≡ 1 [ZMOD m]) (hS : (S : ℤ) ≡ -1 [ZMOD m]) :
    pentanomialB2 Q R S (rootUnityCoeff v) = C (v ^ 2 - 1)⁻¹ * eightTermDPlus Q R S v := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  exact eq_eightTermDPlus_of_coeffs (sub_ne_zero.mpr hv2)
    (pow_eq_self_of_modEq_one hv.pow_eq_one hQ) (pow_eq_self_of_modEq_one hv.pow_eq_one hR)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hS)
    (c7 := 0) (c6 := 1) (c5 := -1) (c4 := -1) (c3 := 0) (c2 := 0) (c1 := -(v + v⁻¹)) (c0 := -1)
    (by rw [pentanomialB2_def, rootUnityCoeff_eq_neg_add_inv hv0 hv2]
        simp only [C_0, C_1, C_neg]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]) (by field_simp [hv0]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]; ring) (by field_simp [hv0]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]; ring)

/-- When $(Q, R, S) \equiv (-1, -1, 1) \pmod m$, the negated reflection of `pentanomialB2` equals
$(v^{-1} - v)^{-1} \cdot \mathrm{eightTermDPlus}\, Q\, R\, S\, v$. -/
theorem neg_reflect_pentanomialB2_eq_eightTermDPlus_of_neg_one_neg_one_one {K : Type*} [Field K]
    {Q R S m : ℕ} {v : K} (hm : 3 ≤ m) (hv : IsPrimitiveRoot v m)
    (hQ : (Q : ℤ) ≡ -1 [ZMOD m]) (hR : (R : ℤ) ≡ -1 [ZMOD m]) (hS : (S : ℤ) ≡ 1 [ZMOD m]) :
    C (-1) * (pentanomialB2 Q R S (rootUnityCoeff v)).reflect (Q + R + S) =
      C (v⁻¹ - v)⁻¹ * eightTermDPlus Q R S v := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  exact eq_eightTermDPlus_of_coeffs (inv_sub_self_ne_zero hv0 hv2)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hQ)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hR) (pow_eq_self_of_modEq_one hv.pow_eq_one hS)
    (c7 := 1) (c6 := v + v⁻¹) (c5 := 0) (c4 := 0) (c3 := 1) (c2 := 1) (c1 := -1) (c0 := 0)
    (by rw [reflect_pentanomialB2, rootUnityCoeff_eq_neg_add_inv hv0 hv2]
        simp only [C_0, C_1, C_neg]; ring)
    (by field_simp [hv0]) (by field_simp [hv0]; ring) (by ring) (by ring)
    (by field_simp [hv0]) (by field_simp [hv0]) (by field_simp [hv0]; ring)
    (by field_simp [hv0]; ring)

/-- When $(Q, R, S) \equiv (1, 1, 1) \pmod m$, `pentanomialB2 Q R S (rootUnityCoeff v)` equals
$(v^3 - v)^{-1} \cdot \mathrm{eightTermDMinus}\, Q\, R\, S\, v$. -/
theorem pentanomialB2_eq_eightTermDMinus_of_one_one_one {K : Type*} [Field K] {Q R S m : ℕ}
    {v : K} (hm : 3 ≤ m) (hv : IsPrimitiveRoot v m)
    (hQ : (Q : ℤ) ≡ 1 [ZMOD m]) (hR : (R : ℤ) ≡ 1 [ZMOD m]) (hS : (S : ℤ) ≡ 1 [ZMOD m]) :
    pentanomialB2 Q R S (rootUnityCoeff v) = C (v ^ 3 - v)⁻¹ * eightTermDMinus Q R S v := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  exact eq_eightTermDMinus_of_coeffs (v_cubed_sub_v_ne_zero hv0 hv2)
    (pow_eq_self_of_modEq_one hv.pow_eq_one hQ) (pow_eq_self_of_modEq_one hv.pow_eq_one hR)
    (pow_eq_self_of_modEq_one hv.pow_eq_one hS)
    (c7 := 0) (c6 := 1) (c5 := -1) (c4 := -1) (c3 := 0) (c2 := 0) (c1 := -(v + v⁻¹)) (c0 := -1)
    (by rw [pentanomialB2_def, rootUnityCoeff_eq_neg_add_inv hv0 hv2]
        simp only [C_0, C_1, C_neg]; ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by field_simp [hv0]; ring)
    (by ring)

/-- When $(Q, R, S) \equiv (-1, -1, -1) \pmod m$, the reflection of `pentanomialB2` equals
$(1 - v^{-2})^{-1} \cdot \mathrm{eightTermDMinus}\, Q\, R\, S\, v$. -/
theorem reflect_pentanomialB2_eq_eightTermDMinus_of_neg_one {K : Type*} [Field K] {Q R S m : ℕ}
    {v : K} (hm : 3 ≤ m) (hv : IsPrimitiveRoot v m)
    (hQ : (Q : ℤ) ≡ -1 [ZMOD m]) (hR : (R : ℤ) ≡ -1 [ZMOD m]) (hS : (S : ℤ) ≡ -1 [ZMOD m]) :
    (pentanomialB2 Q R S (rootUnityCoeff v)).reflect (Q + R + S) =
      C (1 - v⁻¹ ^ 2)⁻¹ * eightTermDMinus Q R S v := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  exact eq_eightTermDMinus_of_coeffs (one_sub_inv_sq_ne_zero hv2)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hQ)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hR)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hS)
    (c7 := -1) (c6 := -(v + v⁻¹)) (c5 := 0) (c4 := 0) (c3 := -1) (c2 := -1) (c1 := 1) (c0 := 0)
    (by rw [reflect_pentanomialB2, rootUnityCoeff_eq_neg_add_inv hv0 hv2]
        simp only [C_0, C_1, C_neg]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]; ring) (by field_simp [hv0]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]; ring) (by field_simp [hv0]; ring)
    (by field_simp [hv0]) (by field_simp [hv0]; ring)

/-- When $(Q, R, S) \equiv (1, -1, 1) \pmod m$, the reflection of `pentanomialB3` equals
$(v^2 - 1)^{-1} \cdot \mathrm{eightTermDMinus}\, Q\, R\, S\, v$. -/
theorem reflect_pentanomialB3_eq_eightTermDMinus_of_one_neg_one_one {K : Type*} [Field K]
    {Q R S m : ℕ} {v : K} (hm : 3 ≤ m) (hv : IsPrimitiveRoot v m)
    (hQ : (Q : ℤ) ≡ 1 [ZMOD m]) (hR : (R : ℤ) ≡ -1 [ZMOD m]) (hS : (S : ℤ) ≡ 1 [ZMOD m]) :
    (pentanomialB3 Q R S (rootUnityCoeff v)).reflect (Q + R + S) =
      C (v ^ 2 - 1)⁻¹ * eightTermDMinus Q R S v := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  exact eq_eightTermDMinus_of_coeffs (sub_ne_zero.mpr hv2)
    (pow_eq_self_of_modEq_one hv.pow_eq_one hQ) (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hR)
    (pow_eq_self_of_modEq_one hv.pow_eq_one hS)
    (c7 := -1) (c6 := 0) (c5 := 0) (c4 := -(v + v⁻¹)) (c3 := 1) (c2 := -1) (c1 := -1) (c0 := 0)
    (by rw [reflect_pentanomialB3, rootUnityCoeff_eq_neg_add_inv hv0 hv2]
        simp only [C_0, C_1, C_neg]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]; ring) (by field_simp [hv0]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]) (by field_simp [hv0]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]; ring)

/-- When $(Q, R, S) \equiv (-1, 1, -1) \pmod m$, `pentanomialB3 Q R S (rootUnityCoeff v)` equals
$(v - v^{-1})^{-1} \cdot \mathrm{eightTermDMinus}\, Q\, R\, S\, v$. -/
theorem pentanomialB3_eq_eightTermDMinus_of_neg_one_one_neg_one {K : Type*} [Field K]
    {Q R S m : ℕ} {v : K} (hm : 3 ≤ m) (hv : IsPrimitiveRoot v m)
    (hQ : (Q : ℤ) ≡ -1 [ZMOD m]) (hR : (R : ℤ) ≡ 1 [ZMOD m]) (hS : (S : ℤ) ≡ -1 [ZMOD m]) :
    pentanomialB3 Q R S (rootUnityCoeff v) = C (v - v⁻¹)⁻¹ * eightTermDMinus Q R S v := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  exact eq_eightTermDMinus_of_coeffs (self_sub_inv_ne_zero hv0 hv2)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hQ) (pow_eq_self_of_modEq_one hv.pow_eq_one hR)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hS)
    (c7 := 0) (c6 := -1) (c5 := -1) (c4 := 1) (c3 := -(v + v⁻¹)) (c2 := 0) (c1 := 0) (c0 := -1)
    (by rw [pentanomialB3_def, rootUnityCoeff_eq_neg_add_inv hv0 hv2]
        simp only [C_0, C_1, C_neg]; ring)
    (by ring) (by field_simp [hv0]; ring) (by field_simp [hv0]; ring) (by field_simp [hv0])
    (by field_simp [hv0]; ring) (by field_simp [hv0]; ring) (by field_simp [hv0]; ring)
    (by field_simp [hv0]; ring)

/-- When $(Q, R, S) \equiv (1, 1, -1) \pmod m$, `pentanomialB1 Q R S (rootUnityCoeff v)` equals
$(v^2 - 1)^{-1} \cdot \mathrm{eightTermDMinus}\, Q\, R\, S\, v$. -/
theorem pentanomialB1_eq_eightTermDMinus_of_one_one_neg_one {K : Type*} [Field K] {Q R S m : ℕ}
    {v : K} (hm : 3 ≤ m) (hv : IsPrimitiveRoot v m)
    (hQ : (Q : ℤ) ≡ 1 [ZMOD m]) (hR : (R : ℤ) ≡ 1 [ZMOD m]) (hS : (S : ℤ) ≡ -1 [ZMOD m]) :
    pentanomialB1 Q R S (rootUnityCoeff v) = C (v ^ 2 - 1)⁻¹ * eightTermDMinus Q R S v := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  exact eq_eightTermDMinus_of_coeffs (sub_ne_zero.mpr hv2)
    (pow_eq_self_of_modEq_one hv.pow_eq_one hQ) (pow_eq_self_of_modEq_one hv.pow_eq_one hR)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hS)
    (c7 := 1) (c6 := 0) (c5 := 0) (c4 := 0) (c3 := -1) (c2 := -1) (c1 := -1) (c0 := -(v + v⁻¹))
    (by rw [pentanomialB1_def, rootUnityCoeff_eq_neg_add_inv hv0 hv2]
        simp only [C_0, C_1, C_neg]; ring)
    (by field_simp [hv0]) (by field_simp [hv0]; ring) (by field_simp [hv0]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]; ring) (by field_simp [hv0]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]; ring)

/-- When $(Q, R, S) \equiv (-1, -1, 1) \pmod m$, the negated reflection of `pentanomialB1` equals
$(v^{-1} - v)^{-1} \cdot \mathrm{eightTermDMinus}\, Q\, R\, S\, v$. -/
theorem neg_reflect_pentanomialB1_eq_eightTermDMinus_of_neg_one_neg_one_one {K : Type*} [Field K]
    {Q R S m : ℕ} {v : K} (hm : 3 ≤ m) (hv : IsPrimitiveRoot v m)
    (hQ : (Q : ℤ) ≡ -1 [ZMOD m]) (hR : (R : ℤ) ≡ -1 [ZMOD m]) (hS : (S : ℤ) ≡ 1 [ZMOD m]) :
    C (-1) * (pentanomialB1 Q R S (rootUnityCoeff v)).reflect (Q + R + S) =
      C (v⁻¹ - v)⁻¹ * eightTermDMinus Q R S v := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  exact eq_eightTermDMinus_of_coeffs (inv_sub_self_ne_zero hv0 hv2)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hQ)
    (pow_eq_inv_of_modEq_neg_one hv0 hv.pow_eq_one hR) (pow_eq_self_of_modEq_one hv.pow_eq_one hS)
    (c7 := v + v⁻¹) (c6 := 1) (c5 := 1) (c4 := 1) (c3 := 0) (c2 := 0) (c1 := 0) (c0 := -1)
    (by rw [reflect_pentanomialB1, rootUnityCoeff_eq_neg_add_inv hv0 hv2]
        simp only [C_0, C_1, C_neg]; ring)
    (by field_simp [hv0]; ring) (by field_simp [hv0]) (by field_simp [hv0])
    (by field_simp [hv0]) (by ring) (by ring) (by field_simp [hv0]; ring)
    (by field_simp [hv0]; ring)

private lemma support_card_le_of_eq_C_inv_mul {K : Type*} [Field K] {P D : K[X]} {d : K}
    (hd : d ≠ 0) (h : P = C d⁻¹ * D) : D.support.card ≤ P.support.card := by
  have hD : D = C d * P := by rw [h, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hd, C_1, one_mul]
  rw [hD]; exact support_card_le_of_coeff_eq_zero _ P.support fun i hi ↦ by
    rw [coeff_C_mul, Polynomial.notMem_support_iff.mp hi, mul_zero]

private lemma eightTermDPlus_swap_QR {K : Type*} [CommRing K] (Q R S : ℕ) (v : K) :
    eightTermDPlus Q R S v = eightTermDPlus R Q S v := by
  rw [eightTermDPlus_def, eightTermDPlus_def, add_comm Q R]; ring

private lemma eightTermDPlus_swap_RS {K : Type*} [CommRing K] (Q R S : ℕ) (v : K) :
    eightTermDPlus Q R S v = eightTermDPlus Q S R v := by
  rw [eightTermDPlus_def, eightTermDPlus_def, show Q + R + S = Q + S + R by omega, add_comm R S]
  ring

private lemma eightTermDMinus_swap_QR {K : Type*} [CommRing K] (Q R S : ℕ) (v : K) :
    eightTermDMinus Q R S v = eightTermDMinus R Q S v := by
  rw [eightTermDMinus_def, eightTermDMinus_def, add_comm Q R]; ring

/-- When $v$ is a primitive $m$-th root of unity ($m \ge 3$) and $Q, R, S \equiv \pm 1 \pmod m$,
both `eightTermDPlus Q R S v` and its degree-$(Q + R + S)$ reflection have at most $5$ terms. -/
theorem support_card_eightTermDPlus_le_five_of_modEqPM {K : Type*} [Field K] {Q R S m : ℕ}
    {v : K} (hm : 3 ≤ m) (hv : IsPrimitiveRoot v m)
    (hQ : modEqPM m Q 1) (hR : modEqPM m R 1) (hS : modEqPM m S 1) :
    (eightTermDPlus Q R S v).support.card ≤ 5 ∧
      ((eightTermDPlus Q R S v).reflect (Q + R + S)).support.card ≤ 5 := by
  suffices hD : (eightTermDPlus Q R S v).support.card ≤ 5 by
    exact ⟨hD, (support_card_reflect _ _).le.trans hD⟩
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  have h11m1 {a b c : ℕ} (ha : (a : ℤ) ≡ 1 [ZMOD m]) (hb : (b : ℤ) ≡ 1 [ZMOD m])
      (hc : (c : ℤ) ≡ -1 [ZMOD m]) : (eightTermDPlus a b c v).support.card ≤ 5 :=
    (support_card_le_of_eq_C_inv_mul (sub_ne_zero.mpr hv2)
      (pentanomialB2_eq_eightTermDPlus_of_one_one_neg_one hm hv ha hb hc)).trans
      (support_card_pentanomialB2_le _ _ _ _)
  have hm1m11 {a b c : ℕ} (ha : (a : ℤ) ≡ -1 [ZMOD m]) (hb : (b : ℤ) ≡ -1 [ZMOD m])
      (hc : (c : ℤ) ≡ 1 [ZMOD m]) : (eightTermDPlus a b c v).support.card ≤ 5 :=
    (support_card_le_of_eq_C_inv_mul (inv_sub_self_ne_zero hv0 hv2)
      (neg_reflect_pentanomialB2_eq_eightTermDPlus_of_neg_one_neg_one_one hm hv ha hb hc)).trans
      ((support_card_le_of_coeff_eq_zero _ ((pentanomialB2 a b c (rootUnityCoeff v)).reflect
        (a + b + c)).support fun i hi ↦ by
        rw [coeff_C_mul, Polynomial.notMem_support_iff.mp hi, mul_zero]).trans
        ((support_card_reflect _ _).le.trans (support_card_pentanomialB2_le _ _ _ _)))
  rcases (modEqPM_iff m Q 1).mp hQ with hQ1 | hQm1 <;>
    rcases (modEqPM_iff m R 1).mp hR with hR1 | hRm1 <;>
    rcases (modEqPM_iff m S 1).mp hS with hS1 | hSm1
  · exact (support_card_le_of_eq_C_inv_mul (v_cubed_sub_v_ne_zero hv0 hv2)
      (pentanomialB1_eq_eightTermDPlus_of_one_one_one hm hv hQ1 hR1 hS1)).trans
      (support_card_pentanomialB1_le _ _ _ _)
  · exact h11m1 hQ1 hR1 hSm1
  · rw [eightTermDPlus_swap_RS]; exact h11m1 hQ1 hS1 hRm1
  · rw [eightTermDPlus_swap_QR, eightTermDPlus_swap_RS]; exact hm1m11 hRm1 hSm1 hQ1
  · rw [eightTermDPlus_swap_QR, eightTermDPlus_swap_RS]; exact h11m1 hR1 hS1 hQm1
  · rw [eightTermDPlus_swap_RS]; exact hm1m11 hQm1 hSm1 hR1
  · exact hm1m11 hQm1 hRm1 hS1
  · exact (support_card_le_of_eq_C_inv_mul (one_sub_inv_sq_ne_zero hv2)
      (reflect_pentanomialB1_eq_eightTermDPlus_of_neg_one hm hv hQm1 hRm1 hSm1)).trans
      ((support_card_reflect _ _).le.trans (support_card_pentanomialB1_le _ _ _ _))

/-- When $v$ is a primitive $m$-th root of unity ($m \ge 3$) and $Q, R, S \equiv \pm 1 \pmod m$,
both `eightTermDMinus Q R S v` and its degree-$(Q + R + S)$ reflection have at most $5$ terms. -/
theorem support_card_eightTermDMinus_le_five_of_modEqPM {K : Type*} [Field K] {Q R S m : ℕ}
    {v : K} (hm : 3 ≤ m) (hv : IsPrimitiveRoot v m)
    (hQ : modEqPM m Q 1) (hR : modEqPM m R 1) (hS : modEqPM m S 1) :
    (eightTermDMinus Q R S v).support.card ≤ 5 ∧
      ((eightTermDMinus Q R S v).reflect (Q + R + S)).support.card ≤ 5 := by
  suffices hD : (eightTermDMinus Q R S v).support.card ≤ 5 by
    exact ⟨hD, (support_card_reflect _ _).le.trans hD⟩
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  have h1m11 {a b c : ℕ} (ha : (a : ℤ) ≡ 1 [ZMOD m]) (hb : (b : ℤ) ≡ -1 [ZMOD m])
      (hc : (c : ℤ) ≡ 1 [ZMOD m]) : (eightTermDMinus a b c v).support.card ≤ 5 :=
    (support_card_le_of_eq_C_inv_mul (sub_ne_zero.mpr hv2)
      (reflect_pentanomialB3_eq_eightTermDMinus_of_one_neg_one_one hm hv ha hb hc)).trans
      ((support_card_reflect _ _).le.trans (support_card_pentanomialB3_le _ _ _ _))
  have hm11m1 {a b c : ℕ} (ha : (a : ℤ) ≡ -1 [ZMOD m]) (hb : (b : ℤ) ≡ 1 [ZMOD m])
      (hc : (c : ℤ) ≡ -1 [ZMOD m]) : (eightTermDMinus a b c v).support.card ≤ 5 :=
    (support_card_le_of_eq_C_inv_mul (self_sub_inv_ne_zero hv0 hv2)
      (pentanomialB3_eq_eightTermDMinus_of_neg_one_one_neg_one hm hv ha hb hc)).trans
      (support_card_pentanomialB3_le _ _ _ _)
  rcases (modEqPM_iff m Q 1).mp hQ with hQ1 | hQm1 <;>
    rcases (modEqPM_iff m R 1).mp hR with hR1 | hRm1 <;>
    rcases (modEqPM_iff m S 1).mp hS with hS1 | hSm1
  · exact (support_card_le_of_eq_C_inv_mul (v_cubed_sub_v_ne_zero hv0 hv2)
      (pentanomialB2_eq_eightTermDMinus_of_one_one_one hm hv hQ1 hR1 hS1)).trans
      (support_card_pentanomialB2_le _ _ _ _)
  · exact (support_card_le_of_eq_C_inv_mul (sub_ne_zero.mpr hv2)
      (pentanomialB1_eq_eightTermDMinus_of_one_one_neg_one hm hv hQ1 hR1 hSm1)).trans
      (support_card_pentanomialB1_le _ _ _ _)
  · exact h1m11 hQ1 hRm1 hS1
  · rw [eightTermDMinus_swap_QR]; exact hm11m1 hRm1 hQ1 hSm1
  · rw [eightTermDMinus_swap_QR]; exact h1m11 hR1 hQm1 hS1
  · exact hm11m1 hQm1 hR1 hSm1
  · exact (support_card_le_of_eq_C_inv_mul (inv_sub_self_ne_zero hv0 hv2)
      (neg_reflect_pentanomialB1_eq_eightTermDMinus_of_neg_one_neg_one_one hm hv hQm1 hRm1
        hS1)).trans
      ((support_card_le_of_coeff_eq_zero _ ((pentanomialB1 Q R S (rootUnityCoeff v)).reflect
        (Q + R + S)).support fun i hi ↦ by
        rw [coeff_C_mul, Polynomial.notMem_support_iff.mp hi, mul_zero]).trans
        ((support_card_reflect _ _).le.trans (support_card_pentanomialB1_le _ _ _ _)))
  · exact (support_card_le_of_eq_C_inv_mul (one_sub_inv_sq_ne_zero hv2)
      (reflect_pentanomialB2_eq_eightTermDMinus_of_neg_one hm hv hQm1 hRm1 hSm1)).trans
      ((support_card_reflect _ _).le.trans (support_card_pentanomialB2_le _ _ _ _))

end ScalingIdentities

/-! ### 4. Permutation Pentanomial Classifications and Reciprocal Invariance -/

section PentanomialClassifications

private lemma mem_range_or_muSet_of_modEqPM
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    {v : Fq2} {m : ℕ} (hv : IsPrimitiveRoot v m) (hqm : modEqPM m (Nat.card Fq) 1) :
    v ∈ Set.range (algebraMap Fq Fq2) ∨ v ∈ muSet Fq Fq2 :=
  ((modEqPM_iff m (Nat.card Fq) 1).mp hqm).imp
    (mem_range_of_isPrimitiveRoot_of_modEq_one hv)
    (mem_muSet_of_isPrimitiveRoot_of_modEq_neg_one hv)

private lemma isPermutation_eightTermPlus_rootUnity_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1) {v : Fq2} (hv : IsPrimitiveRoot v m)
    {a : Fq2} (ha : a ≠ 0) :
    (X ^ r * (C a * eightTermDPlus Q R S v).comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      Nat.Coprime r (Nat.card Fq - 1) ∧
        (((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
          ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq - 1))) := by
  have h := isPermutation_eightTermPlus_iff hdeg hp hk hq hQ hR hS hr hmod
    (mem_range_or_muSet_of_modEqPM hv hqm) (isPrimitiveRoot_pow_two_ne_one hv hm) ha
  dsimp only at h
  rw [h, mem_range_iff_modEq_one_of_isPrimitiveRoot (by omega) hv,
    mem_muSet_iff_modEq_neg_one_of_isPrimitiveRoot hv]

private lemma isPermutation_eightTermMinus_rootUnity_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1) {v : Fq2} (hv : IsPrimitiveRoot v m)
    {a : Fq2} (ha : a ≠ 0) :
    (X ^ r * (C a * eightTermDMinus Q R S v).comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      (Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ Nat.Coprime r (Nat.card Fq - 1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1 := by
  have h := isPermutation_eightTermMinus_iff hdeg hp hk hq hQ hR hS hr hmod
    (mem_range_or_muSet_of_modEqPM hv hqm) (isPrimitiveRoot_pow_two_ne_one hv hm) ha
  dsimp only at h
  rw [h, mem_range_iff_modEq_one_of_isPrimitiveRoot (by omega) hv]

/-- Permutation classification for $X^r B_1(X^{q-1})$ when
$(Q, R, S) \equiv \pm (1, 1, 1) \pmod m$ and $q \equiv \pm 1 \pmod m$. -/
theorem isPermutation_mth_B1_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1) {v : Fq2} (hv : IsPrimitiveRoot v m)
    (htriple : tripleModEqPM m Q R S 1 1 1) :
    (X ^ r * (pentanomialB1 Q R S (rootUnityCoeff v)).comp
        (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      Nat.Coprime r (Nat.card Fq - 1) ∧
        (((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
          ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq - 1))) := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  rcases (tripleModEqPM_iff m Q R S 1 1 1).mp htriple with ⟨hcQ, hcR, hcS⟩ | ⟨hcQ, hcR, hcS⟩
  · rw [pentanomialB1_eq_eightTermDPlus_of_one_one_one hm hv hcQ hcR hcS]
    exact isPermutation_eightTermPlus_rootUnity_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv
      (inv_ne_zero (v_cubed_sub_v_ne_zero hv0 hv2))
  · rw [perm_reciprocal_of_modEq hdeg hr hmod (natDegree_pentanomialB1_le Q R S _) (Or.inl rfl),
      C_1, one_mul, reflect_pentanomialB1_eq_eightTermDPlus_of_neg_one hm hv hcQ hcR hcS]
    exact isPermutation_eightTermPlus_rootUnity_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv
      (inv_ne_zero (one_sub_inv_sq_ne_zero hv2))

/-- Permutation classification for $X^r B_2(X^{q-1})$ when
$(Q, R, S) \equiv \pm (1, 1, -1) \pmod m$ and $q \equiv \pm 1 \pmod m$. -/
theorem isPermutation_mth_B2_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1) {v : Fq2} (hv : IsPrimitiveRoot v m)
    (htriple : tripleModEqPM m Q R S 1 1 (-1)) :
    (X ^ r * (pentanomialB2 Q R S (rootUnityCoeff v)).comp
        (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      Nat.Coprime r (Nat.card Fq - 1) ∧
        (((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
          ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq - 1))) := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  rcases (tripleModEqPM_iff m Q R S 1 1 (-1)).mp htriple with ⟨hcQ, hcR, hcS⟩ | ⟨hcQ, hcR, hcS⟩
  · rw [pentanomialB2_eq_eightTermDPlus_of_one_one_neg_one hm hv hcQ hcR hcS]
    exact isPermutation_eightTermPlus_rootUnity_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv
      (inv_ne_zero (sub_ne_zero.mpr hv2))
  · rw [neg_neg] at hcS
    rw [perm_reciprocal_of_modEq hdeg hr hmod (natDegree_pentanomialB2_le Q R S _) (Or.inr rfl),
      neg_reflect_pentanomialB2_eq_eightTermDPlus_of_neg_one_neg_one_one hm hv hcQ hcR hcS]
    exact isPermutation_eightTermPlus_rootUnity_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv
      (inv_ne_zero (inv_sub_self_ne_zero hv0 hv2))

/-- **First classification of permutation pentanomials via roots of unity** (sum exponent family):
for $q = p^k$ ($p$ prime, $k > 0$), $Q, R, S$ powers of $p$, $r > 0$ with
$r \equiv Q + R + S \pmod{q + 1}$, $m \ge 3$ with $q \equiv \pm 1 \pmod m$, a primitive $m$-th
root of unity $v \in F_{q^2}$, and $B = B_1$ with $(Q, R, S) \equiv \pm (1, 1, 1) \pmod m$ or
$B = B_2$ with $(Q, R, S) \equiv \pm (1, 1, -1) \pmod m$, the polynomial $X^r B(X^{q-1})$ permutes
$F_{q^2}$ if and only if $\gcd(r, q - 1) = 1$ and either ($q \equiv 1 \pmod m$ and
$\gcd(Q + R + S, q + 1) = 1$) or ($q \equiv -1 \pmod m$ and $\gcd(Q + R + S, q - 1) = 1$). -/
theorem isPermutation_mth_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1) {v : Fq2} (hv : IsPrimitiveRoot v m)
    {B : Fq2[X]}
    (hB : (B = pentanomialB1 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 1) ∨
      (B = pentanomialB2 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 (-1))) :
    (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      Nat.Coprime r (Nat.card Fq - 1) ∧
        (((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
          ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq - 1))) := by
  rcases hB with ⟨rfl, htr⟩ | ⟨rfl, htr⟩
  · exact isPermutation_mth_B1_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv htr
  · exact isPermutation_mth_B2_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv htr

/-- Permutation classification for $X^r B_2(X^{q-1})$ when
$(Q, R, S) \equiv \pm (1, 1, 1) \pmod m$ and $q \equiv \pm 1 \pmod m$. -/
theorem isPermutation_mth_prime_B2_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1) {v : Fq2} (hv : IsPrimitiveRoot v m)
    (htriple : tripleModEqPM m Q R S 1 1 1) :
    (X ^ r * (pentanomialB2 Q R S (rootUnityCoeff v)).comp
        (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      (Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ Nat.Coprime r (Nat.card Fq - 1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1 := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  rcases (tripleModEqPM_iff m Q R S 1 1 1).mp htriple with ⟨hcQ, hcR, hcS⟩ | ⟨hcQ, hcR, hcS⟩
  · rw [pentanomialB2_eq_eightTermDMinus_of_one_one_one hm hv hcQ hcR hcS]
    exact isPermutation_eightTermMinus_rootUnity_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv
      (inv_ne_zero (v_cubed_sub_v_ne_zero hv0 hv2))
  · rw [perm_reciprocal_of_modEq hdeg hr hmod (natDegree_pentanomialB2_le Q R S _) (Or.inl rfl),
      C_1, one_mul, reflect_pentanomialB2_eq_eightTermDMinus_of_neg_one hm hv hcQ hcR hcS]
    exact isPermutation_eightTermMinus_rootUnity_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv
      (inv_ne_zero (one_sub_inv_sq_ne_zero hv2))

/-- Permutation classification for $X^r B_3(X^{q-1})$ when
$(Q, R, S) \equiv \pm (1, -1, 1) \pmod m$ and $q \equiv \pm 1 \pmod m$. -/
theorem isPermutation_mth_prime_B3_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1) {v : Fq2} (hv : IsPrimitiveRoot v m)
    (htriple : tripleModEqPM m Q R S 1 (-1) 1) :
    (X ^ r * (pentanomialB3 Q R S (rootUnityCoeff v)).comp
        (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      (Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ Nat.Coprime r (Nat.card Fq - 1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1 := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  rcases (tripleModEqPM_iff m Q R S 1 (-1) 1).mp htriple with ⟨hcQ, hcR, hcS⟩ | ⟨hcQ, hcR, hcS⟩
  · rw [perm_reciprocal_of_modEq hdeg hr hmod (natDegree_pentanomialB3_le Q R S _) (Or.inl rfl),
      C_1, one_mul, reflect_pentanomialB3_eq_eightTermDMinus_of_one_neg_one_one hm hv hcQ hcR hcS]
    exact isPermutation_eightTermMinus_rootUnity_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv
      (inv_ne_zero (sub_ne_zero.mpr hv2))
  · rw [neg_neg] at hcR
    rw [pentanomialB3_eq_eightTermDMinus_of_neg_one_one_neg_one hm hv hcQ hcR hcS]
    exact isPermutation_eightTermMinus_rootUnity_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv
      (inv_ne_zero (self_sub_inv_ne_zero hv0 hv2))

/-- Permutation classification for $X^r B_1(X^{q-1})$ when
$(Q, R, S) \equiv \pm (1, 1, -1) \pmod m$ and $q \equiv \pm 1 \pmod m$. -/
theorem isPermutation_mth_prime_B1_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1) {v : Fq2} (hv : IsPrimitiveRoot v m)
    (htriple : tripleModEqPM m Q R S 1 1 (-1)) :
    (X ^ r * (pentanomialB1 Q R S (rootUnityCoeff v)).comp
        (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      (Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ Nat.Coprime r (Nat.card Fq - 1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1 := by
  have hv0 := hv.ne_zero (by omega); have hv2 := isPrimitiveRoot_pow_two_ne_one hv hm
  rcases (tripleModEqPM_iff m Q R S 1 1 (-1)).mp htriple with ⟨hcQ, hcR, hcS⟩ | ⟨hcQ, hcR, hcS⟩
  · rw [pentanomialB1_eq_eightTermDMinus_of_one_one_neg_one hm hv hcQ hcR hcS]
    exact isPermutation_eightTermMinus_rootUnity_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv
      (inv_ne_zero (sub_ne_zero.mpr hv2))
  · rw [neg_neg] at hcS
    rw [perm_reciprocal_of_modEq hdeg hr hmod (natDegree_pentanomialB1_le Q R S _) (Or.inr rfl),
      neg_reflect_pentanomialB1_eq_eightTermDMinus_of_neg_one_neg_one_one hm hv hcQ hcR hcS]
    exact isPermutation_eightTermMinus_rootUnity_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv
      (inv_ne_zero (inv_sub_self_ne_zero hv0 hv2))

/-- **Second classification of permutation pentanomials via roots of unity** (difference exponent
family): for $q = p^k$ ($p$ prime, $k > 0$), $Q, R, S$ powers of $p$, $r > 0$ with
$r \equiv Q + R + S \pmod{q + 1}$, $m \ge 3$ with $q \equiv \pm 1 \pmod m$, a primitive $m$-th
root of unity $v \in F_{q^2}$, and $B = B_2$ with $(Q, R, S) \equiv \pm (1, 1, 1) \pmod m$,
$B = B_3$ with $(Q, R, S) \equiv \pm (1, -1, 1) \pmod m$, or $B = B_1$ with
$(Q, R, S) \equiv \pm (1, 1, -1) \pmod m$, the polynomial $X^r B(X^{q-1})$ permutes $F_{q^2}$ if
and only if $q \equiv 1 \pmod m$, $\gcd(r, q - 1) = 1$, and $\gcd(Q + R - S, q + 1) = 1$. -/
theorem isPermutation_mth_prime_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1) {v : Fq2} (hv : IsPrimitiveRoot v m)
    {B : Fq2[X]}
    (hB : (B = pentanomialB2 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 1) ∨
      (B = pentanomialB3 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 (-1) 1) ∨
      (B = pentanomialB1 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 (-1))) :
    (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      (Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ Nat.Coprime r (Nat.card Fq - 1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1 := by
  rcases hB with ⟨rfl, htr⟩ | ⟨rfl, htr⟩ | ⟨rfl, htr⟩
  · exact isPermutation_mth_prime_B2_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv htr
  · exact isPermutation_mth_prime_B3_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv htr
  · exact isPermutation_mth_prime_B1_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv htr

/-- Sufficient conditions for $f_1(X) = X^r B_1(X^{q-1})$ to permute $F_{q^2}$ for a primitive
$m$-th root of unity $v \in F_{q^2}$ ($m \ge 3$). Note that $q^2 \equiv 1 \pmod m$ holds
automatically from `hdeg` and `hv` via `natCard_sq_modEq_one_of_isPrimitiveRoot`. -/
theorem isPermutation_pp5_f1
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hr_cop : Nat.Coprime r (Nat.card Fq - 1)) (hm : 3 ≤ m) {v : Fq2} (hv : IsPrimitiveRoot v m)
    (hcond :
      ((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 1 ∧
        Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
      ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 1 ∧
        Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
      ((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 (-1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1)) :
    (X ^ r * (pentanomialB1 Q R S (rootUnityCoeff v)).comp
        (X ^ (Nat.card Fq - 1))).IsPermutation := by
  rcases hcond with ⟨hq1, htr, hcop⟩ | ⟨hqm1, htr, hcop⟩ | ⟨hq1, htr, hgcd⟩
  · exact (isPermutation_mth_B1_iff hdeg hp hk hq hQ hR hS hr hmod hm
      ((modEqPM_iff m (Nat.card Fq) 1).mpr (Or.inl hq1)) hv htr).mpr ⟨hr_cop, Or.inl ⟨hq1, hcop⟩⟩
  · exact (isPermutation_mth_B1_iff hdeg hp hk hq hQ hR hS hr hmod hm
      ((modEqPM_iff m (Nat.card Fq) 1).mpr (Or.inr hqm1)) hv htr).mpr
      ⟨hr_cop, Or.inr ⟨hqm1, hcop⟩⟩
  · exact (isPermutation_mth_prime_B1_iff hdeg hp hk hq hQ hR hS hr hmod hm
      ((modEqPM_iff m (Nat.card Fq) 1).mpr (Or.inl hq1)) hv htr).mpr ⟨hq1, hr_cop, hgcd⟩

/-- Sufficient conditions for $f_2(X) = X^r B_2(X^{q-1})$ to permute $F_{q^2}$ for a primitive
$m$-th root of unity $v \in F_{q^2}$ ($m \ge 3$). Note that $q^2 \equiv 1 \pmod m$ holds
automatically from `hdeg` and `hv` via `natCard_sq_modEq_one_of_isPrimitiveRoot`. -/
theorem isPermutation_pp5_f2
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hr_cop : Nat.Coprime r (Nat.card Fq - 1)) (hm : 3 ≤ m) {v : Fq2} (hv : IsPrimitiveRoot v m)
    (hcond :
      ((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 (-1) ∧
        Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
      ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 (-1) ∧
        Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
      ((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 1 ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1) ∨
      ((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 (-1) 1 ∧
        Int.gcd ((Q : ℤ) - R - S) (Nat.card Fq + 1) = 1)) :
    (X ^ r * (pentanomialB2 Q R S (rootUnityCoeff v)).comp
        (X ^ (Nat.card Fq - 1))).IsPermutation := by
  rcases hcond with ⟨hq1, htr, hcop⟩ | ⟨hqm1, htr, hcop⟩ | ⟨hq1, htr, hgcd⟩ | ⟨hq1, htr, hgcd⟩
  · exact (isPermutation_mth_B2_iff hdeg hp hk hq hQ hR hS hr hmod hm
      ((modEqPM_iff m (Nat.card Fq) 1).mpr (Or.inl hq1)) hv htr).mpr ⟨hr_cop, Or.inl ⟨hq1, hcop⟩⟩
  · exact (isPermutation_mth_B2_iff hdeg hp hk hq hQ hR hS hr hmod hm
      ((modEqPM_iff m (Nat.card Fq) 1).mpr (Or.inr hqm1)) hv htr).mpr
      ⟨hr_cop, Or.inr ⟨hqm1, hcop⟩⟩
  · exact (isPermutation_mth_prime_B2_iff hdeg hp hk hq hQ hR hS hr hmod hm
      ((modEqPM_iff m (Nat.card Fq) 1).mpr (Or.inl hq1)) hv htr).mpr ⟨hq1, hr_cop, hgcd⟩
  · have hmod' : r ≡ S + R + Q [MOD Nat.card Fq + 1] := by
      simpa only [show S + R + Q = Q + R + S by omega] using hmod
    have htr' : tripleModEqPM m S R Q 1 (-1) 1 := by
      rw [tripleModEqPM_iff] at htr ⊢
      exact htr.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h2, h1⟩) (fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h2, h1⟩)
    have hgcd' : Int.gcd ((S : ℤ) + R - Q) (Nat.card Fq + 1) = 1 := by
      rw [show (S : ℤ) + R - Q = -((Q : ℤ) - R - S) by ring, Int.gcd, Int.natAbs_neg, ← Int.gcd]
      exact hgcd
    rw [← pentanomialB3_swap_eq_pentanomialB2]
    exact (isPermutation_mth_prime_B3_iff hdeg hp hk hq hS hR hQ hr hmod' hm
      ((modEqPM_iff m (Nat.card Fq) 1).mpr (Or.inl hq1)) hv htr').mpr ⟨hq1, hr_cop, hgcd'⟩

/-- **Two general classes of permutation pentanomials via roots of unity**: unified sufficient
conditions for $f_1(X) = X^r B_1(X^{q-1})$ and $f_2(X) = X^r B_2(X^{q-1})$ to permute $F_{q^2}$
for a primitive $m$-th root of unity $v \in F_{q^2}$ ($m \ge 3$). Note that $q^2 \equiv 1 \pmod m$
holds automatically from `hdeg` and `hv` via `natCard_sq_modEq_one_of_isPrimitiveRoot`. -/
theorem isPermutation_pp5
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hr_cop : Nat.Coprime r (Nat.card Fq - 1)) (hm : 3 ≤ m) {v : Fq2} (hv : IsPrimitiveRoot v m) :
    ((((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 1 ∧
          Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
        ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 1 ∧
          Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
        ((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 (-1) ∧
          Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1)) →
      (X ^ r * (pentanomialB1 Q R S (rootUnityCoeff v)).comp
          (X ^ (Nat.card Fq - 1))).IsPermutation) ∧
    ((((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 (-1) ∧
          Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
        ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 (-1) ∧
          Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
        ((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 1 ∧
          Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1) ∨
        ((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 (-1) 1 ∧
          Int.gcd ((Q : ℤ) - R - S) (Nat.card Fq + 1) = 1)) →
      (X ^ r * (pentanomialB2 Q R S (rootUnityCoeff v)).comp
          (X ^ (Nat.card Fq - 1))).IsPermutation) :=
  ⟨isPermutation_pp5_f1 hdeg hp hk hq hQ hR hS hr hmod hr_cop hm hv,
    isPermutation_pp5_f2 hdeg hp hk hq hQ hR hS hr hmod hr_cop hm hv⟩

/-- Reciprocal invariance for the first pentanomial classification: replacing $B(X)$ by
$\varepsilon X^{Q+R+S} B(1/X)$ ($\varepsilon \in \{1, -1\}$) preserves the permutation
characterization of `isPermutation_mth_iff`. -/
theorem isPermutation_mth_reflect_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1) {v : Fq2} (hv : IsPrimitiveRoot v m)
    {B : Fq2[X]}
    (hB : (B = pentanomialB1 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 1) ∨
      (B = pentanomialB2 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 (-1)))
    {ε : Fq2} (hε : ε = 1 ∨ ε = -1) :
    (X ^ r * (C ε * B.reflect (Q + R + S)).comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      Nat.Coprime r (Nat.card Fq - 1) ∧
        (((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
          ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m] ∧ Nat.Coprime (Q + R + S) (Nat.card Fq - 1))) := by
  have hB_deg : B.natDegree ≤ Q + R + S := by
    rcases hB with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact natDegree_pentanomialB1_le Q R S _
    · exact natDegree_pentanomialB2_le Q R S _
  rw [← perm_reciprocal_of_modEq hdeg hr hmod hB_deg hε]
  exact isPermutation_mth_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv hB

/-- Reciprocal invariance for the second pentanomial classification: replacing $B(X)$ by
$\varepsilon X^{Q+R+S} B(1/X)$ ($\varepsilon \in \{1, -1\}$) preserves the permutation
characterization of `isPermutation_mth_prime_iff`. -/
theorem isPermutation_mth_prime_reflect_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hm : 3 ≤ m) (hqm : modEqPM m (Nat.card Fq) 1) {v : Fq2} (hv : IsPrimitiveRoot v m)
    {B : Fq2[X]}
    (hB : (B = pentanomialB2 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 1) ∨
      (B = pentanomialB3 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 (-1) 1) ∨
      (B = pentanomialB1 Q R S (rootUnityCoeff v) ∧ tripleModEqPM m Q R S 1 1 (-1)))
    {ε : Fq2} (hε : ε = 1 ∨ ε = -1) :
    (X ^ r * (C ε * B.reflect (Q + R + S)).comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      (Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ Nat.Coprime r (Nat.card Fq - 1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1 := by
  have hB_deg : B.natDegree ≤ Q + R + S := by
    rcases hB with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact natDegree_pentanomialB2_le Q R S _
    · exact natDegree_pentanomialB3_le Q R S _
    · exact natDegree_pentanomialB1_le Q R S _
  rw [← perm_reciprocal_of_modEq hdeg hr hmod hB_deg hε]
  exact isPermutation_mth_prime_iff hdeg hp hk hq hQ hR hS hr hmod hm hqm hv hB

/-- Reciprocal invariance for the sufficient conditions of `isPermutation_pp5`: replacing
$B_1, B_2$ by $\varepsilon X^{Q+R+S} B_j(1/X)$ ($\varepsilon \in \{1, -1\}$) preserves permutation
over $F_{q^2}$. -/
theorem isPermutation_pp5_reflect
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j)
    (hS : ∃ l : ℕ, S = p ^ l) (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    (hr_cop : Nat.Coprime r (Nat.card Fq - 1)) (hm : 3 ≤ m)
    {v : Fq2} (hv : IsPrimitiveRoot v m) {ε : Fq2} (hε : ε = 1 ∨ ε = -1) :
    ((((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 1 ∧
          Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
        ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 1 ∧
          Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
        ((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 (-1) ∧
          Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1)) →
      (X ^ r * (C ε * (pentanomialB1 Q R S (rootUnityCoeff v)).reflect (Q + R + S)).comp
          (X ^ (Nat.card Fq - 1))).IsPermutation) ∧
    ((((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 (-1) ∧
          Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
        ((Nat.card Fq : ℤ) ≡ -1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 (-1) ∧
          Nat.Coprime (Q + R + S) (Nat.card Fq - 1)) ∨
        ((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 1 1 ∧
          Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1) ∨
        ((Nat.card Fq : ℤ) ≡ 1 [ZMOD m] ∧ tripleModEqPM m Q R S 1 (-1) 1 ∧
          Int.gcd ((Q : ℤ) - R - S) (Nat.card Fq + 1) = 1)) →
      (X ^ r * (C ε * (pentanomialB2 Q R S (rootUnityCoeff v)).reflect (Q + R + S)).comp
          (X ^ (Nat.card Fq - 1))).IsPermutation) :=
  ⟨fun hcond ↦ (perm_reciprocal_of_modEq hdeg hr hmod (natDegree_pentanomialB1_le Q R S _) hε).mp
      (isPermutation_pp5_f1 hdeg hp hk hq hQ hR hS hr hmod hr_cop hm hv hcond),
    fun hcond ↦ (perm_reciprocal_of_modEq hdeg hr hmod (natDegree_pentanomialB2_le Q R S _) hε).mp
      (isPermutation_pp5_f2 hdeg hp hk hq hQ hR hS hr hmod hr_cop hm hv hcond)⟩

end PentanomialClassifications

end Papers.arxiv_2606_31262
